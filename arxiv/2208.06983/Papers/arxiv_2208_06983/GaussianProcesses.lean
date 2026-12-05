module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Cole Thierrin, Fady Alajaji, Tamás
   Linder, "R\'{e}nyi Cross-Entropy Measures for Common Distributions and Processes with
   Memory", arXiv:2208.06983 (v1), https://arxiv.org/abs/2208.06983v1, DOI:
   https://doi.org/10.3390/e24101417. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06983.Defs
public import Papers.arxiv_2208_06983.GaussianFamilies
public import PaperLib.Analysis.Toeplitz.Matrix
public import PaperLib.Analysis.Toeplitz.Positivity
public import PaperLib.Analysis.Toeplitz.Szego
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Rényi and Natural Rényi Differential Cross-Entropy Rates for Stationary Gaussian Processes

Formalization of Section 4 (Table 3) of Thierrin, Alajaji, and Linder
(`arXiv:2208.06983v1`): Shannon, Rényi, and Natural Rényi differential cross-entropy rates between
two stationary zero-mean Gaussian processes with bounded positive even spectral densities `f` and
`g`, proved under standard Lean axioms via the Szegő eigenvalue distribution
theorem, concavity of `log det`, and Loewner matrix inversion antitonicity.

## Main declarations

- `specSymbol`, `toeplitzCovMatrix`: 1D lift of a real spectral density to `(Fin 1 → ℝ) → ℂ` and
  real `n × n` Toeplitz covariance matrix `T_n(f)` with entries
  `(2π)⁻¹ ∫_{-π}^π f(θ) cos((i - j) θ) dθ`.
- `toeplitzCovMatrix_posDef`, `eigenvalues_toeplitzCovMatrix_mem_Icc`: positive definiteness and
  spectral enclosure `[m_f, M_f]` for `toeplitzCovMatrix n f`.
- `tendsto_inv_mul_log_det_toeplitzCovMatrix`: Szegő log-determinant asymptotic
  `n⁻¹ log det T_n(ψ) → (2π)⁻¹ ∫₀^{2π} log ψ(θ) dθ`.
- `tendsto_inv_mul_trace_inv_mul_toeplitzCovMatrix`: asymptotic trace-ratio limit
  `n⁻¹ tr(T_n(g)⁻¹ T_n(f)) → (2π)⁻¹ ∫₀^{2π} (f(θ) / g(θ)) dθ` via `log det` concavity.
- `gaussianProcess_diffShannonCrossEntropyRate`, `gaussianProcess_diffRenyiCrossEntropyRate`,
  `gaussianProcess_diffNaturalRenyiCrossEntropyRate`: Section 4 Table 3 cross-entropy rates.
- `isStationaryCenteredGaussianSeq_toeplitzCov`: finite-block law and Lebesgue density
  identification for stationary zero-mean Gaussian processes.
- `isGaussianProcess_diffShannonCrossEntropyRate`,
  `isGaussianProcess_diffRenyiCrossEntropyRate`,
  `isGaussianProcess_diffNaturalRenyiCrossEntropyRate`: Section 4 Table 3 cross-entropy rates
  stated directly on `IsGaussianProcess` finite-block Lebesgue densities.

## Source correspondence

- `conference_101719.tex`, Section 4, Table 3.

## Formalization Notes

- **Rényi differential cross-entropy rate (Table 3)**: prints
  `h(λ) = f(λ) + (α - 1) g(λ)` with `f` and `g` swapped; the exact auxiliary spectral density is
  `h(λ) = g(λ) + (α - 1) f(λ)`.
- **Natural Rényi differential cross-entropy rate (Table 3)**: prints
  `(1 / 2) ln(4π² α^{1 / (α - 1)})` instead of `(1 / 2) ln(2π α^{1 / (α - 1)})` and
  `j(λ) = α f(λ) + (1 - α) g(λ)` instead of `j(λ) = α g(λ) + (1 - α) f(λ)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped Matrix MatrixOrder RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2208_06983

section Helpers

private lemma intervalIntegrable_Icc_iff {E : Type*} [NormedAddCommGroup E] (φ : ℝ → E) :
    IntervalIntegrable φ volume (-π) π ↔ IntegrableOn φ (Icc (-π) π) volume := by
  have hle : -π ≤ π := by linarith [Real.pi_pos]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle,
    integrableOn_congr_set_ae Ioc_ae_eq_Icc]

private lemma intervalIntegral_symm_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : ℝ → E) :
    ∫ t in (-π)..π, φ t = ∫ t in Icc (-π) π, φ t := by
  have hle : -π ≤ π := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hle, integral_Icc_eq_integral_Ioc]

private lemma integrableOn_symmPiBox_comp {E : Type*} [NormedAddCommGroup E] (φ : ℝ → E) :
    IntegrableOn (fun θ : Fin 1 → ℝ ↦ φ (θ 0)) (symmPiBox 1) volume ↔
      IntegrableOn φ (Icc (-π) π) volume := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hpre : e ⁻¹' Icc (-π) π = symmPiBox 1 := by
    ext θ
    simp only [mem_preimage, mem_Icc, mem_symmPiBox_iff, Fin.forall_fin_one]
    rfl
  rw [← hpre, show (fun θ : Fin 1 → ℝ ↦ φ (θ 0)) = φ ∘ e from rfl]
  exact hmp.integrableOn_comp_preimage (f := φ) (s := Icc (-π) π) e.measurableEmbedding

private lemma setIntegral_symmPiBox_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) :
    ∫ θ in symmPiBox 1, φ (θ 0) = ∫ t in Icc (-π) π, φ t := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hpre : e ⁻¹' Icc (-π) π = symmPiBox 1 := by
    ext θ
    simp only [mem_preimage, mem_Icc, mem_symmPiBox_iff, Fin.forall_fin_one]
    rfl
  rw [← hpre]
  exact hmp.setIntegral_preimage_emb e.measurableEmbedding φ (Icc (-π) π)

private lemma intervalIntegrable_two_pi_of_periodic {E : Type*} [NormedAddCommGroup E]
    {φ : ℝ → E} (hper : Function.Periodic φ (2 * π))
    (hint : IntervalIntegrable φ volume (-π) π) :
    IntervalIntegrable φ volume 0 (2 * π) := by
  have hpi : -π + 2 * π = π := by ring
  have h0 : (0 : ℝ) + 2 * π = 2 * π := zero_add _
  have hint' : IntervalIntegrable φ volume (-π) (-π + 2 * π) := by rwa [hpi]
  have h := (hper.intervalIntegrable_iff (t₁ := 0) (t₂ := -π)).mpr hint'
  rwa [h0] at h

private lemma intervalIntegral_two_pi_eq_symm_of_periodic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : ℝ → E} (hper : Function.Periodic φ (2 * π)) :
    ∫ t in (0 : ℝ)..(2 * π), φ t = ∫ t in (-π)..π, φ t := by
  have hpi : -π + 2 * π = π := by ring
  have h0 : (0 : ℝ) + 2 * π = 2 * π := zero_add _
  simpa [h0, hpi] using hper.intervalIntegral_add_eq 0 (-π)

private lemma bounds_univ_of_periodic {φ : ℝ → ℝ} (hper : Function.Periodic φ (2 * π))
    {m M : ℝ} (hbdd : ∀ θ ∈ Icc (-π) π, m ≤ φ θ ∧ φ θ ≤ M) (θ : ℝ) :
    m ≤ φ θ ∧ φ θ ≤ M := by
  let t : ℝ := toIocMod Real.two_pi_pos (-π) θ
  have ht_mem : t ∈ Icc (-π) π := by
    have hmem := toIocMod_mem_Ioc Real.two_pi_pos (-π) θ
    rw [show -π + 2 * π = π by ring] at hmem
    exact Ioc_subset_Icc_self hmem
  have ht_eq : φ t = φ θ := by
    let k : ℤ := toIocDiv Real.two_pi_pos (-π) θ
    have hadd : t + k • (2 * π) = θ := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-π) θ
    rw [← hadd]
    exact (hper.zsmul k t).symm
  rw [← ht_eq]
  exact hbdd t ht_mem

private lemma intervalIntegrable_log_of_bounds {φ : ℝ → ℝ}
    (hint : IntervalIntegrable φ volume (-π) π) {m M : ℝ} (hm : 0 < m)
    (hbdd : ∀ θ ∈ Icc (-π) π, m ≤ φ θ ∧ φ θ ≤ M) :
    IntervalIntegrable (fun θ ↦ Real.log (φ θ)) volume (-π) π := by
  rw [intervalIntegrable_Icc_iff] at hint ⊢
  have hmeas : AEStronglyMeasurable (fun θ ↦ Real.log (φ θ)) (volume.restrict (Icc (-π) π)) :=
    (Real.measurable_log.comp_aemeasurable hint.aemeasurable).aestronglyMeasurable
  let B : ℝ := max |Real.log m| |Real.log M|
  refine Integrable.mono'
    (integrableOn_const (C := B) (hs := isCompact_Icc.measure_lt_top.ne)) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  have hθ_b := hbdd θ hθ
  have hm_le : Real.log m ≤ Real.log (φ θ) := Real.log_le_log hm hθ_b.1
  have hle_M : Real.log (φ θ) ≤ Real.log M :=
    Real.log_le_log (lt_of_lt_of_le hm hθ_b.1) hθ_b.2
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (Real.log m), le_max_left |Real.log m| |Real.log M|],
    by linarith [le_abs_self (Real.log M), le_max_right |Real.log m| |Real.log M|]⟩

private lemma intervalIntegrable_div_of_bounds {f g : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume (-π) π) (hg_int : IntervalIntegrable g volume (-π) π)
    {m_f M_f m_g M_g : ℝ} (hm_f : 0 < m_f) (hm_g : 0 < m_g)
    (hf_bdd : ∀ θ ∈ Icc (-π) π, m_f ≤ f θ ∧ f θ ≤ M_f)
    (hg_bdd : ∀ θ ∈ Icc (-π) π, m_g ≤ g θ ∧ g θ ≤ M_g) :
    IntervalIntegrable (fun θ ↦ f θ / g θ) volume (-π) π := by
  rw [intervalIntegrable_Icc_iff] at hf_int hg_int ⊢
  have hmeas : AEStronglyMeasurable (fun θ ↦ f θ / g θ) (volume.restrict (Icc (-π) π)) :=
    (hf_int.aestronglyMeasurable.mul
      (measurable_inv.comp_aemeasurable hg_int.aemeasurable).aestronglyMeasurable).congr
      (Eventually.of_forall fun θ ↦ (div_eq_mul_inv (f θ) (g θ)).symm)
  refine Integrable.mono'
    (integrableOn_const (C := M_f / m_g) (hs := isCompact_Icc.measure_lt_top.ne)) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  have hfθ := hf_bdd θ hθ
  have hgθ := hg_bdd θ hθ
  have hf0 : 0 ≤ f θ := (lt_of_lt_of_le hm_f hfθ.1).le
  have hg0 : 0 < g θ := lt_of_lt_of_le hm_g hgθ.1
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hf0 hg0.le)]
  exact div_le_div₀ (lt_of_lt_of_le hm_f (hfθ.1.trans hfθ.2)).le hfθ.2 hm_g hgθ.1

open scoped ComplexOrder in
private lemma toeplitzReindex_posDef_to_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hAc : (A.map Complex.ofReal).PosDef) : A.PosDef := by
  have hHerm : A.IsHermitian := by
    ext i j
    have hij := congrArg Complex.re (congrFun (congrFun hAc.isHermitian.eq i) j)
    simpa [Matrix.conjTranspose_apply] using hij
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  let z : Fin n → ℂ := fun i ↦ (x i : ℂ)
  have hz : z ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by simpa [z] using congrFun h0 i)
  have hre := hAc.re_dotProduct_pos hz
  have heq : (star z ⬝ᵥ (A.map Complex.ofReal *ᵥ z)).re = x ⬝ᵥ (A *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, z, Complex.star_def,
      Complex.conj_ofReal, Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.ofReal_re]
  simpa [star_trivial, heq] using hre

end Helpers

/-! ### 1. Toeplitz Covariance Matrices and Spectral Enclosure -/

section ToeplitzCovariance

/-- Lift of a real spectral density `f : ℝ → ℝ` to a 1D complex Toeplitz symbol on `Fin 1 → ℝ`. -/
@[expose] def specSymbol (f : ℝ → ℝ) : (Fin 1 → ℝ) → ℂ :=
  fun θ ↦ (f (θ 0) : ℂ)

theorem specSymbol_def (f : ℝ → ℝ) :
    specSymbol f = fun θ ↦ (f (θ 0) : ℂ) := rfl

@[simp]
theorem specSymbol_apply (f : ℝ → ℝ) (θ : Fin 1 → ℝ) :
    specSymbol f θ = (f (θ 0) : ℂ) := rfl

private lemma specSymbol_eq_tensorProdFun (f : ℝ → ℝ) :
    specSymbol f = MeasureTheory.tensorProdFun (fun _ : Fin 1 ↦ fun t ↦ (f t : ℂ)) := by
  ext θ
  simp [specSymbol_apply, MeasureTheory.tensorProdFun_apply]

/-- The `n × n` real Toeplitz covariance matrix `T_n(f)` generated by a real spectral density
`f : ℝ → ℝ`, obtained from `Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) (specSymbol f)` via the
canonical `Fin (∏ _ : Fin 1, n) ≃ Fin n` reindexing and entrywise real part. -/
@[expose] def toeplitzCovMatrix (n : ℕ) (f : ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) (specSymbol f)).reindex
    (finCongr (Fin.prod_univ_one fun _ ↦ n))
    (finCongr (Fin.prod_univ_one fun _ ↦ n))).map Complex.re

theorem toeplitzCovMatrix_def (n : ℕ) (f : ℝ → ℝ) :
    toeplitzCovMatrix n f =
      ((Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) (specSymbol f)).reindex
        (finCongr (Fin.prod_univ_one fun _ ↦ n))
        (finCongr (Fin.prod_univ_one fun _ ↦ n))).map Complex.re := rfl

private lemma multilevelToeplitz_specSymbol_reindex (n : ℕ) (f : ℝ → ℝ) :
    (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) (specSymbol f)).reindex
        (finCongr (Fin.prod_univ_one fun _ ↦ n))
        (finCongr (Fin.prod_univ_one fun _ ↦ n)) =
      Matrix.toeplitz1D n (fun t ↦ (f t : ℂ)) := by
  rw [specSymbol_eq_tensorProdFun, Matrix.multilevelToeplitz_kronProd]
  simpa using Matrix.kronProd_fin_one
    (fun _ : Fin 1 ↦ Matrix.toeplitz1D n (fun t ↦ (f t : ℂ)))

private lemma integrableOn_specSymbol {f : ℝ → ℝ} (hf_int : IntervalIntegrable f volume (-π) π) :
    IntegrableOn (specSymbol f) (symmPiBox 1) volume := by
  have hint_Icc : IntegrableOn f (Icc (-π) π) volume := (intervalIntegrable_Icc_iff f).mp hf_int
  exact Complex.ofRealCLM.integrableOn_comp ((integrableOn_symmPiBox_comp f).mpr hint_Icc)

private lemma fourierCoeff1D_ofReal_re {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume (-π) π) (m : ℤ) :
    (MeasureTheory.fourierCoeff1D (fun t ↦ (f t : ℂ)) m).re =
      (2 * π)⁻¹ * ∫ t in (-π)..π, f t * Real.cos ((m : ℝ) * t) := by
  have hf_Icc : IntegrableOn (fun t ↦ (f t : ℂ)) (Icc (-π) π) volume :=
    Complex.ofRealCLM.integrableOn_comp ((intervalIntegrable_Icc_iff f).mp hf_int)
  have hexp_cont : Continuous fun t : ℝ ↦ Complex.exp (-Complex.I * (m : ℂ) * t) := by
    fun_prop
  have hint_prod : IntegrableOn
      (fun t : ℝ ↦ (f t : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * t)) (Icc (-π) π) volume := by
    refine hf_Icc.norm.mono'
      (hf_Icc.aestronglyMeasurable.mul hexp_cont.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    have harg : -Complex.I * (m : ℂ) * t = ((-(m * t : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hre_const :
      ((2 * (Real.pi : ℂ))⁻¹ *
        ∫ t in Icc (-π) π, (f t : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * t)).re =
      (2 * π)⁻¹ *
        (∫ t in Icc (-π) π, (f t : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * t)).re := by
    have hinv : ((2 * (Real.pi : ℂ))⁻¹) = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [MeasureTheory.fourierCoeff1D_def, hre_const]
  change (2 * π)⁻¹ *
      Complex.reCLM (∫ t in Icc (-π) π, (f t : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * t)) = _
  rw [← Complex.reCLM.integral_comp_comm hint_prod, intervalIntegral_symm_eq_setIntegral]
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  have harg : -Complex.I * (m : ℂ) * t = ((-(m * t : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hexp_re : (Complex.exp (-Complex.I * (m : ℂ) * t)).re = Real.cos ((m : ℝ) * t) := by
    rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  change ((f t : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * t)).re = f t * Real.cos ((m : ℝ) * t)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hexp_re]

/-- Entrywise Fourier cosine representation of `toeplitzCovMatrix n f`:
`toeplitzCovMatrix n f i j = (2π)⁻¹ ∫_{-π}^π f(θ) cos((i - j) θ) dθ`. -/
theorem toeplitzCovMatrix_apply {n : ℕ} {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume (-π) π) (i j : Fin n) :
    toeplitzCovMatrix n f i j =
      (2 * π)⁻¹ * ∫ t in (-π)..π, f t * Real.cos (((i.val : ℤ) - j.val : ℤ) * t) := by
  rw [toeplitzCovMatrix_def, Matrix.map_apply, multilevelToeplitz_specSymbol_reindex,
    Matrix.toeplitz1D_apply]
  exact fourierCoeff1D_ofReal_re hf_int ((i.val : ℤ) - j.val)

/-- Entrywise absolute-lag cosine formula for `toeplitzCovMatrix n f`:
`toeplitzCovMatrix n f i j = (2π)⁻¹ ∫_{-π}^π f(θ) cos(|i - j| θ) dθ`. -/
theorem toeplitzCovMatrix_apply_natAbs {n : ℕ} {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume (-π) π) (i j : Fin n) :
    toeplitzCovMatrix n f i j =
      (2 * π)⁻¹ * ∫ t in (-π)..π, f t * Real.cos ((Int.natAbs ((i : ℤ) - j) : ℝ) * t) := by
  rw [toeplitzCovMatrix_apply hf_int i j]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rcases le_or_gt (0 : ℤ) ((i : ℤ) - j) with h | h
  · rw [← Int.cast_natCast (Int.natAbs ((i : ℤ) - j)), Int.natAbs_of_nonneg h]
  · rw [← Int.cast_natCast (Int.natAbs ((i : ℤ) - j)), Int.ofNat_natAbs_of_nonpos h.le,
      Int.cast_neg, neg_mul, Real.cos_neg]

/-- The Toeplitz matrix of the constant spectral density `1` is the identity matrix. -/
@[simp]
theorem toeplitzCovMatrix_one (n : ℕ) : toeplitzCovMatrix n (fun _ ↦ 1) = 1 := by
  ext i j
  rw [toeplitzCovMatrix_apply intervalIntegrable_const i j, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero, mul_one,
      intervalIntegral.integral_const, smul_eq_mul, ↓reduceIte]
    have h2pi : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    field_simp [h2pi]
    ring
  · have hm : ((i.val : ℤ) - j.val : ℤ) ≠ 0 := by
      intro h0
      exact hij (Fin.ext (by omega))
    have hmr : (((i.val : ℤ) - j.val : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hint : ∫ t in (-π)..π, Real.cos ((((i.val : ℤ) - j.val : ℤ) : ℝ) * t) = 0 := by
      have hmul := intervalIntegral.integral_comp_mul_left (a := -π) (b := π)
        (f := Real.cos) hmr
      rw [hmul, _root_.integral_cos,
        show (((i.val : ℤ) - j.val : ℤ) : ℝ) * (-π) =
          -((((i.val : ℤ) - j.val : ℤ) : ℝ) * π) by ring,
        Real.sin_neg, Real.sin_int_mul_pi, neg_zero, sub_self, smul_zero]
    simp only [one_mul, hint, mul_zero]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hij).symm

private lemma toeplitzCovMatrix_add (n : ℕ) {f g : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume (-π) π) (hg_int : IntervalIntegrable g volume (-π) π) :
    toeplitzCovMatrix n (fun θ ↦ f θ + g θ) = toeplitzCovMatrix n f + toeplitzCovMatrix n g := by
  ext i j
  rw [Matrix.add_apply, toeplitzCovMatrix_apply (hf_int.add hg_int) i j,
    toeplitzCovMatrix_apply hf_int i j, toeplitzCovMatrix_apply hg_int i j]
  have h1 : IntervalIntegrable (fun t ↦ f t * Real.cos (((i.val : ℤ) - j.val : ℤ) * t))
      volume (-π) π :=
    hf_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  have h2 : IntervalIntegrable (fun t ↦ g t * Real.cos (((i.val : ℤ) - j.val : ℤ) * t))
      volume (-π) π :=
    hg_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add h1 h2, mul_add]

private lemma toeplitzCovMatrix_sub (n : ℕ) {f g : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume (-π) π) (hg_int : IntervalIntegrable g volume (-π) π) :
    toeplitzCovMatrix n (fun θ ↦ f θ - g θ) = toeplitzCovMatrix n f - toeplitzCovMatrix n g := by
  ext i j
  rw [Matrix.sub_apply, toeplitzCovMatrix_apply (hf_int.sub hg_int) i j,
    toeplitzCovMatrix_apply hf_int i j, toeplitzCovMatrix_apply hg_int i j]
  have h1 : IntervalIntegrable (fun t ↦ f t * Real.cos (((i.val : ℤ) - j.val : ℤ) * t))
      volume (-π) π :=
    hf_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  have h2 : IntervalIntegrable (fun t ↦ g t * Real.cos (((i.val : ℤ) - j.val : ℤ) * t))
      volume (-π) π :=
    hg_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub h1 h2, mul_sub]

private lemma toeplitzCovMatrix_smul (n : ℕ) (c : ℝ) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume (-π) π) :
    toeplitzCovMatrix n (fun θ ↦ c * f θ) = c • toeplitzCovMatrix n f := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, toeplitzCovMatrix_apply (hf_int.const_mul c) i j,
    toeplitzCovMatrix_apply hf_int i j]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  ring

private lemma map_ofReal_toeplitzCovMatrix (n : ℕ) {f : ℝ → ℝ}
    (hf_even : ∀ θ ∈ Icc (-π) π, f (-θ) = f θ) :
    (toeplitzCovMatrix n f).map Complex.ofReal =
      (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) (specSymbol f)).reindex
        (finCongr (Fin.prod_univ_one fun _ ↦ n))
        (finCongr (Fin.prod_univ_one fun _ ↦ n)) := by
  ext i j
  rw [Matrix.map_apply, toeplitzCovMatrix_def, Matrix.map_apply]
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im]
    let e := finCongr (Fin.prod_univ_one fun _ ↦ n)
    change 0 = (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) (specSymbol f)
      (e.symm i) (e.symm j)).im
    symm
    exact Matrix.multilevelToeplitz_im_eq_zero_of_real_even (fun _ : Fin 1 ↦ n)
      (fun θ _ ↦ Complex.ofReal_im (f (θ 0)))
      (fun θ hθ ↦ by
        simp only [Pi.neg_apply, hf_even (θ 0) (mem_symmPiBox_iff.mp hθ 0)])
      (e.symm i) (e.symm j)

/-- `toeplitzCovMatrix n f` is real symmetric (`IsHermitian`) for every `f : ℝ → ℝ`. -/
theorem isHermitian_toeplitzCovMatrix (n : ℕ) (f : ℝ → ℝ) :
    (toeplitzCovMatrix n f).IsHermitian := by
  have hTℂ : (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) (specSymbol f)).IsHermitian :=
    Matrix.isHermitian_multilevelToeplitz_of_real (fun _ : Fin 1 ↦ n)
      fun θ _ ↦ Complex.ofReal_im (f (θ 0))
  ext i j
  have hij := congrArg Complex.re (congrFun (congrFun hTℂ.eq
    ((finCongr (Fin.prod_univ_one fun _ ↦ n)).symm i))
    ((finCongr (Fin.prod_univ_one fun _ ↦ n)).symm j))
  simpa [toeplitzCovMatrix_def, Matrix.conjTranspose_apply, Matrix.reindex_apply] using hij

open scoped ComplexOrder in
/-- **Positive definiteness of `toeplitzCovMatrix n f`**: if `f` is even, integrable on `[-π, π]`,
and bounded below by `m_f > 0` on `[-π, π]`, then `toeplitzCovMatrix n f` is positive definite
for every `n : ℕ`. -/
theorem toeplitzCovMatrix_posDef (n : ℕ) {f : ℝ → ℝ}
    (hf_even : ∀ θ ∈ Icc (-π) π, f (-θ) = f θ)
    (hf_int : IntervalIntegrable f volume (-π) π)
    {m_f : ℝ} (hm_f : 0 < m_f) (hf_low : ∀ θ ∈ Icc (-π) π, m_f ≤ f θ) :
    (toeplitzCovMatrix n f).PosDef := by
  have hspec_int : IntegrableOn (specSymbol f) (symmPiBox 1) volume :=
    integrableOn_specSymbol hf_int
  have hpos_int : 0 < ∫ θ in symmPiBox 1, (specSymbol f θ).re := by
    change 0 < ∫ θ in symmPiBox 1, f (θ 0)
    rw [setIntegral_symmPiBox_comp f]
    have hconst : ∫ _ in Icc (-π) π, m_f = 2 * π * m_f := by
      simp only [setIntegral_const, Real.volume_real_Icc, show π - -π = 2 * π by ring,
        max_eq_left Real.two_pi_pos.le, smul_eq_mul]
    have hm_pos : 0 < ∫ _ in Icc (-π) π, m_f := by rw [hconst]; positivity
    have hf_Icc : IntegrableOn f (Icc (-π) π) volume := (intervalIntegrable_Icc_iff f).mp hf_int
    exact lt_of_lt_of_le hm_pos (setIntegral_mono_on
      (integrableOn_const (C := m_f) (hs := isCompact_Icc.measure_lt_top.ne)) hf_Icc
      measurableSet_Icc hf_low)
  have hTℂ : (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) (specSymbol f)).PosDef :=
    Matrix.posDef_multilevelToeplitz_of_nonneg (fun _ : Fin 1 ↦ n) hspec_int
      (fun θ _ ↦ Complex.ofReal_im (f (θ 0)))
      (fun θ hθ ↦ (hm_f.trans_le (hf_low (θ 0) (mem_symmPiBox_iff.mp hθ 0))).le)
      hpos_int
  have hreidx : ((Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) (specSymbol f)).reindex
      (finCongr (Fin.prod_univ_one fun _ ↦ n))
      (finCongr (Fin.prod_univ_one fun _ ↦ n))).PosDef :=
    hTℂ.submatrix (finCongr (Fin.prod_univ_one fun _ ↦ n)).symm.injective
  rw [← map_ofReal_toeplitzCovMatrix n hf_even] at hreidx
  exact toeplitzReindex_posDef_to_real hreidx

/-- Lower Loewner bound: `m_f • 1 ≤ toeplitzCovMatrix n f` whenever `m_f ≤ f` on `[-π, π]`. -/
theorem smul_one_le_toeplitzCovMatrix (n : ℕ) {f : ℝ → ℝ}
    (hf_even : ∀ θ ∈ Icc (-π) π, f (-θ) = f θ)
    (hf_int : IntervalIntegrable f volume (-π) π)
    {m_f : ℝ} (hf_low : ∀ θ ∈ Icc (-π) π, m_f ≤ f θ) :
    m_f • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ toeplitzCovMatrix n f := by
  rw [Matrix.le_iff]
  have hHerm : (toeplitzCovMatrix n f - m_f • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    (isHermitian_toeplitzCovMatrix n f).sub
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all m_f))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  have hquad (ε : ℝ) (hε : 0 < ε) :
      (m_f - ε) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (toeplitzCovMatrix n f *ᵥ x) := by
    have hpd : (toeplitzCovMatrix n (fun θ ↦ f θ - (m_f - ε))).PosDef :=
      toeplitzCovMatrix_posDef n (fun θ hθ ↦ by simp [hf_even θ hθ])
        (hf_int.sub intervalIntegrable_const) hε (fun θ hθ ↦ by linarith [hf_low θ hθ])
    have heq : toeplitzCovMatrix n (fun θ ↦ f θ - (m_f - ε)) =
        toeplitzCovMatrix n f - (m_f - ε) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have hsub := toeplitzCovMatrix_sub n hf_int
        (intervalIntegrable_const (c := m_f - ε) : IntervalIntegrable _ volume (-π) π)
      have hsc : toeplitzCovMatrix n (fun _ ↦ m_f - ε) =
          (m_f - ε) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        simpa [toeplitzCovMatrix_one] using
          toeplitzCovMatrix_smul n (m_f - ε) (f := fun _ ↦ 1) intervalIntegrable_const
      simpa [hsc] using hsub
    have hnn := hpd.posSemidef.dotProduct_mulVec_nonneg x
    rw [heq] at hnn
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hnn
    exact hnn
  have hfin : m_f * (x ⬝ᵥ x) ≤ x ⬝ᵥ (toeplitzCovMatrix n f *ᵥ x) := by
    by_cases hx0 : x ⬝ᵥ x = 0
    · have h1 := hquad 1 one_pos
      simpa [hx0] using h1
    · have hxpos : 0 < x ⬝ᵥ x :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)) (Ne.symm hx0)
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hq := hquad (δ / (x ⬝ᵥ x)) (div_pos hδ hxpos)
      have hmul : (m_f - δ / (x ⬝ᵥ x)) * (x ⬝ᵥ x) = m_f * (x ⬝ᵥ x) - δ := by
        field_simp [hxpos.ne']
      linarith
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  exact hfin

/-- Upper Loewner bound: `toeplitzCovMatrix n f ≤ M_f • 1` whenever `f ≤ M_f` on `[-π, π]`. -/
theorem toeplitzCovMatrix_le_smul_one (n : ℕ) {f : ℝ → ℝ}
    (hf_even : ∀ θ ∈ Icc (-π) π, f (-θ) = f θ)
    (hf_int : IntervalIntegrable f volume (-π) π)
    {M_f : ℝ} (hf_high : ∀ θ ∈ Icc (-π) π, f θ ≤ M_f) :
    toeplitzCovMatrix n f ≤ M_f • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hlow := smul_one_le_toeplitzCovMatrix n (f := fun θ ↦ -f θ)
    (fun θ hθ ↦ by simp [hf_even θ hθ]) hf_int.neg (m_f := -M_f)
    (fun θ hθ ↦ neg_le_neg (hf_high θ hθ))
  have hneg : toeplitzCovMatrix n (fun θ ↦ -f θ) = -toeplitzCovMatrix n f := by
    simpa using toeplitzCovMatrix_smul n (-1) hf_int
  rw [hneg, Matrix.le_iff] at hlow
  rw [Matrix.le_iff]
  simpa [sub_eq_add_neg, add_comm] using hlow

/-- **Eigenvalue enclosure**: every eigenvalue of `toeplitzCovMatrix n f` lies in `[m_f, M_f]`. -/
theorem eigenvalues_toeplitzCovMatrix_mem_Icc (n : ℕ) {f : ℝ → ℝ}
    (hf_even : ∀ θ ∈ Icc (-π) π, f (-θ) = f θ)
    (hf_int : IntervalIntegrable f volume (-π) π)
    {m_f M_f : ℝ} (hf_bdd : ∀ θ ∈ Icc (-π) π, m_f ≤ f θ ∧ f θ ≤ M_f) (i : Fin n) :
    (isHermitian_toeplitzCovMatrix n f).eigenvalues i ∈ Icc m_f M_f := by
  have hA := isHermitian_toeplitzCovMatrix n f
  let v : Fin n → ℝ := ⇑(hA.eigenvectorBasis i)
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hor := hA.eigenvectorBasis.orthonormal.1 i
    have h1 : ⟪hA.eigenvectorBasis i, hA.eigenvectorBasis i⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hor, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    exact h1
  have hv_eig : toeplitzCovMatrix n f *ᵥ v = hA.eigenvalues i • v := hA.mulVec_eigenvectorBasis i
  have hlo := (Matrix.le_iff.mp (smul_one_le_toeplitzCovMatrix n hf_even hf_int
    fun θ hθ ↦ (hf_bdd θ hθ).1)).dotProduct_mulVec_nonneg v
  have hhi := (Matrix.le_iff.mp (toeplitzCovMatrix_le_smul_one n hf_even hf_int
    fun θ hθ ↦ (hf_bdd θ hθ).2)).dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, sub_nonneg] at hlo hhi
  exact ⟨hlo, hhi⟩

end ToeplitzCovariance

/-! ### 2. Szegő Log-Determinant Limit and Trace-Ratio Limit via `log det` Concavity -/

section SzegoLimits

private lemma charpoly_map_ofReal (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom := by
  rw [show A.map Complex.ofReal = A.map Complex.ofRealHom from rfl, Matrix.charpoly_map]

/-- **Szegő log-determinant asymptotic**: for any `2π`-periodic, even, integrable spectral
density `ψ` satisfying `0 < m ≤ ψ ≤ M` on `[-π, π]`,
`n⁻¹ log det T_n(ψ) → (2π)⁻¹ ∫₀^{2π} log ψ(θ) dθ` as `n → ∞`. -/
theorem tendsto_inv_mul_log_det_toeplitzCovMatrix {ψ : ℝ → ℝ}
    (hψ_per : Function.Periodic ψ (2 * π))
    (hψ_even : ∀ θ ∈ Icc (-π) π, ψ (-θ) = ψ θ)
    (hψ_int : IntervalIntegrable ψ volume (-π) π)
    {m M : ℝ} (hm : 0 < m) (hψ_bdd : ∀ θ ∈ Icc (-π) π, m ≤ ψ θ ∧ ψ θ ≤ M) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (toeplitzCovMatrix n ψ).det) atTop
      (𝓝 ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.log (ψ θ))) := by
  have hmM : m ≤ M := by
    have h0 := hψ_bdd 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    exact h0.1.trans h0.2
  let ramp : ℝ → ℝ := fun t ↦ max 0 (min 1 (min ((t - m / 2) / (m / 2)) (M + 1 - t)))
  let F : ℂ → ℂ := fun z ↦
    ((max (0 : ℝ) (1 - |z.im|) * (ramp z.re * Real.log (max m (min z.re M))) : ℝ) : ℂ)
  have hF_cont : Continuous F := by
    have hramp : Continuous ramp :=
      continuous_const.max (continuous_const.min (Continuous.min
        (((continuous_id.sub continuous_const).div_const _)) (continuous_const.sub continuous_id)))
    have hlog : Continuous fun t : ℝ ↦ Real.log (max m (min t M)) :=
      Real.continuousOn_log.comp_continuous
        (continuous_const.max (continuous_id.min continuous_const))
        fun t ↦ (lt_of_lt_of_le hm (le_max_left m _)).ne'
    exact Complex.continuous_ofReal.comp ((continuous_const.max
      (continuous_const.sub (continuous_abs.comp Complex.continuous_im))).mul
      ((hramp.comp Complex.continuous_re).mul (hlog.comp Complex.continuous_re)))
  have hF_supp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (M + 2)) ?_
    intro z hz
    rw [Function.mem_support] at hz
    have him_lt : |z.im| < 1 := by
      by_contra hge
      push Not at hge
      have h0 : max (0 : ℝ) (1 - |z.im|) = 0 := max_eq_left (by linarith)
      exact hz (by simp [F, h0])
    have hramp_pos : 0 < ramp z.re := by
      by_contra hle
      push Not at hle
      have h0 : ramp z.re = 0 := le_antisymm hle (le_max_left 0 _)
      exact hz (by simp [F, h0])
    have hmin_pos : 0 < min 1 (min ((z.re - m / 2) / (m / 2)) (M + 1 - z.re)) := by
      by_contra hle
      push Not at hle
      have h0 : ramp z.re = 0 := max_eq_left hle
      exact hramp_pos.ne' h0
    have hleft : m / 2 < z.re := by
      have h1 := (lt_min_iff.mp (lt_min_iff.mp hmin_pos).2).1
      have h2 := mul_pos h1 (half_pos hm)
      rw [div_mul_cancel₀ _ (half_pos hm).ne'] at h2
      linarith
    have hright : z.re < M + 1 := by
      have h1 := (lt_min_iff.mp (lt_min_iff.mp hmin_pos).2).2
      linarith
    have hre_abs : |z.re| < M + 1 := abs_lt.mpr ⟨by linarith, hright⟩
    have hnorm : ‖z‖ ≤ |z.re| + |z.im| := by
      simpa [Complex.norm_real, Complex.norm_I] using
        norm_add_le (z.re : ℂ) (z.im * Complex.I)
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hF_eq : ∀ t ∈ Icc m M, F (t : ℂ) = (Real.log t : ℂ) := by
    intro t ht
    have hr1 : 1 ≤ (t - m / 2) / (m / 2) := by
      rw [le_div_iff₀ (half_pos hm)]
      linarith [ht.1]
    have hr2 : 1 ≤ M + 1 - t := by linarith [ht.2]
    have hramp_eq : ramp t = 1 := by
      dsimp only [ramp]
      rw [min_eq_left (le_min hr1 hr2), max_eq_right zero_le_one]
    have hclamp : max m (min t M) = t := by
      rw [min_eq_left ht.2, max_eq_right ht.1]
    simp [F, hramp_eq, hclamp]
  have hszego := Matrix.hasSymbolEigenvalueDist_multilevelToeplitz
    (integrableOn_specSymbol hψ_int) (fun θ _ ↦ Complex.ofReal_im (ψ (θ 0))) F hF_cont hF_supp
  have hidx : Tendsto (fun n : ℕ ↦ fun _ : Fin 1 ↦ n) atTop (Filter.multiIndexAtTop 1) := by
    rw [Filter.multiIndexAtTop_def, Filter.tendsto_pi]
    intro _
    exact tendsto_id
  have hcomp := hszego.comp hidx
  have hcomp_re := (Complex.continuous_re.tendsto _).comp hcomp
  have hrhs_eq :
      (symbolIntegralFunctional (symmPiBox 1) (specSymbol ψ) F).re =
        (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.log (ψ θ) := by
    have hcongr : ∫ θ in symmPiBox 1, F (specSymbol ψ θ) =
        ∫ θ in symmPiBox 1, ((Real.log (ψ (θ 0)) : ℝ) : ℂ) :=
      setIntegral_congr_fun (measurableSet_symmPiBox 1) fun θ hθ ↦
        hF_eq (ψ (θ 0)) (hψ_bdd (θ 0) (mem_symmPiBox_iff.mp hθ 0))
    rw [symbolIntegralFunctional_apply, volume_real_symmPiBox, pow_one, hcongr,
      integral_complex_ofReal]
    have hinv : (((2 * π : ℝ) : ℂ))⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv, ← Complex.ofReal_mul, Complex.ofReal_re,
      setIntegral_symmPiBox_comp (fun t ↦ Real.log (ψ t)),
      ← intervalIntegral_symm_eq_setIntegral,
      ← intervalIntegral_two_pi_eq_symm_of_periodic (φ := fun t ↦ Real.log (ψ t))
        (fun t ↦ congrArg Real.log (hψ_per t))]
  rw [hrhs_eq] at hcomp_re
  refine hcomp_re.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
  dsimp only [Function.comp_def]
  let A := toeplitzCovMatrix n ψ
  have hA_pd := toeplitzCovMatrix_posDef n hψ_even hψ_int hm (fun θ hθ ↦ (hψ_bdd θ hθ).1)
  have hA_herm := isHermitian_toeplitzCovMatrix n ψ
  have hchar : (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) (specSymbol ψ)).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (hA_herm.eigenvalues i : ℂ)) := by
    rw [← Matrix.charpoly_reindex (finCongr (Fin.prod_univ_one fun _ ↦ n)),
      ← map_ofReal_toeplitzCovMatrix n hψ_even, charpoly_map_ofReal, hA_herm.charpoly_eq,
      Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hne0 : (∏ i : Fin n, (Polynomial.X - Polynomial.C (hA_herm.eigenvalues i : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hroots :
      (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) (specSymbol ψ)).charpoly.roots =
        Multiset.map (fun i : Fin n ↦ (hA_herm.eigenvalues i : ℂ)) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ Finset.univ hne0]
    simp [Polynomial.roots_X_sub_C]
  have hsum :
      ((Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) (specSymbol ψ)).charpoly.roots.map F).sum =
        ((Real.log A.det : ℝ) : ℂ) := by
    rw [hroots, Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum]
    have hterm : ∑ i : Fin n, F (hA_herm.eigenvalues i : ℂ) =
        ∑ i : Fin n, (Real.log (hA_herm.eigenvalues i) : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦
        hF_eq _ (eigenvalues_toeplitzCovMatrix_mem_Icc n hψ_even hψ_int hψ_bdd i)
    rw [hterm, ← Complex.ofReal_sum]
    congr 1
    rw [hA_herm.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [Real.log_prod fun i _ ↦ (hA_pd.eigenvalues_pos i).ne']
  have hprod_n : ((∏ _ : Fin 1, n : ℕ) : ℂ) = (n : ℂ) := by simp
  rw [hprod_n, hsum]
  have hinv_n : ((n : ℂ))⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hinv_n, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Trace-ratio asymptotic via `log det` concavity and Szegő**: for `2π`-periodic even integrable
spectral densities `f, g` bounded in `[m_f, M_f]` and `[m_g, M_g]` with `0 < m_f, m_g`,
`n⁻¹ tr(T_n(g)⁻¹ T_n(f)) → (2π)⁻¹ ∫₀^{2π} (f(θ) / g(θ)) dθ` as `n → ∞`. -/
theorem tendsto_inv_mul_trace_inv_mul_toeplitzCovMatrix {f g : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * π)) (hg_per : Function.Periodic g (2 * π))
    (hf_even : ∀ θ ∈ Icc (-π) π, f (-θ) = f θ) (hg_even : ∀ θ ∈ Icc (-π) π, g (-θ) = g θ)
    (hf_int : IntervalIntegrable f volume (-π) π) (hg_int : IntervalIntegrable g volume (-π) π)
    {m_f M_f m_g M_g : ℝ} (hm_f : 0 < m_f) (hm_g : 0 < m_g)
    (hf_bdd : ∀ θ ∈ Icc (-π) π, m_f ≤ f θ ∧ f θ ≤ M_f)
    (hg_bdd : ∀ θ ∈ Icc (-π) π, m_g ≤ g θ ∧ g θ ≤ M_g) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((toeplitzCovMatrix n g)⁻¹ * toeplitzCovMatrix n f).trace)
      atTop (𝓝 ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), f θ / g θ)) := by
  have hmM_f : m_f ≤ M_f :=
    (hf_bdd 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩).1.trans
      (hf_bdd 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩).2
  have hM_f : 0 < M_f := lt_of_lt_of_le hm_f hmM_f
  let δ : ℝ := m_g / (2 * M_f)
  have hδ : 0 < δ := by positivity
  let φ : ℕ → ℝ → ℝ := fun n t ↦
    (n : ℝ)⁻¹ * Real.log (toeplitzCovMatrix n g + t • toeplitzCovMatrix n f).det
  let Φ : ℝ → ℝ := fun t ↦ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.log (g θ + t * f θ)
  have hcomb_eq (n : ℕ) (t : ℝ) :
      toeplitzCovMatrix n g + t • toeplitzCovMatrix n f =
        toeplitzCovMatrix n (fun θ ↦ g θ + t * f θ) := by
    rw [toeplitzCovMatrix_add n hg_int (hf_int.const_mul t),
      toeplitzCovMatrix_smul n t hf_int]
  have hcomb_pd (n : ℕ) {t : ℝ} (ht : |t| ≤ δ) :
      (toeplitzCovMatrix n g + t • toeplitzCovMatrix n f).PosDef := by
    rw [hcomb_eq]
    refine toeplitzCovMatrix_posDef n (fun θ hθ ↦ by simp [hg_even θ hθ, hf_even θ hθ])
      (hg_int.add (hf_int.const_mul t)) (m_f := m_g / 2) (half_pos hm_g) fun θ hθ ↦ ?_
    have hf0 : 0 ≤ f θ := (lt_of_lt_of_le hm_f (hf_bdd θ hθ).1).le
    have hmul : |t * f θ| ≤ m_g / 2 := by
      rw [abs_mul, abs_of_nonneg hf0]
      calc |t| * f θ ≤ δ * M_f := mul_le_mul ht (hf_bdd θ hθ).2 hf0 hδ.le
        _ = m_g / 2 := by dsimp [δ]; field_simp [hM_f.ne']
    linarith [(hg_bdd θ hθ).1, neg_abs_le (t * f θ)]
  have hcomb_lim {t : ℝ} (ht : |t| ≤ δ) : Tendsto (fun n ↦ φ n t) atTop (𝓝 (Φ t)) := by
    have hlim := tendsto_inv_mul_log_det_toeplitzCovMatrix
      (ψ := fun θ ↦ g θ + t * f θ)
      (fun θ ↦ by dsimp; rw [hg_per θ, hf_per θ])
      (fun θ hθ ↦ by simp [hg_even θ hθ, hf_even θ hθ])
      (hg_int.add (hf_int.const_mul t))
      (m := m_g / 2) (M := M_g + δ * M_f) (half_pos hm_g)
      fun θ hθ ↦ by
        have hf0 : 0 ≤ f θ := (lt_of_lt_of_le hm_f (hf_bdd θ hθ).1).le
        have hmul : |t * f θ| ≤ m_g / 2 := by
          rw [abs_mul, abs_of_nonneg hf0]
          calc |t| * f θ ≤ δ * M_f := mul_le_mul ht (hf_bdd θ hθ).2 hf0 hδ.le
            _ = m_g / 2 := by dsimp [δ]; field_simp [hM_f.ne']
        have hmul2 : t * f θ ≤ δ * M_f := by
          calc t * f θ ≤ |t * f θ| := le_abs_self _
            _ = |t| * f θ := by rw [abs_mul, abs_of_nonneg hf0]
            _ ≤ δ * M_f := mul_le_mul ht (hf_bdd θ hθ).2 hf0 hδ.le
        exact ⟨by linarith [(hg_bdd θ hθ).1, neg_abs_le (t * f θ)],
          by linarith [(hg_bdd θ hθ).2]⟩
    exact hlim.congr fun n ↦ by simp [φ, hcomb_eq]
  have hΦ_deriv : HasDerivAt Φ ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), f θ / g θ) 0 := by
    have hf_02pi : IntervalIntegrable f volume 0 (2 * π) :=
      intervalIntegrable_two_pi_of_periodic hf_per hf_int
    have hg_02pi : IntervalIntegrable g volume 0 (2 * π) :=
      intervalIntegrable_two_pi_of_periodic hg_per hg_int
    let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
    have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ),
        AEStronglyMeasurable (fun θ ↦ Real.log (g θ + t * f θ)) μ :=
      Eventually.of_forall fun t ↦
        (Real.measurable_log.comp_aemeasurable
          (hg_02pi.add (hf_02pi.const_mul t)).aestronglyMeasurable.aemeasurable
          ).aestronglyMeasurable
    have hg_log_int : Integrable (fun θ ↦ Real.log (g θ + (0 : ℝ) * f θ)) μ := by
      have hg_log := intervalIntegrable_two_pi_of_periodic (φ := fun θ ↦ Real.log (g θ))
        (fun θ ↦ congrArg Real.log (hg_per θ))
        (intervalIntegrable_log_of_bounds hg_int hm_g hg_bdd)
      have h1 : Integrable (fun θ ↦ Real.log (g θ)) μ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hg_log
      simpa using h1
    have hF'_meas : AEStronglyMeasurable (fun θ ↦ f θ / (g θ + (0 : ℝ) * f θ)) μ := by
      have hdiv := intervalIntegrable_two_pi_of_periodic
        (fun θ ↦ by rw [hf_per θ, hg_per θ])
        (intervalIntegrable_div_of_bounds hf_int hg_int hm_f hm_g hf_bdd hg_bdd)
      have hint_div : Integrable (fun θ ↦ f θ / g θ) μ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hdiv
      simpa using hint_div.aestronglyMeasurable
    have h_bound : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) δ,
        ‖f θ / (g θ + t * f θ)‖ ≤ 2 * M_f / m_g := by
      refine ae_of_all _ fun θ t ht ↦ ?_
      have hfθ := bounds_univ_of_periodic hf_per hf_bdd θ
      have hgθ := bounds_univ_of_periodic hg_per hg_bdd θ
      have hf0 : 0 ≤ f θ := (lt_of_lt_of_le hm_f hfθ.1).le
      have htab : |t| < δ := by simpa [Metric.mem_ball, dist_zero_right] using ht
      have hden : m_g / 2 ≤ g θ + t * f θ := by
        have hmul : |t * f θ| ≤ m_g / 2 := by
          rw [abs_mul, abs_of_nonneg hf0]
          calc |t| * f θ ≤ δ * M_f := mul_le_mul htab.le hfθ.2 hf0 hδ.le
            _ = m_g / 2 := by dsimp [δ]; field_simp [hM_f.ne']
        linarith [hgθ.1, neg_abs_le (t * f θ)]
      have hden_pos : 0 < g θ + t * f θ := lt_of_lt_of_le (half_pos hm_g) hden
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hf0 hden_pos.le)]
      calc f θ / (g θ + t * f θ) ≤ M_f / (m_g / 2) :=
            div_le_div₀ (lt_of_lt_of_le hm_f (hfθ.1.trans hfθ.2)).le hfθ.2 (half_pos hm_g) hden
        _ = 2 * M_f / m_g := by ring
    have bound_int : Integrable (fun _ : ℝ ↦ 2 * M_f / m_g) μ :=
      integrableOn_const (C := 2 * M_f / m_g) (hs := measure_Ioc_lt_top.ne)
    have h_diff : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) δ,
        HasDerivAt (fun s : ℝ ↦ Real.log (g θ + s * f θ)) (f θ / (g θ + t * f θ)) t := by
      refine ae_of_all _ fun θ t ht ↦ ?_
      have hfθ := bounds_univ_of_periodic hf_per hf_bdd θ
      have hgθ := bounds_univ_of_periodic hg_per hg_bdd θ
      have hf0 : 0 ≤ f θ := (lt_of_lt_of_le hm_f hfθ.1).le
      have htab : |t| < δ := by simpa [Metric.mem_ball, dist_zero_right] using ht
      have hden : 0 < g θ + t * f θ := by
        have hmul : |t * f θ| ≤ m_g / 2 := by
          rw [abs_mul, abs_of_nonneg hf0]
          calc |t| * f θ ≤ δ * M_f := mul_le_mul htab.le hfθ.2 hf0 hδ.le
            _ = m_g / 2 := by dsimp [δ]; field_simp [hM_f.ne']
        linarith [hgθ.1, neg_abs_le (t * f θ), half_pos hm_g]
      have hlin : HasDerivAt (fun s : ℝ ↦ g θ + s * f θ) (f θ) t := by
        simpa using ((hasDerivAt_id t).mul_const (f θ)).const_add (g θ)
      exact hlin.log hden.ne'
    have hI := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hδ)
      hF_meas hg_log_int hF'_meas h_bound bound_int h_diff).2
    have hI' := hI.const_mul (2 * π)⁻¹
    have hΦ_eq : (fun t ↦ (2 * π)⁻¹ * ∫ θ, Real.log (g θ + t * f θ) ∂μ) = Φ := by
      ext t
      simp [Φ, μ, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [hΦ_eq] at hI'
    simpa [μ, intervalIntegral.integral_of_le Real.two_pi_pos.le] using hI'
  let d : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * ((toeplitzCovMatrix n g)⁻¹ * toeplitzCovMatrix n f).trace
  have htan (n : ℕ) (hn : 1 ≤ n) {t : ℝ} (ht : |t| ≤ δ) : φ n t ≤ φ n 0 + d n * t := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hA : (toeplitzCovMatrix n g).PosDef := by
      simpa using hcomb_pd n (t := 0) (by simpa using hδ.le)
    have hB : (toeplitzCovMatrix n g + t • toeplitzCovMatrix n f).PosDef := hcomb_pd n ht
    have hle := Matrix.log_det_le_add_trace_mul_sub hA hB
    have hsub : toeplitzCovMatrix n g + t • toeplitzCovMatrix n f - toeplitzCovMatrix n g =
        t • toeplitzCovMatrix n f := add_sub_cancel_left _ _
    rw [hsub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hle
    have hdiv := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hn_pos).le
    convert hdiv using 1
    simp only [φ, d, zero_smul, add_zero]
    ring
  let L : ℝ := (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), f θ / g θ
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hslope : Tendsto (slope Φ 0) (𝓝[≠] 0) (𝓝 L) := hΦ_deriv.tendsto_slope
  obtain ⟨r, hr, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope (ε / 2) (half_pos hε)
  let s : ℝ := min (δ / 2) (r / 2)
  have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos hr)
  have hs_le : s ≤ δ := (min_le_left _ _).trans (by linarith)
  have hs_r : s < r := (min_le_right _ _).trans_lt (by linarith)
  have hplus : L - ε / 2 < (Φ s - Φ 0) / s := by
    have hdist := hball hs_pos.ne' (by simpa [Real.dist_eq, abs_of_pos hs_pos] using hs_r)
    rw [Real.dist_eq, abs_lt, slope_def_field, sub_zero] at hdist
    linarith [hdist.1]
  have hminus : (Φ 0 - Φ (-s)) / s < L + ε / 2 := by
    have hdist := hball (neg_ne_zero.mpr hs_pos.ne')
      (by simpa [Real.dist_eq, abs_neg, abs_of_pos hs_pos] using hs_r)
    have hneg : -((Φ (-s) - Φ 0) / s) = (Φ 0 - Φ (-s)) / s := by ring
    rw [Real.dist_eq, abs_lt, slope_def_field, sub_zero, div_neg, hneg] at hdist
    linarith [hdist.2]
  have hlim_pos : Tendsto (fun n ↦ (φ n s - φ n 0) / s) atTop (𝓝 ((Φ s - Φ 0) / s)) :=
    ((hcomb_lim (by simpa [abs_of_pos hs_pos] using hs_le)).sub
      (hcomb_lim (by simpa using hδ.le))).div_const s
  have hlim_neg : Tendsto (fun n ↦ (φ n 0 - φ n (-s)) / s) atTop (𝓝 ((Φ 0 - Φ (-s)) / s)) :=
    ((hcomb_lim (by simpa using hδ.le)).sub
      (hcomb_lim (by simpa [abs_neg, abs_of_pos hs_pos] using hs_le))).div_const s
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim_pos.eventually (lt_mem_nhds hplus))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlim_neg.eventually (gt_mem_nhds hminus))
  refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have h1 := hN₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have h2 := hN₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hlo_d : (φ n s - φ n 0) / s ≤ d n := by
    have ht1 := htan n hn1 (t := s) (by simpa [abs_of_pos hs_pos] using hs_le)
    rw [div_le_iff₀ hs_pos]
    linarith
  have hhi_d : d n ≤ (φ n 0 - φ n (-s)) / s := by
    have ht2 := htan n hn1 (t := -s) (by simpa [abs_neg, abs_of_pos hs_pos] using hs_le)
    rw [le_div_iff₀ hs_pos]
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end SzegoLimits

/-! ### 3. Precision `PosDef` Lemma and Section 4 Table 3 Cross-Entropy Rates -/

section CrossEntropyRates

private lemma posDef_inv_sub_smul_inv_of_le {n : ℕ} {F G : Matrix (Fin n) (Fin n) ℝ}
    (hF : F.PosDef) {c_m c_h M_f : ℝ} (hc_m : 0 < c_m) (hc_h : 0 < c_h)
    (hM_f : 0 < M_f) (hF_le : F ≤ M_f • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hdiff : c_h • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ G - c_m • F) :
    (F⁻¹ - c_m • G⁻¹).PosDef := by
  let ε : ℝ := c_h / (c_m * M_f)
  have hε : 0 < ε := by positivity
  have h1ε : 0 < 1 + ε := by linarith
  have hF_psd : (M_f • (1 : Matrix (Fin n) (Fin n) ℝ) - F).PosSemidef := Matrix.le_iff.mp hF_le
  have hdiff_psd : (G - c_m • F - c_h • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.le_iff.mp hdiff
  have hscaled_psd : (c_h • (1 : Matrix (Fin n) (Fin n) ℝ) - (ε * c_m) • F).PosSemidef := by
    have hs := hF_psd.smul (show 0 ≤ c_h / M_f by positivity)
    have hterm : (c_h / M_f) • (M_f • (1 : Matrix (Fin n) (Fin n) ℝ) - F) =
        c_h • (1 : Matrix (Fin n) (Fin n) ℝ) - (ε * c_m) • F := by
      have heq1 : (c_h / M_f) * M_f = c_h := div_mul_cancel₀ _ hM_f.ne'
      have heq2 : c_h / M_f = ε * c_m := by dsimp [ε]; field_simp [hc_m.ne', hM_f.ne']
      rw [smul_sub, smul_smul, heq1, heq2]
    rwa [hterm] at hs
  have hle_G : (1 + ε) • (c_m • F) ≤ G := by
    rw [Matrix.le_iff]
    have hsum := hdiff_psd.add hscaled_psd
    have heq : G - c_m • F - c_h • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (c_h • (1 : Matrix (Fin n) (Fin n) ℝ) - (ε * c_m) • F) =
        G - (1 + ε) • (c_m • F) := by
      rw [add_smul, one_smul, smul_smul]
      abel
    rwa [heq] at hsum
  have hinv_le : G⁻¹ ≤ ((1 + ε) • (c_m • F))⁻¹ :=
    ((hF.smul hc_m).smul h1ε).inv_le_inv hle_G
  have hinv_eq : ((1 + ε) • (c_m • F))⁻¹ = ((1 + ε) * c_m)⁻¹ • F⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    have hu : IsUnit F.det := hF.det_pos.ne'.isUnit
    rw [smul_smul, smul_mul_smul_comm, mul_inv_cancel₀ (mul_pos h1ε hc_m).ne', one_smul,
      Matrix.mul_nonsing_inv F hu]
  rw [hinv_eq] at hinv_le
  have hpsd_scaled : ((1 + ε)⁻¹ • F⁻¹ - c_m • G⁻¹).PosSemidef := by
    have h := (Matrix.le_iff.mp hinv_le).smul hc_m.le
    have hsimp : c_m • (((1 + ε) * c_m)⁻¹ • F⁻¹ - G⁻¹) = (1 + ε)⁻¹ • F⁻¹ - c_m • G⁻¹ := by
      rw [smul_sub, smul_smul]
      have hc : c_m * ((1 + ε) * c_m)⁻¹ = (1 + ε)⁻¹ := by field_simp [hc_m.ne', h1ε.ne']
      rw [hc]
    rwa [hsimp] at h
  have hpd_rem : ((ε / (1 + ε)) • F⁻¹).PosDef := hF.inv.smul (div_pos hε h1ε)
  have hsum_eq : (ε / (1 + ε)) • F⁻¹ + ((1 + ε)⁻¹ • F⁻¹ - c_m • G⁻¹) = F⁻¹ - c_m • G⁻¹ := by
    have h1 : ε / (1 + ε) + (1 + ε)⁻¹ = 1 := by field_simp [h1ε.ne']; ring
    calc (ε / (1 + ε)) • F⁻¹ + ((1 + ε)⁻¹ • F⁻¹ - c_m • G⁻¹)
        = (ε / (1 + ε) + (1 + ε)⁻¹) • F⁻¹ - c_m • G⁻¹ := by rw [add_smul]; abel
      _ = F⁻¹ - c_m • G⁻¹ := by rw [h1, one_smul]
  rw [← hsum_eq]
  exact hpd_rem.add_posSemidef hpsd_scaled

private lemma tendsto_congr_toeplitz_atTop {F G : ℕ → ℝ} {L₁ L₂ : ℝ}
    (hcomb : Tendsto F atTop (𝓝 L₁)) (hlim : L₁ = L₂) {f g : ℝ → ℝ}
    (hf_even : ∀ θ ∈ Icc (-π) π, f (-θ) = f θ) (hg_even : ∀ θ ∈ Icc (-π) π, g (-θ) = g θ)
    (hf_int : IntervalIntegrable f volume (-π) π) (hg_int : IntervalIntegrable g volume (-π) π)
    {m_f m_g : ℝ} (hm_f : 0 < m_f) (hm_g : 0 < m_g)
    (hf_low : ∀ θ ∈ Icc (-π) π, m_f ≤ f θ) (hg_low : ∀ θ ∈ Icc (-π) π, m_g ≤ g θ)
    (hcongr : ∀ n : ℕ, (0 : ℝ) < n →
      (toeplitzCovMatrix n f).PosDef → (toeplitzCovMatrix n g).PosDef → F n = G n) :
    Tendsto G atTop (𝓝 L₂) := by
  rw [hlim] at hcomb
  refine hcomb.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  exact hcongr n (Nat.cast_pos.mpr hn)
    (toeplitzCovMatrix_posDef n hf_even hf_int hm_f hf_low)
    (toeplitzCovMatrix_posDef n hg_even hg_int hm_g hg_low)

/-- **Section 4 Table 3 Shannon differential cross-entropy rate**: for stationary zero-mean
Gaussian processes with bounded positive even `2π`-periodic spectral densities `f, g`,
`n⁻¹ h(N(0, T_n(f)); N(0, T_n(g))) → (1/2) ln(2π) + (4π)⁻¹ ∫₀^{2π} [ln g(θ) + f(θ) / g(θ)] dθ`. -/
theorem gaussianProcess_diffShannonCrossEntropyRate {f g : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * π)) (hg_per : Function.Periodic g (2 * π))
    (hf_even : ∀ θ ∈ Icc (-π) π, f (-θ) = f θ) (hg_even : ∀ θ ∈ Icc (-π) π, g (-θ) = g θ)
    (hf_int : IntervalIntegrable f volume (-π) π) (hg_int : IntervalIntegrable g volume (-π) π)
    {m_f M_f m_g M_g : ℝ} (hm_f : 0 < m_f) (hm_g : 0 < m_g)
    (hf_bdd : ∀ θ ∈ Icc (-π) π, m_f ≤ f θ ∧ f θ ≤ M_f)
    (hg_bdd : ∀ θ ∈ Icc (-π) π, m_g ≤ g θ ∧ g θ ≤ M_g) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * diffShannonCrossEntropy
        (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) (toeplitzCovMatrix n f))
        (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) (toeplitzCovMatrix n g)))
      atTop
      (𝓝 (Real.log (2 * π) / 2 +
        (4 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), (Real.log (g θ) + f θ / g θ))) := by
  have hlog := tendsto_inv_mul_log_det_toeplitzCovMatrix hg_per hg_even hg_int hm_g hg_bdd
  have htr := tendsto_inv_mul_trace_inv_mul_toeplitzCovMatrix hf_per hg_per hf_even hg_even
    hf_int hg_int hm_f hm_g hf_bdd hg_bdd
  have hcomb : Tendsto (fun n : ℕ ↦
      Real.log (2 * π) / 2 +
        ((n : ℝ)⁻¹ * Real.log (toeplitzCovMatrix n g).det +
          (n : ℝ)⁻¹ * ((toeplitzCovMatrix n g)⁻¹ * toeplitzCovMatrix n f).trace) / 2)
      atTop
      (𝓝 (Real.log (2 * π) / 2 +
        ((2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), Real.log (g θ)) +
          (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), f θ / g θ)) / 2)) :=
    tendsto_const_nhds.add ((hlog.add htr).div_const 2)
  have hlim_eq :
      Real.log (2 * π) / 2 +
          ((2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), Real.log (g θ)) +
            (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), f θ / g θ)) / 2 =
        Real.log (2 * π) / 2 +
          (4 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), (Real.log (g θ) + f θ / g θ) := by
    have hint1 : IntervalIntegrable (fun θ ↦ Real.log (g θ)) volume 0 (2 * π) :=
      intervalIntegrable_two_pi_of_periodic (φ := fun θ ↦ Real.log (g θ))
        (fun θ ↦ congrArg Real.log (hg_per θ))
        (intervalIntegrable_log_of_bounds hg_int hm_g hg_bdd)
    have hint2 : IntervalIntegrable (fun θ ↦ f θ / g θ) volume 0 (2 * π) :=
      intervalIntegrable_two_pi_of_periodic (fun θ ↦ by rw [hf_per θ, hg_per θ])
        (intervalIntegrable_div_of_bounds hf_int hg_int hm_f hm_g hf_bdd hg_bdd)
    rw [← mul_add, ← intervalIntegral.integral_add hint1 hint2]
    ring
  refine tendsto_congr_toeplitz_atTop hcomb hlim_eq hf_even hg_even hf_int hg_int hm_f hm_g
    (fun θ hθ ↦ (hf_bdd θ hθ).1) (fun θ hθ ↦ (hg_bdd θ hθ).1)
    fun n hn_pos hf_pd hg_pd ↦ ?_
  rw [multivariateGaussian_diffShannonCrossEntropy_centered hf_pd hg_pd, Fintype.card_fin]
  field_simp [hn_pos.ne']
  ring

/-- **Section 4 Table 3 Rényi differential cross-entropy rate** (`α ≠ 1`):
for bounded positive even `2π`-periodic spectral densities `f, g` with
`h(θ) = g(θ) + (α - 1) f(θ) ≥ m_h > 0` (correcting the printed `f, g` swap in Table 3),
`n⁻¹ h_α(N(0, T_n(f)); N(0, T_n(g)))` converges to
`(1/2) ln(2π) + (4π(1-α))⁻¹ ∫₀^{2π} [(2-α) ln g(θ) - ln h(θ)] dθ`. -/
theorem gaussianProcess_diffRenyiCrossEntropyRate {α : ℝ} (hα : α ≠ 1) {f g : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * π)) (hg_per : Function.Periodic g (2 * π))
    (hf_even : ∀ θ ∈ Icc (-π) π, f (-θ) = f θ) (hg_even : ∀ θ ∈ Icc (-π) π, g (-θ) = g θ)
    (hf_int : IntervalIntegrable f volume (-π) π) (hg_int : IntervalIntegrable g volume (-π) π)
    {m_f M_f m_g M_g m_h : ℝ} (hm_f : 0 < m_f) (hm_g : 0 < m_g) (hm_h : 0 < m_h)
    (hf_bdd : ∀ θ ∈ Icc (-π) π, m_f ≤ f θ ∧ f θ ≤ M_f)
    (hg_bdd : ∀ θ ∈ Icc (-π) π, m_g ≤ g θ ∧ g θ ≤ M_g)
    (hh_low : ∀ θ ∈ Icc (-π) π, m_h ≤ g θ + (α - 1) * f θ) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * diffRenyiCrossEntropy α
        (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) (toeplitzCovMatrix n f))
        (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) (toeplitzCovMatrix n g)))
      atTop
      (𝓝 (Real.log (2 * π) / 2 +
        (4 * π * (1 - α))⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          ((2 - α) * Real.log (g θ) - Real.log (g θ + (α - 1) * f θ)))) := by
  let h : ℝ → ℝ := fun θ ↦ g θ + (α - 1) * f θ
  have hh_per : Function.Periodic h (2 * π) := fun θ ↦ by dsimp [h]; rw [hg_per θ, hf_per θ]
  have hh_even : ∀ θ ∈ Icc (-π) π, h (-θ) = h θ := fun θ hθ ↦ by
    dsimp [h]; rw [hg_even θ hθ, hf_even θ hθ]
  have hh_int : IntervalIntegrable h volume (-π) π := hg_int.add (hf_int.const_mul (α - 1))
  have hh_bdd : ∀ θ ∈ Icc (-π) π, m_h ≤ h θ ∧ h θ ≤ M_g + |α - 1| * M_f := fun θ hθ ↦ by
    refine ⟨hh_low θ hθ, ?_⟩
    have hf0 : 0 ≤ f θ := (lt_of_lt_of_le hm_f (hf_bdd θ hθ).1).le
    have hmul : (α - 1) * f θ ≤ |α - 1| * M_f :=
      calc (α - 1) * f θ ≤ |α - 1| * f θ := mul_le_mul_of_nonneg_right (le_abs_self _) hf0
        _ ≤ |α - 1| * M_f := mul_le_mul_of_nonneg_left (hf_bdd θ hθ).2 (abs_nonneg _)
    linarith [(hg_bdd θ hθ).2]
  have hlog_g := tendsto_inv_mul_log_det_toeplitzCovMatrix hg_per hg_even hg_int hm_g hg_bdd
  have hlog_h := tendsto_inv_mul_log_det_toeplitzCovMatrix hh_per hh_even hh_int hm_h hh_bdd
  have hcomb : Tendsto (fun n : ℕ ↦
      Real.log (2 * π) / 2 +
        (1 - α)⁻¹ * ((2 - α) * ((n : ℝ)⁻¹ * Real.log (toeplitzCovMatrix n g).det) -
          (n : ℝ)⁻¹ * Real.log (toeplitzCovMatrix n h).det) / 2)
      atTop
      (𝓝 (Real.log (2 * π) / 2 +
        (1 - α)⁻¹ * ((2 - α) * ((2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), Real.log (g θ))) -
          (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), Real.log (h θ))) / 2)) :=
    tendsto_const_nhds.add
      ((((hlog_g.const_mul (2 - α)).sub hlog_h).const_mul (1 - α)⁻¹).div_const 2)
  have hlim_eq :
      Real.log (2 * π) / 2 +
          (1 - α)⁻¹ * ((2 - α) * ((2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), Real.log (g θ))) -
            (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), Real.log (h θ))) / 2 =
        Real.log (2 * π) / 2 +
          (4 * π * (1 - α))⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * π), ((2 - α) * Real.log (g θ) - Real.log (h θ)) := by
    have hint1 : IntervalIntegrable (fun θ ↦ (2 - α) * Real.log (g θ)) volume 0 (2 * π) :=
      (intervalIntegrable_two_pi_of_periodic (φ := fun θ ↦ Real.log (g θ))
        (fun θ ↦ congrArg Real.log (hg_per θ))
        (intervalIntegrable_log_of_bounds hg_int hm_g hg_bdd)).const_mul (2 - α)
    have hint2 : IntervalIntegrable (fun θ ↦ Real.log (h θ)) volume 0 (2 * π) :=
      intervalIntegrable_two_pi_of_periodic (φ := fun θ ↦ Real.log (h θ))
        (fun θ ↦ congrArg Real.log (hh_per θ))
        (intervalIntegrable_log_of_bounds hh_int hm_h hh_bdd)
    have hsub := intervalIntegral.integral_sub hint1 hint2
    rw [intervalIntegral.integral_const_mul] at hsub
    rw [hsub]
    field_simp [Real.pi_ne_zero, sub_ne_zero.mpr hα.symm]
    ring
  refine tendsto_congr_toeplitz_atTop hcomb hlim_eq hf_even hg_even hf_int hg_int hm_f hm_g
    (fun θ hθ ↦ (hf_bdd θ hθ).1) (fun θ hθ ↦ (hg_bdd θ hθ).1)
    fun n hn_pos hf_pd hg_pd ↦ ?_
  have hprec : ((toeplitzCovMatrix n f)⁻¹ + (α - 1) • (toeplitzCovMatrix n g)⁻¹).PosDef := by
    rcases lt_or_gt_of_ne hα with hlt | hgt
    · have hc_m : 0 < 1 - α := sub_pos.mpr hlt
      have hmM_f : m_f ≤ M_f :=
        (hf_bdd 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩).1.trans
          (hf_bdd 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩).2
      have hM_f : 0 < M_f := lt_of_lt_of_le hm_f hmM_f
      have hF_le : toeplitzCovMatrix n f ≤ M_f • (1 : Matrix (Fin n) (Fin n) ℝ) :=
        toeplitzCovMatrix_le_smul_one n hf_even hf_int fun θ hθ ↦ (hf_bdd θ hθ).2
      have hdiff_cov : toeplitzCovMatrix n g - (1 - α) • toeplitzCovMatrix n f =
          toeplitzCovMatrix n h := by
        rw [← toeplitzCovMatrix_smul n (1 - α) hf_int, ← toeplitzCovMatrix_sub n hg_int
          (hf_int.const_mul (1 - α))]
        congr 1; ext θ; dsimp [h]; ring
      have hdiff_le : m_h • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
          toeplitzCovMatrix n g - (1 - α) • toeplitzCovMatrix n f := by
        rw [hdiff_cov]
        exact smul_one_le_toeplitzCovMatrix n hh_even hh_int (fun θ hθ ↦ hh_low θ hθ)
      have hinv := posDef_inv_sub_smul_inv_of_le hf_pd hc_m hm_h hM_f hF_le hdiff_le
      have hsm :
          (α - 1) • (toeplitzCovMatrix n g)⁻¹ = -((1 - α) • (toeplitzCovMatrix n g)⁻¹) := by
        rw [← neg_smul, neg_sub]
      rw [hsm, ← sub_eq_add_neg]
      exact hinv
    · exact hf_pd.inv.add (hg_pd.inv.smul (sub_pos.mpr hgt))
  have hcov_h : toeplitzCovMatrix n g + (α - 1) • toeplitzCovMatrix n f =
      toeplitzCovMatrix n h := by
    rw [← toeplitzCovMatrix_smul n (α - 1) hf_int, ← toeplitzCovMatrix_add n hg_int
      (hf_int.const_mul (α - 1))]
  rw [multivariateGaussian_diffRenyiCrossEntropy_centered hα hf_pd hg_pd hprec, Fintype.card_fin,
    hcov_h]
  field_simp [hn_pos.ne']

/-- **Section 4 Table 3 Natural Rényi differential cross-entropy rate** (`0 < α`, `α ≠ 1`):
for bounded positive even `2π`-periodic spectral densities `f, g` with
`j(θ) = α g(θ) + (1 - α) f(θ) ≥ m_j > 0` (correcting both the printed `4π²` prefactor and the
`f, g` swap in `j` in Table 3), `n⁻¹ h̃_α(N(0, T_n(f)); N(0, T_n(g)))` converges to
`(1/2) ln(2π α^{(α-1)⁻¹}) + (4π(1-α))⁻¹ ∫₀^{2π} ln(j(θ)/g(θ)^α) dθ`. -/
theorem gaussianProcess_diffNaturalRenyiCrossEntropyRate {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    {f g : ℝ → ℝ} (hf_per : Function.Periodic f (2 * π)) (hg_per : Function.Periodic g (2 * π))
    (hf_even : ∀ θ ∈ Icc (-π) π, f (-θ) = f θ) (hg_even : ∀ θ ∈ Icc (-π) π, g (-θ) = g θ)
    (hf_int : IntervalIntegrable f volume (-π) π) (hg_int : IntervalIntegrable g volume (-π) π)
    {m_f M_f m_g M_g m_j : ℝ} (hm_f : 0 < m_f) (hm_g : 0 < m_g) (hm_j : 0 < m_j)
    (hf_bdd : ∀ θ ∈ Icc (-π) π, m_f ≤ f θ ∧ f θ ≤ M_f)
    (hg_bdd : ∀ θ ∈ Icc (-π) π, m_g ≤ g θ ∧ g θ ≤ M_g)
    (hj_low : ∀ θ ∈ Icc (-π) π, m_j ≤ α * g θ + (1 - α) * f θ) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * diffNaturalRenyiCrossEntropy α
        (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) (toeplitzCovMatrix n f))
        (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) (toeplitzCovMatrix n g)))
      atTop
      (𝓝 (Real.log (2 * π * α ^ (α - 1)⁻¹) / 2 +
        (4 * π * (1 - α))⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * π), Real.log ((α * g θ + (1 - α) * f θ) / g θ ^ α))) := by
  let j : ℝ → ℝ := fun θ ↦ α * g θ + (1 - α) * f θ
  have hj_per : Function.Periodic j (2 * π) := fun θ ↦ by dsimp [j]; rw [hg_per θ, hf_per θ]
  have hj_even : ∀ θ ∈ Icc (-π) π, j (-θ) = j θ := fun θ hθ ↦ by
    dsimp [j]; rw [hg_even θ hθ, hf_even θ hθ]
  have hj_int : IntervalIntegrable j volume (-π) π :=
    (hg_int.const_mul α).add (hf_int.const_mul (1 - α))
  have hj_bdd : ∀ θ ∈ Icc (-π) π, m_j ≤ j θ ∧ j θ ≤ α * M_g + |1 - α| * M_f := fun θ hθ ↦ by
    refine ⟨hj_low θ hθ, ?_⟩
    have hf0 : 0 ≤ f θ := (lt_of_lt_of_le hm_f (hf_bdd θ hθ).1).le
    have hmul : (1 - α) * f θ ≤ |1 - α| * M_f :=
      calc (1 - α) * f θ ≤ |1 - α| * f θ := mul_le_mul_of_nonneg_right (le_abs_self _) hf0
        _ ≤ |1 - α| * M_f := mul_le_mul_of_nonneg_left (hf_bdd θ hθ).2 (abs_nonneg _)
    linarith [mul_le_mul_of_nonneg_left (hg_bdd θ hθ).2 hα0.le]
  have hlog_g := tendsto_inv_mul_log_det_toeplitzCovMatrix hg_per hg_even hg_int hm_g hg_bdd
  have hlog_j := tendsto_inv_mul_log_det_toeplitzCovMatrix hj_per hj_even hj_int hm_j hj_bdd
  have hpre : Real.log (2 * π) + (α - 1)⁻¹ * Real.log α = Real.log (2 * π * α ^ (α - 1)⁻¹) := by
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hα0 _).ne', Real.log_rpow hα0]
  have hint_eq :
      (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), Real.log (j θ)) -
          α * ((2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), Real.log (g θ))) =
        (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.log (j θ / g θ ^ α) := by
    have hint1 : IntervalIntegrable (fun θ ↦ Real.log (j θ)) volume 0 (2 * π) :=
      intervalIntegrable_two_pi_of_periodic (φ := fun θ ↦ Real.log (j θ))
        (fun θ ↦ congrArg Real.log (hj_per θ))
        (intervalIntegrable_log_of_bounds hj_int hm_j hj_bdd)
    have hint2 : IntervalIntegrable (fun θ ↦ α * Real.log (g θ)) volume 0 (2 * π) :=
      (intervalIntegrable_two_pi_of_periodic (φ := fun θ ↦ Real.log (g θ))
        (fun θ ↦ congrArg Real.log (hg_per θ))
        (intervalIntegrable_log_of_bounds hg_int hm_g hg_bdd)).const_mul α
    have hcongr : ∫ θ in (0 : ℝ)..(2 * π), (Real.log (j θ) - α * Real.log (g θ)) =
        ∫ θ in (0 : ℝ)..(2 * π), Real.log (j θ / g θ ^ α) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hj_pos : 0 < j θ :=
        lt_of_lt_of_le hm_j (bounds_univ_of_periodic hj_per hj_bdd θ).1
      have hg_pos : 0 < g θ :=
        lt_of_lt_of_le hm_g (bounds_univ_of_periodic hg_per hg_bdd θ).1
      rw [Real.log_div hj_pos.ne' (Real.rpow_pos_of_pos hg_pos α).ne', Real.log_rpow hg_pos]
    rw [← hcongr, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
    ring
  have hcomb : Tendsto (fun n : ℕ ↦
      Real.log (2 * π * α ^ (α - 1)⁻¹) / 2 +
        (1 - α)⁻¹ * ((n : ℝ)⁻¹ * Real.log (toeplitzCovMatrix n j).det -
          α * ((n : ℝ)⁻¹ * Real.log (toeplitzCovMatrix n g).det)) / 2)
      atTop
      (𝓝 (Real.log (2 * π * α ^ (α - 1)⁻¹) / 2 +
        (1 - α)⁻¹ * ((2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), Real.log (j θ)) -
          α * ((2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), Real.log (g θ)))) / 2)) :=
    tendsto_const_nhds.add (((hlog_j.sub (hlog_g.const_mul α)).const_mul (1 - α)⁻¹).div_const 2)
  have hlim_eq :
      Real.log (2 * π * α ^ (α - 1)⁻¹) / 2 +
          (1 - α)⁻¹ * ((2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), Real.log (j θ)) -
            α * ((2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), Real.log (g θ)))) / 2 =
        Real.log (2 * π * α ^ (α - 1)⁻¹) / 2 +
          (4 * π * (1 - α))⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Real.log (j θ / g θ ^ α) := by
    rw [hint_eq]
    field_simp [Real.pi_ne_zero, sub_ne_zero.mpr hα1.symm]
    ring
  refine tendsto_congr_toeplitz_atTop hcomb hlim_eq hf_even hg_even hf_int hg_int hm_f hm_g
    (fun θ hθ ↦ (hf_bdd θ hθ).1) (fun θ hθ ↦ (hg_bdd θ hθ).1)
    fun n hn_pos hf_pd hg_pd ↦ ?_
  have hprec : (α • (toeplitzCovMatrix n f)⁻¹ + (1 - α) • (toeplitzCovMatrix n g)⁻¹).PosDef := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · exact (hf_pd.inv.smul hα0).add (hg_pd.inv.smul (sub_pos.mpr hlt))
    · have hc_m : 0 < (α - 1) / α := div_pos (sub_pos.mpr hgt) hα0
      have hc_h : 0 < m_j / α := div_pos hm_j hα0
      have hmM_f : m_f ≤ M_f :=
        (hf_bdd 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩).1.trans
          (hf_bdd 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩).2
      have hM_f : 0 < M_f := lt_of_lt_of_le hm_f hmM_f
      have hF_le : toeplitzCovMatrix n f ≤ M_f • (1 : Matrix (Fin n) (Fin n) ℝ) :=
        toeplitzCovMatrix_le_smul_one n hf_even hf_int fun θ hθ ↦ (hf_bdd θ hθ).2
      have hdiff_cov : toeplitzCovMatrix n g - ((α - 1) / α) • toeplitzCovMatrix n f =
          toeplitzCovMatrix n (fun θ ↦ j θ / α) := by
        rw [← toeplitzCovMatrix_smul n ((α - 1) / α) hf_int, ← toeplitzCovMatrix_sub n hg_int
          (hf_int.const_mul ((α - 1) / α))]
        congr 1; ext θ; dsimp [j]; field_simp [hα0.ne']; ring
      have hdiff_le : (m_j / α) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
          toeplitzCovMatrix n g - ((α - 1) / α) • toeplitzCovMatrix n f := by
        rw [hdiff_cov]
        exact smul_one_le_toeplitzCovMatrix n (fun θ hθ ↦ congrArg (· / α) (hj_even θ hθ))
          (hj_int.div_const α) fun θ hθ ↦ div_le_div_of_nonneg_right (hj_low θ hθ) hα0.le
      have hinv := posDef_inv_sub_smul_inv_of_le hf_pd hc_m hc_h hM_f hF_le hdiff_le
      have hscaled := hinv.smul hα0
      have hrewrite : α • ((toeplitzCovMatrix n f)⁻¹ - ((α - 1) / α) • (toeplitzCovMatrix n g)⁻¹) =
          α • (toeplitzCovMatrix n f)⁻¹ + (1 - α) • (toeplitzCovMatrix n g)⁻¹ := by
        rw [smul_sub, smul_smul]
        have hc : α * ((α - 1) / α) = α - 1 := mul_div_cancel₀ _ hα0.ne'
        rw [hc, sub_eq_add_neg, ← neg_smul, neg_sub]
      rwa [hrewrite] at hscaled
  have hcov_j : α • toeplitzCovMatrix n g + (1 - α) • toeplitzCovMatrix n f =
      toeplitzCovMatrix n j := by
    rw [← toeplitzCovMatrix_smul n α hg_int, ← toeplitzCovMatrix_smul n (1 - α) hf_int,
      ← toeplitzCovMatrix_add n (hg_int.const_mul α) (hf_int.const_mul (1 - α))]
  rw [multivariateGaussian_diffNaturalRenyiCrossEntropy_centered hα0 hα1 hf_pd hg_pd hprec,
    Fintype.card_fin, hcov_j, hpre]
  field_simp [hn_pos.ne']

end CrossEntropyRates

/-! ### 4. Stationary Zero-Mean Gaussian Process Block Law and Non-Vacuity Witness -/

section StationaryGaussianProcess

/-- Every positive bounded even integrable spectral density `f` induces a valid covariance kernel
`K i j = (2π)⁻¹ ∫_{-π}^π f(θ) cos(|i - j| θ) dθ` on `ℕ`. -/
theorem isCovarianceKernel_spectralDensity {f : ℝ → ℝ}
    (hf_even : ∀ θ ∈ Icc (-π) π, f (-θ) = f θ)
    (hf_int : IntervalIntegrable f volume (-π) π)
    {m_f : ℝ} (hm_f : 0 < m_f) (hf_low : ∀ θ ∈ Icc (-π) π, m_f ≤ f θ) :
    IsCovarianceKernel (fun i j : ℕ ↦
      (2 * π)⁻¹ * ∫ θ in (-π)..π, f θ * Real.cos ((Int.natAbs ((i : ℤ) - j) : ℝ) * θ)) := by
  rw [isCovarianceKernel_iff]
  intro I
  let N : ℕ := I.sup id + 1
  have hpd := toeplitzCovMatrix_posDef N hf_even hf_int hm_f hf_low
  let emb : I → Fin N := fun a ↦ ⟨a.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) a.2)⟩
  have hemb : Function.Injective emb := fun a b hab ↦
    Subtype.ext (congrArg Fin.val hab)
  have hsub : (Matrix.of fun a b : I ↦
      (2 * π)⁻¹ * ∫ θ in (-π)..π, f θ * Real.cos ((Int.natAbs ((a.1 : ℤ) - b.1) : ℝ) * θ)) =
      (toeplitzCovMatrix N f).submatrix emb emb := by
    ext a b
    simp only [Matrix.of_apply, Matrix.submatrix_apply,
      toeplitzCovMatrix_apply_natAbs hf_int (emb a) (emb b), emb]
  rw [hsub]
  exact (hpd.submatrix hemb).posSemidef

/-- **Finite-block Gaussian law and density bridge**: for any stationary zero-mean Gaussian
process `X : ℕ → Ω → ℝ` under `P` with autocovariance
`cov[X i, X j; P] = (2π)⁻¹ ∫_{-π}^π f(θ) cos(|i - j| θ) dθ`, the `n`-block random vector
`ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ X i ω)` has law `multivariateGaussian 0 (toeplitzCovMatrix n f)`
and Lebesgue density equal a.e. to `multivariateGaussianPDFReal 0 (toeplitzCovMatrix n f)`. -/
theorem isStationaryCenteredGaussianSeq_toeplitzCov
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hmean : ∀ t : ℕ, ∫ ω, X t ω ∂P = 0)
    {f : ℝ → ℝ} (hf_even : ∀ θ ∈ Icc (-π) π, f (-θ) = f θ)
    (hf_int : IntervalIntegrable f volume (-π) π)
    {m_f : ℝ} (hm_f : 0 < m_f) (hf_low : ∀ θ ∈ Icc (-π) π, m_f ≤ f θ)
    (hcov : ∀ i j : ℕ, cov[X i, X j; P] =
      (2 * π)⁻¹ * ∫ θ in (-π)..π, f θ * Real.cos ((Int.natAbs ((i : ℤ) - j) : ℝ) * θ))
    (n : ℕ) :
    let Xn : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ X i ω)
    HasLaw Xn (multivariateGaussian 0 (toeplitzCovMatrix n f)) P ∧
      HasPDF Xn P ∧
      (fun x ↦ (pdf Xn P volume x).toReal) =ᵐ[volume]
        multivariateGaussianPDFReal 0 (toeplitzCovMatrix n f) := by
  intro Xn
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let L : ((Finset.range n) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin n ↦
        ContinuousLinearMap.proj ⟨i.1, Finset.mem_range.mpr i.2⟩)
  have hcomp : L ∘ (fun ω ↦ (Finset.range n).restrict (X · ω)) = Xn := by
    ext ω i; rfl
  have hGL : HasGaussianLaw Xn P := by
    rw [← hcomp]
    exact (hX.hasGaussianLaw (Finset.range n)).map L
  have : IsGaussian (P.map Xn) := hGL.isGaussian_map
  have hf_pd : (toeplitzCovMatrix n f).PosDef :=
    toeplitzCovMatrix_posDef n hf_even hf_int hm_f hf_low
  have hlaw_eq : P.map Xn = multivariateGaussian 0 (toeplitzCovMatrix n f) := by
    apply IsGaussian.ext
    · change ∫ x, x ∂(P.map Xn) = ∫ x, x ∂multivariateGaussian 0 (toeplitzCovMatrix n f)
      rw [integral_map hGL.aemeasurable (by fun_prop), integral_id_multivariateGaussian]
      apply PiLp.ext
      intro i
      change (∫ ω, Xn ω ∂P) i = 0
      have hproj_i := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hGL.integrable
      change ∫ ω, X i.1 ω ∂P = (∫ ω, Xn ω ∂P) i at hproj_i
      rw [← hproj_i, hmean i.1]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis fun i j ↦ ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covarianceBilin_multivariateGaussian hf_pd.posSemidef,
        covariance_map (by fun_prop) (by fun_prop) hGL.aemeasurable]
      have hproj (k : Fin n) :
          (fun u : EuclideanSpace ℝ (Fin n) ↦
            ⟪(EuclideanSpace.basisFun (Fin n) ℝ).toBasis k, u⟫) ∘ Xn = X k.1 := by
        ext ω
        simp [Xn, PiLp.inner_apply]
      rw [hproj i, hproj j, hcov i.1 j.1, ← toeplitzCovMatrix_apply_natAbs hf_int i j]
      simp [EuclideanSpace.basisFun_apply]
  have hHasLaw : HasLaw Xn (multivariateGaussian 0 (toeplitzCovMatrix n f)) P :=
    ⟨hGL.aemeasurable, hlaw_eq⟩
  have hPDF := hasPDF_of_hasLaw_multivariateGaussian hf_pd hHasLaw
  have hpdf_eq := pdf_eq_multivariateGaussianPDF_of_hasLaw_multivariateGaussian hf_pd hHasLaw
  refine ⟨hHasLaw, hPDF, hpdf_eq.mono fun x hx ↦ ?_⟩
  dsimp only
  rw [hx, toReal_multivariateGaussianPDF]

/-- **Section 4 Table 3 Shannon rate for `IsGaussianProcess`**: directly states the Shannon
differential cross-entropy rate on the finite-block Lebesgue densities of two stationary zero-mean
Gaussian processes `X` and `Y`. -/
theorem isGaussianProcess_diffShannonCrossEntropyRate
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : ℕ → Ω₁ → ℝ} {Y : ℕ → Ω₂ → ℝ}
    (hX : IsGaussianProcess X P₁) (hY : IsGaussianProcess Y P₂)
    (hmeanX : ∀ t : ℕ, ∫ ω, X t ω ∂P₁ = 0) (hmeanY : ∀ t : ℕ, ∫ ω, Y t ω ∂P₂ = 0)
    {f g : ℝ → ℝ} (hf_per : Function.Periodic f (2 * π)) (hg_per : Function.Periodic g (2 * π))
    (hf_even : ∀ θ ∈ Icc (-π) π, f (-θ) = f θ) (hg_even : ∀ θ ∈ Icc (-π) π, g (-θ) = g θ)
    (hf_int : IntervalIntegrable f volume (-π) π) (hg_int : IntervalIntegrable g volume (-π) π)
    {m_f M_f m_g M_g : ℝ} (hm_f : 0 < m_f) (hm_g : 0 < m_g)
    (hf_bdd : ∀ θ ∈ Icc (-π) π, m_f ≤ f θ ∧ f θ ≤ M_f)
    (hg_bdd : ∀ θ ∈ Icc (-π) π, m_g ≤ g θ ∧ g θ ≤ M_g)
    (hcovX : ∀ i j : ℕ, cov[X i, X j; P₁] =
      (2 * π)⁻¹ * ∫ θ in (-π)..π, f θ * Real.cos ((Int.natAbs ((i : ℤ) - j) : ℝ) * θ))
    (hcovY : ∀ i j : ℕ, cov[Y i, Y j; P₂] =
      (2 * π)⁻¹ * ∫ θ in (-π)..π, g θ * Real.cos ((Int.natAbs ((i : ℤ) - j) : ℝ) * θ)) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * diffShannonCrossEntropy
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (pdf (fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ X i ω)) P₁ volume x).toReal)
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (pdf (fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ Y i ω)) P₂ volume x).toReal))
      atTop
      (𝓝 (Real.log (2 * π) / 2 +
        (4 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), (Real.log (g θ) + f θ / g θ))) := by
  refine (gaussianProcess_diffShannonCrossEntropyRate hf_per hg_per hf_even hg_even
    hf_int hg_int hm_f hm_g hf_bdd hg_bdd).congr fun n ↦ ?_
  have hX_pdf := (isStationaryCenteredGaussianSeq_toeplitzCov hX hmeanX hf_even hf_int hm_f
    (fun θ hθ ↦ (hf_bdd θ hθ).1) hcovX n).2.2
  have hY_pdf := (isStationaryCenteredGaussianSeq_toeplitzCov hY hmeanY hg_even hg_int hm_g
    (fun θ hθ ↦ (hg_bdd θ hθ).1) hcovY n).2.2
  rw [diffShannonCrossEntropy_congr_ae hX_pdf hY_pdf]

/-- **Section 4 Table 3 Rényi rate for `IsGaussianProcess`** (`α ≠ 1`). -/
theorem isGaussianProcess_diffRenyiCrossEntropyRate
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : ℕ → Ω₁ → ℝ} {Y : ℕ → Ω₂ → ℝ}
    (hX : IsGaussianProcess X P₁) (hY : IsGaussianProcess Y P₂)
    (hmeanX : ∀ t : ℕ, ∫ ω, X t ω ∂P₁ = 0) (hmeanY : ∀ t : ℕ, ∫ ω, Y t ω ∂P₂ = 0)
    {α : ℝ} (hα : α ≠ 1) {f g : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * π)) (hg_per : Function.Periodic g (2 * π))
    (hf_even : ∀ θ ∈ Icc (-π) π, f (-θ) = f θ) (hg_even : ∀ θ ∈ Icc (-π) π, g (-θ) = g θ)
    (hf_int : IntervalIntegrable f volume (-π) π) (hg_int : IntervalIntegrable g volume (-π) π)
    {m_f M_f m_g M_g m_h : ℝ} (hm_f : 0 < m_f) (hm_g : 0 < m_g) (hm_h : 0 < m_h)
    (hf_bdd : ∀ θ ∈ Icc (-π) π, m_f ≤ f θ ∧ f θ ≤ M_f)
    (hg_bdd : ∀ θ ∈ Icc (-π) π, m_g ≤ g θ ∧ g θ ≤ M_g)
    (hh_low : ∀ θ ∈ Icc (-π) π, m_h ≤ g θ + (α - 1) * f θ)
    (hcovX : ∀ i j : ℕ, cov[X i, X j; P₁] =
      (2 * π)⁻¹ * ∫ θ in (-π)..π, f θ * Real.cos ((Int.natAbs ((i : ℤ) - j) : ℝ) * θ))
    (hcovY : ∀ i j : ℕ, cov[Y i, Y j; P₂] =
      (2 * π)⁻¹ * ∫ θ in (-π)..π, g θ * Real.cos ((Int.natAbs ((i : ℤ) - j) : ℝ) * θ)) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * diffRenyiCrossEntropy α
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (pdf (fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ X i ω)) P₁ volume x).toReal)
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (pdf (fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ Y i ω)) P₂ volume x).toReal))
      atTop
      (𝓝 (Real.log (2 * π) / 2 +
        (4 * π * (1 - α))⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          ((2 - α) * Real.log (g θ) - Real.log (g θ + (α - 1) * f θ)))) := by
  refine (gaussianProcess_diffRenyiCrossEntropyRate hα hf_per hg_per hf_even hg_even
    hf_int hg_int hm_f hm_g hm_h hf_bdd hg_bdd hh_low).congr fun n ↦ ?_
  have hX_pdf := (isStationaryCenteredGaussianSeq_toeplitzCov hX hmeanX hf_even hf_int hm_f
    (fun θ hθ ↦ (hf_bdd θ hθ).1) hcovX n).2.2
  have hY_pdf := (isStationaryCenteredGaussianSeq_toeplitzCov hY hmeanY hg_even hg_int hm_g
    (fun θ hθ ↦ (hg_bdd θ hθ).1) hcovY n).2.2
  rw [diffRenyiCrossEntropy_congr_ae α hX_pdf hY_pdf]

/-- **Section 4 Table 3 Natural Rényi rate for `IsGaussianProcess`** (`0 < α`, `α ≠ 1`). -/
theorem isGaussianProcess_diffNaturalRenyiCrossEntropyRate
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : ℕ → Ω₁ → ℝ} {Y : ℕ → Ω₂ → ℝ}
    (hX : IsGaussianProcess X P₁) (hY : IsGaussianProcess Y P₂)
    (hmeanX : ∀ t : ℕ, ∫ ω, X t ω ∂P₁ = 0) (hmeanY : ∀ t : ℕ, ∫ ω, Y t ω ∂P₂ = 0)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) {f g : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * π)) (hg_per : Function.Periodic g (2 * π))
    (hf_even : ∀ θ ∈ Icc (-π) π, f (-θ) = f θ) (hg_even : ∀ θ ∈ Icc (-π) π, g (-θ) = g θ)
    (hf_int : IntervalIntegrable f volume (-π) π) (hg_int : IntervalIntegrable g volume (-π) π)
    {m_f M_f m_g M_g m_j : ℝ} (hm_f : 0 < m_f) (hm_g : 0 < m_g) (hm_j : 0 < m_j)
    (hf_bdd : ∀ θ ∈ Icc (-π) π, m_f ≤ f θ ∧ f θ ≤ M_f)
    (hg_bdd : ∀ θ ∈ Icc (-π) π, m_g ≤ g θ ∧ g θ ≤ M_g)
    (hj_low : ∀ θ ∈ Icc (-π) π, m_j ≤ α * g θ + (1 - α) * f θ)
    (hcovX : ∀ i j : ℕ, cov[X i, X j; P₁] =
      (2 * π)⁻¹ * ∫ θ in (-π)..π, f θ * Real.cos ((Int.natAbs ((i : ℤ) - j) : ℝ) * θ))
    (hcovY : ∀ i j : ℕ, cov[Y i, Y j; P₂] =
      (2 * π)⁻¹ * ∫ θ in (-π)..π, g θ * Real.cos ((Int.natAbs ((i : ℤ) - j) : ℝ) * θ)) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * diffNaturalRenyiCrossEntropy α
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (pdf (fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ X i ω)) P₁ volume x).toReal)
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (pdf (fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ Y i ω)) P₂ volume x).toReal))
      atTop
      (𝓝 (Real.log (2 * π * α ^ (α - 1)⁻¹) / 2 +
        (4 * π * (1 - α))⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * π), Real.log ((α * g θ + (1 - α) * f θ) / g θ ^ α))) := by
  refine (gaussianProcess_diffNaturalRenyiCrossEntropyRate hα0 hα1 hf_per hg_per hf_even hg_even
    hf_int hg_int hm_f hm_g hm_j hf_bdd hg_bdd hj_low).congr fun n ↦ ?_
  have hX_pdf := (isStationaryCenteredGaussianSeq_toeplitzCov hX hmeanX hf_even hf_int hm_f
    (fun θ hθ ↦ (hf_bdd θ hθ).1) hcovX n).2.2
  have hY_pdf := (isStationaryCenteredGaussianSeq_toeplitzCov hY hmeanY hg_even hg_int hm_g
    (fun θ hθ ↦ (hg_bdd θ hθ).1) hcovY n).2.2
  rw [diffNaturalRenyiCrossEntropy_congr_ae α hX_pdf hY_pdf]

/-- Joint non-vacuity witness for Section 4 Table 3: exhibits two `2π`-periodic even spectral
densities `f(θ) = 2 + cos θ` and `g(θ) = 3 + cos θ` together with canonical stationary zero-mean
Gaussian processes and Rényi orders `α = 1 / 2` and `α = 2` satisfying all hypotheses of the
Shannon, Rényi, and Natural Rényi cross-entropy rate theorems simultaneously. -/
theorem gaussianProcessCrossEntropyRate_nonvacuity :
    ∃ (f g : ℝ → ℝ) (m_f M_f m_g M_g : ℝ),
      Function.Periodic f (2 * π) ∧ Function.Periodic g (2 * π) ∧
        (∀ θ ∈ Icc (-π) π, f (-θ) = f θ) ∧ (∀ θ ∈ Icc (-π) π, g (-θ) = g θ) ∧
        IntervalIntegrable f volume (-π) π ∧ IntervalIntegrable g volume (-π) π ∧
        0 < m_f ∧ 0 < m_g ∧
        (∀ θ ∈ Icc (-π) π, m_f ≤ f θ ∧ f θ ≤ M_f) ∧
        (∀ θ ∈ Icc (-π) π, m_g ≤ g θ ∧ g θ ≤ M_g) ∧
        (∃ m_h > 0, ∀ θ ∈ Icc (-π) π, m_h ≤ g θ + (1 / 2 - 1) * f θ) ∧
        (∃ m_h > 0, ∀ θ ∈ Icc (-π) π, m_h ≤ g θ + (2 - 1) * f θ) ∧
        (∃ m_j > 0, ∀ θ ∈ Icc (-π) π, m_j ≤ (1 / 2) * g θ + (1 - 1 / 2) * f θ) ∧
        (∃ m_j > 0, ∀ θ ∈ Icc (-π) π, m_j ≤ 2 * g θ + (1 - 2) * f θ) ∧
        (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ),
          IsGaussianProcess X P ∧ (∀ t : ℕ, ∫ ω, X t ω ∂P = 0) ∧
          (∀ i j : ℕ, cov[X i, X j; P] =
            (2 * π)⁻¹ * ∫ θ in (-π)..π,
              f θ * Real.cos ((Int.natAbs ((i : ℤ) - j) : ℝ) * θ))) := by
  let f : ℝ → ℝ := fun θ ↦ 2 + Real.cos θ
  let g : ℝ → ℝ := fun θ ↦ 3 + Real.cos θ
  have hf_per : Function.Periodic f (2 * π) := fun θ ↦ by simp [f, Real.cos_add_two_pi]
  have hg_per : Function.Periodic g (2 * π) := fun θ ↦ by simp [g, Real.cos_add_two_pi]
  have hf_even : ∀ θ ∈ Icc (-π) π, f (-θ) = f θ := fun θ _ ↦ by simp [f]
  have hg_even : ∀ θ ∈ Icc (-π) π, g (-θ) = g θ := fun θ _ ↦ by simp [g]
  have hf_int : IntervalIntegrable f volume (-π) π :=
    (Continuous.intervalIntegrable (by fun_prop) (-π) π)
  have hg_int : IntervalIntegrable g volume (-π) π :=
    (Continuous.intervalIntegrable (by fun_prop) (-π) π)
  have hf_bdd : ∀ θ ∈ Icc (-π) π, (1 : ℝ) ≤ f θ ∧ f θ ≤ 3 := fun θ _ ↦
    ⟨by linarith [Real.neg_one_le_cos θ], by linarith [Real.cos_le_one θ]⟩
  have hg_bdd : ∀ θ ∈ Icc (-π) π, (2 : ℝ) ≤ g θ ∧ g θ ≤ 4 := fun θ _ ↦
    ⟨by linarith [Real.neg_one_le_cos θ], by linarith [Real.cos_le_one θ]⟩
  let K : ℕ → ℕ → ℝ := fun i j ↦
    (2 * π)⁻¹ * ∫ θ in (-π)..π, f θ * Real.cos ((Int.natAbs ((i : ℤ) - j) : ℝ) * θ)
  have hK := isCovarianceKernel_spectralDensity hf_even hf_int one_pos fun θ hθ ↦ (hf_bdd θ hθ).1
  refine ⟨f, g, 1, 3, 2, 4, hf_per, hg_per, hf_even, hg_even, hf_int, hg_int, one_pos, two_pos,
    hf_bdd, hg_bdd,
    ⟨1 / 2, by norm_num, fun θ _ ↦ by dsimp [f, g]; linarith [Real.neg_one_le_cos θ]⟩,
    ⟨3, by norm_num, fun θ _ ↦ by dsimp [f, g]; linarith [Real.neg_one_le_cos θ]⟩,
    ⟨3 / 2, by norm_num, fun θ _ ↦ by dsimp [f, g]; linarith [Real.neg_one_le_cos θ]⟩,
    ⟨3, by norm_num, fun θ _ ↦ by dsimp [f, g]; linarith [Real.neg_one_le_cos θ]⟩,
    ℕ → ℝ, inferInstance, gaussianProcessLaw 0 K hK, fun t ω ↦ ω t,
    isGaussianProcess_eval_gaussianProcessLaw 0 K hK,
    fun t ↦ integral_eval_gaussianProcessLaw 0 K hK t,
    fun i j ↦ covariance_eval_gaussianProcessLaw 0 K hK i j⟩

end StationaryGaussianProcess

end Papers.arxiv_2208_06983
