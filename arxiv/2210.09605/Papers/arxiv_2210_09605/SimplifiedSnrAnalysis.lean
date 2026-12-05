module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea L. Miller, Peter J. Smith, Pawel A.
   Dmochowski, "Optimal Phase Design for RIS Channel Estimation", arXiv:2210.09605 (v1),
   https://arxiv.org/abs/2210.09605. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2210_09605.OptimalRisTransmission

/-!
# Simplified Mean SNR Analysis and High-SNR Spectral Efficiency Loss

This module formalizes the i.i.d. zero-mean Gaussian RIS phase-error measure,
characteristic-function expectation identities, exact conditional and joint Bochner-integral mean
SNR identities and lower bounds, and the high-SNR spectral efficiency loss asymptotic from
Chelsea L. Miller, Peter J. Smith, and Pawel A. Dmochowski, *Optimal Phase Design for RIS Channel
Estimation* (`arXiv:2210.09605v1`), building on `OptimalRisTransmission`. All declarations and
proofs hold under standard Lean axioms.

## Main declarations

* `gaussianPhaseErrorSingle`, `gaussianPhaseErrorMeasure`,
  `integral_exp_I_gaussianPhaseErrorSingle`, `integral_exp_I_gaussianPhaseError`,
  `integral_exp_neg_I_gaussianPhaseError`, and `integral_exp_I_sub_gaussianPhaseError`: genuine
  i.i.d. $\mathcal{N}(0, \sigma_e^2)^{\otimes N}$ RIS phase-error measure and complex-exponential
  characteristic-function expectations.
* `integral_meanSnr_perturbedRisPhaseDiag`, `meanSnrLowerBound`, `optimalMeanSnr`,
  `meanSnrLowerBound_at_zero_error`, `meanSnrLowerBound_le_optimalMeanSnr`,
  `integral_meanSnr_perturbedRisPhaseDiag_ge_lowerBound`, `integral_joint_meanSnr_eq`,
  `integral_joint_meanSnr_at_zero_error`, `integral_joint_meanSnr_ge_lowerBound`,
  `integral_joint_meanSnr_clustered_eq`, and `integral_joint_meanSnr_clustered_ge_lowerBound`:
  exact conditional and joint mean SNR identities, zero-error optimal joint SNR, analytical lower
  bounds $\rho^{\mathrm{D}}(S_1 + S_2 e^{-\sigma_e^2 / 2} + S_3 e^{-\sigma_e^2})$, and direct
  instantiations on the Section II clustered ray-based channel model.
* `seDropApprox`, `seDropApprox_eq`, `seDropApprox_nonneg`, and `tendsto_se_drop_atTop`:
  high-SNR spectral efficiency drop approximation $\Delta \mathrm{SE} = \sigma_e^2 \log_2(e)$ and
  its exact $\mathrm{SNR}^* \to \infty$ limit.

## Source correspondence

* Section VI, Eqs. (37)–(39): `gaussianPhaseErrorSingle`,
  `gaussianPhaseErrorMeasure`, `integral_meanSnr_perturbedRisPhaseDiag`, `meanSnrLowerBound`,
  `optimalMeanSnr`, `integral_meanSnr_perturbedRisPhaseDiag_ge_lowerBound`,
  `integral_joint_meanSnr_eq`, `integral_joint_meanSnr_at_zero_error`,
  `integral_joint_meanSnr_ge_lowerBound`, `integral_joint_meanSnr_clustered_eq`,
  `integral_joint_meanSnr_clustered_ge_lowerBound`, `seDropApprox`, `tendsto_se_drop_atTop`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

namespace Papers.arxiv_2210_09605

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Matrix ComplexConjugate ENNReal NNReal Topology

/-! ### Section VI: Gaussian RIS Phase-Error Measure and Mean SNR Analysis -/

/-- Univariate zero-mean real Gaussian probability measure $\mathcal{N}(0, \sigma_e^2)$ for a
single RIS element phase error $e_n$. -/
noncomputable def gaussianPhaseErrorSingle (sigmaE : ℝ) : Measure ℝ :=
  gaussianReal 0 (Real.toNNReal (sigmaE ^ 2))

instance instIsProbabilityMeasureGaussianPhaseErrorSingle (sigmaE : ℝ) :
    IsProbabilityMeasure (gaussianPhaseErrorSingle sigmaE) := by
  unfold gaussianPhaseErrorSingle; infer_instance

/-- Product probability measure $\mathcal{N}(0, \sigma_e^2)^{\otimes N}$ for i.i.d. Gaussian RIS
phase errors $\mathbf{e} = [e_1, \dots, e_N]^{\mathrm{T}}$. -/
noncomputable def gaussianPhaseErrorMeasure (N : ℕ) (sigmaE : ℝ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ gaussianPhaseErrorSingle sigmaE

instance instIsProbabilityMeasureGaussianPhaseError (N : ℕ) (sigmaE : ℝ) :
    IsProbabilityMeasure (gaussianPhaseErrorMeasure N sigmaE) := by
  unfold gaussianPhaseErrorMeasure; infer_instance

/-- Characteristic function of a single zero-mean Gaussian phase error $e \sim \mathcal{N}(0,
\sigma_e^2)$: $\mathbb{E}[\exp(j t e)] = \exp(-\sigma_e^2 t^2 / 2)$. -/
theorem integral_exp_I_gaussianPhaseErrorSingle (sigmaE t : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * ↑(t * x)) ∂gaussianPhaseErrorSingle sigmaE =
      Complex.exp (-(((sigmaE ^ 2 * t ^ 2 / 2 : ℝ) : ℂ))) := by
  have hfun : (fun x : ℝ ↦ Complex.exp (Complex.I * ↑(t * x))) =
      fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
    ext x; congr 1; push_cast; ring
  rw [hfun, ← charFun_apply_real (μ := gaussianPhaseErrorSingle sigmaE) t,
    gaussianPhaseErrorSingle, charFun_gaussianReal]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    Real.coe_toNNReal _ (sq_nonneg sigmaE)]
  push_cast; ring

private theorem norm_exp_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

private theorem norm_exp_neg_I_mul_ofReal' (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  have h : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I (-x)

private theorem integral_exp_I_mul_coord_gaussian (N : ℕ) (sigmaE t : ℝ) (n : Fin N) :
    ∫ e : Fin N → ℝ, Complex.exp (Complex.I * ↑(t * e n))
        ∂gaussianPhaseErrorMeasure N sigmaE =
      (↑(Real.exp (-(sigmaE ^ 2 * t ^ 2 / 2))) : ℂ) := by
  classical
  let f : Fin N → ℝ → ℂ := fun i x ↦ if i = n then Complex.exp (Complex.I * ↑(t * x)) else 1
  have hprod : ∀ e : Fin N → ℝ,
      Complex.exp (Complex.I * ↑(t * e n)) = ∏ i : Fin N, f i (e i) := by
    intro e
    rw [Finset.prod_eq_single n]
    · simp [f]
    · intro i _ hin; simp [f, hin]
    · intro hn; exact (hn (Finset.mem_univ n)).elim
  simp_rw [hprod]
  rw [gaussianPhaseErrorMeasure, integral_fintype_prod_eq_prod, Finset.prod_eq_single n]
  · simp only [f, ↓reduceIte, integral_exp_I_gaussianPhaseErrorSingle, Complex.ofReal_exp,
      Complex.ofReal_neg]
  · intro i _ hin; simp [f, hin]
  · intro hn; exact (hn (Finset.mem_univ n)).elim

/-- Marginal expectation $\mathbb{E}[\exp(j e_n)] = \exp(-\sigma_e^2 / 2)$ under i.i.d.
$\mathcal{N}(0, \sigma_e^2)$ RIS phase errors. -/
theorem integral_exp_I_gaussianPhaseError (N : ℕ) (sigmaE : ℝ) (n : Fin N) :
    ∫ e : Fin N → ℝ, Complex.exp (Complex.I * ↑(e n)) ∂gaussianPhaseErrorMeasure N sigmaE =
      (↑(Real.exp (-sigmaE ^ 2 / 2)) : ℂ) := by
  have h := integral_exp_I_mul_coord_gaussian N sigmaE 1 n
  simp only [one_mul, one_pow, mul_one] at h
  rw [h]; congr 2; ring

/-- Negative-phase marginal expectation $\mathbb{E}[\exp(-j e_n)] = \exp(-\sigma_e^2 / 2)$ under
i.i.d. $\mathcal{N}(0, \sigma_e^2)$ RIS phase errors. -/
theorem integral_exp_neg_I_gaussianPhaseError (N : ℕ) (sigmaE : ℝ) (n : Fin N) :
    ∫ e : Fin N → ℝ, Complex.exp (-Complex.I * ↑(e n)) ∂gaussianPhaseErrorMeasure N sigmaE =
      (↑(Real.exp (-sigmaE ^ 2 / 2)) : ℂ) := by
  have hfun : (fun e : Fin N → ℝ ↦ Complex.exp (-Complex.I * ↑(e n))) =
      fun e : Fin N → ℝ ↦ Complex.exp (Complex.I * ↑((-1 : ℝ) * e n)) := by
    ext e; congr 1; push_cast; ring
  rw [hfun, integral_exp_I_mul_coord_gaussian N sigmaE (-1) n]
  congr 2; ring

/-- Pairwise phase-difference expectation $\mathbb{E}[\exp(j(e_n - e_{n'}))] = \exp(-\sigma_e^2)$
for distinct RIS elements $n \ne n'$ under i.i.d. $\mathcal{N}(0, \sigma_e^2)$ phase errors. -/
theorem integral_exp_I_sub_gaussianPhaseError (N : ℕ) (sigmaE : ℝ) {n n' : Fin N}
    (hne : n ≠ n') :
    ∫ e : Fin N → ℝ, Complex.exp (Complex.I * ↑(e n - e n'))
        ∂gaussianPhaseErrorMeasure N sigmaE =
      (↑(Real.exp (-sigmaE ^ 2)) : ℂ) := by
  classical
  let f : Fin N → ℝ → ℂ := fun i x ↦
    if i = n then Complex.exp (Complex.I * ↑x)
    else if i = n' then Complex.exp (-Complex.I * ↑x) else 1
  have hprod : ∀ e : Fin N → ℝ,
      Complex.exp (Complex.I * ↑(e n - e n')) = ∏ i : Fin N, f i (e i) := by
    intro e
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (e i)) (Finset.mem_univ n)]
    have hmem' : n' ∈ Finset.univ.erase n := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ n'⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase n) (fun i ↦ f i (e i)) hmem']
    have hrest : (∏ i ∈ (Finset.univ.erase n).erase n', f i (e i)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        simp [f, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1]
    rw [hrest, mul_one]; simp only [f, ↓reduceIte, hne.symm]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hprod]
  rw [gaussianPhaseErrorMeasure, integral_fintype_prod_eq_prod,
    ← Finset.mul_prod_erase Finset.univ
      (fun i ↦ ∫ x, f i x ∂gaussianPhaseErrorSingle sigmaE) (Finset.mem_univ n)]
  have hmem' : n' ∈ Finset.univ.erase n := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ n'⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase n)
    (fun i ↦ ∫ x, f i x ∂gaussianPhaseErrorSingle sigmaE) hmem']
  have hrest : (∏ i ∈ (Finset.univ.erase n).erase n',
      ∫ x, f i x ∂gaussianPhaseErrorSingle sigmaE) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      simp [f, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1]
  rw [hrest, mul_one]; simp only [f, ↓reduceIte, hne.symm]
  have hpos := integral_exp_I_gaussianPhaseErrorSingle sigmaE 1
  simp only [one_mul, one_pow, mul_one] at hpos
  have hneg := integral_exp_I_gaussianPhaseErrorSingle sigmaE (-1)
  have hfun_neg : (fun x : ℝ ↦ Complex.exp (-Complex.I * ↑x)) =
      fun x : ℝ ↦ Complex.exp (Complex.I * ↑((-1 : ℝ) * x)) := by
    ext x; congr 1; push_cast; ring
  rw [hpos, hfun_neg, hneg, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1; push_cast; ring

private theorem integrable_sum_finset {Ω ι E : Type*} [MeasurableSpace Ω] {mu : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) mu) :
    Integrable (fun w ↦ ∑ i ∈ s, f i w) mu := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | cons a s ha ih =>
    have h1 : (fun w ↦ ∑ i ∈ Finset.cons a s ha, f i w) =
        fun w ↦ f a w + ∑ i ∈ s, f i w := funext fun _ ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integral_sum_finset {Ω ι E : Type*} [MeasurableSpace Ω] {mu : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) mu) :
    (∫ w, (∑ i ∈ s, f i w) ∂mu) = ∑ i ∈ s, ∫ w, f i w ∂mu := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest := integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have h1 : (fun w ↦ ∑ i ∈ Finset.cons a s ha, f i w) =
        fun w ↦ f a w + ∑ i ∈ s, f i w := funext fun _ ↦ Finset.sum_cons _
    rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private theorem sum_norm_sq_eq_diag_add_offdiag {N : ℕ} (hRU : Fin N → ℂ) :
    (∑ n : Fin N, ‖hRU n‖) ^ 2 =
      (∑ n : Fin N, ‖hRU n‖ ^ 2) +
        ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU n‖ * ‖hRU n'‖ := by
  rw [sq, Finset.sum_mul]
  have hterm : ∀ n : Fin N,
      ‖hRU n‖ * (∑ n' : Fin N, ‖hRU n'‖) =
        ‖hRU n‖ ^ 2 + ∑ n' ∈ Finset.univ.erase n, ‖hRU n‖ * ‖hRU n'‖ := fun n ↦ by
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), sq]
  simp_rw [hterm, Finset.sum_add_distrib]

private theorem integral_re_of_unit_phase {N : ℕ} (sigmaE : ℝ) {g : (Fin N → ℝ) → ℂ}
    (hg_cont : Continuous g) (hg_norm : ∀ e, ‖g e‖ = 1) :
    (∫ e : Fin N → ℝ, (g e).re ∂gaussianPhaseErrorMeasure N sigmaE) =
      (∫ e : Fin N → ℝ, g e ∂gaussianPhaseErrorMeasure N sigmaE).re := by
  have hint : Integrable g (gaussianPhaseErrorMeasure N sigmaE) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable 1 (Eventually.of_forall fun e ↦ by
      rw [hg_norm e])
  simpa using Complex.reCLM.integral_comp_comm hint

/-- Exact conditional mean SNR identity (Section VI, Eq. ): under pure LoS RIS-BS
propagation and i.i.d. zero-mean Gaussian RIS phase errors $e_n \sim \mathcal{N}(0, \sigma_e^2)$,
the conditional expectation of $\rho^{\mathrm{D}} \|\mathbf{h}^{\mathrm{TOT}}\|_2^2$ given
$(\mathbf{h}^{\mathrm{BU}}, \mathbf{h}^{\mathrm{RU}})$ evaluates in closed form via the Gaussian
characteristic function. -/
theorem integral_meanSnr_perturbedRisPhaseDiag {M N : ℕ} (rhoD : ℝ) {betaBR : ℝ}
    (hbeta : 0 ≤ betaBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (hBU : Fin M → ℂ) (hRU : Fin N → ℂ)
    (sigmaE : ℝ) :
    (∫ e : Fin N → ℝ,
        rhoD * (∑ m : Fin M,
          ‖totalChannel (losChannelBR betaBR aB aR)
            (perturbedRisPhaseDiag aB hBU aR hRU e) hRU hBU m‖ ^ 2)
        ∂gaussianPhaseErrorMeasure N sigmaE) =
      rhoD * ((∑ m : Fin M, ‖hBU m‖ ^ 2) +
        2 * Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖ *
          (∑ n : Fin N, ‖hRU n‖) * Real.exp (-sigmaE ^ 2 / 2) +
        betaBR * (M : ℝ) *
          ((∑ n : Fin N, ‖hRU n‖ ^ 2) +
            (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU n‖ * ‖hRU n'‖) *
              Real.exp (-sigmaE ^ 2))) := by
  rw [integral_const_mul]; congr 1
  simp_rw [norm_sq_totalChannel_perturbed_expand hbeta haB haR hBU hRU]
  have hint_unit : ∀ (c : ℝ) (hc : 0 ≤ c) {g : (Fin N → ℝ) → ℂ},
      Continuous g → (∀ e, ‖g e‖ = 1) →
      Integrable (fun e : Fin N → ℝ ↦ c * (g e).re) (gaussianPhaseErrorMeasure N sigmaE) := by
    intro c hc g hg_cont hg_norm
    refine Integrable.of_bound
      ((continuous_const.mul (Complex.continuous_re.comp hg_cont)).aestronglyMeasurable) c ?_
    filter_upwards with e
    rw [norm_mul, Real.norm_of_nonneg hc]
    calc
      c * ‖(g e).re‖ ≤ c * ‖g e‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hc
      _ = c := by rw [hg_norm e, mul_one]
  have hc_pos : ∀ n : Fin N, Continuous fun e : Fin N → ℝ ↦ Complex.exp (Complex.I * ↑(e n)) :=
    fun n ↦ Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply n)))
  have hc_neg : ∀ n : Fin N, Continuous fun e : Fin N → ℝ ↦ Complex.exp (-Complex.I * ↑(e n)) :=
    fun n ↦ Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply n)))
  have hc_sub : ∀ n n' : Fin N,
      Continuous fun e : Fin N → ℝ ↦ Complex.exp (Complex.I * ↑(e n - e n')) := fun n n' ↦
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_apply n).sub (continuous_apply n'))))
  have hint_pos := fun n ↦ hint_unit ‖hRU n‖ (norm_nonneg _) (hc_pos n) (fun e ↦
    norm_exp_I_mul_ofReal (e n))
  have hint_neg := fun n ↦ hint_unit ‖hRU n‖ (norm_nonneg _) (hc_neg n) (fun e ↦
    norm_exp_neg_I_mul_ofReal' (e n))
  have hint_sub := fun n n' ↦ hint_unit (‖hRU n‖ * ‖hRU n'‖)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hc_sub n n')
    (fun e ↦ norm_exp_I_mul_ofReal (e n - e n'))
  let t1 : (Fin N → ℝ) → ℝ := fun _ ↦ ∑ m : Fin M, ‖hBU m‖ ^ 2
  let t2 : (Fin N → ℝ) → ℝ := fun e ↦
    Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖ *
      ∑ n : Fin N, ‖hRU n‖ * (Complex.exp (Complex.I * ↑(e n))).re
  let t3 : (Fin N → ℝ) → ℝ := fun e ↦
    Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖ *
      ∑ n : Fin N, ‖hRU n‖ * (Complex.exp (-Complex.I * ↑(e n))).re
  let t4a : (Fin N → ℝ) → ℝ := fun _ ↦ ∑ n : Fin N, ‖hRU n‖ ^ 2
  let t4b : (Fin N → ℝ) → ℝ := fun e ↦
    ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n,
      ‖hRU n‖ * ‖hRU n'‖ * (Complex.exp (Complex.I * ↑(e n - e n'))).re
  let t4 : (Fin N → ℝ) → ℝ := fun e ↦ betaBR * (M : ℝ) * (t4a e + t4b e)
  have h1 : Integrable t1 (gaussianPhaseErrorMeasure N sigmaE) := integrable_const _
  have h2 : Integrable t2 (gaussianPhaseErrorMeasure N sigmaE) :=
    (integrable_sum_finset (Finset.univ : Finset (Fin N)) fun n _ ↦ hint_pos n).const_mul
      (Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖)
  have h3 : Integrable t3 (gaussianPhaseErrorMeasure N sigmaE) :=
    (integrable_sum_finset (Finset.univ : Finset (Fin N)) fun n _ ↦ hint_neg n).const_mul
      (Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖)
  have h4_inner : Integrable t4b (gaussianPhaseErrorMeasure N sigmaE) :=
    integrable_sum_finset (Finset.univ : Finset (Fin N)) fun n _ ↦
      integrable_sum_finset (Finset.univ.erase n) fun n' _ ↦ hint_sub n n'
  have h4 : Integrable t4 (gaussianPhaseErrorMeasure N sigmaE) :=
    ((integrable_const (∑ n : Fin N, ‖hRU n‖ ^ 2)).add h4_inner).const_mul (betaBR * (M : ℝ))
  change ∫ e, ((t1 e + t2 e) + t3 e) + t4 e ∂gaussianPhaseErrorMeasure N sigmaE = _
  rw [integral_add (f := fun e ↦ t1 e + t2 e + t3 e) (g := t4) ((h1.add h2).add h3) h4,
    integral_add (f := fun e ↦ t1 e + t2 e) (g := t3) (h1.add h2) h3,
    integral_add (f := t1) (g := t2) h1 h2]
  dsimp only [t1, t2, t3, t4, t4a, t4b]
  rw [integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sum_finset (Finset.univ : Finset (Fin N)) fun n _ ↦ hint_pos n,
    integral_const_mul,
    integral_sum_finset (Finset.univ : Finset (Fin N)) fun n _ ↦ hint_neg n,
    integral_const_mul,
    integral_add (f := fun _ ↦ ∑ n : Fin N, ‖hRU n‖ ^ 2) (g := t4b)
      (integrable_const _) h4_inner,
    integral_const, probReal_univ, one_smul,
    integral_sum_finset (Finset.univ : Finset (Fin N)) fun n _ ↦
      integrable_sum_finset (Finset.univ.erase n) fun n' _ ↦ hint_sub n n']
  have hpos_sum : (∑ n : Fin N, ∫ e, ‖hRU n‖ * (Complex.exp (Complex.I * ↑(e n))).re
      ∂gaussianPhaseErrorMeasure N sigmaE) =
      (∑ n : Fin N, ‖hRU n‖) * Real.exp (-sigmaE ^ 2 / 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul, integral_re_of_unit_phase sigmaE (hc_pos n)
      (fun e ↦ norm_exp_I_mul_ofReal (e n)), integral_exp_I_gaussianPhaseError, Complex.ofReal_re]
  have hneg_sum : (∑ n : Fin N, ∫ e, ‖hRU n‖ * (Complex.exp (-Complex.I * ↑(e n))).re
      ∂gaussianPhaseErrorMeasure N sigmaE) =
      (∑ n : Fin N, ‖hRU n‖) * Real.exp (-sigmaE ^ 2 / 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul, integral_re_of_unit_phase sigmaE (hc_neg n)
      (fun e ↦ norm_exp_neg_I_mul_ofReal' (e n)), integral_exp_neg_I_gaussianPhaseError,
      Complex.ofReal_re]
  have hsub_sum : (∑ n : Fin N, ∫ e, ∑ n' ∈ Finset.univ.erase n,
      ‖hRU n‖ * ‖hRU n'‖ * (Complex.exp (Complex.I * ↑(e n - e n'))).re
      ∂gaussianPhaseErrorMeasure N sigmaE) =
      (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU n‖ * ‖hRU n'‖) *
        Real.exp (-sigmaE ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_sum_finset (Finset.univ.erase n) fun n' _ ↦ hint_sub n n', Finset.sum_mul]
    refine Finset.sum_congr rfl fun n' hn' ↦ ?_
    rw [integral_const_mul, integral_re_of_unit_phase sigmaE (hc_sub n n')
      (fun e ↦ norm_exp_I_mul_ofReal (e n - e n')),
      integral_exp_I_sub_gaussianPhaseError N sigmaE (Finset.mem_erase.mp hn').1.symm,
      Complex.ofReal_re]
  rw [hpos_sum, hneg_sum, hsub_sum]; ring

/-- Analytical lower bound on the mean SNR under Gaussian RIS phase errors of standard deviation
$\sigma_e$: $\rho^{\mathrm{D}} (S_1 + S_2 \exp(-\sigma_e^2 / 2) + S_3 \exp(-\sigma_e^2))$. -/
noncomputable def meanSnrLowerBound (rhoD S1 S2 S3 sigmaE : ℝ) : ℝ :=
  rhoD * (S1 + S2 * Real.exp (-sigmaE ^ 2 / 2) + S3 * Real.exp (-sigmaE ^ 2))

/-- Definitional unfolding of `meanSnrLowerBound`. -/
theorem meanSnrLowerBound_def (rhoD S1 S2 S3 sigmaE : ℝ) :
    meanSnrLowerBound rhoD S1 S2 S3 sigmaE =
      rhoD * (S1 + S2 * Real.exp (-sigmaE ^ 2 / 2) + S3 * Real.exp (-sigmaE ^ 2)) := by rfl

/-- Optimal error-free mean SNR $\mathbb{E}[\mathrm{SNR}^*] = \rho^{\mathrm{D}} (S_1 + S_2 +
S_3)$. -/
def optimalMeanSnr (rhoD S1 S2 S3 : ℝ) : ℝ :=
  rhoD * (S1 + S2 + S3)

/-- Definitional unfolding of `optimalMeanSnr`. -/
theorem optimalMeanSnr_def (rhoD S1 S2 S3 : ℝ) :
    optimalMeanSnr rhoD S1 S2 S3 = rhoD * (S1 + S2 + S3) := by rfl

/-- At zero phase error ($\sigma_e = 0$), the analytical mean SNR lower bound equals the optimal
mean SNR $\rho^{\mathrm{D}}(S_1 + S_2 + S_3)$. -/
@[simp] theorem meanSnrLowerBound_at_zero_error (rhoD S1 S2 S3 : ℝ) :
    meanSnrLowerBound rhoD S1 S2 S3 0 = optimalMeanSnr rhoD S1 S2 S3 := by
  simp [meanSnrLowerBound_def, optimalMeanSnr_def]

/-- For nonnegative $\rho^{\mathrm{D}}, S_2, S_3$, the Gaussian phase-error SNR lower bound never
exceeds the optimal error-free mean SNR. -/
theorem meanSnrLowerBound_le_optimalMeanSnr {rhoD S2 S3 : ℝ} (hrho : 0 ≤ rhoD)
    (hS2 : 0 ≤ S2) (hS3 : 0 ≤ S3) (S1 sigmaE : ℝ) :
    meanSnrLowerBound rhoD S1 S2 S3 sigmaE ≤ optimalMeanSnr rhoD S1 S2 S3 := by
  rw [meanSnrLowerBound_def, optimalMeanSnr_def]
  have hexp1 : Real.exp (-sigmaE ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg sigmaE])
  have hexp2 : Real.exp (-sigmaE ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg sigmaE])
  refine mul_le_mul_of_nonneg_left ?_ hrho
  nlinarith

/-- Conditional mean SNR lower bound (Section VI, Eq. ): for $\rho^{\mathrm{D}}
\ge 0$ and $\beta^{\mathrm{BR}} \ge 0$, the exact conditional mean SNR under i.i.d.
$\mathcal{N}(0, \sigma_e^2)$ RIS phase errors is bounded below by `meanSnrLowerBound`. -/
theorem integral_meanSnr_perturbedRisPhaseDiag_ge_lowerBound {M N : ℕ} {rhoD betaBR : ℝ}
    (hrho : 0 ≤ rhoD) (hbeta : 0 ≤ betaBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (hBU : Fin M → ℂ) (hRU : Fin N → ℂ)
    (sigmaE : ℝ) :
    meanSnrLowerBound rhoD (∑ m : Fin M, ‖hBU m‖ ^ 2)
        (2 * Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖ * ∑ n : Fin N, ‖hRU n‖)
        (betaBR * (M : ℝ) * (∑ n : Fin N, ‖hRU n‖) ^ 2) sigmaE ≤
      ∫ e : Fin N → ℝ,
        rhoD * (∑ m : Fin M,
          ‖totalChannel (losChannelBR betaBR aB aR)
            (perturbedRisPhaseDiag aB hBU aR hRU e) hRU hBU m‖ ^ 2)
        ∂gaussianPhaseErrorMeasure N sigmaE := by
  rw [integral_meanSnr_perturbedRisPhaseDiag rhoD hbeta haB haR hBU hRU sigmaE,
    meanSnrLowerBound_def, sum_norm_sq_eq_diag_add_offdiag hRU]
  have hexp : Real.exp (-sigmaE ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg sigmaE])
  have hdiag_nn : 0 ≤ ∑ n : Fin N, ‖hRU n‖ ^ 2 := Finset.sum_nonneg fun n _ ↦ sq_nonneg _
  have hle : (∑ n : Fin N, ‖hRU n‖ ^ 2) * Real.exp (-sigmaE ^ 2) ≤ ∑ n : Fin N, ‖hRU n‖ ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left hexp hdiag_nn
  refine mul_le_mul_of_nonneg_left ?_ hrho
  have hS3 : betaBR * (M : ℝ) *
      (((∑ n : Fin N, ‖hRU n‖ ^ 2) +
          ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU n‖ * ‖hRU n'‖) *
        Real.exp (-sigmaE ^ 2)) ≤
      betaBR * (M : ℝ) * ((∑ n : Fin N, ‖hRU n‖ ^ 2) +
        (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU n‖ * ‖hRU n'‖) *
          Real.exp (-sigmaE ^ 2)) :=
    mul_le_mul_of_nonneg_left (by rw [add_mul]; linarith) (mul_nonneg hbeta (Nat.cast_nonneg M))
  linarith

/-- At zero phase error ($\sigma_e = 0$), the conditional mean SNR equals the optimal mean SNR
`optimalMeanSnr`. -/
theorem integral_meanSnr_perturbedRisPhaseDiag_at_zero_error {M N : ℕ} (rhoD : ℝ)
    {betaBR : ℝ} (hbeta : 0 ≤ betaBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (hBU : Fin M → ℂ) (hRU : Fin N → ℂ) :
    (∫ e : Fin N → ℝ,
        rhoD * (∑ m : Fin M,
          ‖totalChannel (losChannelBR betaBR aB aR)
            (perturbedRisPhaseDiag aB hBU aR hRU e) hRU hBU m‖ ^ 2)
        ∂gaussianPhaseErrorMeasure N 0) =
      optimalMeanSnr rhoD (∑ m : Fin M, ‖hBU m‖ ^ 2)
        (2 * Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU m‖ * ∑ n : Fin N, ‖hRU n‖)
        (betaBR * (M : ℝ) * (∑ n : Fin N, ‖hRU n‖) ^ 2) := by
  rw [integral_meanSnr_perturbedRisPhaseDiag rhoD hbeta haB haR hBU hRU 0,
    optimalMeanSnr_def, sum_norm_sq_eq_diag_add_offdiag hRU]
  simp

private theorem integrable_diag_and_offdiag_hRU {N : ℕ} {ΩRU : Type*} [MeasurableSpace ΩRU]
    {muRU : Measure ΩRU} {hRU : ΩRU → Fin N → ℂ}
    (hhRU_meas : ∀ n : Fin N, Measurable fun w ↦ hRU w n)
    (hhRU_sq : Integrable (fun w ↦ (∑ n : Fin N, ‖hRU w n‖) ^ 2) muRU) :
    Integrable (fun w : ΩRU ↦ ∑ n : Fin N, ‖hRU w n‖ ^ 2) muRU ∧
      Integrable (fun w : ΩRU ↦
        ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖) muRU := by
  have hdiag : Integrable (fun w : ΩRU ↦ ∑ n : Fin N, ‖hRU w n‖ ^ 2) muRU := by
    refine Integrable.mono' hhRU_sq
      (Finset.measurable_sum _ fun n _ ↦ ((hhRU_meas n).norm).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with w
    have hnn : 0 ≤ ∑ n : Fin N, ‖hRU w n‖ ^ 2 := Finset.sum_nonneg fun n _ ↦ sq_nonneg _
    have hoff : 0 ≤ ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖ :=
      Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun n' _ ↦
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg hnn, sum_norm_sq_eq_diag_add_offdiag (hRU w)]; linarith
  have hoff : Integrable (fun w : ΩRU ↦
      ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖) muRU := by
    have heq : (fun w : ΩRU ↦ ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖) =
        fun w ↦ (∑ n : Fin N, ‖hRU w n‖) ^ 2 - ∑ n : Fin N, ‖hRU w n‖ ^ 2 := by
      ext w; linarith [sum_norm_sq_eq_diag_add_offdiag (hRU w)]
    rw [heq]; exact hhRU_sq.sub hdiag
  exact ⟨hdiag, hoff⟩

/-- Full joint mean SNR identity (Section VI, Eq. ): taking expectation jointly
over independent UE-BS channel $\mathbf{h}^{\mathrm{BU}}$ (with $\mathbb{E}[\|\mathbf{h}^{
\mathrm{BU}}\|_2^2] = M \beta^{\mathrm{BU}}$), UE-RIS channel $\mathbf{h}^{\mathrm{RU}}$, and
i.i.d. Gaussian RIS phase errors $\mathbf{e} \sim \mathcal{N}(0, \sigma_e^2)^{\otimes N}$ yields
the exact unapproximated expression in Eq.  with
$\Xi = \mathbb{E}[|\mathbf{a}^{\mathrm{B}\dagger} \mathbf{h}^{\mathrm{BU}}|]$. -/
theorem integral_joint_meanSnr_eq {M N : ℕ} {ΩBU ΩRU : Type*}
    [MeasurableSpace ΩBU] [MeasurableSpace ΩRU]
    (muBU : Measure ΩBU) [IsProbabilityMeasure muBU]
    (muRU : Measure ΩRU) [IsProbabilityMeasure muRU]
    (rhoD betaBU : ℝ) {betaBR : ℝ} (hbeta : 0 ≤ betaBR)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    (hBU : ΩBU → Fin M → ℂ) (hRU : ΩRU → Fin N → ℂ)
    (hhBU_meas : ∀ m : Fin M, Measurable fun w ↦ hBU w m)
    (hhRU_meas : ∀ n : Fin N, Measurable fun w ↦ hRU w n)
    (hhBU_sq : Integrable (fun w ↦ ∑ m : Fin M, ‖hBU w m‖ ^ 2) muBU)
    (hhBU_power : ∫ w, (∑ m : Fin M, ‖hBU w m‖ ^ 2) ∂muBU = (M : ℝ) * betaBU)
    (hhBU_xi : Integrable (fun w ↦ ‖∑ m : Fin M, star (aB m) * hBU w m‖) muBU)
    (hhRU_l1 : Integrable (fun w ↦ ∑ n : Fin N, ‖hRU w n‖) muRU)
    (hhRU_sq : Integrable (fun w ↦ (∑ n : Fin N, ‖hRU w n‖) ^ 2) muRU)
    (sigmaE : ℝ) :
    (∫ z : (ΩBU × ΩRU) × (Fin N → ℝ),
        rhoD * (∑ m : Fin M,
          ‖totalChannel (losChannelBR betaBR aB aR)
            (perturbedRisPhaseDiag aB (hBU z.1.1) aR (hRU z.1.2) z.2)
            (hRU z.1.2) (hBU z.1.1) m‖ ^ 2)
        ∂((muBU.prod muRU).prod (gaussianPhaseErrorMeasure N sigmaE))) =
      rhoD * ((M : ℝ) * betaBU +
        2 * Real.sqrt betaBR *
          (∫ w, ‖∑ m : Fin M, star (aB m) * hBU w m‖ ∂muBU) *
          (∫ w, (∑ n : Fin N, ‖hRU w n‖) ∂muRU) *
          Real.exp (-sigmaE ^ 2 / 2) +
        betaBR * (M : ℝ) *
          ((∫ w, (∑ n : Fin N, ‖hRU w n‖ ^ 2) ∂muRU) +
            (∫ w, (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖) ∂muRU) *
              Real.exp (-sigmaE ^ 2))) := by
  let f : (ΩBU × ΩRU) × (Fin N → ℝ) → ℝ := fun z ↦
    rhoD * (∑ m : Fin M,
      ‖totalChannel (losChannelBR betaBR aB aR)
        (perturbedRisPhaseDiag aB (hBU z.1.1) aR (hRU z.1.2) z.2)
        (hRU z.1.2) (hBU z.1.1) m‖ ^ 2)
  have hmeas_f : Measurable f := by
    have hfun_eq : f = fun z ↦
        rhoD * ((∑ m : Fin M, ‖hBU z.1.1 m‖ ^ 2) +
          Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU z.1.1 m‖ *
            (∑ n : Fin N, ‖hRU z.1.2 n‖ * (Complex.exp (Complex.I * ((z.2 n : ℝ) : ℂ))).re) +
          Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU z.1.1 m‖ *
            (∑ n : Fin N, ‖hRU z.1.2 n‖ * (Complex.exp (-Complex.I * ((z.2 n : ℝ) : ℂ))).re) +
          betaBR * (M : ℝ) *
            ((∑ n : Fin N, ‖hRU z.1.2 n‖ ^ 2) +
              ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n,
                ‖hRU z.1.2 n‖ * ‖hRU z.1.2 n'‖ *
                  (Complex.exp (Complex.I * (((z.2 n - z.2 n' : ℝ) : ℂ)))).re)) := by
      ext z; dsimp [f]
      rw [norm_sq_totalChannel_perturbed_expand hbeta haB haR]
      simp only [Complex.star_def]
    rw [hfun_eq]
    have hm1 : Measurable fun z : (ΩBU × ΩRU) × (Fin N → ℝ) ↦ ∑ m : Fin M, ‖hBU z.1.1 m‖ ^ 2 :=
      Finset.measurable_sum _ fun m _ ↦
        (((hhBU_meas m).comp (measurable_fst.comp measurable_fst)).norm).pow_const 2
    have hm_xi : Measurable fun z : (ΩBU × ΩRU) × (Fin N → ℝ) ↦
        ‖∑ m : Fin M, star (aB m) * hBU z.1.1 m‖ :=
      (Finset.measurable_sum _ fun m _ ↦
        measurable_const.mul ((hhBU_meas m).comp (measurable_fst.comp measurable_fst))).norm
    have hm_n : ∀ n : Fin N, Measurable fun z : (ΩBU × ΩRU) × (Fin N → ℝ) ↦ ‖hRU z.1.2 n‖ :=
      fun n ↦ ((hhRU_meas n).comp (measurable_snd.comp measurable_fst)).norm
    have hm_e : ∀ (c : ℂ) (g : (Fin N → ℝ) → ℝ), Continuous g →
        Measurable fun z : (ΩBU × ΩRU) × (Fin N → ℝ) ↦
          (Complex.exp (c * ((g z.2 : ℝ) : ℂ))).re := fun c g hg ↦
      (Complex.continuous_re.comp (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hg)))).measurable.comp measurable_snd
    refine measurable_const.mul (((hm1.add ?_).add ?_).add ?_)
    · exact (measurable_const.mul hm_xi).mul (Finset.measurable_sum _ fun n _ ↦
        (hm_n n).mul (hm_e Complex.I (fun e ↦ e n) (continuous_apply n)))
    · exact (measurable_const.mul hm_xi).mul (Finset.measurable_sum _ fun n _ ↦
        (hm_n n).mul (hm_e (-Complex.I) (fun e ↦ e n) (continuous_apply n)))
    · exact measurable_const.mul ((Finset.measurable_sum _ fun n _ ↦ (hm_n n).pow_const 2).add
        (Finset.measurable_sum _ fun n _ ↦ Finset.measurable_sum _ fun n' _ ↦
          ((hm_n n).mul (hm_n n')).mul
            (hm_e Complex.I (fun e ↦ e n - e n') ((continuous_apply n).sub (continuous_apply n')))))
  have hdom_prod : Integrable (fun p : ΩBU × ΩRU ↦
      |rhoD| * ((∑ m : Fin M, ‖hBU p.1 m‖ ^ 2) +
        2 * Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU p.1 m‖ *
          (∑ n : Fin N, ‖hRU p.2 n‖) +
        betaBR * (M : ℝ) * (∑ n : Fin N, ‖hRU p.2 n‖) ^ 2)) (muBU.prod muRU) := by
    have ht2 : Integrable (fun p : ΩBU × ΩRU ↦
        2 * Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU p.1 m‖ *
          (∑ n : Fin N, ‖hRU p.2 n‖)) (muBU.prod muRU) := by
      simpa [mul_assoc] using (hhBU_xi.const_mul (2 * Real.sqrt betaBR)).mul_prod hhRU_l1
    exact (((hhBU_sq.comp_fst muRU).add ht2).add
      ((hhRU_sq.const_mul (betaBR * (M : ℝ))).comp_snd muBU)).const_mul |rhoD|
  have hint_f : Integrable f ((muBU.prod muRU).prod (gaussianPhaseErrorMeasure N sigmaE)) := by
    refine Integrable.mono' (hdom_prod.comp_fst (gaussianPhaseErrorMeasure N sigmaE))
      hmeas_f.aestronglyMeasurable ?_
    filter_upwards with z
    have hnn : 0 ≤ ∑ m : Fin M,
        ‖totalChannel (losChannelBR betaBR aB aR)
          (perturbedRisPhaseDiag aB (hBU z.1.1) aR (hRU z.1.2) z.2)
          (hRU z.1.2) (hBU z.1.1) m‖ ^ 2 := Finset.sum_nonneg fun m _ ↦ sq_nonneg _
    dsimp [f]; rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left
      (norm_sq_totalChannel_perturbed_le hbeta haB haR _ _ _) (abs_nonneg rhoD)
  change ∫ z, f z ∂((muBU.prod muRU).prod (gaussianPhaseErrorMeasure N sigmaE)) = _
  rw [integral_prod f hint_f]
  have hinner : ∀ p : ΩBU × ΩRU,
      (∫ e : Fin N → ℝ, f (p, e) ∂gaussianPhaseErrorMeasure N sigmaE) =
        rhoD * ((∑ m : Fin M, ‖hBU p.1 m‖ ^ 2) +
          2 * Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU p.1 m‖ *
            (∑ n : Fin N, ‖hRU p.2 n‖) * Real.exp (-sigmaE ^ 2 / 2) +
          betaBR * (M : ℝ) *
            ((∑ n : Fin N, ‖hRU p.2 n‖ ^ 2) +
              (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU p.2 n‖ * ‖hRU p.2 n'‖) *
                Real.exp (-sigmaE ^ 2))) := fun p ↦
    integral_meanSnr_perturbedRisPhaseDiag rhoD hbeta haB haR (hBU p.1) (hRU p.2) sigmaE
  simp_rw [hinner]; rw [integral_const_mul]; congr 1
  rcases integrable_diag_and_offdiag_hRU hhRU_meas hhRU_sq with ⟨hdiag_int, hoff_int⟩
  let g1 : ΩBU × ΩRU → ℝ := fun p ↦ ∑ m : Fin M, ‖hBU p.1 m‖ ^ 2
  let g2 : ΩBU × ΩRU → ℝ := fun p ↦
    2 * Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU p.1 m‖ *
      (∑ n : Fin N, ‖hRU p.2 n‖) * Real.exp (-sigmaE ^ 2 / 2)
  let g3 : ΩBU × ΩRU → ℝ := fun p ↦
    betaBR * (M : ℝ) * ((∑ n : Fin N, ‖hRU p.2 n‖ ^ 2) +
      (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU p.2 n‖ * ‖hRU p.2 n'‖) *
        Real.exp (-sigmaE ^ 2))
  have hg1 : Integrable g1 (muBU.prod muRU) := hhBU_sq.comp_fst muRU
  have hg2 : Integrable g2 (muBU.prod muRU) := by
    have hmul := (hhBU_xi.const_mul (2 * Real.sqrt betaBR)).mul_prod
      (hhRU_l1.mul_const (Real.exp (-sigmaE ^ 2 / 2)))
    simpa [g2, mul_assoc] using hmul
  have hg3 : Integrable g3 (muBU.prod muRU) :=
    ((hdiag_int.add (hoff_int.mul_const _)).const_mul (betaBR * (M : ℝ))).comp_snd muBU
  change ∫ p, (g1 p + g2 p) + g3 p ∂muBU.prod muRU = _
  rw [integral_add (f := fun p ↦ g1 p + g2 p) (g := g3) (hg1.add hg2) hg3,
    integral_add (f := g1) (g := g2) hg1 hg2]
  have hint1 : ∫ p, g1 p ∂muBU.prod muRU = (M : ℝ) * betaBU := by
    dsimp [g1]
    rw [integral_fun_fst (fun w ↦ ∑ m : Fin M, ‖hBU w m‖ ^ 2), probReal_univ, one_smul,
      hhBU_power]
  have hint2 : ∫ p, g2 p ∂muBU.prod muRU =
      2 * Real.sqrt betaBR * (∫ w, ‖∑ m : Fin M, star (aB m) * hBU w m‖ ∂muBU) *
        (∫ w, (∑ n : Fin N, ‖hRU w n‖) ∂muRU) * Real.exp (-sigmaE ^ 2 / 2) := by
    have hrew : ∀ p : ΩBU × ΩRU, g2 p =
        (2 * Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU p.1 m‖) *
          ((∑ n : Fin N, ‖hRU p.2 n‖) * Real.exp (-sigmaE ^ 2 / 2)) := by
      intro p; dsimp [g2]; ring
    simp_rw [hrew]
    rw [integral_prod_mul
        (f := fun w : ΩBU ↦ 2 * Real.sqrt betaBR * ‖∑ m : Fin M, star (aB m) * hBU w m‖)
        (g := fun w : ΩRU ↦ (∑ n : Fin N, ‖hRU w n‖) * Real.exp (-sigmaE ^ 2 / 2)),
      integral_const_mul, integral_mul_const]
    ring
  have hint3 : ∫ p, g3 p ∂muBU.prod muRU =
      betaBR * (M : ℝ) * ((∫ w, (∑ n : Fin N, ‖hRU w n‖ ^ 2) ∂muRU) +
        (∫ w, (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖) ∂muRU) *
          Real.exp (-sigmaE ^ 2)) := by
    dsimp [g3]
    rw [integral_fun_snd (fun w ↦ betaBR * (M : ℝ) * ((∑ n : Fin N, ‖hRU w n‖ ^ 2) +
      (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖) *
        Real.exp (-sigmaE ^ 2))),
      probReal_univ, one_smul, integral_const_mul,
      integral_add hdiag_int (hoff_int.mul_const _), integral_mul_const]
  rw [hint1, hint2, hint3]

/-- Full joint mean SNR lower bound (Section VI, Eq. ): for $\rho^{\mathrm{D}}
\ge 0$ and $\beta^{\mathrm{BR}} \ge 0$, the joint expectation over $\mathbf{h}^{\mathrm{BU}}$,
$\mathbf{h}^{\mathrm{RU}}$, and i.i.d. $\mathcal{N}(0, \sigma_e^2)$ phase errors is bounded below
by `meanSnrLowerBound` with $S_1 = M\beta^{\mathrm{BU}}$,
$S_2 = 2\sqrt{\beta^{\mathrm{BR}}}\,\Xi\,\mathbb{E}[\sum_n \|h^{\mathrm{RU}}_n\|]$, and
$S_3 = \beta^{\mathrm{BR}} M \mathbb{E}[(\sum_n \|h^{\mathrm{RU}}_n\|)^2]$. -/
theorem integral_joint_meanSnr_ge_lowerBound {M N : ℕ} {ΩBU ΩRU : Type*}
    [MeasurableSpace ΩBU] [MeasurableSpace ΩRU]
    (muBU : Measure ΩBU) [IsProbabilityMeasure muBU]
    (muRU : Measure ΩRU) [IsProbabilityMeasure muRU]
    {rhoD : ℝ} (hrho : 0 ≤ rhoD) (betaBU : ℝ) {betaBR : ℝ} (hbeta : 0 ≤ betaBR)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    (hBU : ΩBU → Fin M → ℂ) (hRU : ΩRU → Fin N → ℂ)
    (hhBU_meas : ∀ m : Fin M, Measurable fun w ↦ hBU w m)
    (hhRU_meas : ∀ n : Fin N, Measurable fun w ↦ hRU w n)
    (hhBU_sq : Integrable (fun w ↦ ∑ m : Fin M, ‖hBU w m‖ ^ 2) muBU)
    (hhBU_power : ∫ w, (∑ m : Fin M, ‖hBU w m‖ ^ 2) ∂muBU = (M : ℝ) * betaBU)
    (hhBU_xi : Integrable (fun w ↦ ‖∑ m : Fin M, star (aB m) * hBU w m‖) muBU)
    (hhRU_l1 : Integrable (fun w ↦ ∑ n : Fin N, ‖hRU w n‖) muRU)
    (hhRU_sq : Integrable (fun w ↦ (∑ n : Fin N, ‖hRU w n‖) ^ 2) muRU)
    (sigmaE : ℝ) :
    meanSnrLowerBound rhoD ((M : ℝ) * betaBU)
        (2 * Real.sqrt betaBR *
          (∫ w, ‖∑ m : Fin M, star (aB m) * hBU w m‖ ∂muBU) *
          (∫ w, (∑ n : Fin N, ‖hRU w n‖) ∂muRU))
        (betaBR * (M : ℝ) * (∫ w, (∑ n : Fin N, ‖hRU w n‖) ^ 2 ∂muRU)) sigmaE ≤
      ∫ z : (ΩBU × ΩRU) × (Fin N → ℝ),
        rhoD * (∑ m : Fin M,
          ‖totalChannel (losChannelBR betaBR aB aR)
            (perturbedRisPhaseDiag aB (hBU z.1.1) aR (hRU z.1.2) z.2)
            (hRU z.1.2) (hBU z.1.1) m‖ ^ 2)
        ∂((muBU.prod muRU).prod (gaussianPhaseErrorMeasure N sigmaE)) := by
  rw [integral_joint_meanSnr_eq muBU muRU rhoD betaBU hbeta haB haR hBU hRU
    hhBU_meas hhRU_meas hhBU_sq hhBU_power hhBU_xi hhRU_l1 hhRU_sq sigmaE, meanSnrLowerBound_def]
  rcases integrable_diag_and_offdiag_hRU hhRU_meas hhRU_sq with ⟨hdiag_int, hoff_int⟩
  have hsq_split : (∫ w, (∑ n : Fin N, ‖hRU w n‖) ^ 2 ∂muRU) =
      (∫ w, (∑ n : Fin N, ‖hRU w n‖ ^ 2) ∂muRU) +
        ∫ w, (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖) ∂muRU := by
    have heq : (fun w : ΩRU ↦ (∑ n : Fin N, ‖hRU w n‖) ^ 2) =
        fun w ↦ (∑ n : Fin N, ‖hRU w n‖ ^ 2) +
          ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖ :=
      funext fun w ↦ sum_norm_sq_eq_diag_add_offdiag (hRU w)
    rw [heq, integral_add hdiag_int hoff_int]
  rw [hsq_split]
  have hexp : Real.exp (-sigmaE ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg sigmaE])
  have hdiag_nn : 0 ≤ ∫ w, (∑ n : Fin N, ‖hRU w n‖ ^ 2) ∂muRU :=
    integral_nonneg fun w ↦ Finset.sum_nonneg fun n _ ↦ sq_nonneg _
  have hle : (∫ w, (∑ n : Fin N, ‖hRU w n‖ ^ 2) ∂muRU) * Real.exp (-sigmaE ^ 2) ≤
      ∫ w, (∑ n : Fin N, ‖hRU w n‖ ^ 2) ∂muRU := by
    simpa using mul_le_mul_of_nonneg_left hexp hdiag_nn
  refine mul_le_mul_of_nonneg_left ?_ hrho
  have hS3 : betaBR * (M : ℝ) *
      (((∫ w, (∑ n : Fin N, ‖hRU w n‖ ^ 2) ∂muRU) +
          ∫ w, (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖) ∂muRU) *
        Real.exp (-sigmaE ^ 2)) ≤
      betaBR * (M : ℝ) * ((∫ w, (∑ n : Fin N, ‖hRU w n‖ ^ 2) ∂muRU) +
        (∫ w, (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖) ∂muRU) *
          Real.exp (-sigmaE ^ 2)) :=
    mul_le_mul_of_nonneg_left (by rw [add_mul]; linarith) (mul_nonneg hbeta (Nat.cast_nonneg M))
  linarith

/-- At zero phase error ($\sigma_e = 0$), the full joint mean SNR over $\mathbf{h}^{\mathrm{BU}}$,
$\mathbf{h}^{\mathrm{RU}}$, and the degenerate zero-variance phase error distribution equals the
optimal error-free mean SNR $\mathbb{E}[\mathrm{SNR}^*] = \rho^{\mathrm{D}}(S_1 + S_2 + S_3)$. -/
theorem integral_joint_meanSnr_at_zero_error {M N : ℕ} {ΩBU ΩRU : Type*}
    [MeasurableSpace ΩBU] [MeasurableSpace ΩRU]
    (muBU : Measure ΩBU) [IsProbabilityMeasure muBU]
    (muRU : Measure ΩRU) [IsProbabilityMeasure muRU]
    (rhoD betaBU : ℝ) {betaBR : ℝ} (hbeta : 0 ≤ betaBR)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    (hBU : ΩBU → Fin M → ℂ) (hRU : ΩRU → Fin N → ℂ)
    (hhBU_meas : ∀ m : Fin M, Measurable fun w ↦ hBU w m)
    (hhRU_meas : ∀ n : Fin N, Measurable fun w ↦ hRU w n)
    (hhBU_sq : Integrable (fun w ↦ ∑ m : Fin M, ‖hBU w m‖ ^ 2) muBU)
    (hhBU_power : ∫ w, (∑ m : Fin M, ‖hBU w m‖ ^ 2) ∂muBU = (M : ℝ) * betaBU)
    (hhBU_xi : Integrable (fun w ↦ ‖∑ m : Fin M, star (aB m) * hBU w m‖) muBU)
    (hhRU_l1 : Integrable (fun w ↦ ∑ n : Fin N, ‖hRU w n‖) muRU)
    (hhRU_sq : Integrable (fun w ↦ (∑ n : Fin N, ‖hRU w n‖) ^ 2) muRU) :
    (∫ z : (ΩBU × ΩRU) × (Fin N → ℝ),
        rhoD * (∑ m : Fin M,
          ‖totalChannel (losChannelBR betaBR aB aR)
            (perturbedRisPhaseDiag aB (hBU z.1.1) aR (hRU z.1.2) z.2)
            (hRU z.1.2) (hBU z.1.1) m‖ ^ 2)
        ∂((muBU.prod muRU).prod (gaussianPhaseErrorMeasure N 0))) =
      optimalMeanSnr rhoD ((M : ℝ) * betaBU)
        (2 * Real.sqrt betaBR *
          (∫ w, ‖∑ m : Fin M, star (aB m) * hBU w m‖ ∂muBU) *
          (∫ w, (∑ n : Fin N, ‖hRU w n‖) ∂muRU))
        (betaBR * (M : ℝ) * (∫ w, (∑ n : Fin N, ‖hRU w n‖) ^ 2 ∂muRU)) := by
  rw [integral_joint_meanSnr_eq muBU muRU rhoD betaBU hbeta haB haR hBU hRU
    hhBU_meas hhRU_meas hhBU_sq hhBU_power hhBU_xi hhRU_l1 hhRU_sq 0, optimalMeanSnr_def]
  rcases integrable_diag_and_offdiag_hRU hhRU_meas hhRU_sq with ⟨hdiag_int, hoff_int⟩
  have hsq_split : (∫ w, (∑ n : Fin N, ‖hRU w n‖) ^ 2 ∂muRU) =
      (∫ w, (∑ n : Fin N, ‖hRU w n‖ ^ 2) ∂muRU) +
        ∫ w, (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖) ∂muRU := by
    have heq : (fun w : ΩRU ↦ (∑ n : Fin N, ‖hRU w n‖) ^ 2) =
        fun w ↦ (∑ n : Fin N, ‖hRU w n‖ ^ 2) +
          ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖ :=
      funext fun w ↦ sum_norm_sq_eq_diag_add_offdiag (hRU w)
    rw [heq, integral_add hdiag_int hoff_int]
  rw [hsq_split]
  simp

private theorem continuous_sum_finset {X ι E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | cons a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun _ ↦ Finset.sum_cons _
    rw [h1]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem continuous_clusteredChannelVec_apply {C S K : ℕ}
    (beta : Fin C → Fin S → ℝ) (steering : Fin C → Fin S → Fin K → ℂ) (k : Fin K) :
    Continuous fun Theta : (Fin C × Fin S) → ℝ ↦
      clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering k := by
  simp_rw [clusteredChannelVec_apply, rayGain_def]
  refine continuous_sum_finset _ fun c _ ↦ continuous_sum_finset _ fun s _ ↦ ?_
  exact (continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_apply (c, s)))))).mul continuous_const

private theorem norm_clusteredChannelVec_le {C S K : ℕ} (beta : Fin C → Fin S → ℝ)
    {steering : Fin C → Fin S → Fin K → ℂ}
    (hsteer : ∀ c s, IsUnitModulusVec (steering c s))
    (Theta : (Fin C × Fin S) → ℝ) (k : Fin K) :
    ‖clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering k‖ ≤
      ∑ c : Fin C, ∑ s : Fin S, Real.sqrt (beta c s) := by
  rw [clusteredChannelVec_apply]
  calc
    ‖∑ c : Fin C, ∑ s : Fin S, rayGain (beta c s) (Theta (c, s)) * steering c s k‖ ≤
        ∑ c : Fin C, ‖∑ s : Fin S, rayGain (beta c s) (Theta (c, s)) * steering c s k‖ :=
      norm_sum_le _ _
    _ ≤ ∑ c : Fin C, ∑ s : Fin S,
          ‖rayGain (beta c s) (Theta (c, s)) * steering c s k‖ :=
      Finset.sum_le_sum fun c _ ↦ norm_sum_le _ _
    _ = ∑ c : Fin C, ∑ s : Fin S, Real.sqrt (beta c s) := by
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [norm_mul, norm_rayGain, norm_eq_one_of_isUnitModulusVec (hsteer c s) k, mul_one]

private theorem clustered_hBU_integrable {C S M : ℕ} (beta : Fin C → Fin S → ℝ)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {steering : Fin C → Fin S → Fin M → ℂ} (hsteer : ∀ c s, IsUnitModulusVec (steering c s)) :
    Integrable (fun Theta : (Fin C × Fin S) → ℝ ↦
        ∑ m : Fin M,
          ‖clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering m‖ ^ 2)
        (uniformRayPhaseMeasure C S) ∧
      Integrable (fun Theta : (Fin C × Fin S) → ℝ ↦
        ‖∑ m : Fin M, star (aB m) *
          clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering m‖)
        (uniformRayPhaseMeasure C S) := by
  set B : ℝ := ∑ c : Fin C, ∑ s : Fin S, Real.sqrt (beta c s)
  have hcont_m := fun m ↦ continuous_clusteredChannelVec_apply beta steering m
  refine ⟨?_, ?_⟩
  · refine Integrable.of_bound
      ((continuous_sum_finset _ fun m _ ↦ (hcont_m m).norm.pow 2).aestronglyMeasurable)
      ((M : ℝ) * B ^ 2) ?_
    filter_upwards with Theta
    have hnn : 0 ≤ ∑ m : Fin M,
        ‖clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering m‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg hnn]
    calc
      (∑ m : Fin M,
          ‖clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering m‖ ^ 2) ≤
          ∑ _m : Fin M, B ^ 2 :=
        Finset.sum_le_sum fun m _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_clusteredChannelVec_le beta hsteer Theta m) 2
      _ = (M : ℝ) * B ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · refine Integrable.of_bound
      ((continuous_sum_finset _ fun m _ ↦
        continuous_const.mul (hcont_m m)).norm.aestronglyMeasurable)
      ((M : ℝ) * B) ?_
    filter_upwards with Theta
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc
      ‖∑ m : Fin M, star (aB m) *
          clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering m‖ ≤
          ∑ m : Fin M, ‖star (aB m) *
            clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering m‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _m : Fin M, B := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [norm_mul, norm_star, norm_eq_one_of_isUnitModulusVec haB m, one_mul]
        exact norm_clusteredChannelVec_le beta hsteer Theta m
      _ = (M : ℝ) * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem clustered_hRU_integrable {C S N : ℕ} (beta : Fin C → Fin S → ℝ)
    {steering : Fin C → Fin S → Fin N → ℂ} (hsteer : ∀ c s, IsUnitModulusVec (steering c s)) :
    Integrable (fun Theta : (Fin C × Fin S) → ℝ ↦
        ∑ n : Fin N,
          ‖clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering n‖)
        (uniformRayPhaseMeasure C S) ∧
      Integrable (fun Theta : (Fin C × Fin S) → ℝ ↦
        (∑ n : Fin N,
          ‖clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering n‖) ^ 2)
        (uniformRayPhaseMeasure C S) := by
  set B : ℝ := ∑ c : Fin C, ∑ s : Fin S, Real.sqrt (beta c s)
  have hcont_l1 : Continuous fun Theta : (Fin C × Fin S) → ℝ ↦
      ∑ n : Fin N,
        ‖clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering n‖ :=
    continuous_sum_finset _ fun n _ ↦ (continuous_clusteredChannelVec_apply beta steering n).norm
  have hl1_le : ∀ Theta : (Fin C × Fin S) → ℝ,
      (∑ n : Fin N,
        ‖clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering n‖) ≤
      (N : ℝ) * B := fun Theta ↦ by
    calc
      (∑ n : Fin N,
          ‖clusteredChannelVec (fun c s ↦ rayGain (beta c s) (Theta (c, s))) steering n‖) ≤
          ∑ _n : Fin N, B :=
        Finset.sum_le_sum fun n _ ↦ norm_clusteredChannelVec_le beta hsteer Theta n
      _ = (N : ℝ) * B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨?_, ?_⟩
  · refine Integrable.of_bound hcont_l1.aestronglyMeasurable ((N : ℝ) * B) ?_
    filter_upwards with Theta
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact hl1_le Theta
  · refine Integrable.of_bound (hcont_l1.pow 2).aestronglyMeasurable (((N : ℝ) * B) ^ 2) ?_
    filter_upwards with Theta
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (hl1_le Theta) 2

/-- Full joint mean SNR identity instantiated directly on canonical clustered ray-based UE-BS and
UE-RIS channels (`clusteredChannelVec`, `uniformRayPhaseMeasure`, `rayGain`) with independent
uniform ray phases and i.i.d. Gaussian RIS phase errors: all measurability, integrability, and
second-moment power assumptions are discharged automatically. -/
theorem integral_joint_meanSnr_clustered_eq {M N CBU SBU CRU SRU : ℕ}
    (rhoD betaBU : ℝ) {betaBR : ℝ} (hbetaBR : 0 ≤ betaBR)
    {betaBU_cs : Fin CBU → Fin SBU → ℝ} (hbetaBU_cs : ∀ c s, 0 ≤ betaBU_cs c s)
    (hsumBU : (∑ c : Fin CBU, ∑ s : Fin SBU, betaBU_cs c s) = betaBU)
    {betaRU_cs : Fin CRU → Fin SRU → ℝ} (hbetaRU_cs : ∀ c s, 0 ≤ betaRU_cs c s)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    {aBU : Fin CBU → Fin SBU → Fin M → ℂ} (haBU : ∀ c s, IsUnitModulusVec (aBU c s))
    {aRU : Fin CRU → Fin SRU → Fin N → ℂ} (haRU : ∀ c s, IsUnitModulusVec (aRU c s))
    (sigmaE : ℝ) :
    let hBU : ((Fin CBU × Fin SBU) → ℝ) → Fin M → ℂ := fun Th ↦
      clusteredChannelVec (fun c s ↦ rayGain (betaBU_cs c s) (Th (c, s))) aBU
    let hRU : ((Fin CRU × Fin SRU) → ℝ) → Fin N → ℂ := fun Th ↦
      clusteredChannelVec (fun c s ↦ rayGain (betaRU_cs c s) (Th (c, s))) aRU
    (∫ z : (((Fin CBU × Fin SBU) → ℝ) × ((Fin CRU × Fin SRU) → ℝ)) × (Fin N → ℝ),
        rhoD * (∑ m : Fin M,
          ‖totalChannel (losChannelBR betaBR aB aR)
            (perturbedRisPhaseDiag aB (hBU z.1.1) aR (hRU z.1.2) z.2)
            (hRU z.1.2) (hBU z.1.1) m‖ ^ 2)
        ∂(((uniformRayPhaseMeasure CBU SBU).prod (uniformRayPhaseMeasure CRU SRU)).prod
          (gaussianPhaseErrorMeasure N sigmaE))) =
      rhoD * ((M : ℝ) * betaBU +
        2 * Real.sqrt betaBR *
          (∫ w, ‖∑ m : Fin M, star (aB m) * hBU w m‖ ∂uniformRayPhaseMeasure CBU SBU) *
          (∫ w, (∑ n : Fin N, ‖hRU w n‖) ∂uniformRayPhaseMeasure CRU SRU) *
          Real.exp (-sigmaE ^ 2 / 2) +
        betaBR * (M : ℝ) *
          ((N : ℝ) * (∑ c : Fin CRU, ∑ s : Fin SRU, betaRU_cs c s) +
            (∫ w, (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖)
              ∂uniformRayPhaseMeasure CRU SRU) * Real.exp (-sigmaE ^ 2))) := by
  intro hBU hRU
  rcases clustered_hBU_integrable betaBU_cs haB haBU with ⟨hhBU_sq, hhBU_xi⟩
  rcases clustered_hRU_integrable betaRU_cs haRU with ⟨hhRU_l1, hhRU_sq⟩
  have hhBU_power : ∫ w, (∑ m : Fin M, ‖hBU w m‖ ^ 2) ∂uniformRayPhaseMeasure CBU SBU =
      (M : ℝ) * betaBU := by
    rw [integral_norm_sq_clusteredChannelVec hbetaBU_cs haBU, hsumBU]
  have hhRU_power : ∫ w, (∑ n : Fin N, ‖hRU w n‖ ^ 2) ∂uniformRayPhaseMeasure CRU SRU =
      (N : ℝ) * ∑ c : Fin CRU, ∑ s : Fin SRU, betaRU_cs c s :=
    integral_norm_sq_clusteredChannelVec hbetaRU_cs haRU
  rw [integral_joint_meanSnr_eq (uniformRayPhaseMeasure CBU SBU) (uniformRayPhaseMeasure CRU SRU)
    rhoD betaBU hbetaBR haB haR hBU hRU
    (fun m ↦ (continuous_clusteredChannelVec_apply betaBU_cs aBU m).measurable)
    (fun n ↦ (continuous_clusteredChannelVec_apply betaRU_cs aRU n).measurable)
    hhBU_sq hhBU_power hhBU_xi hhRU_l1 hhRU_sq sigmaE, hhRU_power]

/-- Full joint mean SNR lower bound instantiated directly on canonical clustered ray-based UE-BS
and UE-RIS channels (`clusteredChannelVec`, `uniformRayPhaseMeasure`, `rayGain`) with all
measurability, integrability, and channel-power hypotheses discharged automatically. -/
theorem integral_joint_meanSnr_clustered_ge_lowerBound {M N CBU SBU CRU SRU : ℕ}
    {rhoD : ℝ} (hrho : 0 ≤ rhoD) (betaBU : ℝ) {betaBR : ℝ} (hbetaBR : 0 ≤ betaBR)
    {betaBU_cs : Fin CBU → Fin SBU → ℝ} (hbetaBU_cs : ∀ c s, 0 ≤ betaBU_cs c s)
    (hsumBU : (∑ c : Fin CBU, ∑ s : Fin SBU, betaBU_cs c s) = betaBU)
    {betaRU_cs : Fin CRU → Fin SRU → ℝ} (hbetaRU_cs : ∀ c s, 0 ≤ betaRU_cs c s)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    {aBU : Fin CBU → Fin SBU → Fin M → ℂ} (haBU : ∀ c s, IsUnitModulusVec (aBU c s))
    {aRU : Fin CRU → Fin SRU → Fin N → ℂ} (haRU : ∀ c s, IsUnitModulusVec (aRU c s))
    (sigmaE : ℝ) :
    let hBU : ((Fin CBU × Fin SBU) → ℝ) → Fin M → ℂ := fun Th ↦
      clusteredChannelVec (fun c s ↦ rayGain (betaBU_cs c s) (Th (c, s))) aBU
    let hRU : ((Fin CRU × Fin SRU) → ℝ) → Fin N → ℂ := fun Th ↦
      clusteredChannelVec (fun c s ↦ rayGain (betaRU_cs c s) (Th (c, s))) aRU
    meanSnrLowerBound rhoD ((M : ℝ) * betaBU)
        (2 * Real.sqrt betaBR *
          (∫ w, ‖∑ m : Fin M, star (aB m) * hBU w m‖ ∂uniformRayPhaseMeasure CBU SBU) *
          (∫ w, (∑ n : Fin N, ‖hRU w n‖) ∂uniformRayPhaseMeasure CRU SRU))
        (betaBR * (M : ℝ) * (∫ w, (∑ n : Fin N, ‖hRU w n‖) ^ 2 ∂uniformRayPhaseMeasure CRU SRU))
        sigmaE ≤
      ∫ z : (((Fin CBU × Fin SBU) → ℝ) × ((Fin CRU × Fin SRU) → ℝ)) × (Fin N → ℝ),
        rhoD * (∑ m : Fin M,
          ‖totalChannel (losChannelBR betaBR aB aR)
            (perturbedRisPhaseDiag aB (hBU z.1.1) aR (hRU z.1.2) z.2)
            (hRU z.1.2) (hBU z.1.1) m‖ ^ 2)
        ∂(((uniformRayPhaseMeasure CBU SBU).prod (uniformRayPhaseMeasure CRU SRU)).prod
          (gaussianPhaseErrorMeasure N sigmaE)) := by
  intro hBU hRU
  rcases clustered_hRU_integrable betaRU_cs haRU with ⟨_, hhRU_sq⟩
  have hhRU_meas := fun n ↦ (continuous_clusteredChannelVec_apply betaRU_cs aRU n).measurable
  rw [integral_joint_meanSnr_clustered_eq rhoD betaBU hbetaBR hbetaBU_cs hsumBU hbetaRU_cs haB haR
    haBU haRU sigmaE, meanSnrLowerBound_def]
  rcases integrable_diag_and_offdiag_hRU hhRU_meas hhRU_sq with ⟨hdiag_int, hoff_int⟩
  have hsq_split : (∫ w, (∑ n : Fin N, ‖hRU w n‖) ^ 2 ∂uniformRayPhaseMeasure CRU SRU) =
      (N : ℝ) * (∑ c : Fin CRU, ∑ s : Fin SRU, betaRU_cs c s) +
        ∫ w, (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖)
          ∂uniformRayPhaseMeasure CRU SRU := by
    have heq : (fun w : (Fin CRU × Fin SRU) → ℝ ↦ (∑ n : Fin N, ‖hRU w n‖) ^ 2) =
        fun w ↦ (∑ n : Fin N, ‖hRU w n‖ ^ 2) +
          ∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖ :=
      funext fun w ↦ sum_norm_sq_eq_diag_add_offdiag (hRU w)
    rw [heq, integral_add hdiag_int hoff_int,
      integral_norm_sq_clusteredChannelVec hbetaRU_cs haRU]
  rw [hsq_split]
  have hexp : Real.exp (-sigmaE ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg sigmaE])
  have hdiag_nn : 0 ≤ (N : ℝ) * ∑ c : Fin CRU, ∑ s : Fin SRU, betaRU_cs c s :=
    mul_nonneg (Nat.cast_nonneg N)
      (Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun s _ ↦ hbetaRU_cs c s)
  have hle : ((N : ℝ) * ∑ c : Fin CRU, ∑ s : Fin SRU, betaRU_cs c s) * Real.exp (-sigmaE ^ 2) ≤
      (N : ℝ) * ∑ c : Fin CRU, ∑ s : Fin SRU, betaRU_cs c s := by
    simpa using mul_le_mul_of_nonneg_left hexp hdiag_nn
  refine mul_le_mul_of_nonneg_left ?_ hrho
  have hS3 : betaBR * (M : ℝ) *
      (((N : ℝ) * (∑ c : Fin CRU, ∑ s : Fin SRU, betaRU_cs c s) +
          ∫ w, (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖)
            ∂uniformRayPhaseMeasure CRU SRU) * Real.exp (-sigmaE ^ 2)) ≤
      betaBR * (M : ℝ) * ((N : ℝ) * (∑ c : Fin CRU, ∑ s : Fin SRU, betaRU_cs c s) +
        (∫ w, (∑ n : Fin N, ∑ n' ∈ Finset.univ.erase n, ‖hRU w n‖ * ‖hRU w n'‖)
          ∂uniformRayPhaseMeasure CRU SRU) * Real.exp (-sigmaE ^ 2)) :=
    mul_le_mul_of_nonneg_left (by rw [add_mul]; linarith) (mul_nonneg hbetaBR (Nat.cast_nonneg M))
  linarith

/-- High-SNR spectral efficiency drop approximation (Section VI, Eq. ):
$\Delta \mathrm{SE}(\sigma_e) = \log_2(\exp(\sigma_e^2)) = \sigma_e^2 \log_2(e)$. -/
noncomputable def seDropApprox (sigmaE : ℝ) : ℝ :=
  Real.logb 2 (Real.exp (sigmaE ^ 2))

/-- Definitional unfolding of `seDropApprox`. -/
theorem seDropApprox_def (sigmaE : ℝ) :
    seDropApprox sigmaE = Real.logb 2 (Real.exp (sigmaE ^ 2)) := by rfl

/-- Equivalent linear-in-variance form $\log_2(\exp(\sigma_e^2)) = \sigma_e^2 \log_2(e)$. -/
theorem seDropApprox_eq (sigmaE : ℝ) :
    seDropApprox sigmaE = sigmaE ^ 2 * Real.logb 2 (Real.exp 1) := by
  rw [seDropApprox_def, Real.logb, Real.logb, Real.log_exp, Real.log_exp, mul_one_div]

/-- Zero phase error ($\sigma_e = 0$) incurs zero spectral efficiency drop. -/
@[simp] theorem seDropApprox_zero : seDropApprox 0 = 0 := by simp [seDropApprox_def]

/-- The spectral efficiency drop approximation is nonnegative for all $\sigma_e \in \mathbb{R}$. -/
theorem seDropApprox_nonneg (sigmaE : ℝ) : 0 ≤ seDropApprox sigmaE := by
  rw [seDropApprox_def]
  exact Real.logb_nonneg (by norm_num) (Real.one_le_exp (sq_nonneg sigmaE))

/-- Exact high-SNR asymptotic limit justifying Eq. : as the optimal SNR
$\mathrm{SNR}^* \to +\infty$, the spectral efficiency drop
$\log_2(1 + \mathrm{SNR}^*) - \log_2(1 + \mathrm{SNR}^* e^{-\sigma_e^2})$ converges to
$\log_2(\exp(\sigma_e^2)) = \sigma_e^2 \log_2(e)$. -/
theorem tendsto_se_drop_atTop (sigmaE : ℝ) :
    Tendsto
      (fun snrOpt : ℝ ↦
        Real.logb 2 (1 + snrOpt) - Real.logb 2 (1 + snrOpt * Real.exp (-sigmaE ^ 2)))
      atTop (nhds (seDropApprox sigmaE)) := by
  have hexp_pos : 0 < Real.exp (-sigmaE ^ 2) := Real.exp_pos _
  have hratio_tendsto :
      Tendsto (fun x : ℝ ↦ (1 + x) / (1 + x * Real.exp (-sigmaE ^ 2)))
        atTop (nhds (Real.exp (sigmaE ^ 2))) := by
    have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have hdiv := (hinv.add (tendsto_const_nhds (x := (1 : ℝ)))).div
      (hinv.add (tendsto_const_nhds (x := Real.exp (-sigmaE ^ 2))))
      (by simp [ne_of_gt hexp_pos])
    have hlim : (0 + 1) / (0 + Real.exp (-sigmaE ^ 2)) = Real.exp (sigmaE ^ 2) := by
      rw [zero_add, zero_add, one_div, ← Real.exp_neg, neg_neg]
    rw [hlim] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxne : x ≠ 0 := ne_of_gt hx
    have h1 : x⁻¹ + 1 = (1 + x) / x := by field_simp [hxne]
    have h2 : x⁻¹ + Real.exp (-sigmaE ^ 2) = (1 + x * Real.exp (-sigmaE ^ 2)) / x := by
      field_simp [hxne]
    dsimp only [Pi.div_apply]
    rw [h1, h2, div_div_div_cancel_right₀ hxne]
  have hlogb_cont : ContinuousAt (Real.logb 2) (Real.exp (sigmaE ^ 2)) :=
    (Real.continuousAt_log (ne_of_gt (Real.exp_pos _))).div_const (Real.log 2)
  refine (hlogb_cont.tendsto.comp hratio_tendsto).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact Real.logb_div (by linarith) (by nlinarith [mul_pos hx hexp_pos])

end Papers.arxiv_2210_09605
