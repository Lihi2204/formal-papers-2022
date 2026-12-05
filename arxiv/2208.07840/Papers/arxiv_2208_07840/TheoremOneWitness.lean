module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhangjie Peng, Xue Liu, Cunhua Pan, Li Li, and Jiangzhou Wang, "Multi-Pair D2D Communications Aided
by An Active RIS over Spatially Correlated Channels with Phase Noise", arXiv:2208.07840 (v1),
https://arxiv.org/abs/2208.07840, DOI: 10.1109/LWC.2022.3193868. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2208_07840.TheoremOne
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Printed Index-Discrepancy Counterexamples and Joint Probabilistic Witness

This module formalizes two explicit counterexamples to the printed index mismatch in Section III,
Theorem 1 (`WCL.tex:166`) of `arXiv:2208.07840v1` together with a joint canonical product
probability space non-vacuity witness satisfying all hypotheses of Lemma 1 and Theorem 1
simultaneously. All results use only standard Lean axioms.

## Source correspondence

* Printed index discrepancy (`WCL.tex:166`): `thm1_printed_index_typo_counterexample`,
  `thm1_printed_rate_typo_counterexample`.
* Joint intended-domain witness (Lemma 1 + Theorem 1):
  `theorem1_probabilistic_intended_domain_witness`.

## Formalization notes

In `WCL.tex:166` (Theorem 1), the printed formula for $\Omega_{i,j}$ writes
$+\gamma_{B,j} L_{\zeta_i^a, \zeta_i^e}$ with subscript $i$ instead of $j$, whereas
Appendix A Eqs. (24) and (28) (`WCL.tex:319, 337`) derive
$+\gamma_{B,j} L_{\zeta_j^a, \zeta_j^e}$. Theorem `thm1_printed_index_typo_counterexample`
exhibits a two-pair canonical product probability space where the true reflecting-link second
moment equals the Appendix A formula and is strictly less than the literally printed
expression, while `thm1_printed_rate_typo_counterexample` shows that at receiver $j = 1$ on the
same two-pair system, the true analytical rate approximation equals the Appendix A Theorem 1 rate
and strictly exceeds the literally printed Eq. (12) expression.
-/

public section

namespace Papers.arxiv_2208_07840

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators Matrix ComplexOrder

private instance instIsProbabilityMeasureVonMisesFour :
    IsProbabilityMeasure (vonMisesAngleMeasure 0 4) :=
  isProbabilityMeasure_vonMisesAngleMeasure 0 (by norm_num)

/-! ### 1. Printed Index-Discrepancy Counterexamples (`WCL.tex:166`) -/

private lemma indepFun_finset_two {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {f : ∀ i, Ω → β i}
    (hf : iIndepFun f μ) (hm : ∀ i, Measurable (f i))
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) :
    IndepFun (f i) (fun ω ↦ (f j ω, f k ω)) μ := by
  classical
  have hdisj : Disjoint ({i} : Finset ι) ({j, k} : Finset ι) :=
    Finset.disjoint_singleton_left.mpr (by simp [hij, hik])
  exact (hf.indepFun_finset {i} {j, k} hdisj hm).comp
    (measurable_pi_apply ⟨i, by simp⟩)
    ((measurable_pi_apply ⟨j, by simp⟩).prodMk (measurable_pi_apply ⟨k, by simp⟩))

private lemma indepFun_finset_three {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {f : ∀ i, Ω → β i}
    (hf : iIndepFun f μ) (hm : ∀ i, Measurable (f i))
    {i j k l : ι} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) :
    IndepFun (f i) (fun ω ↦ (f j ω, f k ω, f l ω)) μ := by
  classical
  have hdisj : Disjoint ({i} : Finset ι) ({j, k, l} : Finset ι) :=
    Finset.disjoint_singleton_left.mpr (by simp [hij, hik, hil])
  exact (hf.indepFun_finset {i} {j, k, l} hdisj hm).comp
    (measurable_pi_apply ⟨i, by simp⟩)
    ((measurable_pi_apply ⟨j, by simp⟩).prodMk
      ((measurable_pi_apply ⟨k, by simp⟩).prodMk (measurable_pi_apply ⟨l, by simp⟩)))

private abbrev CounterexampleFiber : Fin 3 → Type
  | 0 => Fin 2 → ℂ
  | 1 => Fin 2 → ℂ
  | 2 => Fin 2 → ℝ

@[reducible]
private noncomputable instance instMeasurableSpaceCounterexampleFiber :
    ∀ i : Fin 3, MeasurableSpace (CounterexampleFiber i)
  | 0 => inferInstance
  | 1 => inferInstance
  | 2 => inferInstance

private noncomputable abbrev counterexampleMeasure : ∀ i : Fin 3, Measure (CounterexampleFiber i)
  | 0 => properComplexGaussianMeasure 0
      ((spatialCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1).map Complex.ofReal)
  | 1 => properComplexGaussianMeasure 0
      ((spatialCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1).map Complex.ofReal)
  | 2 => Measure.pi (fun _ : Fin 2 ↦ vonMisesAngleMeasure 0 4)

private instance instIsProbabilityMeasureCounterexampleMeasure (i : Fin 3) :
    IsProbabilityMeasure (counterexampleMeasure i) := by
  fin_cases i <;> exact inferInstance

private noncomputable abbrev counterexampleSpaceMeasure :
    Measure (∀ i : Fin 3, CounterexampleFiber i) :=
  Measure.pi counterexampleMeasure

private instance instIsProbabilityMeasureCounterexampleSpaceMeasure :
    IsProbabilityMeasure counterexampleSpaceMeasure := by
  dsimp only [counterexampleSpaceMeasure]
  infer_instance

private lemma lAngleTerm_two_quarterWavelength_zero_elev (κ x : ℝ) :
    let R : Matrix (Fin 2) (Fin 2) ℝ := spatialCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1
    let θ : Fin 2 → ℝ := ![0, 0]
    lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ x 0 =
      2 * κ ^ 2 * (Real.sinc (Real.pi / 2) * Real.cos (Real.pi / 2 * Real.sin x)) := by
  intro R θ
  rw [lAngleTerm_def]
  have hsum :
      (∑ p : Fin 2, ∑ q ∈ Finset.univ.filter (fun q : Fin 2 ↦ q < p),
        R p q * Real.cos (θ p - θ q + (2 * Real.pi / 1) *
          (singleHorizDiff 2 (1 / 4) x 0 p.val q.val + singleVertDiff 2 (1 / 4) 0 p.val q.val))) =
      R 1 0 * Real.cos (θ 1 - θ 0 + (2 * Real.pi / 1) *
        (singleHorizDiff 2 (1 / 4) x 0 1 0 + singleVertDiff 2 (1 / 4) 0 1 0)) := by
    have h0 : Finset.univ.filter (fun q : Fin 2 ↦ q < 0) = ∅ := by decide
    have h1 : Finset.univ.filter (fun q : Fin 2 ↦ q < 1) = {0} := by decide
    rw [Fin.sum_univ_two, h0, h1, Finset.sum_empty, Finset.sum_singleton, zero_add]
    simp only [Fin.val_one, Fin.val_zero]
  rw [hsum]
  have hh0 : upaHorizIdx 2 0 = 0 := by rw [upaHorizIdx_def]
  have hv0 : upaVertIdx 2 0 = 0 := by rw [upaVertIdx_def]
  have hh1 : upaHorizIdx 2 1 = 1 := by rw [upaHorizIdx_def]
  have hv1 : upaVertIdx 2 1 = 0 := by rw [upaVertIdx_def]
  have hR10 : R 1 0 = Real.sinc (Real.pi / 2) := by
    simp only [R, spatialCorrelationMatrix_apply, spatialCorrelationEntry_def, Fin.val_one,
      Fin.val_zero, hh1, hh0, hv1, hv0, Nat.cast_one, Nat.cast_zero]
    have hrad :
        ((1 : ℝ) - 0) ^ 2 * (1 / 4 : ℝ) ^ 2 + ((0 : ℝ) - 0) ^ 2 * (1 / 4 : ℝ) ^ 2 =
          (1 / 4 : ℝ) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    congr 1; ring
  have hdiff :
      θ 1 - θ 0 + (2 * Real.pi / 1) *
        (singleHorizDiff 2 (1 / 4) x 0 1 0 + singleVertDiff 2 (1 / 4) 0 1 0) =
      Real.pi / 2 * Real.sin x := by
    have hθ0 : θ 0 = 0 := rfl
    have hθ1 : θ 1 = 0 := rfl
    rw [hθ0, hθ1, singleHorizDiff_def, singleVertDiff_def, hh1, hh0, hv1, hv0]
    simp only [Nat.cast_one, Nat.cast_zero, Real.cos_zero, Real.sin_zero]
    ring
  rw [hR10, hdiff]

/-- Printed index-discrepancy counterexample (`WCL.tex:166`):
in Theorem 1 (`WCL.tex:166`), the printed formula for $\Omega_{i,j}$ writes
$+\gamma_{B,j} L_{\zeta_i^a, \zeta_i^e}$ with subscript $i$ instead of $j$, contradicting
Appendix A Eqs. (24) and (28) (`WCL.tex:319, 337`), which derive
$+\gamma_{B,j} L_{\zeta_j^a, \zeta_j^e}$.

On the concrete two-pair system $K = 2, N = 2, N_H = 2, d_H = d_V = 1/4, \lambda = 1, \eta = 1,
\bm{\theta} = \mathbf{0}, \kappa_{\tilde{\theta}} = 4, \alpha_i = \beta_j = \gamma_{A,i} =
\gamma_{B,j} = 1, \phi_i^a = \phi_i^e = \zeta_j^e = 0, \zeta_0^a = 0, \zeta_1^a = \pi / 2$ for
$(i, j) = (0, 1)$, evaluated on the canonical product probability space, the true second moment
$\mathbb{E}[|\mathbf{g}_{B,1}^T \bm{\Lambda\Theta\Phi}\mathbf{g}_{A,0}|^2]$ equals the repaired
Appendix A formula $\eta^2 \Omega_{0,1}$ (with $L_{\zeta_1^a, \zeta_1^e}$) and is strictly less
than (hence unequal to) the literally printed `WCL.tex:166` expression (with
$L_{\zeta_0^a, \zeta_0^e}$). -/
theorem thm1_printed_index_typo_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (g_tilde_A g_tilde_B : Ω → Fin 2 → ℂ) (θ_tilde : Ω → Fin 2 → ℝ),
      let R : Matrix (Fin 2) (Fin 2) ℝ := spatialCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1
      let φ_a : Fin 2 → ℝ := ![0, 0]
      let φ_e : Fin 2 → ℝ := ![0, 0]
      let ζ_a : Fin 2 → ℝ := ![0, Real.pi / 2]
      let ζ_e : Fin 2 → ℝ := ![0, 0]
      let θ : Fin 2 → ℝ := ![0, 0]
      let κ : ℝ := vonMisesKappa 4
      HasLaw g_tilde_A (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ ∧
      HasLaw g_tilde_B (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ ∧
      iIndepFun (fun n ω ↦ θ_tilde ω n) μ ∧
      (∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 4) μ) ∧
      IndepFun g_tilde_A (fun ω ↦ (g_tilde_B ω, θ_tilde ω)) μ ∧
      IndepFun g_tilde_B θ_tilde μ ∧
      (∫ ω, ‖reflectingChannelVec 1 1 (losVecB 2 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e 1) (g_tilde_B ω) ⬝ᵥ
          (risOperator 1 θ (θ_tilde ω) *ᵥ
            reflectingChannelVec 1 1 (losVecA 2 2 (1 / 4) (1 / 4) 1 φ_a φ_e 0)
              (g_tilde_A ω))‖ ^ 2 ∂μ =
        (1 : ℝ) ^ 2 * omegaTerm 2 1 1 1 1
          (gammaTerm 2 (1 / 4) (1 / 4) 1 κ θ (φ_a 0) (φ_e 0) (ζ_a 1) (ζ_e 1))
          (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (ζ_a 1) (ζ_e 1))
          (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (φ_a 0) (φ_e 0))
          (lZeroTerm κ (fun p q ↦ R p q) θ)) ∧
      (∫ ω, ‖reflectingChannelVec 1 1 (losVecB 2 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e 1) (g_tilde_B ω) ⬝ᵥ
          (risOperator 1 θ (θ_tilde ω) *ᵥ
            reflectingChannelVec 1 1 (losVecA 2 2 (1 / 4) (1 / 4) 1 φ_a φ_e 0)
              (g_tilde_A ω))‖ ^ 2 ∂μ <
        (1 : ℝ) ^ 2 * omegaTerm 2 1 1 1 1
          (gammaTerm 2 (1 / 4) (1 / 4) 1 κ θ (φ_a 0) (φ_e 0) (ζ_a 1) (ζ_e 1))
          (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (ζ_a 0) (ζ_e 0))
          (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (φ_a 0) (φ_e 0))
          (lZeroTerm κ (fun p q ↦ R p q) θ)) ∧
      (∫ ω, ‖reflectingChannelVec 1 1 (losVecB 2 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e 1) (g_tilde_B ω) ⬝ᵥ
          (risOperator 1 θ (θ_tilde ω) *ᵥ
            reflectingChannelVec 1 1 (losVecA 2 2 (1 / 4) (1 / 4) 1 φ_a φ_e 0)
              (g_tilde_A ω))‖ ^ 2 ∂μ ≠
        (1 : ℝ) ^ 2 * omegaTerm 2 1 1 1 1
          (gammaTerm 2 (1 / 4) (1 / 4) 1 κ θ (φ_a 0) (φ_e 0) (ζ_a 1) (ζ_e 1))
          (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (ζ_a 0) (ζ_e 0))
          (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (φ_a 0) (φ_e 0))
          (lZeroTerm κ (fun p q ↦ R p q) θ)) := by
  let Ω := ∀ i : Fin 3, CounterexampleFiber i
  let mΩ : MeasurableSpace Ω := inferInstance
  let μ : Measure Ω := counterexampleSpaceMeasure
  have hμ : IsProbabilityMeasure μ := instIsProbabilityMeasureCounterexampleSpaceMeasure
  let R : Matrix (Fin 2) (Fin 2) ℝ := spatialCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1
  let φ_a : Fin 2 → ℝ := ![0, 0]
  let φ_e : Fin 2 → ℝ := ![0, 0]
  let ζ_a : Fin 2 → ℝ := ![0, Real.pi / 2]
  let ζ_e : Fin 2 → ℝ := ![0, 0]
  let θ : Fin 2 → ℝ := ![0, 0]
  let κ : ℝ := vonMisesKappa 4
  let g_tilde_A : Ω → Fin 2 → ℂ := fun ω ↦ ω 0
  let g_tilde_B : Ω → Fin 2 → ℂ := fun ω ↦ ω 1
  let θ_tilde : Ω → Fin 2 → ℝ := fun ω ↦ ω 2
  have hg_tilde_A : HasLaw g_tilde_A (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ :=
    (measurePreserving_eval counterexampleMeasure 0).hasLaw
  have hg_tilde_B : HasLaw g_tilde_B (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ :=
    (measurePreserving_eval counterexampleMeasure 1).hasLaw
  have hθ_mp : MeasurePreserving θ_tilde μ
      (Measure.pi (fun _ : Fin 2 ↦ vonMisesAngleMeasure 0 4)) :=
    measurePreserving_eval counterexampleMeasure 2
  have hθ_law : ∀ n : Fin 2, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 4) μ :=
    fun n ↦ ((measurePreserving_eval (fun _ : Fin 2 ↦ vonMisesAngleMeasure 0 4) n).comp
      hθ_mp).hasLaw
  have hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ :=
    (iIndepFun_iff_hasLaw_pi_pi hθ_law).mpr hθ_mp.hasLaw
  have h_pi : iIndepFun (fun (i : Fin 3) (ω : Ω) ↦ ω i) μ :=
    iIndepFun_pi (μ := counterexampleMeasure) (fun _ ↦ measurable_id.aemeasurable)
  have h_ind_A : IndepFun g_tilde_A (fun ω ↦ (g_tilde_B ω, θ_tilde ω)) μ :=
    indepFun_finset_two h_pi (fun i ↦ measurable_pi_apply i)
      (i := (0 : Fin 3)) (j := (1 : Fin 3)) (k := (2 : Fin 3)) (by decide) (by decide)
  have h_ind_B : IndepFun g_tilde_B θ_tilde μ := h_pi.indepFun (by decide)
  have hR_psd : (R.map Complex.ofReal).PosSemidef :=
    posSemidef_spatialCorrelationMatrix_complex 2 2 (1 / 4) (1 / 4) (by norm_num)
  have hR_symm : ∀ p q : Fin 2, R p q = R q p := fun p q ↦ by
    simp only [R, spatialCorrelationMatrix_apply]
    exact spatialCorrelationEntry_comm 2 (1 / 4) (1 / 4) 1 p.val q.val
  have hR_diag : ∀ p : Fin 2, R p p = 1 :=
    fun p ↦ spatialCorrelationMatrix_diag 2 2 (1 / 4) (1 / 4) 1 p
  have heq :
      ∫ ω, ‖reflectingChannelVec 1 1 (losVecB 2 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e 1) (g_tilde_B ω) ⬝ᵥ
          (risOperator 1 θ (θ_tilde ω) *ᵥ
            reflectingChannelVec 1 1 (losVecA 2 2 (1 / 4) (1 / 4) 1 φ_a φ_e 0)
              (g_tilde_A ω))‖ ^ 2 ∂μ =
        (1 : ℝ) ^ 2 * omegaTerm 2 1 1 1 1
          (gammaTerm 2 (1 / 4) (1 / 4) 1 κ θ (φ_a 0) (φ_e 0) (ζ_a 1) (ζ_e 1))
          (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (ζ_a 1) (ζ_e 1))
          (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (φ_a 0) (φ_e 0))
          (lZeroTerm κ (fun p q ↦ R p q) θ) :=
    integral_norm_sq_reflectingLink_eq (K := 2) (N := 2) 2 (1 / 4) (1 / 4) 1 1 θ
      φ_a φ_e ζ_a ζ_e 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hR_psd hR_symm hR_diag (by norm_num) hg_tilde_A hg_tilde_B hθ_indep hθ_law
      h_ind_A h_ind_B
  have hL1 : lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (ζ_a 1) (ζ_e 1) = 0 := by
    have h := lAngleTerm_two_quarterWavelength_zero_elev κ (Real.pi / 2)
    have hζa1 : ζ_a 1 = Real.pi / 2 := rfl
    have hζe1 : ζ_e 1 = 0 := rfl
    rw [hζa1, hζe1, h, Real.sin_pi_div_two, mul_one, Real.cos_pi_div_two, mul_zero, mul_zero]
  have hL0 : lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (ζ_a 0) (ζ_e 0) =
      2 * κ ^ 2 * Real.sinc (Real.pi / 2) := by
    have h := lAngleTerm_two_quarterWavelength_zero_elev κ 0
    have hζa0 : ζ_a 0 = 0 := rfl
    have hζe0 : ζ_e 0 = 0 := rfl
    rw [hζa0, hζe0, h, Real.sin_zero, mul_zero, Real.cos_zero, mul_one]
  have hκ_pos : 0 < κ := by
    rw [show κ = vonMisesKappa 4 by rfl, vonMisesKappa_def]
    exact div_pos (Real.besselI_pos (by norm_num) (by norm_num))
      (Real.besselI_zero_left_pos 4)
  have hsinc_pos : 0 < Real.sinc (Real.pi / 2) := by
    have hpi2 : Real.pi / 2 ≠ 0 := by positivity
    rw [Real.sinc_of_ne_zero hpi2, Real.sin_pi_div_two]
    positivity
  have hL_lt :
      lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (ζ_a 1) (ζ_e 1) <
        lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (ζ_a 0) (ζ_e 0) := by
    rw [hL1, hL0]
    positivity
  have hlt :
      ∫ ω, ‖reflectingChannelVec 1 1 (losVecB 2 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e 1) (g_tilde_B ω) ⬝ᵥ
          (risOperator 1 θ (θ_tilde ω) *ᵥ
            reflectingChannelVec 1 1 (losVecA 2 2 (1 / 4) (1 / 4) 1 φ_a φ_e 0)
              (g_tilde_A ω))‖ ^ 2 ∂μ <
        (1 : ℝ) ^ 2 * omegaTerm 2 1 1 1 1
          (gammaTerm 2 (1 / 4) (1 / 4) 1 κ θ (φ_a 0) (φ_e 0) (ζ_a 1) (ζ_e 1))
          (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (ζ_a 0) (ζ_e 0))
          (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (φ_a 0) (φ_e 0))
          (lZeroTerm κ (fun p q ↦ R p q) θ) := by
    rw [heq]
    simp only [one_pow, one_mul, omegaTerm_def, tauCoeff_def]
    linarith
  exact ⟨Ω, mΩ, μ, hμ, g_tilde_A, g_tilde_B, θ_tilde,
    hg_tilde_A, hg_tilde_B, hθ_indep, hθ_law, h_ind_A, h_ind_B, heq, hlt, hlt.ne⟩

private abbrev RateCounterexampleIdx : Type :=
  Fin 2 ⊕ Fin 2 ⊕ Unit ⊕ (Fin 2 × Fin 2)

private abbrev RateCounterexampleFiber : RateCounterexampleIdx → Type
  | Sum.inl _ => Fin 2 → ℂ
  | Sum.inr (Sum.inl _) => Fin 2 → ℂ
  | Sum.inr (Sum.inr (Sum.inl _)) => Fin 2 → ℝ
  | Sum.inr (Sum.inr (Sum.inr _)) => Fin 1 → ℂ

@[reducible]
private noncomputable instance instMeasurableSpaceRateCounterexampleFiber :
    ∀ idx : RateCounterexampleIdx, MeasurableSpace (RateCounterexampleFiber idx)
  | Sum.inl _ => inferInstance
  | Sum.inr (Sum.inl _) => inferInstance
  | Sum.inr (Sum.inr (Sum.inl _)) => inferInstance
  | Sum.inr (Sum.inr (Sum.inr _)) => inferInstance

private noncomputable abbrev rateCounterexampleCovR : Matrix (Fin 2) (Fin 2) ℂ :=
  (spatialCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1).map Complex.ofReal

private noncomputable abbrev rateCounterexampleDirectCov : Matrix (Fin 1) (Fin 1) ℂ :=
  (((1 ^ 2 / (1 + 1) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))

private noncomputable abbrev rateCounterexampleMeasure :
    ∀ idx : RateCounterexampleIdx, Measure (RateCounterexampleFiber idx)
  | Sum.inl _ => properComplexGaussianMeasure 0 rateCounterexampleCovR
  | Sum.inr (Sum.inl _) => properComplexGaussianMeasure 0 rateCounterexampleCovR
  | Sum.inr (Sum.inr (Sum.inl _)) => Measure.pi (fun _ : Fin 2 ↦ vonMisesAngleMeasure 0 4)
  | Sum.inr (Sum.inr (Sum.inr _)) =>
      properComplexGaussianMeasure (fun _ ↦ (directLos 1 1 : ℂ)) rateCounterexampleDirectCov

private instance instIsProbabilityMeasureRateCounterexampleMeasure (idx : RateCounterexampleIdx) :
    IsProbabilityMeasure (rateCounterexampleMeasure idx) := by
  rcases idx with i | j | ⟨⟩ | ⟨i, j⟩ <;> exact inferInstance

private noncomputable abbrev rateCounterexampleSpaceMeasure :
    Measure (∀ idx : RateCounterexampleIdx, RateCounterexampleFiber idx) :=
  Measure.pi rateCounterexampleMeasure

private instance instIsProbabilityMeasureRateCounterexampleSpaceMeasure :
    IsProbabilityMeasure rateCounterexampleSpaceMeasure := by
  dsimp only [rateCounterexampleSpaceMeasure]
  infer_instance

private lemma rateCounterexample_hasLaw_gA (i : Fin 2) :
    HasLaw
      (fun ω : ∀ idx : RateCounterexampleIdx, RateCounterexampleFiber idx ↦ ω (Sum.inl i))
      (properComplexGaussianMeasure 0
        ((spatialCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1).map Complex.ofReal))
      rateCounterexampleSpaceMeasure :=
  (measurePreserving_eval rateCounterexampleMeasure (Sum.inl i)).hasLaw

private lemma rateCounterexample_hasLaw_gB (j : Fin 2) :
    HasLaw
      (fun ω : ∀ idx : RateCounterexampleIdx, RateCounterexampleFiber idx ↦
        ω (Sum.inr (Sum.inl j)))
      (properComplexGaussianMeasure 0
        ((spatialCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1).map Complex.ofReal))
      rateCounterexampleSpaceMeasure :=
  (measurePreserving_eval rateCounterexampleMeasure (Sum.inr (Sum.inl j))).hasLaw

private lemma rateCounterexample_mp_theta :
    MeasurePreserving
      (fun ω : ∀ idx : RateCounterexampleIdx, RateCounterexampleFiber idx ↦
        ω (Sum.inr (Sum.inr (Sum.inl ()))))
      rateCounterexampleSpaceMeasure
      (Measure.pi (fun _ : Fin 2 ↦ vonMisesAngleMeasure 0 4)) :=
  measurePreserving_eval rateCounterexampleMeasure (Sum.inr (Sum.inr (Sum.inl ())))

private lemma rateCounterexample_hasLaw_hdir (i j : Fin 2) :
    HasLaw
      (fun (ω : ∀ idx : RateCounterexampleIdx, RateCounterexampleFiber idx) (_ : Fin 1) ↦
        ω (Sum.inr (Sum.inr (Sum.inr (i, j)))) 0)
      (properComplexGaussianMeasure (fun _ ↦ (directLos 1 1 : ℂ))
        (((1 ^ 2 / (1 + 1) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
      rateCounterexampleSpaceMeasure := by
  have hfun :
      (fun (ω : ∀ idx : RateCounterexampleIdx, RateCounterexampleFiber idx) (_ : Fin 1) ↦
        ω (Sum.inr (Sum.inr (Sum.inr (i, j)))) 0) =
      fun ω ↦ ω (Sum.inr (Sum.inr (Sum.inr (i, j)))) := by
    funext ω k
    fin_cases k
    rfl
  rw [hfun]
  exact (measurePreserving_eval rateCounterexampleMeasure
    (Sum.inr (Sum.inr (Sum.inr (i, j))))).hasLaw

private lemma rateCounterexample_indep_A (i j : Fin 2) :
    IndepFun
      (fun ω : ∀ idx : RateCounterexampleIdx, RateCounterexampleFiber idx ↦ ω (Sum.inl i))
      (fun ω : ∀ idx : RateCounterexampleIdx, RateCounterexampleFiber idx ↦
        (ω (Sum.inr (Sum.inl j)),
          ω (Sum.inr (Sum.inr (Sum.inl ()))),
          ω (Sum.inr (Sum.inr (Sum.inr (i, j)))) 0))
      rateCounterexampleSpaceMeasure := by
  have hpi :
      iIndepFun (fun (idx : RateCounterexampleIdx)
          (ω : ∀ idx : RateCounterexampleIdx, RateCounterexampleFiber idx) ↦ ω idx)
        rateCounterexampleSpaceMeasure :=
    iIndepFun_pi (μ := rateCounterexampleMeasure) (fun _ ↦ measurable_id.aemeasurable)
  have hind := indepFun_finset_three hpi (fun idx ↦ measurable_pi_apply idx)
    (i := Sum.inl i) (j := Sum.inr (Sum.inl j))
    (k := Sum.inr (Sum.inr (Sum.inl ())))
    (l := Sum.inr (Sum.inr (Sum.inr (i, j))))
    Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
  have hm_ev :
      Measurable (fun x : RateCounterexampleFiber (Sum.inr (Sum.inr (Sum.inr (i, j)))) ↦ x 0) :=
    measurable_pi_apply (a := (0 : Fin 1))
  exact hind.comp measurable_id
    (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (hm_ev.comp (measurable_snd.comp measurable_snd))))

private lemma rateCounterexample_indep_B (i j : Fin 2) :
    IndepFun
      (fun ω : ∀ idx : RateCounterexampleIdx, RateCounterexampleFiber idx ↦
        ω (Sum.inr (Sum.inl j)))
      (fun ω : ∀ idx : RateCounterexampleIdx, RateCounterexampleFiber idx ↦
        (ω (Sum.inr (Sum.inr (Sum.inl ()))),
          ω (Sum.inr (Sum.inr (Sum.inr (i, j)))) 0))
      rateCounterexampleSpaceMeasure := by
  have hpi :
      iIndepFun (fun (idx : RateCounterexampleIdx)
          (ω : ∀ idx : RateCounterexampleIdx, RateCounterexampleFiber idx) ↦ ω idx)
        rateCounterexampleSpaceMeasure :=
    iIndepFun_pi (μ := rateCounterexampleMeasure) (fun _ ↦ measurable_id.aemeasurable)
  have hjk : (Sum.inr (Sum.inl j) : RateCounterexampleIdx) ≠ Sum.inr (Sum.inr (Sum.inl ())) := by
    intro h
    exact Sum.inl_ne_inr (Sum.inr.inj h)
  have hjl : (Sum.inr (Sum.inl j) : RateCounterexampleIdx) ≠
      Sum.inr (Sum.inr (Sum.inr (i, j))) := by
    intro h
    exact Sum.inl_ne_inr (Sum.inr.inj h)
  have hind := indepFun_finset_two hpi (fun idx ↦ measurable_pi_apply idx)
    (i := Sum.inr (Sum.inl j))
    (j := Sum.inr (Sum.inr (Sum.inl ())))
    (k := Sum.inr (Sum.inr (Sum.inr (i, j))))
    hjk hjl
  have hm_ev :
      Measurable (fun x : RateCounterexampleFiber (Sum.inr (Sum.inr (Sum.inr (i, j)))) ↦ x 0) :=
    measurable_pi_apply (a := (0 : Fin 1))
  exact hind.comp measurable_id (measurable_fst.prodMk (hm_ev.comp measurable_snd))

private lemma rateCounterexample_indep_theta (i j : Fin 2) :
    IndepFun
      (fun ω : ∀ idx : RateCounterexampleIdx, RateCounterexampleFiber idx ↦
        ω (Sum.inr (Sum.inr (Sum.inl ()))))
      (fun ω : ∀ idx : RateCounterexampleIdx, RateCounterexampleFiber idx ↦
        ω (Sum.inr (Sum.inr (Sum.inr (i, j)))) 0)
      rateCounterexampleSpaceMeasure := by
  have hpi :
      iIndepFun (fun (idx : RateCounterexampleIdx)
          (ω : ∀ idx : RateCounterexampleIdx, RateCounterexampleFiber idx) ↦ ω idx)
        rateCounterexampleSpaceMeasure :=
    iIndepFun_pi (μ := rateCounterexampleMeasure) (fun _ ↦ measurable_id.aemeasurable)
  have hkl : (Sum.inr (Sum.inr (Sum.inl ())) : RateCounterexampleIdx) ≠
      Sum.inr (Sum.inr (Sum.inr (i, j))) := by
    intro h
    exact Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj h))
  have hind := hpi.indepFun
    (i := Sum.inr (Sum.inr (Sum.inl ())))
    (j := Sum.inr (Sum.inr (Sum.inr (i, j))))
    hkl
  have hm_ev :
      Measurable (fun x : RateCounterexampleFiber (Sum.inr (Sum.inr (Sum.inr (i, j)))) ↦ x 0) :=
    measurable_pi_apply (a := (0 : Fin 1))
  exact hind.comp measurable_id hm_ev

/-- Printed index-discrepancy rate-level counterexample (`WCL.tex:166`, Eq. (12)):
on the same concrete two-pair system $K = 2, N = 2, N_H = 2, d_H = d_V = 1/4, \lambda = 1,
\eta = 1, \bm{\theta} = \mathbf{0}, \kappa_{\tilde{\theta}} = 4$ with unit powers $P = [1, 1]$,
$\alpha_i = \beta_j = \gamma_{A,i} = \gamma_{B,j} = \gamma_{i,j} = \sigma_{i,j} = \sigma_F =
\sigma_j = 1$, $\phi_i^a = \phi_i^e = \zeta_j^e = 0$, $\zeta_0^a = 0$, $\zeta_1^a = \pi / 2$,
evaluated on the canonical product probability space at receiver $j = 1$, the true analytical rate
approximation `analyticalRateApprox` equals the repaired `approxErgodicRate` (with
$L_{\zeta_1^a, \zeta_1^e}$ in $\Omega_{0,1}$) and strictly exceeds (hence disagrees with) the
literally printed Theorem 1 Eq. (12) rate (with $L_{\zeta_0^a, \zeta_0^e}$ in $\Omega_{0,1}$). -/
theorem thm1_printed_rate_typo_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (g_tilde_A g_tilde_B : Fin 2 → Ω → Fin 2 → ℂ)
      (θ_tilde : Ω → Fin 2 → ℝ)
      (h_dir : Fin 2 → Fin 2 → Ω → ℂ),
      let R : Matrix (Fin 2) (Fin 2) ℝ := spatialCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1
      let P : Fin 2 → ℝ := ![1, 1]
      let α : Fin 2 → ℝ := fun _ ↦ 1
      let β : Fin 2 → ℝ := fun _ ↦ 1
      let γ_A : Fin 2 → ℝ := fun _ ↦ 1
      let γ_B : Fin 2 → ℝ := fun _ ↦ 1
      let γ_dir : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
      let σ_dir : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
      let σ_F : ℝ := 1
      let σ_static : Fin 2 → ℝ := fun _ ↦ 1
      let φ_a : Fin 2 → ℝ := ![0, 0]
      let φ_e : Fin 2 → ℝ := ![0, 0]
      let ζ_a : Fin 2 → ℝ := ![0, Real.pi / 2]
      let ζ_e : Fin 2 → ℝ := ![0, 0]
      let θ : Fin 2 → ℝ := ![0, 0]
      let κ : ℝ := vonMisesKappa 4
      let Ω_rep : Fin 2 → Fin 2 → ℝ := fun i j' ↦
        omegaTerm 2 (α i) (β j') (γ_A i) (γ_B j')
          (gammaTerm 2 (1 / 4) (1 / 4) 1 κ θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
          (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (ζ_a j') (ζ_e j'))
          (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (φ_a i) (φ_e i))
          (lZeroTerm κ (fun p q ↦ R p q) θ)
      let Ω_prt : Fin 2 → Fin 2 → ℝ := fun i j' ↦
        omegaTerm 2 (α i) (β j') (γ_A i) (γ_B j')
          (gammaTerm 2 (1 / 4) (1 / 4) 1 κ θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
          (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (ζ_a i) (ζ_e i))
          (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (φ_a i) (φ_e i))
          (lZeroTerm κ (fun p q ↦ R p q) θ)
      let c : Fin 2 → Fin 2 → ℝ := fun i j' ↦
        crossCoeff κ (σ_dir i j') (α i) (β j') (γ_A i) (γ_B j') (γ_dir i j')
      let Υ : Fin 2 → Fin 2 → ℝ := fun i j' ↦
        upsilonTerm 2 (1 / 4) (1 / 4) 1 θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j')
      (∀ i, HasLaw (g_tilde_A i) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ) ∧
      (∀ j, HasLaw (g_tilde_B j) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ) ∧
      iIndepFun (fun n ω ↦ θ_tilde ω n) μ ∧
      (∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 4) μ) ∧
      (∀ i j, HasLaw (fun ω (_ : Fin 1) ↦ h_dir i j ω)
        (properComplexGaussianMeasure (fun _ ↦ (directLos (σ_dir i j) (γ_dir i j) : ℂ))
          (((σ_dir i j ^ 2 / (1 + γ_dir i j) : ℝ) : ℂ) •
            (1 : Matrix (Fin 1) (Fin 1) ℂ))) μ) ∧
      (∀ i j, IndepFun (g_tilde_A i) (fun ω ↦ (g_tilde_B j ω, θ_tilde ω, h_dir i j ω)) μ) ∧
      (∀ i j, IndepFun (g_tilde_B j) (fun ω ↦ (θ_tilde ω, h_dir i j ω)) μ) ∧
      (∀ i j, IndepFun θ_tilde (h_dir i j) μ) ∧
      (analyticalRateApprox P
          (fun i j' ↦ ∫ ω, ‖compositeChannel 1 θ (θ_tilde ω)
            (reflectingChannelVec (β j') (γ_B j')
              (losVecB 2 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e j') (g_tilde_B j' ω))
            (reflectingChannelVec (α i) (γ_A i)
              (losVecA 2 2 (1 / 4) (1 / 4) 1 φ_a φ_e i) (g_tilde_A i ω))
            (h_dir i j' ω)‖ ^ 2 ∂μ)
          (fun j' ↦ ∫ ω, ∑ n : Fin 2,
            ‖reflectingChannelVec (β j') (γ_B j')
              (losVecB 2 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e j') (g_tilde_B j' ω) n *
              (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde ω n : ℝ) : ℂ)))‖ ^ 2 ∂μ)
          σ_F σ_static 1 =
        approxErgodicRate 2 P 1 Ω_rep c Υ σ_dir β σ_F σ_static 1) ∧
      (approxErgodicRate 2 P 1 Ω_prt c Υ σ_dir β σ_F σ_static 1 <
        analyticalRateApprox P
          (fun i j' ↦ ∫ ω, ‖compositeChannel 1 θ (θ_tilde ω)
            (reflectingChannelVec (β j') (γ_B j')
              (losVecB 2 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e j') (g_tilde_B j' ω))
            (reflectingChannelVec (α i) (γ_A i)
              (losVecA 2 2 (1 / 4) (1 / 4) 1 φ_a φ_e i) (g_tilde_A i ω))
            (h_dir i j' ω)‖ ^ 2 ∂μ)
          (fun j' ↦ ∫ ω, ∑ n : Fin 2,
            ‖reflectingChannelVec (β j') (γ_B j')
              (losVecB 2 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e j') (g_tilde_B j' ω) n *
              (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde ω n : ℝ) : ℂ)))‖ ^ 2 ∂μ)
          σ_F σ_static 1) ∧
      (approxErgodicRate 2 P 1 Ω_prt c Υ σ_dir β σ_F σ_static 1 ≠
        analyticalRateApprox P
          (fun i j' ↦ ∫ ω, ‖compositeChannel 1 θ (θ_tilde ω)
            (reflectingChannelVec (β j') (γ_B j')
              (losVecB 2 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e j') (g_tilde_B j' ω))
            (reflectingChannelVec (α i) (γ_A i)
              (losVecA 2 2 (1 / 4) (1 / 4) 1 φ_a φ_e i) (g_tilde_A i ω))
            (h_dir i j' ω)‖ ^ 2 ∂μ)
          (fun j' ↦ ∫ ω, ∑ n : Fin 2,
            ‖reflectingChannelVec (β j') (γ_B j')
              (losVecB 2 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e j') (g_tilde_B j' ω) n *
              (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde ω n : ℝ) : ℂ)))‖ ^ 2 ∂μ)
          σ_F σ_static 1) := by
  let Ω := ∀ idx : RateCounterexampleIdx, RateCounterexampleFiber idx
  let mΩ : MeasurableSpace Ω := inferInstance
  let μ : Measure Ω := rateCounterexampleSpaceMeasure
  have hμ : IsProbabilityMeasure μ := instIsProbabilityMeasureRateCounterexampleSpaceMeasure
  let R : Matrix (Fin 2) (Fin 2) ℝ := spatialCorrelationMatrix 2 2 (1 / 4) (1 / 4) 1
  let P : Fin 2 → ℝ := ![1, 1]
  let α : Fin 2 → ℝ := fun _ ↦ 1
  let β : Fin 2 → ℝ := fun _ ↦ 1
  let γ_A : Fin 2 → ℝ := fun _ ↦ 1
  let γ_B : Fin 2 → ℝ := fun _ ↦ 1
  let γ_dir : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let σ_dir : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let σ_F : ℝ := 1
  let σ_static : Fin 2 → ℝ := fun _ ↦ 1
  let φ_a : Fin 2 → ℝ := ![0, 0]
  let φ_e : Fin 2 → ℝ := ![0, 0]
  let ζ_a : Fin 2 → ℝ := ![0, Real.pi / 2]
  let ζ_e : Fin 2 → ℝ := ![0, 0]
  let θ : Fin 2 → ℝ := ![0, 0]
  let κ : ℝ := vonMisesKappa 4
  let Ω_rep : Fin 2 → Fin 2 → ℝ := fun i j' ↦
    omegaTerm 2 (α i) (β j') (γ_A i) (γ_B j')
      (gammaTerm 2 (1 / 4) (1 / 4) 1 κ θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
      (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (ζ_a j') (ζ_e j'))
      (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (φ_a i) (φ_e i))
      (lZeroTerm κ (fun p q ↦ R p q) θ)
  let Ω_prt : Fin 2 → Fin 2 → ℝ := fun i j' ↦
    omegaTerm 2 (α i) (β j') (γ_A i) (γ_B j')
      (gammaTerm 2 (1 / 4) (1 / 4) 1 κ θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
      (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (ζ_a i) (ζ_e i))
      (lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (φ_a i) (φ_e i))
      (lZeroTerm κ (fun p q ↦ R p q) θ)
  let c : Fin 2 → Fin 2 → ℝ := fun i j' ↦
    crossCoeff κ (σ_dir i j') (α i) (β j') (γ_A i) (γ_B j') (γ_dir i j')
  let Υ : Fin 2 → Fin 2 → ℝ := fun i j' ↦
    upsilonTerm 2 (1 / 4) (1 / 4) 1 θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j')
  let g_tilde_A : Fin 2 → Ω → Fin 2 → ℂ := fun i ω ↦ ω (Sum.inl i)
  let g_tilde_B : Fin 2 → Ω → Fin 2 → ℂ := fun j ω ↦ ω (Sum.inr (Sum.inl j))
  let θ_tilde : Ω → Fin 2 → ℝ := fun ω ↦ ω (Sum.inr (Sum.inr (Sum.inl ())))
  let h_dir : Fin 2 → Fin 2 → Ω → ℂ :=
    fun i j ω ↦ ω (Sum.inr (Sum.inr (Sum.inr (i, j)))) 0
  have hα : ∀ i : Fin 2, 0 ≤ α i := fun _ ↦ zero_le_one
  have hβ : ∀ j : Fin 2, 0 ≤ β j := fun _ ↦ zero_le_one
  have hγA : ∀ i : Fin 2, 0 ≤ γ_A i := fun _ ↦ zero_le_one
  have hγB : ∀ j : Fin 2, 0 ≤ γ_B j := fun _ ↦ zero_le_one
  have hγ_dir : ∀ i j : Fin 2, 0 ≤ γ_dir i j := fun _ _ ↦ zero_le_one
  have hR_psd : (R.map Complex.ofReal).PosSemidef :=
    posSemidef_spatialCorrelationMatrix_complex 2 2 (1 / 4) (1 / 4) (by norm_num)
  have hR_symm : ∀ p q : Fin 2, R p q = R q p := fun p q ↦ by
    simp only [R, spatialCorrelationMatrix_apply]
    exact spatialCorrelationEntry_comm 2 (1 / 4) (1 / 4) 1 p.val q.val
  have hR_diag : ∀ p : Fin 2, R p p = 1 :=
    fun p ↦ spatialCorrelationMatrix_diag 2 2 (1 / 4) (1 / 4) 1 p
  have hg_tilde_A : ∀ i : Fin 2,
      HasLaw (g_tilde_A i) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ :=
    rateCounterexample_hasLaw_gA
  have hg_tilde_B : ∀ j : Fin 2,
      HasLaw (g_tilde_B j) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ :=
    rateCounterexample_hasLaw_gB
  have hθ_law : ∀ n : Fin 2, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 4) μ :=
    fun n ↦ ((measurePreserving_eval (fun _ : Fin 2 ↦ vonMisesAngleMeasure 0 4) n).comp
      rateCounterexample_mp_theta).hasLaw
  have hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ :=
    (iIndepFun_iff_hasLaw_pi_pi hθ_law).mpr rateCounterexample_mp_theta.hasLaw
  have hh_dir : ∀ i j : Fin 2,
      HasLaw (fun ω (_ : Fin 1) ↦ h_dir i j ω)
        (properComplexGaussianMeasure (fun _ ↦ (directLos (σ_dir i j) (γ_dir i j) : ℂ))
          (((σ_dir i j ^ 2 / (1 + γ_dir i j) : ℝ) : ℂ) •
            (1 : Matrix (Fin 1) (Fin 1) ℂ))) μ :=
    rateCounterexample_hasLaw_hdir
  have h_ind_A : ∀ i j : Fin 2,
      IndepFun (g_tilde_A i) (fun ω ↦ (g_tilde_B j ω, θ_tilde ω, h_dir i j ω)) μ :=
    rateCounterexample_indep_A
  have h_ind_B : ∀ i j : Fin 2,
      IndepFun (g_tilde_B j) (fun ω ↦ (θ_tilde ω, h_dir i j ω)) μ :=
    rateCounterexample_indep_B
  have h_ind_θ : ∀ i j : Fin 2, IndepFun θ_tilde (h_dir i j) μ :=
    rateCounterexample_indep_theta
  have heq_rate :
      analyticalRateApprox P
          (fun i j' ↦ ∫ ω, ‖compositeChannel 1 θ (θ_tilde ω)
            (reflectingChannelVec (β j') (γ_B j')
              (losVecB 2 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e j') (g_tilde_B j' ω))
            (reflectingChannelVec (α i) (γ_A i)
              (losVecA 2 2 (1 / 4) (1 / 4) 1 φ_a φ_e i) (g_tilde_A i ω))
            (h_dir i j' ω)‖ ^ 2 ∂μ)
          (fun j' ↦ ∫ ω, ∑ n : Fin 2,
            ‖reflectingChannelVec (β j') (γ_B j')
              (losVecB 2 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e j') (g_tilde_B j' ω) n *
              (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde ω n : ℝ) : ℂ)))‖ ^ 2 ∂μ)
          σ_F σ_static 1 =
        approxErgodicRate 2 P 1 Ω_rep c Υ σ_dir β σ_F σ_static 1 :=
    thm_approxErgodicRate_spatialCorrelation_eq 2 (1 / 4) (1 / 4) (by norm_num) 1 θ
      φ_a φ_e ζ_a ζ_e P α β γ_A γ_B γ_dir σ_dir σ_F σ_static hα hβ hγA hγB hγ_dir
      (by norm_num) hg_tilde_A hg_tilde_B hθ_indep hθ_law hh_dir h_ind_A h_ind_B h_ind_θ 1
  have hκ_pos : 0 < κ := by
    rw [show κ = vonMisesKappa 4 by rfl, vonMisesKappa_def]
    exact div_pos (Real.besselI_pos (by norm_num) (by norm_num))
      (Real.besselI_zero_left_pos 4)
  have hΩ01_lt : Ω_rep 0 1 < Ω_prt 0 1 := by
    have hL1 : lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (ζ_a 1) (ζ_e 1) = 0 := by
      have h := lAngleTerm_two_quarterWavelength_zero_elev κ (Real.pi / 2)
      have hζa1 : ζ_a 1 = Real.pi / 2 := rfl
      have hζe1 : ζ_e 1 = 0 := rfl
      rw [hζa1, hζe1, h, Real.sin_pi_div_two, mul_one, Real.cos_pi_div_two, mul_zero, mul_zero]
    have hL0 : lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (ζ_a 0) (ζ_e 0) =
        2 * κ ^ 2 * Real.sinc (Real.pi / 2) := by
      have h := lAngleTerm_two_quarterWavelength_zero_elev κ 0
      have hζa0 : ζ_a 0 = 0 := rfl
      have hζe0 : ζ_e 0 = 0 := rfl
      rw [hζa0, hζe0, h, Real.sin_zero, mul_zero, Real.cos_zero, mul_one]
    have hsinc_pos : 0 < Real.sinc (Real.pi / 2) := by
      have hpi2 : Real.pi / 2 ≠ 0 := by positivity
      rw [Real.sinc_of_ne_zero hpi2, Real.sin_pi_div_two]
      positivity
    have hL_lt :
        lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (ζ_a 1) (ζ_e 1) <
          lAngleTerm 2 (1 / 4) (1 / 4) 1 κ (fun p q ↦ R p q) θ (ζ_a 0) (ζ_e 0) := by
      rw [hL1, hL0]
      positivity
    simp only [Ω_rep, Ω_prt, α, β, γ_A, γ_B, omegaTerm_def, tauCoeff_def]
    linarith
  have hΩ11_nonneg : 0 ≤ (1 : ℝ) ^ 2 * Ω_rep 1 1 := by
    have h_ind_A_11 : IndepFun (g_tilde_A 1) (fun ω ↦ (g_tilde_B 1 ω, θ_tilde ω)) μ :=
      (h_ind_A 1 1).comp measurable_id (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h_ind_B_11 : IndepFun (g_tilde_B 1) θ_tilde μ :=
      (h_ind_B 1 1).comp measurable_id measurable_fst
    have hrefl11 := integral_norm_sq_reflectingLink_eq (K := 2) (N := 2) 2 (1 / 4) (1 / 4) 1 1 θ
      φ_a φ_e ζ_a ζ_e 1 1 (hα 1) (hβ 1) (hγA 1) (hγB 1) hR_psd hR_symm hR_diag (by norm_num)
      (hg_tilde_A 1) (hg_tilde_B 1) hθ_indep hθ_law h_ind_A_11 h_ind_B_11
    rw [← hrefl11]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hc11_nonneg : 0 ≤ c 1 1 := by
    simp only [c, σ_dir, α, β, γ_A, γ_B, γ_dir, crossCoeff_def, tauCoeff_def]
    positivity
  have hΥ11 : Υ 1 1 = 1 := by
    have hθ0 : θ 0 = 0 := rfl
    have hθ1 : θ 1 = 0 := rfl
    have hφa1 : φ_a 1 = 0 := rfl
    have hφe1 : φ_e 1 = 0 := rfl
    have hζa1 : ζ_a 1 = Real.pi / 2 := rfl
    have hζe1 : ζ_e 1 = 0 := rfl
    have hh0 : upaHorizIdx 2 0 = 0 := by rw [upaHorizIdx_def]
    have hv0 : upaVertIdx 2 0 = 0 := by rw [upaVertIdx_def]
    have hh1 : upaHorizIdx 2 1 = 1 := by rw [upaHorizIdx_def]
    have hv1 : upaVertIdx 2 1 = 0 := by rw [upaVertIdx_def]
    dsimp only [Υ]
    rw [upsilonTerm_def, Fin.sum_univ_two, hθ0, hθ1, hφa1, hφe1, hζa1, hζe1,
      Fin.val_zero, Fin.val_one]
    simp only [pathDelay_def, hh0, hv0, hh1, hv1, Nat.cast_zero, Nat.cast_one,
      Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two]
    have harg0 :
        (0 : ℝ) + 2 * Real.pi * (0 * (1 / 4) * (0 * 1 + 1 * 1) + 0 * (1 / 4) * (0 + 0)) / 1 =
          0 := by ring
    have harg1 :
        (0 : ℝ) + 2 * Real.pi * (1 * (1 / 4) * (0 * 1 + 1 * 1) + 0 * (1 / 4) * (0 + 0)) / 1 =
          Real.pi / 2 := by ring
    rw [harg0, harg1, Real.cos_zero, Real.cos_pi_div_two, add_zero]
  have hE01_nonneg :
      0 ≤ (1 : ℝ) ^ 2 * Ω_rep 0 1 + 2 * 1 * c 0 1 * Υ 0 1 + (σ_dir 0 1) ^ 2 := by
    have hE01 := integral_norm_sq_compositeChannel_eq (K := 2) (N := 2) 2 (1 / 4) (1 / 4) 1 1 θ
      φ_a φ_e ζ_a ζ_e 0 1 (hα 0) (hβ 1) (hγA 0) (hγB 1) (hγ_dir 0 1)
      hR_psd hR_symm hR_diag (by norm_num) (hg_tilde_A 0) (hg_tilde_B 1) hθ_indep hθ_law
      (hh_dir 0 1) (h_ind_A 0 1) (h_ind_B 0 1) (h_ind_θ 0 1)
    rw [← hE01]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hlt_rate :
      approxErgodicRate 2 P 1 Ω_prt c Υ σ_dir β σ_F σ_static 1 <
        analyticalRateApprox P
          (fun i j' ↦ ∫ ω, ‖compositeChannel 1 θ (θ_tilde ω)
            (reflectingChannelVec (β j') (γ_B j')
              (losVecB 2 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e j') (g_tilde_B j' ω))
            (reflectingChannelVec (α i) (γ_A i)
              (losVecA 2 2 (1 / 4) (1 / 4) 1 φ_a φ_e i) (g_tilde_A i ω))
            (h_dir i j' ω)‖ ^ 2 ∂μ)
          (fun j' ↦ ∫ ω, ∑ n : Fin 2,
            ‖reflectingChannelVec (β j') (γ_B j')
              (losVecB 2 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e j') (g_tilde_B j' ω) n *
              (((1 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde ω n : ℝ) : ℂ)))‖ ^ 2 ∂μ)
          σ_F σ_static 1 := by
    rw [heq_rate, approxErgodicRate_def, approxErgodicRate_def]
    have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    have hP0 : P 0 = 1 := rfl
    have hP1 : P 1 = 1 := rfl
    have hΩ11 : Ω_prt 1 1 = Ω_rep 1 1 := rfl
    simp only [herase, Finset.sum_singleton, hP0, hP1, hΩ11, one_mul, Nat.cast_ofNat]
    set num : ℝ := (1 : ℝ) ^ 2 * Ω_rep 1 1 + 2 * 1 * c 1 1 * Υ 1 1 + (σ_dir 1 1) ^ 2
    set den_rep : ℝ :=
      ((1 : ℝ) ^ 2 * Ω_rep 0 1 + 2 * 1 * c 0 1 * Υ 0 1 + (σ_dir 0 1) ^ 2) +
        (1 : ℝ) ^ 2 * 2 * β 1 * σ_F ^ 2 + (σ_static 1) ^ 2
    set den_prt : ℝ :=
      ((1 : ℝ) ^ 2 * Ω_prt 0 1 + 2 * 1 * c 0 1 * Υ 0 1 + (σ_dir 0 1) ^ 2) +
        (1 : ℝ) ^ 2 * 2 * β 1 * σ_F ^ 2 + (σ_static 1) ^ 2
    have hnum_pos : 0 < num := by
      have hσ11 : (σ_dir 1 1) ^ 2 = 1 := by simp only [σ_dir]; norm_num
      dsimp only [num]
      rw [hΥ11, hσ11]
      linarith
    have hden_rep_pos : 0 < den_rep := by
      have hnoise : (1 : ℝ) ^ 2 * 2 * β 1 * σ_F ^ 2 + (σ_static 1) ^ 2 = 3 := by
        simp only [β, σ_F, σ_static]; norm_num
      dsimp only [den_rep]
      linarith
    have hden_lt : den_rep < den_prt := by
      dsimp only [den_rep, den_prt]
      linarith
    have hden_prt_pos : 0 < den_prt := lt_trans hden_rep_pos hden_lt
    have hfrac_lt : num / den_prt < num / den_rep :=
      div_lt_div_of_pos_left hnum_pos hden_rep_pos hden_lt
    have harg_pos : 0 < 1 + num / den_prt := by positivity
    have harg_lt : 1 + num / den_prt < 1 + num / den_rep := by linarith
    exact Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) harg_pos harg_lt
  exact ⟨Ω, mΩ, μ, hμ, g_tilde_A, g_tilde_B, θ_tilde, h_dir,
    hg_tilde_A, hg_tilde_B, hθ_indep, hθ_law, hh_dir, h_ind_A, h_ind_B, h_ind_θ,
    heq_rate, hlt_rate, hlt_rate.ne⟩

/-! ### 2. Probabilistic Joint Intended-Domain Non-Vacuity Witness -/

private abbrev JointWitnessIdx : Type :=
  Fin 2 ⊕ Fin 2 ⊕ Unit ⊕ (Fin 2 × Fin 2) ⊕ Unit

private abbrev JointWitnessFiber : JointWitnessIdx → Type
  | Sum.inl _ => Fin 4 → ℂ
  | Sum.inr (Sum.inl _) => Fin 4 → ℂ
  | Sum.inr (Sum.inr (Sum.inl _)) => Fin 4 → ℝ
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => Fin 1 → ℂ
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => Fin 4 → ℂ

@[reducible]
private noncomputable instance instMeasurableSpaceJointWitnessFiber :
    ∀ idx : JointWitnessIdx, MeasurableSpace (JointWitnessFiber idx)
  | Sum.inl _ => inferInstance
  | Sum.inr (Sum.inl _) => inferInstance
  | Sum.inr (Sum.inr (Sum.inl _)) => inferInstance
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => inferInstance
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => inferInstance

private noncomputable abbrev jointWitnessCovR : Matrix (Fin 4) (Fin 4) ℂ :=
  (spatialCorrelationMatrix 4 2 (1 / 4) (1 / 4) 1).map Complex.ofReal

private noncomputable abbrev jointWitnessDirectCov : Matrix (Fin 1) (Fin 1) ℂ :=
  (((1 ^ 2 / (1 + 1) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))

private noncomputable abbrev jointWitnessNoiseCov : Matrix (Fin 4) (Fin 4) ℂ :=
  ((((1 / 10 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))

private noncomputable abbrev jointWitnessMeasure :
    ∀ idx : JointWitnessIdx, Measure (JointWitnessFiber idx)
  | Sum.inl _ => properComplexGaussianMeasure 0 jointWitnessCovR
  | Sum.inr (Sum.inl _) => properComplexGaussianMeasure 0 jointWitnessCovR
  | Sum.inr (Sum.inr (Sum.inl _)) => Measure.pi (fun _ : Fin 4 ↦ vonMisesAngleMeasure 0 4)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) =>
      properComplexGaussianMeasure (fun _ ↦ (directLos 1 1 : ℂ)) jointWitnessDirectCov
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) =>
      properComplexGaussianMeasure 0 jointWitnessNoiseCov

private instance instIsProbabilityMeasureJointWitnessMeasure (idx : JointWitnessIdx) :
    IsProbabilityMeasure (jointWitnessMeasure idx) := by
  rcases idx with i | j | ⟨⟩ | ⟨i, j⟩ | ⟨⟩ <;> exact inferInstance

private noncomputable abbrev jointWitnessSpaceMeasure :
    Measure (∀ idx : JointWitnessIdx, JointWitnessFiber idx) :=
  Measure.pi jointWitnessMeasure

private instance instIsProbabilityMeasureJointWitnessSpaceMeasure :
    IsProbabilityMeasure jointWitnessSpaceMeasure := by
  dsimp only [jointWitnessSpaceMeasure]
  infer_instance

private lemma jointWitness_hasLaw_gA (i : Fin 2) :
    HasLaw (fun ω : ∀ idx : JointWitnessIdx, JointWitnessFiber idx ↦ ω (Sum.inl i))
      (properComplexGaussianMeasure 0
        ((spatialCorrelationMatrix 4 2 (1 / 4) (1 / 4) 1).map Complex.ofReal))
      jointWitnessSpaceMeasure :=
  (measurePreserving_eval jointWitnessMeasure (Sum.inl i)).hasLaw

private lemma jointWitness_hasLaw_gB (j : Fin 2) :
    HasLaw (fun ω : ∀ idx : JointWitnessIdx, JointWitnessFiber idx ↦ ω (Sum.inr (Sum.inl j)))
      (properComplexGaussianMeasure 0
        ((spatialCorrelationMatrix 4 2 (1 / 4) (1 / 4) 1).map Complex.ofReal))
      jointWitnessSpaceMeasure :=
  (measurePreserving_eval jointWitnessMeasure (Sum.inr (Sum.inl j))).hasLaw

private lemma jointWitness_mp_theta :
    MeasurePreserving
      (fun ω : ∀ idx : JointWitnessIdx, JointWitnessFiber idx ↦
        ω (Sum.inr (Sum.inr (Sum.inl ()))))
      jointWitnessSpaceMeasure
      (Measure.pi (fun _ : Fin 4 ↦ vonMisesAngleMeasure 0 4)) :=
  measurePreserving_eval jointWitnessMeasure (Sum.inr (Sum.inr (Sum.inl ())))

private lemma jointWitness_hasLaw_hdir (i j : Fin 2) :
    HasLaw
      (fun (ω : ∀ idx : JointWitnessIdx, JointWitnessFiber idx) (_ : Fin 1) ↦
        ω (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))) 0)
      (properComplexGaussianMeasure (fun _ ↦ (directLos 1 1 : ℂ))
        (((1 ^ 2 / (1 + 1) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
      jointWitnessSpaceMeasure := by
  have hfun :
      (fun (ω : ∀ idx : JointWitnessIdx, JointWitnessFiber idx) (_ : Fin 1) ↦
        ω (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))) 0) =
      fun ω ↦ ω (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))) := by
    funext ω k
    fin_cases k
    rfl
  rw [hfun]
  exact (measurePreserving_eval jointWitnessMeasure
    (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))).hasLaw

private lemma jointWitness_hasLaw_nF :
    HasLaw
      (fun ω : ∀ idx : JointWitnessIdx, JointWitnessFiber idx ↦
        ω (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))
      (properComplexGaussianMeasure 0
        ((((1 / 10 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)))
      jointWitnessSpaceMeasure :=
  (measurePreserving_eval jointWitnessMeasure
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))).hasLaw

private lemma jointWitness_indep_A (i j : Fin 2) :
    IndepFun
      (fun ω : ∀ idx : JointWitnessIdx, JointWitnessFiber idx ↦ ω (Sum.inl i))
      (fun ω : ∀ idx : JointWitnessIdx, JointWitnessFiber idx ↦
        (ω (Sum.inr (Sum.inl j)),
          ω (Sum.inr (Sum.inr (Sum.inl ()))),
          ω (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))) 0))
      jointWitnessSpaceMeasure := by
  have hpi :
      iIndepFun (fun (idx : JointWitnessIdx)
          (ω : ∀ idx : JointWitnessIdx, JointWitnessFiber idx) ↦ ω idx)
        jointWitnessSpaceMeasure :=
    iIndepFun_pi (μ := jointWitnessMeasure) (fun _ ↦ measurable_id.aemeasurable)
  have hind := indepFun_finset_three hpi (fun idx ↦ measurable_pi_apply idx)
    (i := Sum.inl i) (j := Sum.inr (Sum.inl j))
    (k := Sum.inr (Sum.inr (Sum.inl ())))
    (l := Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))
    Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
  have hm_ev :
      Measurable (fun x : JointWitnessFiber (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))) ↦
        x 0) :=
    measurable_pi_apply (a := (0 : Fin 1))
  exact hind.comp measurable_id
    (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (hm_ev.comp (measurable_snd.comp measurable_snd))))

private lemma jointWitness_indep_B (i j : Fin 2) :
    IndepFun
      (fun ω : ∀ idx : JointWitnessIdx, JointWitnessFiber idx ↦ ω (Sum.inr (Sum.inl j)))
      (fun ω : ∀ idx : JointWitnessIdx, JointWitnessFiber idx ↦
        (ω (Sum.inr (Sum.inr (Sum.inl ()))),
          ω (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))) 0))
      jointWitnessSpaceMeasure := by
  have hpi :
      iIndepFun (fun (idx : JointWitnessIdx)
          (ω : ∀ idx : JointWitnessIdx, JointWitnessFiber idx) ↦ ω idx)
        jointWitnessSpaceMeasure :=
    iIndepFun_pi (μ := jointWitnessMeasure) (fun _ ↦ measurable_id.aemeasurable)
  have hjk : (Sum.inr (Sum.inl j) : JointWitnessIdx) ≠ Sum.inr (Sum.inr (Sum.inl ())) := by
    intro h
    exact Sum.inl_ne_inr (Sum.inr.inj h)
  have hjl : (Sum.inr (Sum.inl j) : JointWitnessIdx) ≠
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))) := by
    intro h
    exact Sum.inl_ne_inr (Sum.inr.inj h)
  have hind := indepFun_finset_two hpi (fun idx ↦ measurable_pi_apply idx)
    (i := Sum.inr (Sum.inl j))
    (j := Sum.inr (Sum.inr (Sum.inl ())))
    (k := Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))
    hjk hjl
  have hm_ev :
      Measurable (fun x : JointWitnessFiber (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))) ↦
        x 0) :=
    measurable_pi_apply (a := (0 : Fin 1))
  exact hind.comp measurable_id (measurable_fst.prodMk (hm_ev.comp measurable_snd))

private lemma jointWitness_indep_theta (i j : Fin 2) :
    IndepFun
      (fun ω : ∀ idx : JointWitnessIdx, JointWitnessFiber idx ↦
        ω (Sum.inr (Sum.inr (Sum.inl ()))))
      (fun ω : ∀ idx : JointWitnessIdx, JointWitnessFiber idx ↦
        ω (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))) 0)
      jointWitnessSpaceMeasure := by
  have hpi :
      iIndepFun (fun (idx : JointWitnessIdx)
          (ω : ∀ idx : JointWitnessIdx, JointWitnessFiber idx) ↦ ω idx)
        jointWitnessSpaceMeasure :=
    iIndepFun_pi (μ := jointWitnessMeasure) (fun _ ↦ measurable_id.aemeasurable)
  have hkl : (Sum.inr (Sum.inr (Sum.inl ())) : JointWitnessIdx) ≠
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))) := by
    intro h
    exact Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj h))
  have hind := hpi.indepFun
    (i := Sum.inr (Sum.inr (Sum.inl ())))
    (j := Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))
    hkl
  have hm_ev :
      Measurable (fun x : JointWitnessFiber (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))) ↦
        x 0) :=
    measurable_pi_apply (a := (0 : Fin 1))
  exact hind.comp measurable_id hm_ev

/-- Probabilistic joint intended-domain non-vacuity witness:
constructs a concrete canonical product probability space $(\Omega, \mathcal{F}, \mu)$ and
non-degenerate system parameters ($K = 2, N = 4, N_H = 2, d_H = d_V = \lambda / 4, \lambda = 1,
\kappa_{\tilde{\theta}} = 4, P_R = 1/2, \sigma_F = 1/10$) for which **all** hypotheses of both
Lemma 1 (`lemma_uniformAmpFactor_of_powerBalance`) and Theorem 1 (`thm_approxErgodicRate_eq`)
hold simultaneously, witnessing both the active-RIS uniform amplification factor identity and the
closed-form approximate ergodic rate identity directly via Bochner integration. -/
theorem theorem1_probabilistic_intended_domain_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (P α β γ_A γ_B : Fin 2 → ℝ) (γ_dir σ_dir : Fin 2 → Fin 2 → ℝ)
      (η : ℝ) (θ : Fin 4 → ℝ) (φ_a φ_e ζ_a ζ_e σ_static : Fin 2 → ℝ)
      (g_tilde_A g_tilde_B : Fin 2 → Ω → Fin 4 → ℂ)
      (θ_tilde : Ω → Fin 4 → ℝ)
      (h_dir : Fin 2 → Fin 2 → Ω → ℂ)
      (n_F : Ω → Fin 4 → ℂ),
      let R : Matrix (Fin 4) (Fin 4) ℝ := spatialCorrelationMatrix 4 2 (1 / 4) (1 / 4) 1
      0 ≤ η ∧ (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℕ) < 4 ∧
      (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) ∧ (∀ i, 0 ≤ γ_A i) ∧ (∀ j, 0 ≤ γ_B j) ∧
      (∀ i j, 0 ≤ γ_dir i j) ∧
      (0 < (∑ i : Fin 2, P i * α i) + (1 / 10 : ℝ) ^ 2) ∧
      (R.map Complex.ofReal).PosSemidef ∧
      (∀ p q : Fin 4, R p q = R q p) ∧
      (∀ p : Fin 4, R p p = 1) ∧
      (∀ i, HasLaw (g_tilde_A i) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ) ∧
      (∀ j, HasLaw (g_tilde_B j) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ) ∧
      iIndepFun (fun n ω ↦ θ_tilde ω n) μ ∧
      (∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 4) μ) ∧
      (∀ i j, HasLaw (fun ω (_ : Fin 1) ↦ h_dir i j ω)
        (properComplexGaussianMeasure (fun _ ↦ (directLos (σ_dir i j) (γ_dir i j) : ℂ))
          (((σ_dir i j ^ 2 / (1 + γ_dir i j) : ℝ) : ℂ) •
            (1 : Matrix (Fin 1) (Fin 1) ℂ))) μ) ∧
      HasLaw n_F
        (properComplexGaussianMeasure 0
          ((((1 / 10 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) μ ∧
      (∀ i j, IndepFun (g_tilde_A i) (fun ω ↦ (g_tilde_B j ω, θ_tilde ω, h_dir i j ω)) μ) ∧
      (∀ i j, IndepFun (g_tilde_B j) (fun ω ↦ (θ_tilde ω, h_dir i j ω)) μ) ∧
      (∀ i j, IndepFun θ_tilde (h_dir i j) μ) ∧
      activeRisPowerBalance μ P η θ θ_tilde
        (fun i ω ↦ reflectingChannelVec (α i) (γ_A i)
          (losVecA 4 2 (1 / 4) (1 / 4) 1 φ_a φ_e i) (g_tilde_A i ω)) n_F = 1 / 2 ∧
      η = uniformAmpFactor (1 / 2) 4 P α (1 / 10) ∧
      (∀ j : Fin 2,
        analyticalRateApprox P
          (fun i j' ↦ ∫ ω, ‖compositeChannel η θ (θ_tilde ω)
            (reflectingChannelVec (β j') (γ_B j')
              (losVecB 4 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e j') (g_tilde_B j' ω))
            (reflectingChannelVec (α i) (γ_A i)
              (losVecA 4 2 (1 / 4) (1 / 4) 1 φ_a φ_e i) (g_tilde_A i ω))
            (h_dir i j' ω)‖ ^ 2 ∂μ)
          (fun j' ↦ ∫ ω, ∑ n : Fin 4,
            ‖reflectingChannelVec (β j') (γ_B j')
              (losVecB 4 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e j') (g_tilde_B j' ω) n *
              ((η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde ω n : ℝ) : ℂ)))‖ ^ 2 ∂μ)
          (1 / 10) σ_static j =
        approxErgodicRate 4 P η
          (fun i j' ↦ omegaTerm 4 (α i) (β j') (γ_A i) (γ_B j')
            (gammaTerm 2 (1 / 4) (1 / 4) 1 (vonMisesKappa 4) θ
              (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
            (lAngleTerm 2 (1 / 4) (1 / 4) 1 (vonMisesKappa 4) (fun p q ↦ R p q) θ
              (ζ_a j') (ζ_e j'))
            (lAngleTerm 2 (1 / 4) (1 / 4) 1 (vonMisesKappa 4) (fun p q ↦ R p q) θ
              (φ_a i) (φ_e i))
            (lZeroTerm (vonMisesKappa 4) (fun p q ↦ R p q) θ))
          (fun i j' ↦ crossCoeff (vonMisesKappa 4) (σ_dir i j')
            (α i) (β j') (γ_A i) (γ_B j') (γ_dir i j'))
          (fun i j' ↦ upsilonTerm 2 (1 / 4) (1 / 4) 1 θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
          σ_dir β (1 / 10) σ_static j) := by
  let Ω := ∀ idx : JointWitnessIdx, JointWitnessFiber idx
  let mΩ : MeasurableSpace Ω := inferInstance
  let μ : Measure Ω := jointWitnessSpaceMeasure
  have hμ : IsProbabilityMeasure μ := instIsProbabilityMeasureJointWitnessSpaceMeasure
  let R : Matrix (Fin 4) (Fin 4) ℝ := spatialCorrelationMatrix 4 2 (1 / 4) (1 / 4) 1
  let P : Fin 2 → ℝ := fun _ ↦ 1
  let α : Fin 2 → ℝ := fun _ ↦ 1
  let β : Fin 2 → ℝ := fun _ ↦ 1
  let γ_A : Fin 2 → ℝ := fun _ ↦ 1
  let γ_B : Fin 2 → ℝ := fun _ ↦ 1
  let γ_dir : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let σ_dir : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let σ_static : Fin 2 → ℝ := fun _ ↦ 1 / 10
  let θ : Fin 4 → ℝ := ![0, Real.pi / 4, Real.pi / 2, 0]
  let φ_a : Fin 2 → ℝ := ![0, Real.pi / 6]
  let φ_e : Fin 2 → ℝ := fun _ ↦ 0
  let ζ_a : Fin 2 → ℝ := ![Real.pi / 3, Real.pi / 2]
  let ζ_e : Fin 2 → ℝ := fun _ ↦ 0
  let η : ℝ := uniformAmpFactor (1 / 2) 4 P α (1 / 10)
  let g_tilde_A : Fin 2 → Ω → Fin 4 → ℂ := fun i ω ↦ ω (Sum.inl i)
  let g_tilde_B : Fin 2 → Ω → Fin 4 → ℂ := fun j ω ↦ ω (Sum.inr (Sum.inl j))
  let θ_tilde : Ω → Fin 4 → ℝ := fun ω ↦ ω (Sum.inr (Sum.inr (Sum.inl ())))
  let h_dir : Fin 2 → Fin 2 → Ω → ℂ :=
    fun i j ω ↦ ω (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))) 0
  let n_F : Ω → Fin 4 → ℂ := fun ω ↦ ω (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  have hη : 0 ≤ η := by simp only [η, uniformAmpFactor_def]; positivity
  have hPR : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hN : (0 : ℕ) < 4 := by decide
  have hα : ∀ i : Fin 2, 0 ≤ α i := fun _ ↦ zero_le_one
  have hβ : ∀ j : Fin 2, 0 ≤ β j := fun _ ↦ zero_le_one
  have hγA : ∀ i : Fin 2, 0 ≤ γ_A i := fun _ ↦ zero_le_one
  have hγB : ∀ j : Fin 2, 0 ≤ γ_B j := fun _ ↦ zero_le_one
  have hγ_dir : ∀ i j : Fin 2, 0 ≤ γ_dir i j := fun _ _ ↦ zero_le_one
  have hden : 0 < (∑ i : Fin 2, P i * α i) + (1 / 10 : ℝ) ^ 2 := by
    simp only [P, α, Fin.sum_univ_two]
    norm_num
  have hR_psd : (R.map Complex.ofReal).PosSemidef :=
    posSemidef_spatialCorrelationMatrix_complex 4 2 (1 / 4) (1 / 4) (by norm_num)
  have hR_symm : ∀ p q : Fin 4, R p q = R q p := fun p q ↦ by
    simp only [R, spatialCorrelationMatrix_apply]
    exact spatialCorrelationEntry_comm 2 (1 / 4) (1 / 4) 1 p.val q.val
  have hR_diag : ∀ p : Fin 4, R p p = 1 :=
    fun p ↦ spatialCorrelationMatrix_diag 4 2 (1 / 4) (1 / 4) 1 p
  have hg_tilde_A : ∀ i : Fin 2,
      HasLaw (g_tilde_A i) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ :=
    jointWitness_hasLaw_gA
  have hg_tilde_B : ∀ j : Fin 2,
      HasLaw (g_tilde_B j) (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ :=
    jointWitness_hasLaw_gB
  have hθ_law : ∀ n : Fin 4, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 4) μ :=
    fun n ↦ ((measurePreserving_eval (fun _ : Fin 4 ↦ vonMisesAngleMeasure 0 4) n).comp
      jointWitness_mp_theta).hasLaw
  have hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ :=
    (iIndepFun_iff_hasLaw_pi_pi hθ_law).mpr jointWitness_mp_theta.hasLaw
  have hh_dir : ∀ i j : Fin 2,
      HasLaw (fun ω (_ : Fin 1) ↦ h_dir i j ω)
        (properComplexGaussianMeasure (fun _ ↦ (directLos (σ_dir i j) (γ_dir i j) : ℂ))
          (((σ_dir i j ^ 2 / (1 + γ_dir i j) : ℝ) : ℂ) •
            (1 : Matrix (Fin 1) (Fin 1) ℂ))) μ :=
    jointWitness_hasLaw_hdir
  have hn_F : HasLaw n_F
      (properComplexGaussianMeasure 0
        ((((1 / 10 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) μ :=
    jointWitness_hasLaw_nF
  have h_ind_A : ∀ i j : Fin 2,
      IndepFun (g_tilde_A i) (fun ω ↦ (g_tilde_B j ω, θ_tilde ω, h_dir i j ω)) μ :=
    jointWitness_indep_A
  have h_ind_B : ∀ i j : Fin 2,
      IndepFun (g_tilde_B j) (fun ω ↦ (θ_tilde ω, h_dir i j ω)) μ :=
    jointWitness_indep_B
  have h_ind_θ : ∀ i j : Fin 2, IndepFun θ_tilde (h_dir i j) μ :=
    jointWitness_indep_theta
  have hbal :
      activeRisPowerBalance μ P η θ θ_tilde
        (fun i ω ↦ reflectingChannelVec (α i) (γ_A i)
          (losVecA 4 2 (1 / 4) (1 / 4) 1 φ_a φ_e i) (g_tilde_A i ω)) n_F = 1 / 2 := by
    rw [activeRisPowerBalance_eq P η θ θ_tilde hα hγA hR_psd hR_diag
      (fun i ↦ norm_losVecA_apply 4 2 (1 / 4) (1 / 4) 1 φ_a φ_e i) hg_tilde_A (1 / 10) hn_F]
    exact (lemma_uniformAmpFactor_iff hη hPR hN hden).mpr rfl
  have hlemma1 : η = uniformAmpFactor (1 / 2) 4 P α (1 / 10) :=
    lemma_uniformAmpFactor_of_powerBalance θ θ_tilde hη hPR hN hα hγA hden
      hR_psd hR_diag (fun i ↦ norm_losVecA_apply 4 2 (1 / 4) (1 / 4) 1 φ_a φ_e i)
      hg_tilde_A hn_F hbal
  have hthm1 : ∀ j : Fin 2,
      analyticalRateApprox P
        (fun i j' ↦ ∫ ω, ‖compositeChannel η θ (θ_tilde ω)
          (reflectingChannelVec (β j') (γ_B j')
            (losVecB 4 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e j') (g_tilde_B j' ω))
          (reflectingChannelVec (α i) (γ_A i)
            (losVecA 4 2 (1 / 4) (1 / 4) 1 φ_a φ_e i) (g_tilde_A i ω))
          (h_dir i j' ω)‖ ^ 2 ∂μ)
        (fun j' ↦ ∫ ω, ∑ n : Fin 4,
          ‖reflectingChannelVec (β j') (γ_B j')
            (losVecB 4 2 (1 / 4) (1 / 4) 1 ζ_a ζ_e j') (g_tilde_B j' ω) n *
            ((η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde ω n : ℝ) : ℂ)))‖ ^ 2 ∂μ)
        (1 / 10) σ_static j =
      approxErgodicRate 4 P η
        (fun i j' ↦ omegaTerm 4 (α i) (β j') (γ_A i) (γ_B j')
          (gammaTerm 2 (1 / 4) (1 / 4) 1 (vonMisesKappa 4) θ
            (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
          (lAngleTerm 2 (1 / 4) (1 / 4) 1 (vonMisesKappa 4) (fun p q ↦ R p q) θ
            (ζ_a j') (ζ_e j'))
          (lAngleTerm 2 (1 / 4) (1 / 4) 1 (vonMisesKappa 4) (fun p q ↦ R p q) θ
            (φ_a i) (φ_e i))
          (lZeroTerm (vonMisesKappa 4) (fun p q ↦ R p q) θ))
        (fun i j' ↦ crossCoeff (vonMisesKappa 4) (σ_dir i j')
          (α i) (β j') (γ_A i) (γ_B j') (γ_dir i j'))
        (fun i j' ↦ upsilonTerm 2 (1 / 4) (1 / 4) 1 θ (φ_a i) (φ_e i) (ζ_a j') (ζ_e j'))
        σ_dir β (1 / 10) σ_static j :=
    fun j ↦ thm_approxErgodicRate_eq 2 (1 / 4) (1 / 4) 1 η θ φ_a φ_e ζ_a ζ_e
      P α β γ_A γ_B γ_dir σ_dir (1 / 10) σ_static hα hβ hγA hγB hγ_dir
      hR_psd hR_symm hR_diag (by norm_num) hg_tilde_A hg_tilde_B hθ_indep hθ_law
      hh_dir h_ind_A h_ind_B h_ind_θ j
  exact ⟨Ω, mΩ, μ, hμ, P, α, β, γ_A, γ_B, γ_dir, σ_dir, η, θ,
    φ_a, φ_e, ζ_a, ζ_e, σ_static, g_tilde_A, g_tilde_B, θ_tilde, h_dir, n_F,
    hη, hPR, hN, hα, hβ, hγA, hγB, hγ_dir, hden, hR_psd, hR_symm, hR_diag,
    hg_tilde_A, hg_tilde_B, hθ_indep, hθ_law, hh_dir, hn_F,
    h_ind_A, h_ind_B, h_ind_θ, hbal, hlemma1, hthm1⟩

end Papers.arxiv_2208_07840

end
