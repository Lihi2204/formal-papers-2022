module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhangjie Peng, Xue Liu, Cunhua Pan, Li Li, and Jiangzhou Wang, "Multi-Pair D2D Communications Aided
by An Active RIS over Spatially Correlated Channels with Phase Noise", arXiv:2208.07840 (v1),
https://arxiv.org/abs/2208.07840, DOI: 10.1109/LWC.2022.3193868. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2208_07840.PowerBalance
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Appendix A Second-Moment Analysis for Active RIS-Aided D2D

This module formalizes the Appendix A second-moment derivations (Eqs. (21)–(28) and (30), plus
line 292) of Peng et al., *Multi-Pair D2D Communications Aided by An Active RIS over Spatially
Correlated Channels with Phase Noise* (`arXiv:2208.07840v1`). Every expectation is proved as a
genuine Bochner integral over a probability space using the canonical laws
`TauCeti.Probability.properComplexGaussianMeasure` and `TauCeti.Probability.vonMisesAngleMeasure`.
Theorem 1, Remark 1, ideal-hardware specialization, and the `WCL.tex:166` printed index-discrepancy
counterexamples reside in `Papers.arxiv_2208_07840.TheoremOne` and
`Papers.arxiv_2208_07840.TheoremOneWitness`. All results use only standard Lean axioms.

## Source correspondence

* Appendix A, Eqs. (22)–(27): `integral_norm_sq_losLos_eq`, `integral_norm_sq_losNlos_eq`,
  `integral_norm_sq_nlosLos_eq`, `integral_norm_sq_nlosNlos_eq`.
* Appendix A, Eqs. (21) & (28):
  `integral_norm_sq_reflectingLink_eq_decomp`, `integral_norm_sq_reflectingLink_eq`.
* Appendix A, Eq. (30) and line 292:
  `integral_re_reflectingLink_mul_conj_direct_eq`, `integral_norm_sq_compositeChannel_eq`.
* Downstream results (Section III, Theorem 1, Remark 1, ideal hardware, canonical channel measure,
  and the `WCL.tex:166` printed index-discrepancy counterexamples) reside in
  `Papers.arxiv_2208_07840.TheoremOne` and `Papers.arxiv_2208_07840.TheoremOneWitness`.

## Formalization notes

In `WCL.tex:166` (Theorem 1), the printed formula for $\Omega_{i,j}$ writes
$+\gamma_{B,j} L_{\zeta_i^a, \zeta_i^e}$ with subscript $i$ instead of $j$, whereas
Appendix A Eqs. (24) and (28) (`WCL.tex:319, 337`) derive
$+\gamma_{B,j} L_{\zeta_j^a, \zeta_j^e}$. This module establishes the Appendix A second-moment
identities with the $j$-indexed term, while Theorem 1 and explicit counterexamples to the printed
formula are handled in `Papers.arxiv_2208_07840.TheoremOne` and
`Papers.arxiv_2208_07840.TheoremOneWitness`.
-/

public section

namespace Papers.arxiv_2208_07840

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators Matrix ComplexOrder

/-! ### 1. Private Bilinear-Quadratic Bochner Integration Helpers -/

private noncomputable def risDiag {N : ℕ} (η : ℝ) (θ θ_tilde : Fin N → ℝ) : Fin N → ℂ :=
  fun n ↦ (η : ℂ) * Complex.exp (Complex.I * ((θ n + θ_tilde n : ℝ) : ℂ))

private lemma risOperator_eq_diagonal_risDiag {N : ℕ} (η : ℝ) (θ θ_tilde : Fin N → ℝ) :
    risOperator η θ θ_tilde = Matrix.diagonal (risDiag η θ θ_tilde) :=
  risOperator_eq_diagonal η θ θ_tilde

private lemma measurable_risDiag {N : ℕ} (η : ℝ) (θ : Fin N → ℝ) :
    Measurable (fun t : Fin N → ℝ ↦ risDiag η θ t) :=
  (continuous_pi fun n ↦ by
    change Continuous (fun t : Fin N → ℝ ↦
      (η : ℂ) * Complex.exp (Complex.I * ((θ n + t n : ℝ) : ℂ)))
    fun_prop).measurable

private lemma measurable_reflectingChannelVec {N : ℕ} (α γ : ℝ) (g_bar : Fin N → ℂ) :
    Measurable (fun z : Fin N → ℂ ↦ reflectingChannelVec α γ g_bar z) :=
  (continuous_pi fun n ↦ by
    have hfun : (fun z : Fin N → ℂ ↦ reflectingChannelVec α γ g_bar z n) =
        fun z ↦ ((Real.sqrt (α * γ / (1 + γ)) : ℝ) : ℂ) * g_bar n +
          ((Real.sqrt (α / (1 + γ)) : ℝ) : ℂ) * z n := funext fun z ↦ reflectingChannelVec_apply ..
    rw [hfun]; fun_prop).measurable

private lemma norm_sq_dotProduct_diagonal_eq {N : ℕ} (u v d : Fin N → ℂ) :
    ‖u ⬝ᵥ (Matrix.diagonal d *ᵥ v)‖ ^ 2 =
      (∑ p : Fin N, ∑ q : Fin N,
        (v p * star (v q)) * (u p * star (u q)) * (d p * star (d q))).re := by
  set z : ℂ := u ⬝ᵥ (Matrix.diagonal d *ᵥ v)
  have hz : ‖z‖ ^ 2 = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hz]
  congr 1
  simp only [z, dotProduct, Matrix.mulVec_diagonal, star_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [star_mul]
  ring

private lemma integrable_and_integral_norm_sq_dotProduct_diagonal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} {u v d : Ω → Fin N → ℂ}
    (h_ind_v : IndepFun v (fun ω ↦ (u ω, d ω)) μ)
    (h_ind_u : IndepFun u d μ)
    (hint_v : ∀ p q, Integrable (fun ω ↦ v ω p * star (v ω q)) μ)
    (hint_u : ∀ p q, Integrable (fun ω ↦ u ω p * star (u ω q)) μ)
    (hint_d : ∀ p q, Integrable (fun ω ↦ d ω p * star (d ω q)) μ) :
    Integrable (fun ω ↦ ‖u ω ⬝ᵥ (Matrix.diagonal (d ω) *ᵥ v ω)‖ ^ 2) μ ∧
    ∫ ω, ‖u ω ⬝ᵥ (Matrix.diagonal (d ω) *ᵥ v ω)‖ ^ 2 ∂μ =
      (∑ p : Fin N, ∑ q : Fin N,
        (∫ ω, v ω p * star (v ω q) ∂μ) *
        (∫ ω, u ω p * star (u ω q) ∂μ) *
        (∫ ω, d ω p * star (d ω q) ∂μ)).re := by
  have hterm : ∀ p q : Fin N,
      Integrable (fun ω ↦
        (v ω p * star (v ω q)) * (u ω p * star (u ω q)) * (d ω p * star (d ω q))) μ ∧
      ∫ ω, (v ω p * star (v ω q)) * (u ω p * star (u ω q)) * (d ω p * star (d ω q)) ∂μ =
        (∫ ω, v ω p * star (v ω q) ∂μ) *
        (∫ ω, u ω p * star (u ω q) ∂μ) *
        (∫ ω, d ω p * star (d ω q) ∂μ) := by
    intro p q
    have hm_pair : Measurable (fun x : Fin N → ℂ ↦ x p * star (x q)) :=
      (by fun_prop : Continuous (fun x : Fin N → ℂ ↦ x p * star (x q))).measurable
    have hm_ud : Measurable (fun x : (Fin N → ℂ) × (Fin N → ℂ) ↦
        (x.1 p * star (x.1 q)) * (x.2 p * star (x.2 q))) :=
      (by fun_prop : Continuous (fun x : (Fin N → ℂ) × (Fin N → ℂ) ↦
        (x.1 p * star (x.1 q)) * (x.2 p * star (x.2 q)))).measurable
    have hind_ud : IndepFun (fun ω ↦ u ω p * star (u ω q)) (fun ω ↦ d ω p * star (d ω q)) μ :=
      h_ind_u.comp hm_pair hm_pair
    have hint_ud : Integrable (fun ω ↦ (u ω p * star (u ω q)) * (d ω p * star (d ω q))) μ :=
      hind_ud.integrable_mul (hint_u p q) (hint_d p q)
    have hint_ud_eq :
        ∫ ω, (u ω p * star (u ω q)) * (d ω p * star (d ω q)) ∂μ =
          (∫ ω, u ω p * star (u ω q) ∂μ) * (∫ ω, d ω p * star (d ω q) ∂μ) :=
      hind_ud.integral_fun_mul_eq_mul_integral
        (hint_u p q).aestronglyMeasurable (hint_d p q).aestronglyMeasurable
    have hind_vud :
        IndepFun (fun ω ↦ v ω p * star (v ω q))
          (fun ω ↦ (u ω p * star (u ω q)) * (d ω p * star (d ω q))) μ :=
      h_ind_v.comp hm_pair hm_ud
    have hint_vud :
        Integrable (fun ω ↦
          (v ω p * star (v ω q)) * ((u ω p * star (u ω q)) * (d ω p * star (d ω q)))) μ :=
      hind_vud.integrable_mul (hint_v p q) hint_ud
    have hint_vud_eq :
        ∫ ω, (v ω p * star (v ω q)) * ((u ω p * star (u ω q)) * (d ω p * star (d ω q))) ∂μ =
          (∫ ω, v ω p * star (v ω q) ∂μ) *
            ((∫ ω, u ω p * star (u ω q) ∂μ) * (∫ ω, d ω p * star (d ω q) ∂μ)) := by
      rw [hind_vud.integral_fun_mul_eq_mul_integral
        (hint_v p q).aestronglyMeasurable hint_ud.aestronglyMeasurable, hint_ud_eq]
    refine ⟨?_, ?_⟩
    · simpa only [mul_assoc] using hint_vud
    · simpa only [mul_assoc] using hint_vud_eq
  have hint_sum :
      Integrable (fun ω ↦ ∑ p : Fin N, ∑ q : Fin N,
        (v ω p * star (v ω q)) * (u ω p * star (u ω q)) * (d ω p * star (d ω q))) μ :=
    integrable_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦ (hterm p q).1
  simp_rw [norm_sq_dotProduct_diagonal_eq]
  refine ⟨Complex.reCLM.integrable_comp hint_sum, ?_⟩
  change ∫ ω, Complex.reCLM (∑ p : Fin N, ∑ q : Fin N,
      (v ω p * star (v ω q)) * (u ω p * star (u ω q)) * (d ω p * star (d ω q))) ∂μ = _
  rw [Complex.reCLM.integral_comp_comm hint_sum]
  change (∫ ω, ∑ p : Fin N, ∑ q : Fin N,
      (v ω p * star (v ω q)) * (u ω p * star (u ω q)) * (d ω p * star (d ω q)) ∂μ).re = _
  rw [integral_finsetSum Finset.univ (fun p _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦ (hterm p q).1)]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun q _ ↦ (hterm p q).1)]
  exact Finset.sum_congr rfl fun q _ ↦ (hterm p q).2

private lemma star_ofReal_complex (x : ℝ) : star (x : ℂ) = (x : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal]

private lemma star_cexp_I_ofReal (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-Complex.I * (t : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

private lemma re_exp_I_mul_ofReal (t : ℝ) :
    (Complex.exp (Complex.I * (t : ℂ))).re = Real.cos t := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_re]

private lemma risDiag_mul_star {N : ℕ} (η : ℝ) (θ θ_tilde : Fin N → ℝ) (p q : Fin N) :
    risDiag η θ θ_tilde p * star (risDiag η θ θ_tilde q) =
      (((η ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ))) *
        (Complex.exp (Complex.I * (θ_tilde p : ℂ)) *
          Complex.exp (-Complex.I * (θ_tilde q : ℂ))) := by
  simp only [risDiag, star_mul, star_ofReal_complex, star_cexp_I_ofReal]
  have h1 : Complex.exp (Complex.I * ((θ p + θ_tilde p : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ p : ℂ)) * Complex.exp (Complex.I * (θ_tilde p : ℂ)) := by
    rw [← Complex.exp_add, ← mul_add, Complex.ofReal_add]
  have h2 : Complex.exp (-Complex.I * ((θ q + θ_tilde q : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (θ q : ℂ)) * Complex.exp (-Complex.I * (θ_tilde q : ℂ)) := by
    rw [← Complex.exp_add, ← mul_add, Complex.ofReal_add]
  have h3 : Complex.exp (Complex.I * (θ p : ℂ)) * Complex.exp (-Complex.I * (θ q : ℂ)) =
      Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [h1, h2]
  calc ((η : ℂ) * (Complex.exp (Complex.I * (θ p : ℂ)) *
          Complex.exp (Complex.I * (θ_tilde p : ℂ)))) *
        ((Complex.exp (-Complex.I * (θ q : ℂ)) *
          Complex.exp (-Complex.I * (θ_tilde q : ℂ))) * (η : ℂ))
      = ((η : ℂ) ^ 2 * (Complex.exp (Complex.I * (θ p : ℂ)) *
          Complex.exp (-Complex.I * (θ q : ℂ)))) *
        (Complex.exp (Complex.I * (θ_tilde p : ℂ)) *
          Complex.exp (-Complex.I * (θ_tilde q : ℂ))) := by ring
    _ = (((η ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ))) *
        (Complex.exp (Complex.I * (θ_tilde p : ℂ)) *
          Complex.exp (-Complex.I * (θ_tilde q : ℂ))) := by
        rw [h3, Complex.ofReal_pow]

private lemma integrable_risDiag_mul_star {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (η : ℝ) (θ : Fin N → ℝ)
    {θ_tilde : Ω → Fin N → ℝ} {κ_theta : ℝ}
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    (p q : Fin N) :
    Integrable (fun ω ↦ risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q)) μ := by
  simp_rw [risDiag_mul_star]
  exact (integrable_cexp_phaseNoise_mul_conj hθ_law p q).const_mul _

private lemma integral_risDiag_mul_star {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (η : ℝ) (θ : Fin N → ℝ)
    {θ_tilde : Ω → Fin N → ℝ} {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    (p q : Fin N) :
    ∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ =
      ((η ^ 2 : ℝ) : ℂ) * (if p = q then (1 : ℂ) else ((vonMisesKappa κ_theta ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ)) := by
  simp_rw [risDiag_mul_star]
  rw [integral_const_mul, integral_cexp_phaseNoise_mul_conj hκ hθ_indep hθ_law p q]
  ring

private lemma integrable_eval_pcg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {m : Fin N → ℂ} {C : Matrix (Fin N) (Fin N) ℂ} {Z : Ω → Fin N → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) μ) (n : Fin N) :
    Integrable (fun ω ↦ Z ω n) μ := by
  have hmem : MemLp (fun z : Fin N → ℂ ↦ z n) 1 (properComplexGaussianMeasure m C) :=
    memLp_apply_properComplexGaussianMeasure m C n 1 (by simp)
  exact hZ.integrable_fun_comp (memLp_one_iff_integrable.mp hmem)

private lemma integral_eval_pcg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {m : Fin N → ℂ} {C : Matrix (Fin N) (Fin N) ℂ} {Z : Ω → Fin N → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure m C) μ) (n : Fin N) :
    ∫ ω, Z ω n ∂μ = m n := by
  have hmem_id : Integrable (id : (Fin N → ℂ) → (Fin N →
    ℂ)) (properComplexGaussianMeasure m C) := by
    rw [integrable_pi_iff]
    intro i
    exact memLp_one_iff_integrable.mp (memLp_apply_properComplexGaussianMeasure m C i 1 (by simp))
  have h1 : ∫ ω, Z ω n ∂μ = ∫ z, z n ∂properComplexGaussianMeasure m C :=
    hZ.integral_comp (continuous_apply n).aestronglyMeasurable
  rw [h1]
  have heval := (ContinuousLinearMap.proj (R := ℂ) n).integral_comp_comm hmem_id
  change ∫ z, (ContinuousLinearMap.proj (R := ℂ) n) (id z) ∂properComplexGaussianMeasure m C = _
  rw [heval]
  change (∫ z, z ∂properComplexGaussianMeasure m C) n = m n
  rw [integral_id_properComplexGaussianMeasure]

private lemma integrable_reflectingChannelVec_mul_conj {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (α γ : ℝ)
    {C : Matrix (Fin N) (Fin N) ℂ} (g_bar : Fin N → ℂ) {g_tilde : Ω → Fin N → ℂ}
    (hg_tilde : HasLaw g_tilde (properComplexGaussianMeasure 0 C) μ) (p q : Fin N) :
    Integrable (fun ω ↦
      reflectingChannelVec α γ g_bar (g_tilde ω) p *
        star (reflectingChannelVec α γ g_bar (g_tilde ω) q)) μ := by
  set c₁ : ℂ := ((Real.sqrt (α * γ / (1 + γ)) : ℝ) : ℂ)
  set c₂ : ℂ := ((Real.sqrt (α / (1 + γ)) : ℝ) : ℂ)
  have hexp :
      (fun ω ↦ reflectingChannelVec α γ g_bar (g_tilde ω) p *
        star (reflectingChannelVec α γ g_bar (g_tilde ω) q)) =
      fun ω ↦ ((c₁ * g_bar p * (c₁ * star (g_bar q))) +
        (c₁ * g_bar p * c₂) * star (g_tilde ω q)) +
        ((c₂ * c₁ * star (g_bar q)) * g_tilde ω p +
          (c₂ * c₂) * (g_tilde ω p * star (g_tilde ω q))) := by
    funext ω
    simp only [reflectingChannelVec_apply, star_add, star_mul, star_ofReal_complex]
    simp only [c₁, c₂]; ring
  rw [hexp]
  have h1 : Integrable (fun ω ↦ g_tilde ω p) μ := integrable_eval_pcg hg_tilde p
  have h2 : Integrable (fun ω ↦ star (g_tilde ω q)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_eval_pcg hg_tilde q)
  have h3 : Integrable (fun ω ↦ g_tilde ω p * star (g_tilde ω q)) μ :=
    hg_tilde.integrable_mul_conj_properComplexGaussianMeasure p q
  exact ((integrable_const _).add (h2.const_mul _)).add ((h1.const_mul _).add (h3.const_mul _))

private lemma integral_reflectingChannelVec_mul_conj {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} {α γ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR_psd : (R.map Complex.ofReal).PosSemidef)
    (g_bar : Fin N → ℂ) {g_tilde : Ω → Fin N → ℂ}
    (hg_tilde : HasLaw g_tilde (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (p q : Fin N) :
    ∫ ω, reflectingChannelVec α γ g_bar (g_tilde ω) p *
        star (reflectingChannelVec α γ g_bar (g_tilde ω) q) ∂μ =
      ((α / (1 + γ) : ℝ) : ℂ) * ((γ : ℂ) * (g_bar p * star (g_bar q)) + (R p q : ℂ)) := by
  set c₁ : ℝ := Real.sqrt (α * γ / (1 + γ))
  set c₂ : ℝ := Real.sqrt (α / (1 + γ))
  have h1γ : 0 < 1 + γ := by linarith
  have hc1_sq : c₁ ^ 2 = α * γ / (1 + γ) := Real.sq_sqrt (div_nonneg (mul_nonneg hα hγ) h1γ.le)
  have hc2_sq : c₂ ^ 2 = α / (1 + γ) := Real.sq_sqrt (div_nonneg hα h1γ.le)
  have hexp :
      (fun ω ↦ reflectingChannelVec α γ g_bar (g_tilde ω) p *
        star (reflectingChannelVec α γ g_bar (g_tilde ω) q)) =
      fun ω ↦ ((((c₁ ^ 2 : ℝ) : ℂ) * (g_bar p * star (g_bar q))) +
        (((c₁ * c₂ : ℝ) : ℂ) * g_bar p) * star (g_tilde ω q)) +
        ((((c₁ * c₂ : ℝ) : ℂ) * star (g_bar q)) * g_tilde ω p +
          ((c₂ ^ 2 : ℝ) : ℂ) * (g_tilde ω p * star (g_tilde ω q))) := by
    funext ω
    simp only [reflectingChannelVec_apply, star_add, star_mul, star_ofReal_complex,
      Complex.ofReal_pow, Complex.ofReal_mul]
    simp only [c₁, c₂]; ring
  rw [hexp]
  have h1 : Integrable (fun ω ↦ g_tilde ω p) μ := integrable_eval_pcg hg_tilde p
  have h2 : Integrable (fun ω ↦ star (g_tilde ω q)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_eval_pcg hg_tilde q)
  have h3 : Integrable (fun ω ↦ g_tilde ω p * star (g_tilde ω q)) μ :=
    hg_tilde.integrable_mul_conj_properComplexGaussianMeasure p q
  have hstar_zero : ∫ ω, star (g_tilde ω q) ∂μ = 0 := by
    change ∫ ω, Complex.conjCLE.toContinuousLinearMap (g_tilde ω q) ∂μ = 0
    rw [Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (integrable_eval_pcg hg_tilde q),
      hg_tilde.integral_single_properComplexGaussianMeasure_zero q, map_zero]
  have h12 : Integrable (fun ω ↦ (((c₁ ^ 2 : ℝ) : ℂ) * (g_bar p * star (g_bar q))) +
      (((c₁ * c₂ : ℝ) : ℂ) * g_bar p) * star (g_tilde ω q)) μ :=
    (integrable_const _).add (h2.const_mul _)
  have h34 : Integrable (fun ω ↦ (((c₁ * c₂ : ℝ) : ℂ) * star (g_bar q)) * g_tilde ω p +
      ((c₂ ^ 2 : ℝ) : ℂ) * (g_tilde ω p * star (g_tilde ω q))) μ :=
    (h1.const_mul _).add (h3.const_mul _)
  rw [integral_add (f := fun ω ↦ (((c₁ ^ 2 : ℝ) : ℂ) * (g_bar p * star (g_bar q))) +
      (((c₁ * c₂ : ℝ) : ℂ) * g_bar p) * star (g_tilde ω q)) h12 h34,
    integral_add (f := fun _ : Ω ↦ ((c₁ ^ 2 : ℝ) : ℂ) * (g_bar p * star (g_bar q)))
      (integrable_const _) (h2.const_mul _),
    integral_add (f := fun ω ↦ (((c₁ * c₂ : ℝ) : ℂ) * star (g_bar q)) * g_tilde ω p)
      (h1.const_mul _) (h3.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, hstar_zero, hg_tilde.integral_single_properComplexGaussianMeasure_zero p,
    hg_tilde.integral_mul_conj_properComplexGaussianMeasure hR_psd p q,
    mul_zero, mul_zero, add_zero, zero_add, hc1_sq, hc2_sq]
  simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.map_apply]
  have h1γ_ne : (1 + γ : ℝ) ≠ 0 := h1γ.ne'
  have h1γ_neC : ((1 + γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1γ_ne
  push_cast
  field_simp [h1γ_neC]

private lemma upaSteeringVec_mul_star_eq_exp {N : ℕ} (N_H : ℕ) (d_H d_V lam az el : ℝ)
    (p q : Fin N) :
    upaSteeringVec N N_H d_H d_V lam az el p * star (upaSteeringVec N N_H d_H d_V lam az el q) =
      Complex.exp (Complex.I * ((upaSteeringPhase N_H d_H d_V lam az el p.val -
        upaSteeringPhase N_H d_H d_V lam az el q.val : ℝ) : ℂ)) := by
  rw [upaSteeringVec_apply, upaSteeringVec_apply, Complex.star_def, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma upaSteeringPhase_sub_eq (N_H : ℕ) (d_H d_V lam x y : ℝ) (p q : ℕ) :
    upaSteeringPhase N_H d_H d_V lam x y p - upaSteeringPhase N_H d_H d_V lam x y q =
      (2 * Real.pi / lam) *
        (singleHorizDiff N_H d_H x y p q + singleVertDiff N_H d_V y p q) := by
  rw [upaSteeringPhase_def, upaSteeringPhase_def, singleHorizDiff_def, singleVertDiff_def]
  ring

/-! ### 2. Appendix A Second-Moment Component Theorems (Genuine Bochner Integrals) -/

/-- Appendix A, Eqs. (22)–(23): genuine Bochner-integral evaluation
of the LoS-LoS second moment
$\mathbb{E}[|\bar{\mathbf{g}}_{B,j}^T \bm{\Lambda\Theta\Phi}\bar{\mathbf{g}}_{A,i}|^2] =
\eta^2 (N + \Gamma_{i,j})$. -/
theorem integral_norm_sq_losLos_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (N_H : ℕ) (d_H d_V lam η : ℝ) (θ : Fin N → ℝ)
    (φ_a φ_e ζ_a ζ_e : Fin K → ℝ) (i j : Fin K)
    {θ_tilde : Ω → Fin N → ℝ} {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ) :
    ∫ ω, ‖losVecB N N_H d_H d_V lam ζ_a ζ_e j ⬝ᵥ
        (risOperator η θ (θ_tilde ω) *ᵥ losVecA N N_H d_H d_V lam φ_a φ_e i)‖ ^ 2 ∂μ =
      η ^ 2 * ((N : ℝ) +
        gammaTerm N_H d_H d_V lam (vonMisesKappa κ_theta) θ (φ_a i) (φ_e i) (ζ_a j) (ζ_e j)) := by
  simp_rw [risOperator_eq_diagonal_risDiag]
  have hmain := (integrable_and_integral_norm_sq_dotProduct_diagonal
    (u := fun _ ↦ losVecB N N_H d_H d_V lam ζ_a ζ_e j)
    (v := fun _ ↦ losVecA N N_H d_H d_V lam φ_a φ_e i)
    (d := fun ω ↦ risDiag η θ (θ_tilde ω))
    (indepFun_const_left _ _) (indepFun_const_left _ _)
    (fun _ _ ↦ integrable_const _) (fun _ _ ↦ integrable_const _)
    (integrable_risDiag_mul_star η θ hθ_law)).2
  rw [hmain]
  set ψ : Fin N → ℝ := fun n ↦
    θ n + (2 * Real.pi / lam) * pathDelay N_H d_H d_V (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) n.val
  have hterm : ∀ p q : Fin N,
      (∫ _ : Ω, losVecA N N_H d_H d_V lam φ_a φ_e i p *
          star (losVecA N N_H d_H d_V lam φ_a φ_e i q) ∂μ) *
        (∫ _ : Ω, losVecB N N_H d_H d_V lam ζ_a ζ_e j p *
          star (losVecB N N_H d_H d_V lam ζ_a ζ_e j q) ∂μ) *
        (∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ) =
      ((η ^ 2 : ℝ) : ℂ) *
        (((1 : ℝ) : ℂ) *
          (if p = q then (1 : ℂ) else ((vonMisesKappa κ_theta ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((ψ p - ψ q : ℝ) : ℂ))) := by
    intro p q
    rw [integral_const, integral_const, probReal_univ, one_smul, one_smul,
      integral_risDiag_mul_star η θ hκ hθ_indep hθ_law p q, losVecA_def, losVecB_def,
      upaSteeringVec_mul_star_eq_exp, upaSteeringVec_mul_star_eq_exp]
    have hexp_comb :
        Complex.exp (Complex.I * ((upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) p.val -
          upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) q.val : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) p.val -
          upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) q.val : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((ψ p - ψ q : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hph :
          (upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) p.val -
            upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) q.val) +
          (upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) p.val -
            upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) q.val) +
          (θ p - θ q) = ψ p - ψ q := by
        simp only [ψ]
        have hp := upaSteeringPhase_add_eq_pathDelay N_H d_H d_V lam
          (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) p.val
        have hq := upaSteeringPhase_add_eq_pathDelay N_H d_H d_V lam
          (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) q.val
        linarith
      rw [← hph]; push_cast; ring
    rw [← hexp_comb]; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, Complex.re_ofReal_mul]
  rw [re_sum_hermitian_masked_phase_eq (w := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    ψ (vonMisesKappa κ_theta), gammaTerm_def]
  congr 1; congr 1; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [one_mul]
  congr 1
  simp only [ψ]
  have hdiff :
      θ p + 2 * Real.pi / lam * pathDelay N_H d_H d_V (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) p.val -
        (θ q + 2 * Real.pi / lam * pathDelay N_H d_H d_V (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) q.val) =
      θ p - θ q + 2 * Real.pi / lam *
        (pathDelay N_H d_H d_V (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) p.val -
          pathDelay N_H d_H d_V (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) q.val) := by ring
  rw [hdiff, pathDelay_sub_pathDelay]

/-- Appendix A, Eqs. (24)–(25): genuine Bochner-integral evaluation
of the LoS-NLoS second moment
$\mathbb{E}[|\bar{\mathbf{g}}_{B,j}^T \bm{\Lambda\Theta\Phi}\tilde{\mathbf{g}}_{A,i}|^2] =
\eta^2 (N + L_{\zeta_j^a, \zeta_j^e})$. -/
theorem integral_norm_sq_losNlos_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (N_H : ℕ) (d_H d_V lam η : ℝ) (θ : Fin N → ℝ)
    (ζ_a ζ_e : Fin K → ℝ) (j : Fin K)
    {R : Matrix (Fin N) (Fin N) ℝ}
    (hR_psd : (R.map Complex.ofReal).PosSemidef)
    (hR_symm : ∀ p q, R p q = R q p) (hR_diag : ∀ p, R p p = 1)
    {g_tilde_A : Ω → Fin N → ℂ} {θ_tilde : Ω → Fin N → ℝ} {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hg_tilde_A : HasLaw g_tilde_A (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    (h_ind_A_θ : IndepFun g_tilde_A θ_tilde μ) :
    ∫ ω, ‖losVecB N N_H d_H d_V lam ζ_a ζ_e j ⬝ᵥ
        (risOperator η θ (θ_tilde ω) *ᵥ g_tilde_A ω)‖ ^ 2 ∂μ =
      η ^ 2 * ((N : ℝ) +
        lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ
          (ζ_a j) (ζ_e j)) := by
  simp_rw [risOperator_eq_diagonal_risDiag]
  have hind_v : IndepFun g_tilde_A
      (fun ω ↦ (losVecB N N_H d_H d_V lam ζ_a ζ_e j, risDiag η θ (θ_tilde ω))) μ :=
    h_ind_A_θ.comp measurable_id (measurable_const.prodMk (measurable_risDiag η θ))
  have hmain := (integrable_and_integral_norm_sq_dotProduct_diagonal
    (u := fun _ ↦ losVecB N N_H d_H d_V lam ζ_a ζ_e j)
    (v := g_tilde_A) (d := fun ω ↦ risDiag η θ (θ_tilde ω))
    hind_v (indepFun_const_left _ _)
    (hg_tilde_A.integrable_mul_conj_properComplexGaussianMeasure)
    (fun _ _ ↦ integrable_const _)
    (integrable_risDiag_mul_star η θ hθ_law)).2
  rw [hmain]
  set ψ : Fin N → ℝ := fun n ↦ θ n + upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) n.val
  have hterm : ∀ p q : Fin N,
      (∫ ω, g_tilde_A ω p * star (g_tilde_A ω q) ∂μ) *
        (∫ _ : Ω, losVecB N N_H d_H d_V lam ζ_a ζ_e j p *
          star (losVecB N N_H d_H d_V lam ζ_a ζ_e j q) ∂μ) *
        (∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ) =
      ((η ^ 2 : ℝ) : ℂ) *
        ((R p q : ℂ) *
          (if p = q then (1 : ℂ) else ((vonMisesKappa κ_theta ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((ψ p - ψ q : ℝ) : ℂ))) := by
    intro p q
    rw [hg_tilde_A.integral_mul_conj_properComplexGaussianMeasure hR_psd p q,
      integral_const, probReal_univ, one_smul,
      integral_risDiag_mul_star η θ hκ hθ_indep hθ_law p q, losVecB_def,
      upaSteeringVec_mul_star_eq_exp]
    simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.map_apply]
    have hexp_comb :
        Complex.exp (Complex.I * ((upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) p.val -
          upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) q.val : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((ψ p - ψ q : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; simp only [ψ]; push_cast; ring
    rw [← hexp_comb]; ring
  simp_rw [hterm, ← Finset.mul_sum, Complex.re_ofReal_mul]
  rw [re_sum_hermitian_masked_phase_eq (w := fun p q ↦ R p q) hR_symm hR_diag
    ψ (vonMisesKappa κ_theta), lAngleTerm_def]
  congr 1; congr 1; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  congr 2
  simp only [ψ]
  have hdiff :
      θ p + upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) p.val -
        (θ q + upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) q.val) =
      θ p - θ q +
        (upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) p.val -
          upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) q.val) := by ring
  rw [hdiff, upaSteeringPhase_sub_eq]

/-- Appendix A, Eq. (26): genuine Bochner-integral evaluation of the NLoS-LoS
second moment
$\mathbb{E}[|\tilde{\mathbf{g}}_{B,j}^T \bm{\Lambda\Theta\Phi}\bar{\mathbf{g}}_{A,i}|^2] =
\eta^2 (N + L_{\phi_i^a, \phi_i^e})$. -/
theorem integral_norm_sq_nlosLos_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (N_H : ℕ) (d_H d_V lam η : ℝ) (θ : Fin N → ℝ)
    (φ_a φ_e : Fin K → ℝ) (i : Fin K)
    {R : Matrix (Fin N) (Fin N) ℝ}
    (hR_psd : (R.map Complex.ofReal).PosSemidef)
    (hR_symm : ∀ p q, R p q = R q p) (hR_diag : ∀ p, R p p = 1)
    {g_tilde_B : Ω → Fin N → ℂ} {θ_tilde : Ω → Fin N → ℝ} {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hg_tilde_B : HasLaw g_tilde_B (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    (h_ind_B_θ : IndepFun g_tilde_B θ_tilde μ) :
    ∫ ω, ‖g_tilde_B ω ⬝ᵥ
        (risOperator η θ (θ_tilde ω) *ᵥ losVecA N N_H d_H d_V lam φ_a φ_e i)‖ ^ 2 ∂μ =
      η ^ 2 * ((N : ℝ) +
        lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ
          (φ_a i) (φ_e i)) := by
  simp_rw [risOperator_eq_diagonal_risDiag]
  have hind_u : IndepFun g_tilde_B (fun ω ↦ risDiag η θ (θ_tilde ω)) μ :=
    h_ind_B_θ.comp measurable_id (measurable_risDiag η θ)
  have hmain := (integrable_and_integral_norm_sq_dotProduct_diagonal
    (u := g_tilde_B) (v := fun _ ↦ losVecA N N_H d_H d_V lam φ_a φ_e i)
    (d := fun ω ↦ risDiag η θ (θ_tilde ω))
    (indepFun_const_left _ _) hind_u
    (fun _ _ ↦ integrable_const _)
    (hg_tilde_B.integrable_mul_conj_properComplexGaussianMeasure)
    (integrable_risDiag_mul_star η θ hθ_law)).2
  rw [hmain]
  set ψ : Fin N → ℝ := fun n ↦ θ n + upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) n.val
  have hterm : ∀ p q : Fin N,
      (∫ _ : Ω, losVecA N N_H d_H d_V lam φ_a φ_e i p *
          star (losVecA N N_H d_H d_V lam φ_a φ_e i q) ∂μ) *
        (∫ ω, g_tilde_B ω p * star (g_tilde_B ω q) ∂μ) *
        (∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ) =
      ((η ^ 2 : ℝ) : ℂ) *
        ((R p q : ℂ) *
          (if p = q then (1 : ℂ) else ((vonMisesKappa κ_theta ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((ψ p - ψ q : ℝ) : ℂ))) := by
    intro p q
    rw [integral_const, probReal_univ, one_smul,
      hg_tilde_B.integral_mul_conj_properComplexGaussianMeasure hR_psd p q,
      integral_risDiag_mul_star η θ hκ hθ_indep hθ_law p q, losVecA_def,
      upaSteeringVec_mul_star_eq_exp]
    simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.map_apply]
    have hexp_comb :
        Complex.exp (Complex.I * ((upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) p.val -
          upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) q.val : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((ψ p - ψ q : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; simp only [ψ]; push_cast; ring
    rw [← hexp_comb]; ring
  simp_rw [hterm, ← Finset.mul_sum, Complex.re_ofReal_mul]
  rw [re_sum_hermitian_masked_phase_eq (w := fun p q ↦ R p q) hR_symm hR_diag
    ψ (vonMisesKappa κ_theta), lAngleTerm_def]
  congr 1; congr 1; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  congr 2
  simp only [ψ]
  have hdiff :
      θ p + upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) p.val -
        (θ q + upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) q.val) =
      θ p - θ q +
        (upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) p.val -
          upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) q.val) := by ring
  rw [hdiff, upaSteeringPhase_sub_eq]

/-- Appendix A, Eq. (27): genuine Bochner-integral evaluation of the NLoS-NLoS
second moment
$\mathbb{E}[|\tilde{\mathbf{g}}_{B,j}^T \bm{\Lambda\Theta\Phi}\tilde{\mathbf{g}}_{A,i}|^2] =
\eta^2 (N + L_0)$. -/
theorem integral_norm_sq_nlosNlos_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    (η : ℝ) (θ : Fin N → ℝ)
    {R : Matrix (Fin N) (Fin N) ℝ}
    (hR_psd : (R.map Complex.ofReal).PosSemidef)
    (hR_symm : ∀ p q, R p q = R q p) (hR_diag : ∀ p, R p p = 1)
    {g_tilde_A g_tilde_B : Ω → Fin N → ℂ} {θ_tilde : Ω → Fin N → ℝ}
    {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hg_tilde_A : HasLaw g_tilde_A (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hg_tilde_B : HasLaw g_tilde_B (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    (h_ind_A_Bθ : IndepFun g_tilde_A (fun ω ↦ (g_tilde_B ω, θ_tilde ω)) μ)
    (h_ind_B_θ : IndepFun g_tilde_B θ_tilde μ) :
    ∫ ω, ‖g_tilde_B ω ⬝ᵥ (risOperator η θ (θ_tilde ω) *ᵥ g_tilde_A ω)‖ ^ 2 ∂μ =
      η ^ 2 * ((N : ℝ) + lZeroTerm (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ) := by
  simp_rw [risOperator_eq_diagonal_risDiag]
  have hind_v : IndepFun g_tilde_A (fun ω ↦ (g_tilde_B ω, risDiag η θ (θ_tilde ω))) μ :=
    h_ind_A_Bθ.comp measurable_id (measurable_id.prodMap (measurable_risDiag η θ))
  have hind_u : IndepFun g_tilde_B (fun ω ↦ risDiag η θ (θ_tilde ω)) μ :=
    h_ind_B_θ.comp measurable_id (measurable_risDiag η θ)
  have hmain := (integrable_and_integral_norm_sq_dotProduct_diagonal
    (u := g_tilde_B) (v := g_tilde_A) (d := fun ω ↦ risDiag η θ (θ_tilde ω))
    hind_v hind_u
    (hg_tilde_A.integrable_mul_conj_properComplexGaussianMeasure)
    (hg_tilde_B.integrable_mul_conj_properComplexGaussianMeasure)
    (integrable_risDiag_mul_star η θ hθ_law)).2
  rw [hmain]
  have hterm : ∀ p q : Fin N,
      (∫ ω, g_tilde_A ω p * star (g_tilde_A ω q) ∂μ) *
        (∫ ω, g_tilde_B ω p * star (g_tilde_B ω q) ∂μ) *
        (∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ) =
      ((η ^ 2 : ℝ) : ℂ) *
        (((R p q ^ 2 : ℝ) : ℂ) *
          (if p = q then (1 : ℂ) else ((vonMisesKappa κ_theta ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((θ p - θ q : ℝ) : ℂ))) := by
    intro p q
    rw [hg_tilde_A.integral_mul_conj_properComplexGaussianMeasure hR_psd p q,
      hg_tilde_B.integral_mul_conj_properComplexGaussianMeasure hR_psd p q,
      integral_risDiag_mul_star η θ hκ hθ_indep hθ_law p q]
    simp only [Pi.zero_apply, zero_mul, zero_add, Matrix.map_apply, Complex.ofReal_pow]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Complex.re_ofReal_mul]
  rw [re_sum_hermitian_masked_phase_eq (w := fun p q ↦ (R p q) ^ 2)
    (fun p q ↦ by rw [hR_symm p q]) (fun p ↦ by simp [hR_diag p]) θ (vonMisesKappa κ_theta),
    lZeroTerm_def]

/-- Appendix A, Eq. (21): genuine Bochner-integral 4-term decomposition of the
cascaded reflecting channel second moment into its LoS-LoS, LoS-NLoS, NLoS-LoS, and NLoS-NLoS
components. -/
theorem integral_norm_sq_reflectingLink_eq_decomp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (N_H : ℕ) (d_H d_V lam η : ℝ) (θ : Fin N → ℝ)
    (φ_a φ_e ζ_a ζ_e : Fin K → ℝ) (i j : Fin K)
    {α_i β_j γ_Ai γ_Bj : ℝ} (hα : 0 ≤ α_i) (hβ : 0 ≤ β_j) (hγA : 0 ≤ γ_Ai) (hγB : 0 ≤ γ_Bj)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR_psd : (R.map Complex.ofReal).PosSemidef)
    {g_tilde_A g_tilde_B : Ω → Fin N → ℂ} {θ_tilde : Ω → Fin N → ℝ} {κ_theta : ℝ}
    (hg_tilde_A : HasLaw g_tilde_A (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hg_tilde_B : HasLaw g_tilde_B (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    (h_ind_A_Bθ : IndepFun g_tilde_A (fun ω ↦ (g_tilde_B ω, θ_tilde ω)) μ)
    (h_ind_B_θ : IndepFun g_tilde_B θ_tilde μ) :
    ∫ ω, ‖reflectingChannelVec β_j γ_Bj (losVecB N N_H d_H d_V lam ζ_a ζ_e j) (g_tilde_B ω) ⬝ᵥ
        (risOperator η θ (θ_tilde ω) *ᵥ
          reflectingChannelVec α_i γ_Ai (losVecA N N_H d_H d_V lam φ_a φ_e i)
            (g_tilde_A ω))‖ ^ 2 ∂μ =
      tauCoeff α_i β_j γ_Ai γ_Bj *
        (γ_Ai * γ_Bj *
          ∫ ω, ‖losVecB N N_H d_H d_V lam ζ_a ζ_e j ⬝ᵥ
            (risOperator η θ (θ_tilde ω) *ᵥ losVecA N N_H d_H d_V lam φ_a φ_e i)‖ ^ 2 ∂μ +
        γ_Bj *
          ∫ ω, ‖losVecB N N_H d_H d_V lam ζ_a ζ_e j ⬝ᵥ
            (risOperator η θ (θ_tilde ω) *ᵥ g_tilde_A ω)‖ ^ 2 ∂μ +
        γ_Ai *
          ∫ ω, ‖g_tilde_B ω ⬝ᵥ
            (risOperator η θ (θ_tilde ω) *ᵥ losVecA N N_H d_H d_V lam φ_a φ_e i)‖ ^ 2 ∂μ +
        ∫ ω, ‖g_tilde_B ω ⬝ᵥ (risOperator η θ (θ_tilde ω) *ᵥ g_tilde_A ω)‖ ^ 2 ∂μ) := by
  set g_bar_A := losVecA N N_H d_H d_V lam φ_a φ_e i
  set g_bar_B := losVecB N N_H d_H d_V lam ζ_a ζ_e j
  simp_rw [risOperator_eq_diagonal_risDiag]
  have hind_full_v : IndepFun (fun ω ↦ reflectingChannelVec α_i γ_Ai g_bar_A (g_tilde_A ω))
      (fun ω ↦ (reflectingChannelVec β_j γ_Bj g_bar_B (g_tilde_B ω),
        risDiag η θ (θ_tilde ω))) μ :=
    h_ind_A_Bθ.comp (measurable_reflectingChannelVec α_i γ_Ai g_bar_A)
      ((measurable_reflectingChannelVec β_j γ_Bj g_bar_B).prodMap (measurable_risDiag η θ))
  have hind_full_u : IndepFun (fun ω ↦ reflectingChannelVec β_j γ_Bj g_bar_B (g_tilde_B ω))
      (fun ω ↦ risDiag η θ (θ_tilde ω)) μ :=
    h_ind_B_θ.comp (measurable_reflectingChannelVec β_j γ_Bj g_bar_B) (measurable_risDiag η θ)
  have hfull := (integrable_and_integral_norm_sq_dotProduct_diagonal
    hind_full_v hind_full_u
    (integrable_reflectingChannelVec_mul_conj α_i γ_Ai g_bar_A hg_tilde_A)
    (integrable_reflectingChannelVec_mul_conj β_j γ_Bj g_bar_B hg_tilde_B)
    (integrable_risDiag_mul_star η θ hθ_law)).2
  have h1 := (integrable_and_integral_norm_sq_dotProduct_diagonal
    (u := fun _ ↦ g_bar_B) (v := fun _ ↦ g_bar_A) (d := fun ω ↦ risDiag η θ (θ_tilde ω))
    (indepFun_const_left _ _) (indepFun_const_left _ _)
    (fun _ _ ↦ integrable_const _) (fun _ _ ↦ integrable_const _)
    (integrable_risDiag_mul_star η θ hθ_law)).2
  have h_ind_A_θ : IndepFun g_tilde_A θ_tilde μ := h_ind_A_Bθ.comp measurable_id measurable_snd
  have h2 := (integrable_and_integral_norm_sq_dotProduct_diagonal
    (u := fun _ ↦ g_bar_B) (v := g_tilde_A) (d := fun ω ↦ risDiag η θ (θ_tilde ω))
    (h_ind_A_θ.comp measurable_id (measurable_const.prodMk (measurable_risDiag η θ)))
    (indepFun_const_left _ _)
    (hg_tilde_A.integrable_mul_conj_properComplexGaussianMeasure)
    (fun _ _ ↦ integrable_const _)
    (integrable_risDiag_mul_star η θ hθ_law)).2
  have h3 := (integrable_and_integral_norm_sq_dotProduct_diagonal
    (u := g_tilde_B) (v := fun _ ↦ g_bar_A) (d := fun ω ↦ risDiag η θ (θ_tilde ω))
    (indepFun_const_left _ _) (h_ind_B_θ.comp measurable_id (measurable_risDiag η θ))
    (fun _ _ ↦ integrable_const _)
    (hg_tilde_B.integrable_mul_conj_properComplexGaussianMeasure)
    (integrable_risDiag_mul_star η θ hθ_law)).2
  have h4 := (integrable_and_integral_norm_sq_dotProduct_diagonal
    (u := g_tilde_B) (v := g_tilde_A) (d := fun ω ↦ risDiag η θ (θ_tilde ω))
    (h_ind_A_Bθ.comp measurable_id (measurable_id.prodMap (measurable_risDiag η θ)))
    (h_ind_B_θ.comp measurable_id (measurable_risDiag η θ))
    (hg_tilde_A.integrable_mul_conj_properComplexGaussianMeasure)
    (hg_tilde_B.integrable_mul_conj_properComplexGaussianMeasure)
    (integrable_risDiag_mul_star η θ hθ_law)).2
  rw [hfull, h1, h2, h3, h4]
  set S₁ : ℂ := ∑ p : Fin N, ∑ q : Fin N,
    (g_bar_A p * star (g_bar_A q)) * (g_bar_B p * star (g_bar_B q)) *
      ∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ
  set S₂ : ℂ := ∑ p : Fin N, ∑ q : Fin N,
    (R p q : ℂ) * (g_bar_B p * star (g_bar_B q)) *
      ∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ
  set S₃ : ℂ := ∑ p : Fin N, ∑ q : Fin N,
    (g_bar_A p * star (g_bar_A q)) * (R p q : ℂ) *
      ∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ
  set S₄ : ℂ := ∑ p : Fin N, ∑ q : Fin N,
    (R p q : ℂ) * (R p q : ℂ) *
      ∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ
  have hS1 : (∑ p : Fin N, ∑ q : Fin N,
      (∫ _ : Ω, g_bar_A p * star (g_bar_A q) ∂μ) *
      (∫ _ : Ω, g_bar_B p * star (g_bar_B q) ∂μ) *
      ∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ) = S₁ := by
    simp [S₁]
  have hS2 : (∑ p : Fin N, ∑ q : Fin N,
      (∫ ω, g_tilde_A ω p * star (g_tilde_A ω q) ∂μ) *
      (∫ _ : Ω, g_bar_B p * star (g_bar_B q) ∂μ) *
      ∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ) = S₂ := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hg_tilde_A.integral_mul_conj_properComplexGaussianMeasure hR_psd p q,
      integral_const, probReal_univ, one_smul]
    simp
  have hS3 : (∑ p : Fin N, ∑ q : Fin N,
      (∫ _ : Ω, g_bar_A p * star (g_bar_A q) ∂μ) *
      (∫ ω, g_tilde_B ω p * star (g_tilde_B ω q) ∂μ) *
      ∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ) = S₃ := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hg_tilde_B.integral_mul_conj_properComplexGaussianMeasure hR_psd p q,
      integral_const, probReal_univ, one_smul]
    simp
  have hS4 : (∑ p : Fin N, ∑ q : Fin N,
      (∫ ω, g_tilde_A ω p * star (g_tilde_A ω q) ∂μ) *
      (∫ ω, g_tilde_B ω p * star (g_tilde_B ω q) ∂μ) *
      ∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ) = S₄ := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hg_tilde_A.integral_mul_conj_properComplexGaussianMeasure hR_psd p q,
      hg_tilde_B.integral_mul_conj_properComplexGaussianMeasure hR_psd p q]
    simp
  rw [hS1, hS2, hS3, hS4]
  have hsum_eq :
      (∑ p : Fin N, ∑ q : Fin N,
        (∫ ω, reflectingChannelVec α_i γ_Ai g_bar_A (g_tilde_A ω) p *
            star (reflectingChannelVec α_i γ_Ai g_bar_A (g_tilde_A ω) q) ∂μ) *
        (∫ ω, reflectingChannelVec β_j γ_Bj g_bar_B (g_tilde_B ω) p *
            star (reflectingChannelVec β_j γ_Bj g_bar_B (g_tilde_B ω) q) ∂μ) *
        (∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ)) =
      ((tauCoeff α_i β_j γ_Ai γ_Bj : ℝ) : ℂ) *
        (((γ_Ai * γ_Bj : ℝ) : ℂ) * S₁ + (γ_Bj : ℂ) * S₂ + (γ_Ai : ℂ) * S₃ + S₄) := by
    have hcoeff :
        ((α_i / (1 + γ_Ai) : ℝ) : ℂ) * ((β_j / (1 + γ_Bj) : ℝ) : ℂ) =
          (tauCoeff α_i β_j γ_Ai γ_Bj : ℂ) := by
      have h1 : 1 + γ_Ai ≠ 0 := by linarith
      have h2 : 1 + γ_Bj ≠ 0 := by linarith
      rw [← Complex.ofReal_mul, tauCoeff_def]
      congr 1; field_simp
    have hexpand : ∀ p q : Fin N,
        (∫ ω, reflectingChannelVec α_i γ_Ai g_bar_A (g_tilde_A ω) p *
            star (reflectingChannelVec α_i γ_Ai g_bar_A (g_tilde_A ω) q) ∂μ) *
        (∫ ω, reflectingChannelVec β_j γ_Bj g_bar_B (g_tilde_B ω) p *
            star (reflectingChannelVec β_j γ_Bj g_bar_B (g_tilde_B ω) q) ∂μ) *
        (∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ) =
        (tauCoeff α_i β_j γ_Ai γ_Bj : ℂ) *
          (((γ_Ai * γ_Bj : ℝ) : ℂ) *
              ((g_bar_A p * star (g_bar_A q)) * (g_bar_B p * star (g_bar_B q)) *
                ∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ) +
            (γ_Bj : ℂ) *
              ((R p q : ℂ) * (g_bar_B p * star (g_bar_B q)) *
                ∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ) +
            (γ_Ai : ℂ) *
              ((g_bar_A p * star (g_bar_A q)) * (R p q : ℂ) *
                ∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ) +
            ((R p q : ℂ) * (R p q : ℂ) *
              ∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ)) := by
      intro p q
      rw [integral_reflectingChannelVec_mul_conj hα hγA hR_psd g_bar_A hg_tilde_A p q,
        integral_reflectingChannelVec_mul_conj hβ hγB hR_psd g_bar_B hg_tilde_B p q]
      calc (((α_i / (1 + γ_Ai) : ℝ) : ℂ) *
            ((γ_Ai : ℂ) * (g_bar_A p * star (g_bar_A q)) + (R p q : ℂ))) *
          (((β_j / (1 + γ_Bj) : ℝ) : ℂ) *
            ((γ_Bj : ℂ) * (g_bar_B p * star (g_bar_B q)) + (R p q : ℂ))) *
          (∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ)
        = (((α_i / (1 + γ_Ai) : ℝ) : ℂ) * ((β_j / (1 + γ_Bj) : ℝ) : ℂ)) *
          (((γ_Ai : ℂ) * (g_bar_A p * star (g_bar_A q)) + (R p q : ℂ)) *
            ((γ_Bj : ℂ) * (g_bar_B p * star (g_bar_B q)) + (R p q : ℂ)) *
            (∫ ω, risDiag η θ (θ_tilde ω) p * star (risDiag η θ (θ_tilde ω) q) ∂μ)) := by ring
        _ = _ := by rw [hcoeff]; push_cast; ring
    simp_rw [hexpand, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [hsum_eq, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.re_ofReal_mul]

/-- Appendix A, Eq. (28): genuine Bochner-integral evaluation of the
cascaded reflecting channel second moment
$\mathbb{E}[|\mathbf{g}_{B,j}^T \bm{\Lambda\Theta\Phi}\mathbf{g}_{A,i}|^2] =
\eta^2 \Omega_{i,j}$. -/
theorem integral_norm_sq_reflectingLink_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (N_H : ℕ) (d_H d_V lam η : ℝ) (θ : Fin N → ℝ)
    (φ_a φ_e ζ_a ζ_e : Fin K → ℝ) (i j : Fin K)
    {α_i β_j γ_Ai γ_Bj : ℝ} (hα : 0 ≤ α_i) (hβ : 0 ≤ β_j) (hγA : 0 ≤ γ_Ai) (hγB : 0 ≤ γ_Bj)
    {R : Matrix (Fin N) (Fin N) ℝ}
    (hR_psd : (R.map Complex.ofReal).PosSemidef)
    (hR_symm : ∀ p q, R p q = R q p) (hR_diag : ∀ p, R p p = 1)
    {g_tilde_A g_tilde_B : Ω → Fin N → ℂ} {θ_tilde : Ω → Fin N → ℝ}
    {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hg_tilde_A : HasLaw g_tilde_A (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hg_tilde_B : HasLaw g_tilde_B (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    (h_ind_A_Bθ : IndepFun g_tilde_A (fun ω ↦ (g_tilde_B ω, θ_tilde ω)) μ)
    (h_ind_B_θ : IndepFun g_tilde_B θ_tilde μ) :
    ∫ ω, ‖reflectingChannelVec β_j γ_Bj (losVecB N N_H d_H d_V lam ζ_a ζ_e j) (g_tilde_B ω) ⬝ᵥ
        (risOperator η θ (θ_tilde ω) *ᵥ
          reflectingChannelVec α_i γ_Ai
            (losVecA N N_H d_H d_V lam φ_a φ_e i) (g_tilde_A ω))‖ ^ 2 ∂μ =
      η ^ 2 * omegaTerm N α_i β_j γ_Ai γ_Bj
        (gammaTerm N_H d_H d_V lam (vonMisesKappa κ_theta) θ (φ_a i) (φ_e i) (ζ_a j) (ζ_e j))
        (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ (ζ_a j) (ζ_e j))
        (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ (φ_a i) (φ_e i))
        (lZeroTerm (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ) := by
  have h_ind_A_θ : IndepFun g_tilde_A θ_tilde μ := h_ind_A_Bθ.comp measurable_id measurable_snd
  rw [integral_norm_sq_reflectingLink_eq_decomp N_H d_H d_V lam η θ φ_a φ_e ζ_a ζ_e i j
      hα hβ hγA hγB hR_psd hg_tilde_A hg_tilde_B hθ_law h_ind_A_Bθ h_ind_B_θ,
    integral_norm_sq_losLos_eq N_H d_H d_V lam η θ φ_a φ_e ζ_a ζ_e i j hκ hθ_indep hθ_law,
    integral_norm_sq_losNlos_eq N_H d_H d_V lam η θ ζ_a ζ_e j hR_psd hR_symm hR_diag hκ
      hg_tilde_A hθ_indep hθ_law h_ind_A_θ,
    integral_norm_sq_nlosLos_eq N_H d_H d_V lam η θ φ_a φ_e i hR_psd hR_symm hR_diag hκ
      hg_tilde_B hθ_indep hθ_law h_ind_B_θ,
    integral_norm_sq_nlosNlos_eq η θ hR_psd hR_symm hR_diag hκ hg_tilde_A hg_tilde_B
      hθ_indep hθ_law h_ind_A_Bθ h_ind_B_θ,
    omegaTerm_eq_omegaTermExpanded N α_i β_j (by linarith) (by linarith), omegaTermExpanded_def]
  ring

private lemma exp_phaseShift_mul_losVecB_mul_losVecA {K N : ℕ} (N_H : ℕ) (d_H d_V lam : ℝ)
    (θ : Fin N → ℝ) (φ_a φ_e ζ_a ζ_e : Fin K → ℝ) (i j : Fin K) (n : Fin N) :
    Complex.exp (Complex.I * (θ n : ℂ)) *
      losVecB N N_H d_H d_V lam ζ_a ζ_e j n *
      losVecA N N_H d_H d_V lam φ_a φ_e i n =
      Complex.exp (Complex.I *
        ((θ n + 2 * Real.pi * pathDelay N_H d_H d_V (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) n.val /
          lam : ℝ) : ℂ)) := by
  rw [losVecB_def, losVecA_def, upaSteeringVec_apply, upaSteeringVec_apply,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hph := upaSteeringPhase_add_eq_pathDelay N_H d_H d_V lam
    (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) n.val
  have hreal :
      θ n + upaSteeringPhase N_H d_H d_V lam (ζ_a j) (ζ_e j) n.val +
        upaSteeringPhase N_H d_H d_V lam (φ_a i) (φ_e i) n.val =
      θ n + 2 * Real.pi * pathDelay N_H d_H d_V (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) n.val / lam := by
    linarith [show (2 * Real.pi / lam) *
        pathDelay N_H d_H d_V (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) n.val =
      2 * Real.pi * pathDelay N_H d_H d_V (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) n.val / lam by ring]
  rw [← hreal]; push_cast; ring

private lemma losAmplitudeProduct_eq_crossCoeff (κ σ_ij : ℝ) {α_i β_j γ_Ai γ_Bj γ_ij : ℝ}
    (hα : 0 ≤ α_i) (hβ : 0 ≤ β_j) (hγA : 0 ≤ γ_Ai) (hγB : 0 ≤ γ_Bj) (hγ : 0 ≤ γ_ij) :
    κ * Real.sqrt (α_i * γ_Ai / (1 + γ_Ai)) * Real.sqrt (β_j * γ_Bj / (1 + γ_Bj)) *
      directLos σ_ij γ_ij =
      crossCoeff κ σ_ij α_i β_j γ_Ai γ_Bj γ_ij := by
  have h1A : 0 < 1 + γ_Ai := by linarith
  have h1B : 0 < 1 + γ_Bj := by linarith
  have hA_nn : 0 ≤ α_i * γ_Ai / (1 + γ_Ai) := div_nonneg (mul_nonneg hα hγA) h1A.le
  have hAB_nn : 0 ≤ tauCoeff α_i β_j γ_Ai γ_Bj * γ_Ai * γ_Bj := by
    rw [tauCoeff_def]
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hα hβ) (mul_nonneg h1A.le h1B.le)) hγA)
      hγB
  have hAB_eq :
      (α_i * γ_Ai / (1 + γ_Ai)) * (β_j * γ_Bj / (1 + γ_Bj)) =
        tauCoeff α_i β_j γ_Ai γ_Bj * γ_Ai * γ_Bj := by
    rw [tauCoeff_def]
    have h1A_ne : 1 + γ_Ai ≠ 0 := h1A.ne'
    have h1B_ne : 1 + γ_Bj ≠ 0 := h1B.ne'
    field_simp
  rw [directLos_def, crossCoeff_def, Real.sqrt_div hγ]
  have hsqrt :
      Real.sqrt (α_i * γ_Ai / (1 + γ_Ai)) * Real.sqrt (β_j * γ_Bj / (1 + γ_Bj)) *
        Real.sqrt γ_ij =
      Real.sqrt (tauCoeff α_i β_j γ_Ai γ_Bj * γ_Ai * γ_Bj * γ_ij) := by
    rw [← Real.sqrt_mul hA_nn, hAB_eq, ← Real.sqrt_mul hAB_nn]
  calc κ * Real.sqrt (α_i * γ_Ai / (1 + γ_Ai)) * Real.sqrt (β_j * γ_Bj / (1 + γ_Bj)) *
        (σ_ij * (Real.sqrt γ_ij / Real.sqrt (1 + γ_ij)))
      = κ * σ_ij *
          (Real.sqrt (α_i * γ_Ai / (1 + γ_Ai)) * Real.sqrt (β_j * γ_Bj / (1 + γ_Bj)) *
            Real.sqrt γ_ij) / Real.sqrt (1 + γ_ij) := by ring
    _ = _ := by rw [hsqrt]

private lemma integrable_and_integral_re_reflectingLink_mul_conj_direct {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (N_H : ℕ) (d_H d_V lam η : ℝ) (θ : Fin N → ℝ)
    (φ_a φ_e ζ_a ζ_e : Fin K → ℝ) (i j : Fin K)
    {α_i β_j γ_Ai γ_Bj σ_ij γ_ij : ℝ}
    (hα : 0 ≤ α_i) (hβ : 0 ≤ β_j) (hγA : 0 ≤ γ_Ai) (hγB : 0 ≤ γ_Bj) (hγ : 0 ≤ γ_ij)
    {R : Matrix (Fin N) (Fin N) ℝ}
    {g_tilde_A g_tilde_B : Ω → Fin N → ℂ} {θ_tilde : Ω → Fin N → ℝ} {h_ij : Ω → ℂ}
    {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hg_tilde_A : HasLaw g_tilde_A (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hg_tilde_B : HasLaw g_tilde_B (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    (hh_ij : HasLaw (fun ω (_ : Fin 1) ↦ h_ij ω)
      (properComplexGaussianMeasure (fun _ ↦ (directLos σ_ij γ_ij : ℂ))
        (((σ_ij ^ 2 / (1 + γ_ij) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) μ)
    (h_ind_A : IndepFun g_tilde_A (fun ω ↦ (g_tilde_B ω, θ_tilde ω, h_ij ω)) μ)
    (h_ind_B : IndepFun g_tilde_B (fun ω ↦ (θ_tilde ω, h_ij ω)) μ)
    (h_ind_θ : IndepFun θ_tilde h_ij μ) :
    Integrable (fun ω ↦
      ((reflectingChannelVec β_j γ_Bj (losVecB N N_H d_H d_V lam ζ_a ζ_e j) (g_tilde_B ω) ⬝ᵥ
          (risOperator η θ (θ_tilde ω) *ᵥ
            reflectingChannelVec α_i γ_Ai (losVecA N N_H d_H d_V lam φ_a φ_e i) (g_tilde_A ω))) *
        star (h_ij ω)).re) μ ∧
    ∫ ω, ((reflectingChannelVec β_j γ_Bj (losVecB N N_H d_H d_V lam ζ_a ζ_e j) (g_tilde_B ω) ⬝ᵥ
        (risOperator η θ (θ_tilde ω) *ᵥ
          reflectingChannelVec α_i γ_Ai (losVecA N N_H d_H d_V lam φ_a φ_e i) (g_tilde_A ω))) *
        star (h_ij ω)).re ∂μ =
      η * crossCoeff (vonMisesKappa κ_theta) σ_ij α_i β_j γ_Ai γ_Bj γ_ij *
        upsilonTerm N_H d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) := by
  set g_bar_A := losVecA N N_H d_H d_V lam φ_a φ_e i
  set g_bar_B := losVecB N N_H d_H d_V lam ζ_a ζ_e j
  set g_A := fun ω ↦ reflectingChannelVec α_i γ_Ai g_bar_A (g_tilde_A ω)
  set g_B := fun ω ↦ reflectingChannelVec β_j γ_Bj g_bar_B (g_tilde_B ω)
  have hint_h : Integrable (fun ω ↦ star (h_ij ω)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_eval_pcg hh_ij 0)
  have hmean_h : ∫ ω, star (h_ij ω) ∂μ = (directLos σ_ij γ_ij : ℂ) := by
    change ∫ ω, Complex.conjCLE.toContinuousLinearMap ((fun ω (_ : Fin 1) ↦ h_ij ω) ω 0) ∂μ = _
    rw [Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (integrable_eval_pcg hh_ij 0),
      integral_eval_pcg hh_ij 0]
    simp
  have hint_gA : ∀ n, Integrable (fun ω ↦ g_A ω n) μ := by
    intro n
    simp only [g_A, reflectingChannelVec_apply]
    exact (integrable_const _).add ((integrable_eval_pcg hg_tilde_A n).const_mul _)
  have hmean_gA : ∀ n, ∫ ω, g_A ω n ∂μ =
      ((Real.sqrt (α_i * γ_Ai / (1 + γ_Ai)) : ℝ) : ℂ) * g_bar_A n := by
    intro n
    simp only [g_A, reflectingChannelVec_apply]
    rw [integral_add (integrable_const _) ((integrable_eval_pcg hg_tilde_A n).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      hg_tilde_A.integral_single_properComplexGaussianMeasure_zero n, mul_zero, add_zero]
  have hint_gB : ∀ n, Integrable (fun ω ↦ g_B ω n) μ := by
    intro n
    simp only [g_B, reflectingChannelVec_apply]
    exact (integrable_const _).add ((integrable_eval_pcg hg_tilde_B n).const_mul _)
  have hmean_gB : ∀ n, ∫ ω, g_B ω n ∂μ =
      ((Real.sqrt (β_j * γ_Bj / (1 + γ_Bj)) : ℝ) : ℂ) * g_bar_B n := by
    intro n
    simp only [g_B, reflectingChannelVec_apply]
    rw [integral_add (integrable_const _) ((integrable_eval_pcg hg_tilde_B n).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      hg_tilde_B.integral_single_properComplexGaussianMeasure_zero n, mul_zero, add_zero]
  have hint_d : ∀ n, Integrable (fun ω ↦ risDiag η θ (θ_tilde ω) n) μ := by
    intro n
    have hm : AEStronglyMeasurable (fun ω ↦ risDiag η θ (θ_tilde ω) n) μ :=
      ((by fun_prop : Continuous (fun t : ℝ ↦
        (η : ℂ) * Complex.exp (Complex.I * ((θ n + t : ℝ) : ℂ)))).measurable.comp_aemeasurable
        (hθ_law n).aemeasurable).aestronglyMeasurable
    refine Integrable.of_bound hm |η| (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [risDiag, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hmean_d : ∀ n, ∫ ω, risDiag η θ (θ_tilde ω) n ∂μ =
      (η : ℂ) * (vonMisesKappa κ_theta : ℂ) * Complex.exp (Complex.I * (θ n : ℂ)) := by
    intro n
    have hsplit : (fun ω ↦ risDiag η θ (θ_tilde ω) n) = fun ω ↦
        ((η : ℂ) * Complex.exp (Complex.I * (θ n : ℂ))) *
          Complex.exp (Complex.I * (θ_tilde ω n : ℂ)) := by
      funext ω
      simp only [risDiag]
      rw [mul_assoc, ← Complex.exp_add, ← mul_add, Complex.ofReal_add]
    rw [hsplit, integral_const_mul, integral_cexp_I_mul_vonMisesAngleMeasure hκ (hθ_law n)]
    ring
  have hterm : ∀ n : Fin N,
      Integrable (fun ω ↦ g_A ω n * (g_B ω n * (risDiag η θ (θ_tilde ω) n * star (h_ij ω)))) μ ∧
      ∫ ω, g_A ω n * (g_B ω n * (risDiag η θ (θ_tilde ω) n * star (h_ij ω))) ∂μ =
        ((η * crossCoeff (vonMisesKappa κ_theta) σ_ij α_i β_j γ_Ai γ_Bj γ_ij : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((θ n + 2 * Real.pi * pathDelay N_H d_H d_V (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) n.val /
              lam : ℝ) : ℂ)) := by
    intro n
    have hind_θh : IndepFun (fun ω ↦ risDiag η θ (θ_tilde ω) n) (fun ω ↦ star (h_ij ω)) μ :=
      h_ind_θ.comp ((continuous_apply n).measurable.comp (measurable_risDiag η θ))
        Complex.conjCLE.continuous.measurable
    have hint_θh : Integrable (fun ω ↦ risDiag η θ (θ_tilde ω) n * star (h_ij ω)) μ :=
      hind_θh.integrable_mul (hint_d n) hint_h
    have heq_θh :
        ∫ ω, risDiag η θ (θ_tilde ω) n * star (h_ij ω) ∂μ =
          (∫ ω, risDiag η θ (θ_tilde ω) n ∂μ) * (∫ ω, star (h_ij ω) ∂μ) :=
      hind_θh.integral_fun_mul_eq_mul_integral
        (hint_d n).aestronglyMeasurable hint_h.aestronglyMeasurable
    have hm_θh : Measurable (fun p : (Fin N → ℝ) × ℂ ↦ risDiag η θ p.1 n * star p.2) :=
      (((continuous_apply n).measurable.comp (measurable_risDiag η θ)).comp measurable_fst).mul
        (Complex.conjCLE.continuous.measurable.comp measurable_snd)
    have hind_Bθh : IndepFun (fun ω ↦ g_B ω n)
        (fun ω ↦ risDiag η θ (θ_tilde ω) n * star (h_ij ω)) μ :=
      h_ind_B.comp ((continuous_apply n).measurable.comp
        (measurable_reflectingChannelVec β_j γ_Bj g_bar_B)) hm_θh
    have hint_Bθh : Integrable (fun ω ↦ g_B ω n * (risDiag η θ (θ_tilde ω) n * star (h_ij ω))) μ :=
      hind_Bθh.integrable_mul (hint_gB n) hint_θh
    have heq_Bθh :
        ∫ ω, g_B ω n * (risDiag η θ (θ_tilde ω) n * star (h_ij ω)) ∂μ =
          (∫ ω, g_B ω n ∂μ) * ((∫ ω, risDiag η θ (θ_tilde ω) n ∂μ) * (∫ ω, star (h_ij ω) ∂μ)) := by
      rw [hind_Bθh.integral_fun_mul_eq_mul_integral
        (hint_gB n).aestronglyMeasurable hint_θh.aestronglyMeasurable, heq_θh]
    have hm_Bθh : Measurable (fun p : (Fin N → ℂ) × (Fin N → ℝ) × ℂ ↦
        reflectingChannelVec β_j γ_Bj g_bar_B p.1 n * (risDiag η θ p.2.1 n * star p.2.2)) :=
      (((continuous_apply n).measurable.comp
        (measurable_reflectingChannelVec β_j γ_Bj g_bar_B)).comp measurable_fst).mul
        (hm_θh.comp measurable_snd)
    have hind_ABθh : IndepFun (fun ω ↦ g_A ω n)
        (fun ω ↦ g_B ω n * (risDiag η θ (θ_tilde ω) n * star (h_ij ω))) μ :=
      h_ind_A.comp ((continuous_apply n).measurable.comp
        (measurable_reflectingChannelVec α_i γ_Ai g_bar_A)) hm_Bθh
    refine ⟨hind_ABθh.integrable_mul (hint_gA n) hint_Bθh, ?_⟩
    rw [hind_ABθh.integral_fun_mul_eq_mul_integral
        (hint_gA n).aestronglyMeasurable hint_Bθh.aestronglyMeasurable,
      heq_Bθh, hmean_gA n, hmean_gB n, hmean_d n, hmean_h,
      ← losAmplitudeProduct_eq_crossCoeff (vonMisesKappa κ_theta) σ_ij hα hβ hγA hγB hγ,
      ← exp_phaseShift_mul_losVecB_mul_losVecA N_H d_H d_V lam θ φ_a φ_e ζ_a ζ_e i j n]
    simp only [g_bar_A, g_bar_B]
    push_cast; ring
  have hrewrite :
      (fun ω ↦ (g_B ω ⬝ᵥ (risOperator η θ (θ_tilde ω) *ᵥ g_A ω)) * star (h_ij ω)) =
      fun ω ↦ ∑ n : Fin N, g_A ω n * (g_B ω n * (risDiag η θ (θ_tilde ω) n * star (h_ij ω))) := by
    funext ω
    rw [risOperator_eq_diagonal]
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [risDiag]; ring
  have hint_sum : Integrable (fun ω ↦
      (g_B ω ⬝ᵥ (risOperator η θ (θ_tilde ω) *ᵥ g_A ω)) * star (h_ij ω)) μ := by
    rw [hrewrite]
    exact integrable_finsetSum Finset.univ fun n _ ↦ (hterm n).1
  refine ⟨Complex.reCLM.integrable_comp hint_sum, ?_⟩
  change ∫ ω, Complex.reCLM ((g_B ω ⬝ᵥ (risOperator η θ (θ_tilde ω) *ᵥ g_A ω)) * star (h_ij ω)) ∂μ =
    _
  rw [Complex.reCLM.integral_comp_comm hint_sum, hrewrite,
    integral_finsetSum Finset.univ fun n _ ↦ (hterm n).1]
  simp_rw [(hterm _).2]
  rw [← Finset.mul_sum, upsilonTerm_def]
  change (((η * crossCoeff (vonMisesKappa κ_theta) σ_ij α_i β_j γ_Ai γ_Bj γ_ij : ℝ) : ℂ) * _).re = _
  rw [Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact re_exp_I_mul_ofReal _

/-- Appendix A, Eq. (30): genuine Bochner-integral evaluation of the
reflected-direct LoS cross-term expectation
$\mathbb{E}[\mathrm{Re}(\mathbf{g}_{B,j}^T \bm{\Lambda\Theta\Phi}\mathbf{g}_{A,i} h_{i,j}^*)] =
\eta c_{i,j} \Upsilon_{i,j}$. -/
theorem integral_re_reflectingLink_mul_conj_direct_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (N_H : ℕ) (d_H d_V lam η : ℝ) (θ : Fin N → ℝ)
    (φ_a φ_e ζ_a ζ_e : Fin K → ℝ) (i j : Fin K)
    {α_i β_j γ_Ai γ_Bj σ_ij γ_ij : ℝ}
    (hα : 0 ≤ α_i) (hβ : 0 ≤ β_j) (hγA : 0 ≤ γ_Ai) (hγB : 0 ≤ γ_Bj) (hγ : 0 ≤ γ_ij)
    {R : Matrix (Fin N) (Fin N) ℝ}
    {g_tilde_A g_tilde_B : Ω → Fin N → ℂ} {θ_tilde : Ω → Fin N → ℝ} {h_ij : Ω → ℂ}
    {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hg_tilde_A : HasLaw g_tilde_A (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hg_tilde_B : HasLaw g_tilde_B (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    (hh_ij : HasLaw (fun ω (_ : Fin 1) ↦ h_ij ω)
      (properComplexGaussianMeasure (fun _ ↦ (directLos σ_ij γ_ij : ℂ))
        (((σ_ij ^ 2 / (1 + γ_ij) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) μ)
    (h_ind_A : IndepFun g_tilde_A (fun ω ↦ (g_tilde_B ω, θ_tilde ω, h_ij ω)) μ)
    (h_ind_B : IndepFun g_tilde_B (fun ω ↦ (θ_tilde ω, h_ij ω)) μ)
    (h_ind_θ : IndepFun θ_tilde h_ij μ) :
    ∫ ω, ((reflectingChannelVec β_j γ_Bj (losVecB N N_H d_H d_V lam ζ_a ζ_e j) (g_tilde_B ω) ⬝ᵥ
        (risOperator η θ (θ_tilde ω) *ᵥ
          reflectingChannelVec α_i γ_Ai (losVecA N N_H d_H d_V lam φ_a φ_e i) (g_tilde_A ω))) *
        star (h_ij ω)).re ∂μ =
      η * crossCoeff (vonMisesKappa κ_theta) σ_ij α_i β_j γ_Ai γ_Bj γ_ij *
        upsilonTerm N_H d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) :=
  (integrable_and_integral_re_reflectingLink_mul_conj_direct N_H d_H d_V lam η θ
    φ_a φ_e ζ_a ζ_e i j hα hβ hγA hγB hγ hκ hg_tilde_A hg_tilde_B hθ_law hh_ij
    h_ind_A h_ind_B h_ind_θ).2

private lemma posSemidef_direct_cov (σ_ij : ℝ) {γ_ij : ℝ} (hγ : 0 ≤ γ_ij) :
    ((((σ_ij ^ 2 / (1 + γ_ij) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext a b
    fin_cases a; fin_cases b
    simp [Matrix.conjTranspose_apply]
  · intro x
    have hnn : 0 ≤ σ_ij ^ 2 / (1 + γ_ij) := div_nonneg (sq_nonneg σ_ij) (by linarith)
    have hcalc :
        star x ⬝ᵥ ((((σ_ij ^ 2 / (1 + γ_ij) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ x) =
          (((σ_ij ^ 2 / (1 + γ_ij)) * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Fin.sum_univ_one, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.ofReal_mul]
      rw [Complex.star_def, mul_left_comm, Complex.conj_mul']
      push_cast; rfl
    rw [hcalc]
    exact Complex.zero_le_real.mpr (mul_nonneg hnn (sq_nonneg _))

/-- Appendix A, line 292: genuine Bochner-integral evaluation of the composite channel second
moment $\mathbb{E}[|g_{i,j}|^2] = \eta^2 \Omega_{i,j} + 2 \eta c_{i,j} \Upsilon_{i,j} +
\sigma_{i,j}^2$. -/
theorem integral_norm_sq_compositeChannel_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (N_H : ℕ) (d_H d_V lam η : ℝ) (θ : Fin N → ℝ)
    (φ_a φ_e ζ_a ζ_e : Fin K → ℝ) (i j : Fin K)
    {α_i β_j γ_Ai γ_Bj σ_ij γ_ij : ℝ}
    (hα : 0 ≤ α_i) (hβ : 0 ≤ β_j) (hγA : 0 ≤ γ_Ai) (hγB : 0 ≤ γ_Bj) (hγ : 0 ≤ γ_ij)
    {R : Matrix (Fin N) (Fin N) ℝ}
    (hR_psd : (R.map Complex.ofReal).PosSemidef)
    (hR_symm : ∀ p q, R p q = R q p) (hR_diag : ∀ p, R p p = 1)
    {g_tilde_A g_tilde_B : Ω → Fin N → ℂ} {θ_tilde : Ω → Fin N → ℝ} {h_ij : Ω → ℂ}
    {κ_theta : ℝ} (hκ : 0 ≤ κ_theta)
    (hg_tilde_A : HasLaw g_tilde_A (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hg_tilde_B : HasLaw g_tilde_B (properComplexGaussianMeasure 0 (R.map Complex.ofReal)) μ)
    (hθ_indep : iIndepFun (fun n ω ↦ θ_tilde ω n) μ)
    (hθ_law : ∀ n, HasLaw (fun ω ↦ θ_tilde ω n) (vonMisesAngleMeasure 0 κ_theta) μ)
    (hh_ij : HasLaw (fun ω (_ : Fin 1) ↦ h_ij ω)
      (properComplexGaussianMeasure (fun _ ↦ (directLos σ_ij γ_ij : ℂ))
        (((σ_ij ^ 2 / (1 + γ_ij) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) μ)
    (h_ind_A : IndepFun g_tilde_A (fun ω ↦ (g_tilde_B ω, θ_tilde ω, h_ij ω)) μ)
    (h_ind_B : IndepFun g_tilde_B (fun ω ↦ (θ_tilde ω, h_ij ω)) μ)
    (h_ind_θ : IndepFun θ_tilde h_ij μ) :
    ∫ ω, ‖compositeChannel η θ (θ_tilde ω)
        (reflectingChannelVec β_j γ_Bj (losVecB N N_H d_H d_V lam ζ_a ζ_e j) (g_tilde_B ω))
        (reflectingChannelVec α_i γ_Ai (losVecA N N_H d_H d_V lam φ_a φ_e i) (g_tilde_A ω))
        (h_ij ω)‖ ^ 2 ∂μ =
      η ^ 2 * omegaTerm N α_i β_j γ_Ai γ_Bj
          (gammaTerm N_H d_H d_V lam (vonMisesKappa κ_theta) θ (φ_a i) (φ_e i) (ζ_a j) (ζ_e j))
          (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ (ζ_a j) (ζ_e j))
          (lAngleTerm N_H d_H d_V lam (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ (φ_a i) (φ_e i))
          (lZeroTerm (vonMisesKappa κ_theta) (fun p q ↦ R p q) θ) +
        2 * η * crossCoeff (vonMisesKappa κ_theta) σ_ij α_i β_j γ_Ai γ_Bj γ_ij *
          upsilonTerm N_H d_H d_V lam θ (φ_a i) (φ_e i) (ζ_a j) (ζ_e j) +
        σ_ij ^ 2 := by
  set g_bar_A := losVecA N N_H d_H d_V lam φ_a φ_e i
  set g_bar_B := losVecB N N_H d_H d_V lam ζ_a ζ_e j
  set g_A := fun ω ↦ reflectingChannelVec α_i γ_Ai g_bar_A (g_tilde_A ω)
  set g_B := fun ω ↦ reflectingChannelVec β_j γ_Bj g_bar_B (g_tilde_B ω)
  have hm_proj : Measurable (fun p : (Fin N → ℂ) × (Fin N → ℝ) × ℂ ↦ (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h_ind_A_Bθ : IndepFun g_tilde_A (fun ω ↦ (g_tilde_B ω, θ_tilde ω)) μ :=
    h_ind_A.comp measurable_id hm_proj
  have h_ind_B_θ : IndepFun g_tilde_B θ_tilde μ := h_ind_B.comp measurable_id measurable_fst
  have hint_refl :
      Integrable (fun ω ↦ ‖g_B ω ⬝ᵥ (risOperator η θ (θ_tilde ω) *ᵥ g_A ω)‖ ^ 2) μ := by
    simp_rw [risOperator_eq_diagonal_risDiag]
    exact (integrable_and_integral_norm_sq_dotProduct_diagonal
      (h_ind_A_Bθ.comp (measurable_reflectingChannelVec α_i γ_Ai g_bar_A)
        ((measurable_reflectingChannelVec β_j γ_Bj g_bar_B).prodMap (measurable_risDiag η θ)))
      (h_ind_B_θ.comp (measurable_reflectingChannelVec β_j γ_Bj g_bar_B) (measurable_risDiag η θ))
      (integrable_reflectingChannelVec_mul_conj α_i γ_Ai g_bar_A hg_tilde_A)
      (integrable_reflectingChannelVec_mul_conj β_j γ_Bj g_bar_B hg_tilde_B)
      (integrable_risDiag_mul_star η θ hθ_law)).1
  have hint_h : Integrable (fun ω ↦ ‖h_ij ω‖ ^ 2) μ :=
    hh_ij.integrable_norm_sq_eval_properComplexGaussianMeasure 0
  have hcross := integrable_and_integral_re_reflectingLink_mul_conj_direct
    N_H d_H d_V lam η θ φ_a φ_e ζ_a ζ_e i j hα hβ hγA hγB hγ hκ
    hg_tilde_A hg_tilde_B hθ_law hh_ij h_ind_A h_ind_B h_ind_θ
  have hcross_int : Integrable (fun ω ↦
      ((g_B ω ⬝ᵥ (risOperator η θ (θ_tilde ω) *ᵥ g_A ω)) * star (h_ij ω)).re) μ :=
    hcross.1
  have hpoint :
      (fun ω ↦ ‖compositeChannel η θ (θ_tilde ω) (g_B ω) (g_A ω) (h_ij ω)‖ ^ 2) =
      fun ω ↦ (‖g_B ω ⬝ᵥ (risOperator η θ (θ_tilde ω) *ᵥ g_A ω)‖ ^ 2 + ‖h_ij ω‖ ^ 2) +
        2 * ((g_B ω ⬝ᵥ (risOperator η θ (θ_tilde ω) *ᵥ g_A ω)) * star (h_ij ω)).re := by
    funext ω
    rw [compositeChannel_eq_dotProduct_mulVec, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.star_def]
  rw [hpoint,
    integral_add (f := fun ω ↦ ‖g_B ω ⬝ᵥ (risOperator η θ (θ_tilde ω) *ᵥ g_A ω)‖ ^ 2 + ‖h_ij ω‖ ^ 2)
      (hint_refl.add hint_h) (hcross_int.const_mul 2),
    integral_add (f := fun ω ↦ ‖g_B ω ⬝ᵥ (risOperator η θ (θ_tilde ω) *ᵥ g_A ω)‖ ^ 2)
      hint_refl hint_h,
    integral_const_mul,
    integral_norm_sq_reflectingLink_eq N_H d_H d_V lam η θ φ_a φ_e ζ_a ζ_e i j
      hα hβ hγA hγB hR_psd hR_symm hR_diag hκ hg_tilde_A hg_tilde_B hθ_indep hθ_law
      h_ind_A_Bθ h_ind_B_θ,
    hcross.2]
  have hh_sq : ∫ ω, ‖h_ij ω‖ ^ 2 ∂μ = σ_ij ^ 2 := by
    have hval := hh_ij.integral_norm_sq_eval_properComplexGaussianMeasure
      (posSemidef_direct_cov σ_ij hγ) 0
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re] at hval
    rw [hval, directLos_sq_add_nlos_var σ_ij hγ]
  rw [hh_sq]
  ring

end Papers.arxiv_2208_07840

end
