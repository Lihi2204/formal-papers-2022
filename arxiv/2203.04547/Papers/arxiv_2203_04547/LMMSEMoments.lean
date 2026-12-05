module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiamin Li, Qijun Pan, Zhenggang Wu,
   Pengcheng Zhu, Dongming Wang, Xiaohu You, "Spectral Efficiency of Unicast and Multigroup
   Multicast Transmission in Cell-free Distributed Massive MIMO Systems", arXiv:2203.04547 (v1),
   https://arxiv.org/abs/2203.04547. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04547.EstimationMoments
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Unicast LMMSE Estimator Laws, Moments, Optimality, and Error Independence

Exact proper complex Gaussian distributions, second moments, antenna-diagonal MSE optimality, and
cross-system independence of the unicast LMMSE channel estimators and estimation errors from
`JUAM.tex` Eq. (4) on `UplinkSampleSpace`, along with shared block-matrix and orthogonality tools
used for multicast estimation in `MulticastMoments`.

## Main declarations

* `Papers.arxiv_2203_04547.unicastChannelError`,
  `Papers.arxiv_2203_04547.multicastUserChannelError`,
  `Papers.arxiv_2203_04547.multicastGroupChannelError`: LMMSE estimation errors.
* `Papers.arxiv_2203_04547.hasLaw_unicastChannelHat`,
  `Papers.arxiv_2203_04547.hasLaw_unicastChannelError`: exact unicast Gaussian laws.
* `Papers.arxiv_2203_04547.integral_sqNorm₂_unicastChannelHat`,
  `Papers.arxiv_2203_04547.integral_sqNorm₂_unicastChannelError`: exact unicast second moments.
* `Papers.arxiv_2203_04547.indepFun_unicastChannelError_blockProjection_compl`,
  `Papers.arxiv_2203_04547.indepFun_unicastChannelError_of_hatChannels`: independence of
  `c_u - \hat{c}_u` from all channel estimates `(\hat{c}, \hat{t})` across the system.
* `Papers.arxiv_2203_04547.integral_sqNorm₂_unicastChannel_sub_diag_ge`: unicast LMMSE
  optimality among antenna-diagonal linear estimators.

## Source correspondence

* `JUAM.tex` Section II.C (Eq. (4)), Section III.A (Eq. (10)), and Appendix A.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2203_04547

/-! ### 1. LMMSE Estimation Errors and Measurability -/

/-- Unicast LMMSE estimation error `e_u = c_u - \hat{c}_u` (`JUAM.tex` Section II.C). -/
@[expose] noncomputable def unicastChannelError {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (pUl : Fin U → ℝ) (sigmaUlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  unicastChannel beta u ω - unicastChannelHat beta pUl sigmaUlSq Phi u ω

lemma unicastChannelError_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (pUl : Fin U → ℝ) (sigmaUlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) :
    unicastChannelError beta pUl sigmaUlSq Phi u ω =
      unicastChannel beta u ω - unicastChannelHat beta pUl sigmaUlSq Phi u ω := rfl

/-- Multicast user LMMSE estimation error `e_{m,k} = t_{m,k} - \hat{t}_{m,k}`
(`JUAM.tex` Section II.C). -/
@[expose] noncomputable def multicastUserChannelError {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M) (k : Fin (K m))
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  multicastChannel eta m k ω - multicastUserChannelHat eta qUl sigmaUlSq Phi m k ω

lemma multicastUserChannelError_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M) (k : Fin (K m))
    (ω : UplinkSampleSpace N L U M K tau) :
    multicastUserChannelError eta qUl sigmaUlSq Phi m k ω =
      multicastChannel eta m k ω - multicastUserChannelHat eta qUl sigmaUlSq Phi m k ω := rfl

/-- Multicast group LMMSE estimation error `t_m - \hat{t}_m` (`JUAM.tex` Section II.C). -/
@[expose] noncomputable def multicastGroupChannelError {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) : Fin (N * L) → ℂ :=
  multicastGroupChannel eta qUl m ω - multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω

lemma multicastGroupChannelError_def {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M)
    (ω : UplinkSampleSpace N L U M K tau) :
    multicastGroupChannelError eta qUl sigmaUlSq Phi m ω =
      multicastGroupChannel eta qUl m ω - multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω := rfl

@[fun_prop]
theorem measurable_unicastChannelError {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (pUl : Fin U → ℝ) (sigmaUlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U) :
    Measurable (unicastChannelError (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
      beta pUl sigmaUlSq Phi u) :=
  (measurable_unicastChannel beta u).sub (measurable_unicastChannelHat beta pUl sigmaUlSq Phi u)

@[fun_prop]
theorem measurable_multicastUserChannelError {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M) (k : Fin (K m)) :
    Measurable (multicastUserChannelError (N := N) (L := L) (U := U) (M := M) (K := K)
      (tau := tau) eta qUl sigmaUlSq Phi m k) :=
  (measurable_multicastChannel eta m k).sub
    (measurable_multicastUserChannelHat eta qUl sigmaUlSq Phi m k)

@[fun_prop]
theorem measurable_multicastGroupChannelError {N L U M tau : ℕ} {K : Fin M → ℕ}
    (eta : (m : Fin M) → Fin (K m) → Fin N → ℝ) (qUl : (m : Fin M) → Fin (K m) → ℝ)
    (sigmaUlSq : ℝ) (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (m : Fin M) :
    Measurable (multicastGroupChannelError (N := N) (L := L) (U := U) (M := M) (K := K)
      (tau := tau) eta qUl sigmaUlSq Phi m) :=
  (measurable_multicastGroupChannel eta qUl m).sub
    (measurable_multicastGroupChannelHat eta qUl sigmaUlSq Phi m)

/-! ### 2. Shared Block-Projection, Covariance, and MSE Orthogonality Helpers -/

private def blockDiagPair {d : ℕ} (f g : Fin d → ℂ) : Matrix (Fin d) (Fin d ⊕ Fin d) ℂ :=
  Matrix.of fun i col ↦ match col with
    | Sum.inl j => if i = j then f i else 0
    | Sum.inr j => if i = j then g i else 0

private lemma blockDiagPair_mulVec_sumElim {d : ℕ} (f g x y : Fin d → ℂ) (i : Fin d) :
    (blockDiagPair f g *ᵥ Sum.elim x y) i = f i * x i + g i * y i := by
  simp [blockDiagPair, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma blockDiagPair_mul_fromBlocks_mul_conjTranspose {d : ℕ} (σ : ℝ)
    (f₁ g₁ f₂ g₂ : Fin d → ℂ) :
    blockDiagPair f₁ g₁ *
        Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℂ) 0 0 ((σ : ℂ) • 1) *
        (blockDiagPair f₂ g₂)ᴴ =
      Matrix.diagonal fun i ↦ f₁ i * star (f₂ i) + (σ : ℂ) * (g₁ i * star (g₂ i)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [blockDiagPair, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply, Matrix.diagonal_apply_eq]
    simp [mul_assoc, mul_left_comm, mul_comm]
  · simp only [blockDiagPair, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply, Matrix.diagonal_apply_ne _ hij]
    simp [Ne.symm hij]

theorem posSemidef_fromBlocks_one_smul {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] {σ : ℝ} (hσ : 0 ≤ σ) :
    (Matrix.fromBlocks (1 : Matrix ι₁ ι₁ ℂ) 0 0 ((σ : ℂ) • (1 : Matrix ι₂ ι₂ ℂ))).PosSemidef := by
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  refine posSemidef_fromBlocks_zero Matrix.PosDef.one.posSemidef ?_
  have heq : (σ : ℂ) • (1 : Matrix ι₂ ι₂ ℂ) = σ • (1 : Matrix ι₂ ι₂ ℂ) := by
    ext i j; simp [Complex.real_smul]
  rw [heq]
  exact Matrix.PosSemidef.one.smul hσ

theorem hasLaw_blockProjection_eval {N L U M tau : ℕ} {K : Fin M → ℕ}
    {sigmaUlSq : ℝ} (hσ : 0 ≤ sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1)
    (x : Fin U ⊕ Fin M) :
    HasLaw (fun ω ↦ blockProjection (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        Phi ω x)
      (blockMeasure N L U M K sigmaUlSq x)
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  have hev : HasLaw (Function.eval x : ((y : Fin U ⊕ Fin M) → BlockType N L U M K y) →
        BlockType N L U M K x)
      (blockMeasure N L U M K sigmaUlSq x)
      (Measure.pi (blockMeasure N L U M K sigmaUlSq)) :=
    ⟨(measurable_pi_apply x).aemeasurable,
      (measurePreserving_eval (blockMeasure N L U M K sigmaUlSq) x).map_eq⟩
  exact hev.comp (hasLaw_blockProjection hσ hPhi)

theorem integral_sqNorm₂_le_add_diag_of_indepFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e obs : Ω → Fin d → ℂ}
    {C_e C_obs : Matrix (Fin d) (Fin d) ℂ}
    (he : HasLaw e (properComplexGaussianMeasure 0 C_e) P)
    (hobs : HasLaw obs (properComplexGaussianMeasure 0 C_obs) P)
    (hind : IndepFun e obs P) (g : Fin d → ℂ) :
    ∫ ω, sqNorm₂ (e ω) ∂P ≤ ∫ ω, sqNorm₂ (fun i ↦ e ω i + g i * obs ω i) ∂P := by
  have hm_sq : ∀ k : Fin d, Measurable (fun z : Fin d → ℂ ↦ ‖z k‖ ^ 2) := fun k ↦
    ((continuous_norm.comp (continuous_apply k)).pow 2).measurable
  have he_i : ∀ i, Integrable (fun ω ↦ ‖e ω i‖ ^ 2) P := fun i ↦ by
    have h0 := integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin d → ℂ) C_e i
    simp only [Pi.zero_apply, sub_zero] at h0
    rw [← he.map_eq] at h0
    exact (integrable_map_measure (hm_sq i).aestronglyMeasurable he.aemeasurable).mp h0
  have hobs_i : ∀ i, Integrable (fun ω ↦ ‖obs ω i‖ ^ 2) P := fun i ↦ by
    have h0 := integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin d → ℂ) C_obs i
    simp only [Pi.zero_apply, sub_zero] at h0
    rw [← hobs.map_eq] at h0
    exact (integrable_map_measure (hm_sq i).aestronglyMeasurable hobs.aemeasurable).mp h0
  have hgobs_i : ∀ i, Integrable (fun ω ↦ ‖g i * obs ω i‖ ^ 2) P := fun i ↦ by
    simpa [norm_mul, mul_pow] using (hobs_i i).const_mul (‖g i‖ ^ 2)
  have he_lp : ∀ i, MemLp (fun ω ↦ e ω i) 2 P := fun i ↦ by
    have h0 := memLp_apply_properComplexGaussianMeasure (0 : Fin d → ℂ) C_e i 2 (by simp)
    rw [← he.map_eq] at h0
    exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
      he.aemeasurable).mp h0
  have hobs_lp : ∀ i, MemLp (fun ω ↦ obs ω i) 2 P := fun i ↦ by
    have h0 := memLp_apply_properComplexGaussianMeasure (0 : Fin d → ℂ) C_obs i 2 (by simp)
    rw [← hobs.map_eq] at h0
    exact (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
      hobs.aemeasurable).mp h0
  have he_id : ∀ i, Integrable (fun ω ↦ e ω i) P := fun i ↦ (he_lp i).integrable one_le_two
  have hobs_id : ∀ i, Integrable (fun ω ↦ obs ω i) P := fun i ↦ (hobs_lp i).integrable one_le_two
  have hcross_ind : ∀ i, IndepFun (fun ω ↦ e ω i) (fun ω ↦ star (g i * obs ω i)) P := fun i ↦
    hind.comp (measurable_pi_apply i) (continuous_star.measurable.comp
      (measurable_const.mul (measurable_pi_apply i)))
  have hcross_int : ∀ i, Integrable (fun ω ↦ e ω i * star (g i * obs ω i)) P := fun i ↦
    (he_lp i).integrable_mul ((hobs_lp i).const_mul (g i)).star
  have he_mean : ∀ i, ∫ ω, e ω i ∂P = 0 := fun i ↦ by
    rw [← integral_map he.aemeasurable (measurable_pi_apply i).aestronglyMeasurable, he.map_eq]
    have hfull := integral_id_properComplexGaussianMeasure (0 : Fin d → ℂ) C_e
    have hint_id : Integrable (id : (Fin d → ℂ) → Fin d → ℂ)
        (properComplexGaussianMeasure (0 : Fin d → ℂ) C_e) := by
      have hid_eq : (id : (Fin d → ℂ) → Fin d → ℂ) =
          fun z ↦ ∑ j : Fin d, z j • Pi.single j (1 : ℂ) := by
        funext z; ext j
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [hid_eq]
      exact integrable_finsetSum Finset.univ fun j _ ↦
        ((memLp_apply_properComplexGaussianMeasure (0 : Fin d → ℂ) C_e j 1 (by simp)).integrable
          le_rfl).smul_const _
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) i).integral_comp_comm hint_id
    simpa [hfull] using hproj
  have hpt : ∀ i ω, ‖e ω i + g i * obs ω i‖ ^ 2 =
      ‖e ω i‖ ^ 2 + ‖g i * obs ω i‖ ^ 2 + 2 * (e ω i * star (g i * obs ω i)).re := fun i ω ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    simp
  have h12 : ∀ i, Integrable (fun ω ↦ ‖e ω i‖ ^ 2 + ‖g i * obs ω i‖ ^ 2) P := fun i ↦
    (he_i i).add (hgobs_i i)
  have h3 : ∀ i, Integrable (fun ω ↦ 2 * (e ω i * star (g i * obs ω i)).re) P := fun i ↦
    (hcross_int i).re.const_mul 2
  simp_rw [sqNorm₂_def]
  rw [integral_finsetSum Finset.univ fun i _ ↦ he_i i]
  rw [integral_finsetSum Finset.univ fun i _ ↦ by
    simp_rw [hpt i]
    exact (h12 i).add (h3 i)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp_rw [hpt i]
  rw [integral_add (h12 i) (h3 i), integral_add (he_i i) (hgobs_i i), integral_const_mul]
  have hzero : ∫ ω, (e ω i * star (g i * obs ω i)).re ∂P = 0 := by
    have h1 : ∫ ω, (e ω i * star (g i * obs ω i)).re ∂P =
        (∫ ω, e ω i * star (g i * obs ω i) ∂P).re := by
      simpa only [RCLike.re_eq_complex_re] using integral_re (hcross_int i)
    have hmul : ∫ ω, e ω i * star (g i * obs ω i) ∂P =
        (∫ ω, e ω i ∂P) * ∫ ω, star (g i * obs ω i) ∂P :=
      ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral (hcross_ind i)
        (he_id i).aestronglyMeasurable
        (continuous_star.comp_aestronglyMeasurable
          ((hobs_id i).const_mul (g i)).aestronglyMeasurable)
    rw [h1, hmul, he_mean i, zero_mul, Complex.zero_re]
  rw [hzero, mul_zero, add_zero, le_add_iff_nonneg_right]
  exact integral_nonneg fun ω ↦ sq_nonneg _

/-! ### 3. Unicast LMMSE Gaussian Laws, Moments, Independence, and Optimality -/

private noncomputable def unicastBlockObs {N L : ℕ} (tau : ℕ) (beta : Fin N → ℝ) (pUl : ℝ)
    (p : (Fin (N * L) → ℂ) × (Fin (N * L) → ℂ)) : Fin (N * L) → ℂ :=
  fun i ↦ (Real.sqrt ((tau : ℝ) * pUl) * Real.sqrt (beta (rauOf N L i)) : ℂ) * p.1 i + p.2 i

private noncomputable def unicastBlockWeight (tau : ℕ) (pUl sigmaUlSq betaVal : ℝ) : ℝ :=
  Real.sqrt ((tau : ℝ) * pUl) * betaVal / ((tau : ℝ) * pUl * betaVal + sigmaUlSq)

private noncomputable def unicastBlockHat {N L : ℕ} (tau : ℕ) (beta : Fin N → ℝ)
    (pUl sigmaUlSq : ℝ) (p : (Fin (N * L) → ℂ) × (Fin (N * L) → ℂ)) : Fin (N * L) → ℂ :=
  fun i ↦ (unicastBlockWeight tau pUl sigmaUlSq (beta (rauOf N L i)) : ℂ) *
    unicastBlockObs tau beta pUl p i

private noncomputable def unicastBlockErr {N L : ℕ} (tau : ℕ) (beta : Fin N → ℝ)
    (pUl sigmaUlSq : ℝ) (p : (Fin (N * L) → ℂ) × (Fin (N * L) → ℂ)) : Fin (N * L) → ℂ :=
  fun i ↦ (Real.sqrt (beta (rauOf N L i)) : ℂ) * p.1 i -
    unicastBlockHat tau beta pUl sigmaUlSq p i

private lemma unicastMatchedPilot_eq_block {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (pUl : Fin U → ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) :
    unicastMatchedPilot beta pUl Phi u ω =
      unicastBlockObs tau (fun n ↦ beta n u) (pUl u)
        (blockProjection Phi ω (Sum.inl u)) := by
  ext i
  simp [unicastMatchedPilot_def, unicastChannel_def, antennaSqrt_def, Matrix.mulVec_diagonal,
    blockProjection_inl, unicastBlockObs, mul_assoc]

private lemma unicastChannelHat_eq_block {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (pUl : Fin U → ℝ) (sigmaUlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) :
    unicastChannelHat beta pUl sigmaUlSq Phi u ω =
      unicastBlockHat tau (fun n ↦ beta n u) (pUl u) sigmaUlSq
        (blockProjection Phi ω (Sum.inl u)) := by
  ext i
  rw [unicastChannelHat_apply, unicastMatchedPilot_eq_block]
  rfl

private lemma unicastChannelError_eq_block {N L U M tau : ℕ} {K : Fin M → ℕ}
    (beta : Fin N → Fin U → ℝ) (pUl : Fin U → ℝ) (sigmaUlSq : ℝ)
    (Phi : Matrix (Fin tau) (Fin (U + M)) ℂ) (u : Fin U)
    (ω : UplinkSampleSpace N L U M K tau) :
    unicastChannelError beta pUl sigmaUlSq Phi u ω =
      unicastBlockErr tau (fun n ↦ beta n u) (pUl u) sigmaUlSq
        (blockProjection Phi ω (Sum.inl u)) := by
  ext i
  rw [unicastChannelError_def, Pi.sub_apply, unicastChannelHat_eq_block]
  simp [unicastChannel_def, antennaSqrt_def, Matrix.mulVec_diagonal, blockProjection_inl,
    unicastBlockErr]

private lemma hasLaw_sumElim_blockU {N L U M : ℕ} {K : Fin M → ℕ} {sigmaUlSq : ℝ}
    (hσ : 0 ≤ sigmaUlSq) (u : Fin U) :
    HasLaw (fun p : BlockType N L U M K (Sum.inl u) ↦ Sum.elim p.1 p.2)
      (properComplexGaussianMeasure (0 : (Fin (N * L) ⊕ Fin (N * L)) → ℂ)
        (Matrix.fromBlocks 1 0 0 ((sigmaUlSq : ℂ) • 1)))
      (blockMeasure N L U M K sigmaUlSq (Sum.inl u)) := by
  let μ₁ := properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) 1
  let μ₂ := properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) ((sigmaUlSq : ℂ) • 1)
  have hpsd2 : ((sigmaUlSq : ℂ) • (1 : Matrix (Fin (N * L)) (Fin (N * L)) ℂ)).PosSemidef := by
    have heq : (sigmaUlSq : ℂ) • (1 : Matrix (Fin (N * L)) (Fin (N * L)) ℂ) =
        sigmaUlSq • (1 : Matrix (Fin (N * L)) (Fin (N * L)) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [heq]; exact Matrix.PosSemidef.one.smul hσ
  change HasLaw (fun p : (Fin (N * L) → ℂ) × (Fin (N * L) → ℂ) ↦ Sum.elim p.1 p.2) _ (μ₁.prod μ₂)
  refine hasLaw_sumElim_properComplexGaussianMeasure Matrix.PosDef.one.posSemidef hpsd2
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
    ((indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr ?_)
  rw [Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul,
    show (fun p : (Fin (N * L) → ℂ) × (Fin (N * L) → ℂ) ↦ (p.1, p.2)) = id from rfl,
    Measure.map_id]

private lemma hasLaw_blockDiagPair_mulVec {N L U M tau : ℕ} {K : Fin M → ℕ}
    {sigmaUlSq : ℝ} (hσ : 0 ≤ sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (u : Fin U)
    (f g : Fin (N * L) → ℝ) {d : Fin N → ℝ}
    (hcov_pt : ∀ i : Fin (N * L), f i * f i + sigmaUlSq * (g i * g i) = d (rauOf N L i))
    (target : UplinkSampleSpace N L U M K tau → Fin (N * L) → ℂ)
    (htarget : ∀ ω i, (f i : ℂ) * (blockProjection Phi ω (Sum.inl u)).1 i +
      (g i : ℂ) * (blockProjection Phi ω (Sum.inl u)).2 i = target ω i) :
    HasLaw target (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ) (antennaCov N L d))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  let A : Matrix (Fin (N * L)) (Fin (N * L) ⊕ Fin (N * L)) ℂ :=
    blockDiagPair (fun i ↦ (f i : ℂ)) (fun i ↦ (g i : ℂ))
  have hC := posSemidef_fromBlocks_one_smul (ι₁ := Fin (N * L)) (ι₂ := Fin (N * L)) hσ
  have hblk := (hasLaw_sumElim_blockU (N := N) (L := L) (U := U) (M := M) (K := K)
    hσ u).comp (hasLaw_blockProjection_eval hσ hPhi (Sum.inl u))
  have haff := hblk.affine_properComplexGaussianMeasure hC A 0
  have hcov : A * Matrix.fromBlocks 1 0 0 ((sigmaUlSq : ℂ) • 1) * Aᴴ = antennaCov N L d := by
    rw [blockDiagPair_mul_fromBlocks_mul_conjTranspose, antennaCov_def]
    congr 1; funext i
    have hstar : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x ↦ by simp
    simp only [hstar]
    exact_mod_cast hcov_pt i
  have hfun : (fun ω ↦ A *ᵥ ((fun p ↦ Sum.elim p.1 p.2) ∘
      fun ω ↦ blockProjection Phi ω (Sum.inl u)) ω + 0) = target := by
    funext ω; ext i
    simp only [Function.comp_apply, Pi.add_apply, Pi.zero_apply, add_zero, A,
      blockDiagPair_mulVec_sumElim]
    exact htarget ω i
  rw [Matrix.mulVec_zero, add_zero, hcov] at haff
  rwa [hfun] at haff

theorem hasLaw_unicastChannelHat {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {pUl : Fin U → ℝ} {sigmaUlSq : ℝ}
    (hβ : ∀ n u, 0 ≤ beta n u) (hp : ∀ u, 0 ≤ pUl u) (hσ : 0 < sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (u : Fin U) :
    HasLaw (unicastChannelHat (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        beta pUl sigmaUlSq Phi u)
      (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ)
        (antennaCov N L (fun n ↦ lambdaCoeff tau (pUl u) sigmaUlSq (beta n u))))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  let b := fun n ↦ beta n u
  let s := Real.sqrt ((tau : ℝ) * pUl u)
  refine hasLaw_blockDiagPair_mulVec hσ.le hPhi u
    (fun i ↦ unicastBlockWeight tau (pUl u) sigmaUlSq (b (rauOf N L i)) *
      s * Real.sqrt (b (rauOf N L i)))
    (fun i ↦ unicastBlockWeight tau (pUl u) sigmaUlSq (b (rauOf N L i)))
    (fun i ↦ ?_) (unicastChannelHat beta pUl sigmaUlSq Phi u) (fun ω i ↦ ?_)
  · have htp : 0 ≤ (tau : ℝ) * pUl u := mul_nonneg (Nat.cast_nonneg _) (hp u)
    have hbn : 0 ≤ b (rauOf N L i) := hβ _ u
    have hden : (tau : ℝ) * pUl u * b (rauOf N L i) + sigmaUlSq ≠ 0 := by positivity
    have hsq1 : s ^ 2 = (tau : ℝ) * pUl u := Real.sq_sqrt htp
    have hsq2 : Real.sqrt (b (rauOf N L i)) ^ 2 = b (rauOf N L i) := Real.sq_sqrt hbn
    let w := unicastBlockWeight tau (pUl u) sigmaUlSq (b (rauOf N L i))
    have hw_sq : w ^ 2 = (tau : ℝ) * pUl u * b (rauOf N L i) ^ 2 /
        ((tau : ℝ) * pUl u * b (rauOf N L i) + sigmaUlSq) ^ 2 := by
      dsimp only [w, unicastBlockWeight]
      rw [div_pow, mul_pow, Real.sq_sqrt htp]
    calc (w * s * Real.sqrt (b (rauOf N L i))) * (w * s * Real.sqrt (b (rauOf N L i))) +
          sigmaUlSq * (w * w)
        = w ^ 2 * (s ^ 2 * Real.sqrt (b (rauOf N L i)) ^ 2 + sigmaUlSq) := by ring
      _ = ((tau : ℝ) * pUl u * b (rauOf N L i) ^ 2 /
            ((tau : ℝ) * pUl u * b (rauOf N L i) + sigmaUlSq) ^ 2) *
            ((tau : ℝ) * pUl u * b (rauOf N L i) + sigmaUlSq) := by
          rw [hw_sq, hsq1, hsq2]
      _ = lambdaCoeff tau (pUl u) sigmaUlSq (beta (rauOf N L i) u) := by
          rw [lambdaCoeff_def]
          dsimp only [b]
          field_simp [hden]
  · rw [unicastChannelHat_eq_block]
    simp only [unicastBlockHat, unicastBlockObs, Complex.ofReal_mul]
    ring

theorem hasLaw_unicastChannelError {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {pUl : Fin U → ℝ} {sigmaUlSq : ℝ}
    (hβ : ∀ n u, 0 ≤ beta n u) (hp : ∀ u, 0 ≤ pUl u) (hσ : 0 < sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (u : Fin U) :
    HasLaw (unicastChannelError (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        beta pUl sigmaUlSq Phi u)
      (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ)
        (antennaCov N L (fun n ↦ beta n u - lambdaCoeff tau (pUl u) sigmaUlSq (beta n u))))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  let b := fun n ↦ beta n u
  let s := Real.sqrt ((tau : ℝ) * pUl u)
  refine hasLaw_blockDiagPair_mulVec hσ.le hPhi u
    (fun i ↦ Real.sqrt (b (rauOf N L i)) *
      (1 - unicastBlockWeight tau (pUl u) sigmaUlSq (b (rauOf N L i)) * s))
    (fun i ↦ -unicastBlockWeight tau (pUl u) sigmaUlSq (b (rauOf N L i)))
    (fun i ↦ ?_) (unicastChannelError beta pUl sigmaUlSq Phi u) (fun ω i ↦ ?_)
  · have htp : 0 ≤ (tau : ℝ) * pUl u := mul_nonneg (Nat.cast_nonneg _) (hp u)
    have hbn : 0 ≤ b (rauOf N L i) := hβ _ u
    have hden : (tau : ℝ) * pUl u * b (rauOf N L i) + sigmaUlSq ≠ 0 := by positivity
    have hsq2 : Real.sqrt (b (rauOf N L i)) ^ 2 = b (rauOf N L i) := Real.sq_sqrt hbn
    let w := unicastBlockWeight tau (pUl u) sigmaUlSq (b (rauOf N L i))
    have hws : w * s = (tau : ℝ) * pUl u * b (rauOf N L i) /
        ((tau : ℝ) * pUl u * b (rauOf N L i) + sigmaUlSq) := by
      dsimp only [w, unicastBlockWeight, s]
      rw [div_mul_eq_mul_div]
      congr 1
      calc Real.sqrt ((tau : ℝ) * pUl u) * b (rauOf N L i) * Real.sqrt ((tau : ℝ) * pUl u)
          = Real.sqrt ((tau : ℝ) * pUl u) ^ 2 * b (rauOf N L i) := by ring
        _ = (tau : ℝ) * pUl u * b (rauOf N L i) := by rw [Real.sq_sqrt htp]
    have hw_sq : w ^ 2 = (tau : ℝ) * pUl u * b (rauOf N L i) ^ 2 /
        ((tau : ℝ) * pUl u * b (rauOf N L i) + sigmaUlSq) ^ 2 := by
      dsimp only [w, unicastBlockWeight]
      rw [div_pow, mul_pow, Real.sq_sqrt htp]
    let a := (tau : ℝ) * pUl u * beta (rauOf N L i) u
    let bv := beta (rauOf N L i) u
    have hden' : a + sigmaUlSq ≠ 0 := by
      dsimp only [a]
      have := hβ (rauOf N L i) u
      have := hp u
      positivity
    have ha_id : bv * (1 - a / (a + sigmaUlSq)) ^ 2 +
        sigmaUlSq * (a * bv / (a + sigmaUlSq) ^ 2) = bv - a * bv / (a + sigmaUlSq) := by
      have h1 : 1 - a / (a + sigmaUlSq) = sigmaUlSq / (a + sigmaUlSq) := by
        rw [one_sub_div hden']; ring
      rw [h1, div_pow]
      calc bv * (sigmaUlSq ^ 2 / (a + sigmaUlSq) ^ 2) + sigmaUlSq * (a * bv / (a + sigmaUlSq) ^ 2)
          = (bv * sigmaUlSq * (a + sigmaUlSq)) / ((a + sigmaUlSq) * (a + sigmaUlSq)) := by ring
        _ = bv * sigmaUlSq / (a + sigmaUlSq) := mul_div_mul_right _ _ hden'
        _ = bv - a * bv / (a + sigmaUlSq) := by
            rw [eq_sub_iff_add_eq, ← add_div]
            calc (bv * sigmaUlSq + a * bv) / (a + sigmaUlSq)
                = (bv * (a + sigmaUlSq)) / (a + sigmaUlSq) := by ring
              _ = bv := mul_div_cancel_right₀ _ hden'
    calc (Real.sqrt (b (rauOf N L i)) * (1 - w * s)) *
            (Real.sqrt (b (rauOf N L i)) * (1 - w * s)) + sigmaUlSq * (-w * -w)
        = Real.sqrt (b (rauOf N L i)) ^ 2 * (1 - w * s) ^ 2 + sigmaUlSq * w ^ 2 := by ring
      _ = b (rauOf N L i) * (1 - (tau : ℝ) * pUl u * b (rauOf N L i) /
            ((tau : ℝ) * pUl u * b (rauOf N L i) + sigmaUlSq)) ^ 2 +
          sigmaUlSq * ((tau : ℝ) * pUl u * b (rauOf N L i) ^ 2 /
            ((tau : ℝ) * pUl u * b (rauOf N L i) + sigmaUlSq) ^ 2) := by
          rw [hsq2, hws, hw_sq]
      _ = bv * (1 - a / (a + sigmaUlSq)) ^ 2 + sigmaUlSq * (a * bv / (a + sigmaUlSq) ^ 2) := by
          dsimp only [a, bv, b]; ring
      _ = bv - a * bv / (a + sigmaUlSq) := ha_id
      _ = beta (rauOf N L i) u - lambdaCoeff tau (pUl u) sigmaUlSq (beta (rauOf N L i) u) := by
          rw [lambdaCoeff_def]
          dsimp only [a, bv]
          ring
  · rw [unicastChannelError_eq_block]
    simp only [unicastBlockErr, unicastBlockHat, unicastBlockObs, Complex.ofReal_neg,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
    ring

theorem indepFun_unicastChannelError_blockProjection_compl {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {pUl : Fin U → ℝ} {sigmaUlSq : ℝ}
    (hβ : ∀ n u, 0 ≤ beta n u) (hp : ∀ u, 0 ≤ pUl u) (hσ : 0 < sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (u : Fin U) :
    IndepFun
      (unicastChannelError (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        beta pUl sigmaUlSq Phi u)
      (fun ω ↦ (unicastMatchedPilot beta pUl Phi u ω,
        fun j : {j : Fin U ⊕ Fin M // j ≠ Sum.inl u} ↦ blockProjection Phi ω j.1))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  let b := fun n ↦ beta n u
  let s := Real.sqrt ((tau : ℝ) * pUl u)
  let A : Matrix (Fin (N * L)) (Fin (N * L) ⊕ Fin (N * L)) ℂ :=
    blockDiagPair
      (fun i ↦ (Real.sqrt (b (rauOf N L i)) *
        (1 - unicastBlockWeight tau (pUl u) sigmaUlSq (b (rauOf N L i)) * s) : ℂ))
      (fun i ↦ ((-unicastBlockWeight tau (pUl u) sigmaUlSq (b (rauOf N L i)) : ℝ) : ℂ))
  let B : Matrix (Fin (N * L)) (Fin (N * L) ⊕ Fin (N * L)) ℂ :=
    blockDiagPair (fun i ↦ (s * Real.sqrt (b (rauOf N L i)) : ℂ)) (fun _ ↦ (1 : ℂ))
  have hC := posSemidef_fromBlocks_one_smul (ι₁ := Fin (N * L)) (ι₂ := Fin (N * L)) hσ.le
  have hcross : A * Matrix.fromBlocks (1 : Matrix (Fin (N * L)) (Fin (N * L)) ℂ) 0 0
      ((sigmaUlSq : ℂ) • (1 : Matrix (Fin (N * L)) (Fin (N * L)) ℂ)) * Bᴴ = 0 := by
    rw [blockDiagPair_mul_fromBlocks_mul_conjTranspose]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
      have hstar : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x ↦ by simp
      simp only [star_mul, hstar, star_one, mul_one]
      norm_cast
      have htp : 0 ≤ (tau : ℝ) * pUl u := mul_nonneg (Nat.cast_nonneg _) (hp u)
      have hbn : 0 ≤ b (rauOf N L i) := hβ _ u
      have hden : (tau : ℝ) * pUl u * b (rauOf N L i) + sigmaUlSq ≠ 0 := by positivity
      have hsq1 : s ^ 2 = (tau : ℝ) * pUl u := Real.sq_sqrt htp
      have hsq2 : Real.sqrt (b (rauOf N L i)) ^ 2 = b (rauOf N L i) := Real.sq_sqrt hbn
      let w := unicastBlockWeight tau (pUl u) sigmaUlSq (b (rauOf N L i))
      have hw : w * ((tau : ℝ) * pUl u * b (rauOf N L i) + sigmaUlSq) =
          s * b (rauOf N L i) := by
        dsimp only [w, unicastBlockWeight, s]
        exact div_mul_cancel₀ _ hden
      calc _
          = Real.sqrt (b (rauOf N L i)) ^ 2 * s -
              w * (s ^ 2 * Real.sqrt (b (rauOf N L i)) ^ 2 + sigmaUlSq) := by
            dsimp only [w]; ring
        _ = b (rauOf N L i) * s -
              w * ((tau : ℝ) * pUl u * b (rauOf N L i) + sigmaUlSq) := by rw [hsq1, hsq2]
        _ = 0 := by rw [hw]; ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hind_blk : IndepFun
      (unicastBlockErr tau (fun n ↦ beta n u) (pUl u) sigmaUlSq)
      (unicastBlockObs tau (fun n ↦ beta n u) (pUl u))
      (blockMeasure N L U M K sigmaUlSq (Sum.inl u)) := by
    have h0 := indepFun_mulVec_of_hasLaw_properComplexGaussianMeasure hC
      (hasLaw_sumElim_blockU (N := N) (L := L) (U := U) (M := M) (K := K) hσ.le u) hcross
    have hA : (fun p ↦ A *ᵥ Sum.elim p.1 p.2) =
        unicastBlockErr tau (fun n ↦ beta n u) (pUl u) sigmaUlSq := by
      funext p; ext i
      dsimp only [A, s, b]
      rw [blockDiagPair_mulVec_sumElim]
      simp only [unicastBlockErr, unicastBlockHat, unicastBlockObs, Complex.ofReal_neg]
      ring
    have hB : (fun p ↦ B *ᵥ Sum.elim p.1 p.2) =
        unicastBlockObs tau (fun n ↦ beta n u) (pUl u) := by
      funext p; ext i
      dsimp only [B, s, b]
      rw [blockDiagPair_mulVec_sumElim]
      simp only [unicastBlockObs, one_mul]
    rwa [hA, hB] at h0
  have he_meas :
      Measurable (unicastBlockErr (L := L) tau (fun n ↦ beta n u) (pUl u) sigmaUlSq) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [unicastBlockErr, unicastBlockHat, unicastBlockObs]
    exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).sub
      (measurable_const.mul
        ((measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
          ((measurable_pi_apply i).comp measurable_snd)))
  have hobs_meas : Measurable (unicastBlockObs (L := L) tau (fun n ↦ beta n u) (pUl u)) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [unicastBlockObs]
    exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
      ((measurable_pi_apply i).comp measurable_snd)
  have hpi := indepFun_pi_coord_of_indepFun_prod (blockMeasure N L U M K sigmaUlSq)
    (hasLaw_blockProjection hσ.le hPhi) (Sum.inl u) he_meas hobs_meas hind_blk
  have hL : (fun ω : UplinkSampleSpace N L U M K tau ↦
      unicastBlockErr tau (fun n ↦ beta n u) (pUl u) sigmaUlSq
        (blockProjection Phi ω (Sum.inl u))) = unicastChannelError beta pUl sigmaUlSq Phi u := by
    funext ω; exact (unicastChannelError_eq_block beta pUl sigmaUlSq Phi u ω).symm
  have hR : (fun ω : UplinkSampleSpace N L U M K tau ↦
      (unicastBlockObs tau (fun n ↦ beta n u) (pUl u)
          (blockProjection Phi ω (Sum.inl u)),
        fun j : {j : Fin U ⊕ Fin M // j ≠ Sum.inl u} ↦ blockProjection Phi ω j.1)) =
      fun ω ↦ (unicastMatchedPilot beta pUl Phi u ω,
        fun j : {j : Fin U ⊕ Fin M // j ≠ Sum.inl u} ↦ blockProjection Phi ω j.1) := by
    funext ω
    rw [unicastMatchedPilot_eq_block]
  rwa [hL, hR] at hpi

/-- Any measurable function `F` of the full estimated channel vectors `(\hat{c}_v)_v` and
`(\hat{t}_m)_m` across the system is independent of the unicast estimation error `c_u - \hat{c}_u`.
-/
theorem indepFun_unicastChannelError_of_hatChannels {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {eta : (m : Fin M) → Fin (K m) → Fin N → ℝ}
    {pUl : Fin U → ℝ} {qUl : (m : Fin M) → Fin (K m) → ℝ} {sigmaUlSq : ℝ}
    (hβ : ∀ n u, 0 ≤ beta n u) (hp : ∀ u, 0 ≤ pUl u) (hσ : 0 < sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (u : Fin U)
    {E : Type*} [MeasurableSpace E]
    (F : (Fin U → Fin (N * L) → ℂ) × (Fin M → Fin (N * L) → ℂ) → E)
    (hF : Measurable F) :
    IndepFun
      (unicastChannelError (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        beta pUl sigmaUlSq Phi u)
      (fun ω ↦ F (fun v ↦ unicastChannelHat beta pUl sigmaUlSq Phi v ω,
        fun m ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
  classical
  let P_rest := ∀ j : {j : Fin U ⊕ Fin M // j ≠ Sum.inl u}, BlockType N L U M K j.1
  let g : (Fin (N * L) → ℂ) × P_rest → E :=
    fun p ↦ F
      (fun v ↦ if hv : v = u then
          fun i ↦ (unicastBlockWeight tau (pUl u) sigmaUlSq (beta (rauOf N L i) u) : ℂ) * p.1 i
        else
          unicastBlockHat tau (fun n ↦ beta n v) (pUl v) sigmaUlSq (p.2 ⟨Sum.inl v, by simp [hv]⟩),
      fun m ↦ fun i ↦
        (kappaCoeff tau (qUl m) (fun j ↦ eta m j (rauOf N L i)) sigmaUlSq : ℂ) *
          ((∑ j : Fin (K m),
            (Real.sqrt ((tau : ℝ) * qUl m j) * Real.sqrt (eta m j (rauOf N L i)) : ℂ) *
              (p.2 ⟨Sum.inr m, by simp⟩).1 j i) +
            (p.2 ⟨Sum.inr m, by simp⟩).2 i))
  have hP2 : ∀ j : {j : Fin U ⊕ Fin M // j ≠ Sum.inl u},
      Measurable (fun p : (Fin (N * L) → ℂ) × P_rest ↦ p.2 j) :=
    fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hg_meas : Measurable g := by
    refine hF.comp (Measurable.prodMk (Measurable.of_eval fun v ↦ ?_)
        (Measurable.of_eval fun m ↦ ?_))
    · by_cases hv : v = u
      · subst hv; simp only [↓reduceDIte]
        exact Measurable.of_eval fun i ↦ measurable_const.mul
          ((measurable_pi_apply i).comp measurable_fst)
      · simp only [hv, ↓reduceDIte]
        refine Measurable.of_eval fun i ↦ measurable_const.mul
          ((measurable_const.mul ((measurable_pi_apply i).comp
            (measurable_fst.comp (hP2 ⟨Sum.inl v, by simp [hv]⟩)))).add
            ((measurable_pi_apply i).comp
              (measurable_snd.comp (hP2 ⟨Sum.inl v, by simp [hv]⟩))))
    · refine Measurable.of_eval fun i ↦ measurable_const.mul ?_
      exact (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp
          (measurable_fst.comp (hP2 ⟨Sum.inr m, by simp⟩))))).add
        ((measurable_pi_apply i).comp (measurable_snd.comp (hP2 ⟨Sum.inr m, by simp⟩)))
  have hind := (indepFun_unicastChannelError_blockProjection_compl hβ hp hσ hPhi u).comp
    measurable_id hg_meas
  have hR : (g ∘ fun ω ↦ (unicastMatchedPilot beta pUl Phi u ω,
      fun j : {j : Fin U ⊕ Fin M // j ≠ Sum.inl u} ↦ blockProjection Phi ω j.1)) =
      fun ω ↦ F (fun v ↦ unicastChannelHat beta pUl sigmaUlSq Phi v ω,
        fun m ↦ multicastGroupChannelHat eta qUl sigmaUlSq Phi m ω) := by
    funext ω
    dsimp only [Function.comp_apply, g]
    congr 1; refine Prod.ext ?_ ?_
    · funext v; by_cases hv : v = u
      · subst hv; ext i
        simp only [↓reduceDIte, unicastChannelHat_apply, unicastBlockWeight]
      · simp only [hv, ↓reduceDIte]
        exact (unicastChannelHat_eq_block beta pUl sigmaUlSq Phi v ω).symm
    · funext m; ext i
      simp only [multicastGroupChannelHat_apply, multicastMatchedPilot_def,
        multicastChannel_def, antennaSqrt_def, blockProjection_inr, Finset.sum_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, mul_assoc]
  rwa [Function.id_comp, hR] at hind

theorem integral_sqNorm₂_unicastChannelHat {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {pUl : Fin U → ℝ} {sigmaUlSq : ℝ}
    (hβ : ∀ n u, 0 ≤ beta n u) (hp : ∀ u, 0 ≤ pUl u) (hσ : 0 < sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (u : Fin U) :
    ∫ ω, sqNorm₂ (unicastChannelHat (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        beta pUl sigmaUlSq Phi u ω) ∂uplinkMeasure N L U M tau K sigmaUlSq =
      (L : ℝ) * thetaSum tau pUl sigmaUlSq beta u := by
  have hd : ∀ n, 0 ≤ lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) := fun n ↦ by
    rw [lambdaCoeff_def]
    have ht : (0 : ℝ) ≤ tau := Nat.cast_nonneg _
    have hpu := hp u
    have hbn := hβ n u
    positivity
  exact integral_sqNorm₂_of_hasLaw_antennaCov hd
    (hasLaw_unicastChannelHat hβ hp hσ hPhi u)

theorem integral_sqNorm₂_unicastChannelError {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {pUl : Fin U → ℝ} {sigmaUlSq : ℝ}
    (hβ : ∀ n u, 0 ≤ beta n u) (hp : ∀ u, 0 ≤ pUl u) (hσ : 0 < sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (u : Fin U) :
    ∫ ω, sqNorm₂ (unicastChannelError (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        beta pUl sigmaUlSq Phi u ω) ∂uplinkMeasure N L U M tau K sigmaUlSq =
      (L : ℝ) * ∑ n : Fin N, (beta n u - lambdaCoeff tau (pUl u) sigmaUlSq (beta n u)) := by
  have hd : ∀ n, 0 ≤ beta n u - lambdaCoeff tau (pUl u) sigmaUlSq (beta n u) := fun n ↦ by
    rw [lambdaCoeff_def]
    have ht : (0 : ℝ) ≤ tau := Nat.cast_nonneg _
    have hpu := hp u
    have hbn := hβ n u
    have hden : 0 < (tau : ℝ) * pUl u * beta n u + sigmaUlSq := by positivity
    rw [sub_nonneg, div_le_iff₀ hden]
    nlinarith
  exact integral_sqNorm₂_of_hasLaw_antennaCov hd
    (hasLaw_unicastChannelError hβ hp hσ hPhi u)

theorem integral_sqNorm₂_unicastChannel_sub_diag_ge {N L U M tau : ℕ} {K : Fin M → ℕ}
    {beta : Fin N → Fin U → ℝ} {pUl : Fin U → ℝ} {sigmaUlSq : ℝ}
    (hβ : ∀ n u, 0 ≤ beta n u) (hp : ∀ u, 0 ≤ pUl u) (hσ : 0 < sigmaUlSq)
    {Phi : Matrix (Fin tau) (Fin (U + M)) ℂ} (hPhi : Phiᴴ * Phi = 1) (u : Fin U)
    (d : Fin (N * L) → ℂ) :
    ∫ ω, sqNorm₂ (unicastChannelError (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        beta pUl sigmaUlSq Phi u ω) ∂uplinkMeasure N L U M tau K sigmaUlSq ≤
      ∫ ω, sqNorm₂ (unicastChannel beta u ω -
          Matrix.diagonal d *ᵥ unicastMatchedPilot beta pUl Phi u ω)
        ∂uplinkMeasure N L U M tau K sigmaUlSq := by
  have he := hasLaw_unicastChannelError (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
    hβ hp hσ hPhi u
  have hobs : HasLaw (unicastMatchedPilot (N := N) (L := L) (U := U) (M := M) (K := K)
      (tau := tau) beta pUl Phi u)
      (properComplexGaussianMeasure (0 : Fin (N * L) → ℂ)
        (antennaCov N L (fun n ↦ (tau : ℝ) * pUl u * beta n u + sigmaUlSq)))
      (uplinkMeasure N L U M tau K sigmaUlSq) := by
    refine hasLaw_blockDiagPair_mulVec hσ.le hPhi u
      (fun i ↦ Real.sqrt ((tau : ℝ) * pUl u) * Real.sqrt (beta (rauOf N L i) u))
      (fun _ ↦ 1) (fun i ↦ ?_) (unicastMatchedPilot beta pUl Phi u) (fun ω i ↦ ?_)
    · have h1 := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg tau) (hp u))
      have h2 := Real.sq_sqrt (hβ (rauOf N L i) u)
      calc (Real.sqrt ((tau : ℝ) * pUl u) * Real.sqrt (beta (rauOf N L i) u)) *
              (Real.sqrt ((tau : ℝ) * pUl u) * Real.sqrt (beta (rauOf N L i) u)) +
            sigmaUlSq * (1 * 1)
          = Real.sqrt ((tau : ℝ) * pUl u) ^ 2 * Real.sqrt (beta (rauOf N L i) u) ^ 2 +
              sigmaUlSq := by ring
        _ = (tau : ℝ) * pUl u * beta (rauOf N L i) u + sigmaUlSq := by rw [h1, h2]
    · rw [unicastMatchedPilot_eq_block]
      simp [unicastBlockObs]
  have hind : IndepFun
      (unicastChannelError (N := N) (L := L) (U := U) (M := M) (K := K) (tau := tau)
        beta pUl sigmaUlSq Phi u)
      (unicastMatchedPilot beta pUl Phi u)
      (uplinkMeasure N L U M tau K sigmaUlSq) :=
    (indepFun_unicastChannelError_blockProjection_compl hβ hp hσ hPhi u).comp
      measurable_id measurable_fst
  let g : Fin (N * L) → ℂ := fun i ↦
    (unicastBlockWeight tau (pUl u) sigmaUlSq (beta (rauOf N L i) u) : ℂ) - d i
  have hpt : ∀ ω : UplinkSampleSpace N L U M K tau,
      unicastChannel beta u ω -
        Matrix.diagonal d *ᵥ unicastMatchedPilot beta pUl Phi u ω =
      fun i ↦ unicastChannelError beta pUl sigmaUlSq Phi u ω i +
        g i * unicastMatchedPilot beta pUl Phi u ω i := by
    intro ω; ext i
    rw [Pi.sub_apply, Matrix.mulVec_diagonal, unicastChannelError_def, Pi.sub_apply,
      unicastChannelHat_apply]
    simp only [g, unicastBlockWeight]
    ring
  simp_rw [hpt]
  exact integral_sqNorm₂_le_add_diag_of_indepFun he hobs hind g

end Papers.arxiv_2203_04547
