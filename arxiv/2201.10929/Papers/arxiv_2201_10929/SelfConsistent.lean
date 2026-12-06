module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangfang Liu, Wanjie Tong, Yang Yang,
   Zhengfen Sun, Caili Guo, "Task-Oriented Image Semantic Communication Based on Rate-Distortion
   Theory", arXiv:2201.10929 (v1), https://arxiv.org/abs/2201.10929. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10929.Defs

/-!
# Self-Consistent Equations and Alternating Blahut–Arimoto Descent for TOSC-SR

First-order calculus of the extended rate–distortion Lagrangian, Karush–Kuhn–Tucker
characterization of interior row-simplex minimizers via coupled self-consistent Gibbs equations,
monotone descent of the three-step alternating Blahut–Arimoto algorithm, reduction to classical
rate–distortion at fixed downstream conditional decoder, and a concrete non-vacuity witness on
`Bool × Bool`.

## Main declarations

- First-order calculus: `hasDerivAt_toscSrLagrangian_entry`,
  `toscSrLagrangian_eq_rateDistortion_sub_const`, `differentiableAt_toscSrLagrangian`.
- Self-consistent equations (Theorem 1, `main.tex:370–393`): `effectiveSemanticDistortion`,
  `effectiveSemanticDistortion_def`, `toscSr_selfConsistent_equations`,
  `toscSrLagrangian_le_of_selfConsistent`.
- Alternating Blahut–Arimoto iteration (Eqs. (22)–(23), `main.tex:401–413`):
  `blahutArimotoSurrogate`, `blahutArimotoSurrogate_def`, `blahutArimotoSurrogate_self`,
  `extendedRateDistortionLagrangian_le_blahutArimotoSurrogate`,
  `blahutArimotoSurrogate_eq_rateDistortion_sub_const`,
  `blahutArimoto_encoder_update_le`, `blahutArimoto_marginal_and_decoder_update_le`,
  `blahutArimoto_step_monotone_descent`, `blahutArimoto_fixed_decoder_reduction`.
- Non-vacuity witness: `exists_bool_toscSr_stationary_witness`.

## Source correspondence

In `main.tex` (`arXiv:2201.10929v1`):
- Section III-B (Theorem 1, Eqs. (18)–(21), `main.tex:370–393`): `effectiveSemanticDistortion`,
  `toscSr_selfConsistent_equations`.
- Section III-B (Eqs. (22)–(23), `main.tex:399–416`): `blahutArimotoSurrogate`,
  `extendedRateDistortionLagrangian_le_blahutArimotoSurrogate`,
  `blahutArimoto_encoder_update_le`, `blahutArimoto_marginal_and_decoder_update_le`,
  `blahutArimoto_step_monotone_descent`, `blahutArimoto_fixed_decoder_reduction`.
- Appendix B ("Proof of Theorem 2", Eqs. (51)–(66), `main.tex:1017–1144`):
  `hasDerivAt_toscSrLagrangian_entry`, `toscSrLagrangian_eq_rateDistortion_sub_const`,
  `differentiableAt_toscSrLagrangian`.

## Formalization Notes

1. `toscSr_selfConsistent_equations` (Theorem 1, `main.tex:370–393`) makes explicit the finite
   discrete alphabets (`[Fintype ιX] [Nonempty ιX] [Fintype ιXHat] [Fintype ιY]`) and strict
   interior positivity (`0 < pX x`, `0 < pYGivenX x y`, `0 < q x xHat`) implicit in Theorem 1
   and used in Appendix B (`main.tex:1031–1144`) for open-simplex KKT differentiation and division
   by `p(x)`, `p(xHat | x)`, and `p(xHat)`.
2. In `arXiv:2201.10929v1`, Eq. (23) (`main.tex:410`) writes `\sum_{\bm{y}}` instead of
   `\sum_{\bm{x}}` and divides by `p_k(\hat{\bm{x}})` rather than `p_{k+1}(\hat{\bm{x}})` in the
   Bayesian downstream conditional update; `blahutArimoto_step_monotone_descent` uses
   `downstreamCondLaw`, which sums over `x` and normalizes by `channelMarginal pX q`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_10929

open scoped BigOperators Topology
open Filter InformationTheory

section PositivityHelpers

variable {ιX ιXHat ιY : Type*}

private lemma nonempty_of_sum_eq_one {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∑ a, f a = 1) : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  simp at hf

private lemma channelMarginal_nonneg [Fintype ιX] {pX : ιX → ℝ} (hpX : ∀ x, 0 ≤ pX x)
    {q : ιX → ιXHat → ℝ} (hq : ∀ x xHat, 0 ≤ q x xHat) (xHat : ιXHat) :
    0 ≤ channelMarginal pX q xHat := by
  rw [channelMarginal_def]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hpX x) (hq x xHat)

private lemma channelMarginal_pos [Fintype ιX] [Nonempty ιX] {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    {q : ιX → ιXHat → ℝ} (hq : ∀ x xHat, 0 < q x xHat) (xHat : ιXHat) :
    0 < channelMarginal pX q xHat := by
  rw [channelMarginal_def]
  exact Finset.sum_pos (fun x _ ↦ mul_pos (hpX x) (hq x xHat)) Finset.univ_nonempty

private lemma sum_channelMarginal_eq_one [Fintype ιX] [Fintype ιXHat]
    {pX : ιX → ℝ} (hpX_sum : ∑ x, pX x = 1)
    {q : ιX → ιXHat → ℝ} (hq_sum : ∀ x, ∑ xHat, q x xHat = 1) :
    ∑ xHat, channelMarginal pX q xHat = 1 := by
  simp_rw [channelMarginal_def]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hq_sum, mul_one, hpX_sum]

private lemma downstreamCondLaw_nonneg [Fintype ιX] {pX : ιX → ℝ} (hpX : ∀ x, 0 ≤ pX x)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX : ∀ x y, 0 ≤ pYGivenX x y)
    {q : ιX → ιXHat → ℝ} (hq : ∀ x xHat, 0 ≤ q x xHat) (xHat : ιXHat) (y : ιY) :
    0 ≤ downstreamCondLaw pX pYGivenX q xHat y := by
  rw [downstreamCondLaw_def, downstreamJointLaw_def]
  exact div_nonneg
    (Finset.sum_nonneg fun x _ ↦ mul_nonneg (mul_nonneg (hpX x) (hq x xHat)) (hpYGivenX x y))
    (channelMarginal_nonneg hpX hq xHat)

private lemma downstreamCondLaw_pos [Fintype ιX] [Nonempty ιX]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX : ∀ x y, 0 < pYGivenX x y)
    {q : ιX → ιXHat → ℝ} (hq : ∀ x xHat, 0 < q x xHat) (xHat : ιXHat) (y : ιY) :
    0 < downstreamCondLaw pX pYGivenX q xHat y := by
  rw [downstreamCondLaw_def, downstreamJointLaw_def]
  exact div_pos
    (Finset.sum_pos (fun x _ ↦ mul_pos (mul_pos (hpX x) (hq x xHat)) (hpYGivenX x y))
      Finset.univ_nonempty)
    (channelMarginal_pos hpX hq xHat)

private lemma sum_downstreamCondLaw_eq_one [Fintype ιX] [Fintype ιY]
    (pX : ιX → ℝ) {pYGivenX : ιX → ιY → ℝ} (hpYGivenX_sum : ∀ x, ∑ y, pYGivenX x y = 1)
    (q : ιX → ιXHat → ℝ) {xHat : ιXHat} (hmarg : channelMarginal pX q xHat ≠ 0) :
    ∑ y, downstreamCondLaw pX pYGivenX q xHat y = 1 := by
  simp_rw [downstreamCondLaw_def, downstreamJointLaw_def, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hpYGivenX_sum, mul_one, ← channelMarginal_def]
  exact div_self hmarg

end PositivityHelpers

section LagrangianCalculus

variable {ιX ιXHat ιY : Type*}

private lemma hasDerivAt_updateMatrixEntry_entry
    [DecidableEq ιX] [DecidableEq ιXHat]
    (q : ιX → ιXHat → ℝ) (x₀ x : ιX) (xHat₀ xHat : ιXHat) :
    HasDerivAt (fun t ↦ updateMatrixEntry q x₀ xHat₀ t x xHat)
      (if x = x₀ ∧ xHat = xHat₀ then 1 else 0) (q x₀ xHat₀) := by
  by_cases hx : x = x₀ <;> by_cases hxHat : xHat = xHat₀
  · subst hx hxHat
    simp only [updateMatrixEntry_self, and_self, ↓reduceIte]
    exact hasDerivAt_id _
  · subst hx
    simpa [hxHat] using hasDerivAt_const (q x xHat₀) (q x xHat)
  · subst hxHat
    simpa [hx] using hasDerivAt_const (q x₀ xHat) (q x xHat)
  · simpa [hx, hxHat] using hasDerivAt_const (q x₀ xHat₀) (q x xHat)

private lemma hasDerivAt_expectedDistortionKernel_entry
    [Fintype ιX] [Fintype ιXHat] [DecidableEq ιX] [DecidableEq ιXHat]
    (pX : ιX → ℝ) (d : ιX → ιXHat → ℝ) (q : ιX → ιXHat → ℝ) (x₀ : ιX) (xHat₀ : ιXHat) :
    HasDerivAt (fun t ↦ expectedDistortionKernel pX (updateMatrixEntry q x₀ xHat₀ t) d)
      (pX x₀ * d x₀ xHat₀) (q x₀ xHat₀) := by
  simp_rw [expectedDistortionKernel_def]
  refine (HasDerivAt.fun_sum fun x _ ↦ HasDerivAt.fun_sum fun xHat _ ↦
    ((hasDerivAt_updateMatrixEntry_entry q x₀ x xHat₀ xHat).const_mul (pX x)).mul_const
      (d x xHat)).congr_deriv ?_
  rw [Finset.sum_eq_single x₀, Finset.sum_eq_single xHat₀] <;> simp_all

/-- First-order partial derivative of `extendedRateDistortionLagrangian` with respect to entry
`(x₀, xHat₀)` of an interior transition kernel `q > 0`. -/
theorem hasDerivAt_toscSrLagrangian_entry
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY] [DecidableEq ιX] [DecidableEq ιXHat]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    (dR : ιX → ιXHat → ℝ)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX_pos : ∀ x y, 0 < pYGivenX x y)
    (hpYGivenX_sum : ∀ x, ∑ y, pYGivenX x y = 1)
    {pY : ιY → ℝ} (hpY : ∀ y, 0 < pY y)
    (lam β : ℝ)
    {q : ιX → ιXHat → ℝ} (hq : ∀ x xHat, 0 < q x xHat)
    (x₀ : ιX) (xHat₀ : ιXHat) :
    HasDerivAt
      (fun t ↦ extendedRateDistortionLagrangian pX dR pYGivenX pY lam β
        (updateMatrixEntry q x₀ xHat₀ t))
      (pX x₀ * (lam * Real.log (q x₀ xHat₀ / channelMarginal pX q xHat₀) + dR x₀ xHat₀ -
        β * ∑ y, pYGivenX x₀ y *
          Real.log (downstreamCondLaw pX pYGivenX q xHat₀ y / pY y)))
      (q x₀ xHat₀) := by
  simp_rw [extendedRateDistortionLagrangian_def]
  have hmi : HasDerivAt
      (fun t ↦ channelMutualInfoSum pX (updateMatrixEntry q x₀ xHat₀ t))
      (pX x₀ * Real.log (q x₀ xHat₀ / channelMarginal pX q xHat₀)) (q x₀ xHat₀) :=
    hasDerivAt_channelMutualInfoSum_entry hpX hq x₀ xHat₀
  have hdist := hasDerivAt_expectedDistortionKernel_entry pX dR q x₀ xHat₀
  have hdown0 := hasDerivAt_downstreamMutualInfoSum_entry hpX
    (fun x y ↦ (hpYGivenX_pos x y).le) hpYGivenX_sum hpY hq x₀ xHat₀
  have hdown : HasDerivAt
      (fun t ↦ downstreamMutualInfoSum pX pYGivenX pY (updateMatrixEntry q x₀ xHat₀ t))
      (pX x₀ * ∑ y, pYGivenX x₀ y *
        Real.log (downstreamJointLaw pX pYGivenX q xHat₀ y /
          (channelMarginal pX q xHat₀ * pY y)))
      (q x₀ xHat₀) := by
    simp_rw [downstreamMutualInfoSum_def, downstreamJointLaw_def, channelMarginal_def]
    exact hdown0
  refine (((hmi.const_mul lam).add hdist).sub (hdown.const_mul β)).congr_deriv ?_
  have hcond : ∀ y, downstreamJointLaw pX pYGivenX q xHat₀ y /
      (channelMarginal pX q xHat₀ * pY y) =
      downstreamCondLaw pX pYGivenX q xHat₀ y / pY y := fun y ↦ by
    rw [downstreamCondLaw_def, div_div]
  simp_rw [hcond]
  ring

/-- Decomposition of `extendedRateDistortionLagrangian` into rate, expected combined semantic
distortion, and a kernel-independent task mutual information constant `- β I(X; Y)`. -/
theorem toscSrLagrangian_eq_rateDistortion_sub_const
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    (dR : ιX → ιXHat → ℝ)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX : ∀ x y, 0 < pYGivenX x y)
    {pY : ιY → ℝ} (hpY : ∀ y, 0 < pY y)
    (lam β : ℝ)
    {q : ιX → ιXHat → ℝ} (hq_pos : ∀ x xHat, 0 < q x xHat)
    (hq_sum : ∀ x, ∑ xHat, q x xHat = 1) :
    extendedRateDistortionLagrangian pX dR pYGivenX pY lam β q =
      lam * channelMutualInfoSum pX q +
        expectedDistortionKernel pX q
          (fun x xHat ↦ pointwiseSemanticDistortion (dR x xHat)
            (pointwiseTaskDistortion (pYGivenX x) (downstreamCondLaw pX pYGivenX q xHat)) β) -
        β * ∑ x, ∑ y, pX x * pYGivenX x y * Real.log (pYGivenX x y / pY y) := by
  have hib := channelMutualInfoSum_sub_mul_downstreamMutualInfoSum_eq
    hpX hpYGivenX hpY hq_pos hq_sum β
  dsimp only at hib
  simp_rw [← downstreamJointLaw_def, ← downstreamCondLaw_def, ← downstreamMutualInfoSum_def,
    ← pointwiseTaskDistortion_def] at hib
  have hib' : channelMutualInfoSum pX q - β * downstreamMutualInfoSum pX pYGivenX pY q =
      (channelMutualInfoSum pX q +
        β * expectedDistortionKernel pX q (fun x xHat ↦
          pointwiseTaskDistortion (pYGivenX x) (downstreamCondLaw pX pYGivenX q xHat))) -
        β * ∑ x, ∑ y, pX x * pYGivenX x y * Real.log (pYGivenX x y / pY y) := by
    simpa only [expectedDistortionKernel_def] using hib
  rw [extendedRateDistortionLagrangian_def]
  simp_rw [pointwiseSemanticDistortion_def]
  rw [expectedDistortionKernel_add_smul]
  linarith

/-- Fréchet differentiability of `extendedRateDistortionLagrangian` at any positive kernel
`q > 0`. -/
theorem differentiableAt_toscSrLagrangian
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    (dR : ιX → ιXHat → ℝ)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX : ∀ x y, 0 < pYGivenX x y)
    {pY : ιY → ℝ} (hpY : ∀ y, 0 < pY y)
    (lam β : ℝ)
    {q : ιX → ιXHat → ℝ} (hq : ∀ x xHat, 0 < q x xHat) :
    DifferentiableAt ℝ (extendedRateDistortionLagrangian pX dR pYGivenX pY lam β) q := by
  have hfun : extendedRateDistortionLagrangian pX dR pYGivenX pY lam β = fun M ↦
      lam * channelMutualInfoSum pX M + expectedDistortionKernel pX M dR -
        β * downstreamMutualInfoSum pX pYGivenX pY M := by
    ext M; exact extendedRateDistortionLagrangian_def pX dR pYGivenX pY lam β M
  rw [hfun]
  let entryDiff : ∀ x xHat, DifferentiableAt ℝ (fun M : ιX → ιXHat → ℝ ↦ M x xHat) q :=
    fun x xHat ↦ (differentiableAt_pi.1 ((differentiableAt_pi.1 differentiableAt_id) x)) xHat
  have hdist_diff : DifferentiableAt ℝ (fun M : ιX → ιXHat → ℝ ↦
      expectedDistortionKernel pX M dR) q := by
    simp_rw [expectedDistortionKernel_def]
    exact DifferentiableAt.fun_sum fun x _ ↦ DifferentiableAt.fun_sum fun xHat _ ↦
      ((entryDiff x xHat).const_mul (pX x)).mul_const (dR x xHat)
  have hmi_diff := (differentiableAt_channelMutualInfoSum hpX hq).const_mul lam
  by_cases hne : Nonempty ιX
  · obtain ⟨x₀⟩ := hne
    have : Nonempty ιX := ⟨x₀⟩
    have hdown_diff : DifferentiableAt ℝ (fun M : ιX → ιXHat → ℝ ↦
        downstreamMutualInfoSum pX pYGivenX pY M) q := by
      simp_rw [downstreamMutualInfoSum_def]
      refine DifferentiableAt.fun_sum fun xHat _ ↦ DifferentiableAt.fun_sum fun y _ ↦ ?_
      have hj_diff : DifferentiableAt ℝ (fun M : ιX → ιXHat → ℝ ↦
          downstreamJointLaw pX pYGivenX M xHat y) q := by
        simp_rw [downstreamJointLaw_def]
        exact DifferentiableAt.fun_sum fun x _ ↦
          ((entryDiff x xHat).const_mul (pX x)).mul_const (pYGivenX x y)
      have hm_diff : DifferentiableAt ℝ (fun M : ιX → ιXHat → ℝ ↦
          channelMarginal pX M xHat) q := by
        simp_rw [channelMarginal_def]
        exact DifferentiableAt.fun_sum fun x _ ↦ (entryDiff x xHat).const_mul (pX x)
      have hj_pos : 0 < downstreamJointLaw pX pYGivenX q xHat y := by
        rw [downstreamJointLaw_def]
        exact Finset.sum_pos
          (fun x _ ↦ mul_pos (mul_pos (hpX x) (hq x xHat)) (hpYGivenX x y))
          Finset.univ_nonempty
      have hm_pos : 0 < channelMarginal pX q xHat := channelMarginal_pos hpX hq xHat
      have hden_pos : 0 < channelMarginal pX q xHat * pY y := mul_pos hm_pos (hpY y)
      have hdiv_diff : DifferentiableAt ℝ (fun M : ιX → ιXHat → ℝ ↦
          downstreamJointLaw pX pYGivenX M xHat y / (channelMarginal pX M xHat * pY y)) q := by
        simp_rw [div_eq_mul_inv]
        exact hj_diff.mul ((hm_diff.mul_const (pY y)).inv hden_pos.ne')
      exact hj_diff.mul (hdiv_diff.log (div_pos hj_pos hden_pos).ne')
    exact (hmi_diff.add hdist_diff).sub (hdown_diff.const_mul β)
  · rw [not_nonempty_iff] at hne
    have hdown0 : ∀ M : ιX → ιXHat → ℝ,
        β * downstreamMutualInfoSum pX pYGivenX pY M = 0 := fun M ↦ by
      simp [downstreamMutualInfoSum_def, downstreamJointLaw_def]
    simp_rw [hdown0]
    exact (hmi_diff.add hdist_diff).sub (differentiableAt_const (0 : ℝ))

end LagrangianCalculus

section SelfConsistentEquations

variable {ιX ιXHat ιY : Type*}

/-- Effective combined semantic distortion matrix
$d_S(x, \hat{x}) = d_R(x, \hat{x}) + \beta D_{\mathrm{KL}}(p_{Y \mid X}(x, \cdot) \Vert
p_{Y \mid \hat{X}}(\hat{x}, \cdot))$ induced by encoder kernel `q`. -/
def effectiveSemanticDistortion [Fintype ιX] [Fintype ιY]
    (pX : ιX → ℝ) (dR : ιX → ιXHat → ℝ) (pYGivenX : ιX → ιY → ℝ) (β : ℝ)
    (q : ιX → ιXHat → ℝ) (x : ιX) (xHat : ιXHat) : ℝ :=
  pointwiseSemanticDistortion (dR x xHat)
    (pointwiseTaskDistortion (pYGivenX x) (downstreamCondLaw pX pYGivenX q xHat)) β

/-- Definitional unfolding of `effectiveSemanticDistortion`. -/
lemma effectiveSemanticDistortion_def [Fintype ιX] [Fintype ιY]
    (pX : ιX → ℝ) (dR : ιX → ιXHat → ℝ) (pYGivenX : ιX → ιY → ℝ) (β : ℝ)
    (q : ιX → ιXHat → ℝ) (x : ιX) (xHat : ιXHat) :
    effectiveSemanticDistortion pX dR pYGivenX β q x xHat =
      pointwiseSemanticDistortion (dR x xHat)
        (pointwiseTaskDistortion (pYGivenX x) (downstreamCondLaw pX pYGivenX q xHat)) β := by
  unfold effectiveSemanticDistortion; rfl

private lemma gibbsChannel_eq_of_rowMultiplier
    [Fintype ιX] [Fintype ιXHat]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    {q : ιX → ιXHat → ℝ} (hq_pos : ∀ x xHat, 0 < q x xHat)
    (hq_sum : ∀ x, ∑ xHat, q x xHat = 1)
    (d : ιX → ιXHat → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (r : ιX → ℝ)
    (hkkt : ∀ x xHat,
      pX x * (lam * Real.log (q x xHat / channelMarginal pX q xHat) + d x xHat) + r x = 0) :
    q = gibbsChannel (channelMarginal pX q) lam⁻¹ d := by
  ext x xHat
  have : Nonempty ιX := ⟨x⟩
  have hmarg_pos : ∀ xHat', 0 < channelMarginal pX q xHat' :=
    channelMarginal_pos hpX hq_pos
  have hq_exp : ∀ xHat', q x xHat' =
      Real.exp (- r x / (pX x * lam)) *
        (channelMarginal pX q xHat' * Real.exp (- lam⁻¹ * d x xHat')) := fun xHat' ↦ by
    have h0 := hkkt x xHat'
    have hpX_ne : pX x ≠ 0 := (hpX x).ne'
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hlog : Real.log (q x xHat' / channelMarginal pX q xHat') =
        - r x / (pX x * lam) - lam⁻¹ * d x xHat' := by
      rw [add_eq_zero_iff_eq_neg] at h0
      rw [← h0]
      field_simp
      ring
    have hdiv : q x xHat' / channelMarginal pX q xHat' =
        Real.exp (- r x / (pX x * lam)) * Real.exp (- lam⁻¹ * d x xHat') := by
      rw [← Real.exp_add,
        show - r x / (pX x * lam) + - lam⁻¹ * d x xHat' =
          - r x / (pX x * lam) - lam⁻¹ * d x xHat' by ring,
        ← hlog, Real.exp_log (div_pos (hq_pos x xHat') (hmarg_pos xHat'))]
    rw [div_eq_iff (hmarg_pos xHat').ne'] at hdiv
    rw [hdiv]
    ring
  have hZ : ∑ xHat', channelMarginal pX q xHat' * Real.exp (- lam⁻¹ * d x xHat') =
      (Real.exp (- r x / (pX x * lam)))⁻¹ := eq_inv_of_mul_eq_one_right (by
    have hsum1 := hq_sum x
    simp_rw [hq_exp, ← Finset.mul_sum] at hsum1
    exact hsum1)
  rw [gibbsChannel_def, hZ, div_inv_eq_mul, mul_comm, hq_exp xHat]

/-- **Theorem 1 (`arXiv:2201.10929v1`, Eqs. (18)–(21), `main.tex:370–393`; proved in Appendix B
titled "Proof of Theorem 2", `main.tex:1017–1144`)**: any interior row-stochastic local
minimizer `q` of `extendedRateDistortionLagrangian` satisfies the coupled self-consistent Gibbs
encoder equation, output marginal equation, Bayesian downstream conditional equation, and
row-normalization conditions. -/
theorem toscSr_selfConsistent_equations
    [Fintype ιX] [Nonempty ιX] [Fintype ιXHat] [Fintype ιY]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    (dR : ιX → ιXHat → ℝ)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX_pos : ∀ x y, 0 < pYGivenX x y)
    (hpYGivenX_sum : ∀ x, ∑ y, pYGivenX x y = 1)
    {pY : ιY → ℝ} (hpY : ∀ y, pY y = ∑ x, pX x * pYGivenX x y)
    {lam : ℝ} (hlam : 0 < lam) (β : ℝ)
    {q : ιX → ιXHat → ℝ} (hq_pos : ∀ x xHat, 0 < q x xHat)
    (hq_sum : ∀ x, ∑ xHat, q x xHat = 1)
    (hmin : ∀ᶠ M in 𝓝 q,
      (∀ x xHat, 0 < M x xHat) → (∀ x, ∑ xHat, M x xHat = 1) →
        extendedRateDistortionLagrangian pX dR pYGivenX pY lam β q ≤
          extendedRateDistortionLagrangian pX dR pYGivenX pY lam β M) :
    (∀ x xHat, q x xHat = gibbsChannel (channelMarginal pX q) lam⁻¹
      (effectiveSemanticDistortion pX dR pYGivenX β q) x xHat) ∧
    (∀ xHat, channelMarginal pX q xHat = ∑ x, pX x * q x xHat) ∧
    (∀ xHat y, downstreamCondLaw pX pYGivenX q xHat y =
      ∑ x, pYGivenX x y * ((q x xHat * pX x) / channelMarginal pX q xHat)) ∧
    (∀ x, 0 < ∑ xHat, channelMarginal pX q xHat *
      Real.exp (- lam⁻¹ * effectiveSemanticDistortion pX dR pYGivenX β q x xHat)) ∧
    (∀ xHat, ∑ y, downstreamCondLaw pX pYGivenX q xHat y = 1) := by
  classical
  have hpY_pos : ∀ y, 0 < pY y := fun y ↦ by
    rw [hpY y]
    exact Finset.sum_pos (fun x _ ↦ mul_pos (hpX x) (hpYGivenX_pos x y)) Finset.univ_nonempty
  have hmarg_pos : ∀ xHat, 0 < channelMarginal pX q xHat := channelMarginal_pos hpX hq_pos
  have hcond_pos : ∀ xHat y, 0 < downstreamCondLaw pX pYGivenX q xHat y :=
    downstreamCondLaw_pos hpX hpYGivenX_pos hq_pos
  have hdiff := differentiableAt_toscSrLagrangian hpX dR hpYGivenX_pos hpY_pos lam β hq_pos
  have hderiv : ∀ x xHat, HasDerivAt
      (fun t ↦ extendedRateDistortionLagrangian pX dR pYGivenX pY lam β
        (updateMatrixEntry q x xHat t))
      (pX x * (lam * Real.log (q x xHat / channelMarginal pX q xHat) + dR x xHat -
        β * ∑ y, pYGivenX x y *
          Real.log (downstreamCondLaw pX pYGivenX q xHat y / pY y)))
      (q x xHat) := fun x xHat ↦
    hasDerivAt_toscSrLagrangian_entry hpX dR hpYGivenX_pos hpYGivenX_sum hpY_pos lam β hq_pos x xHat
  obtain ⟨r, hr⟩ := exists_rowMultiplier_of_isLocalMin_simplex hq_pos hq_sum hdiff hderiv hmin
  let rShift : ιX → ℝ := fun x ↦
    r x - pX x * (β * ∑ y, pYGivenX x y * Real.log (pYGivenX x y / pY y))
  have hkkt : ∀ x xHat,
      pX x * (lam * Real.log (q x xHat / channelMarginal pX q xHat) +
        effectiveSemanticDistortion pX dR pYGivenX β q x xHat) + rShift x = 0 := by
    intro x xHat
    have hlog_sub : ∑ y, pYGivenX x y * Real.log (downstreamCondLaw pX pYGivenX q xHat y / pY y) =
        (∑ y, pYGivenX x y * Real.log (pYGivenX x y / pY y)) -
          pointwiseTaskDistortion (pYGivenX x) (downstreamCondLaw pX pYGivenX q xHat) := by
      rw [pointwiseTaskDistortion_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Real.log_div (hcond_pos xHat y).ne' (hpY_pos y).ne',
        Real.log_div (hpYGivenX_pos x y).ne' (hpY_pos y).ne',
        Real.log_div (hpYGivenX_pos x y).ne' (hcond_pos xHat y).ne']
      ring
    have h0 := hr x xHat
    rw [hlog_sub] at h0
    dsimp only [rShift]
    rw [effectiveSemanticDistortion_def, pointwiseSemanticDistortion_def]
    linarith
  have hgibbs := gibbsChannel_eq_of_rowMultiplier hpX hq_pos hq_sum
    (effectiveSemanticDistortion pX dR pYGivenX β q) hlam rShift hkkt
  refine ⟨fun x xHat ↦ congrFun (congrFun hgibbs x) xHat,
    fun xHat ↦ channelMarginal_def pX q xHat,
    fun xHat y ↦ ?_,
    fun x ↦ ?_,
    fun xHat ↦ sum_downstreamCondLaw_eq_one pX hpYGivenX_sum q (hmarg_pos xHat).ne'⟩
  · rw [downstreamCondLaw_def, downstreamJointLaw_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  · obtain ⟨x₀⟩ := ‹Nonempty ιX›
    obtain ⟨xHat₀, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by simp [hq_sum x₀] : (∑ xHat : ιXHat, q x₀ xHat) ≠ 0)
    exact Finset.sum_pos
      (fun xHat _ ↦ mul_pos (hmarg_pos xHat) (Real.exp_pos _)) ⟨xHat₀, Finset.mem_univ xHat₀⟩

private lemma klDiv_pushforward_le
    [Fintype ιX] [Fintype ιY]
    {u v : ιX → ℝ} (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 < v x)
    {K : ιX → ιY → ℝ} (hK_pos : ∀ x y, 0 < K x y) (hK_sum : ∀ x, ∑ y, K x y = 1) :
    discreteKLDiv (fun y ↦ ∑ x, K x y * u x) (fun y ↦ ∑ x, K x y * v x) ≤
      discreteKLDiv u v := by
  by_cases hne : Nonempty ιX
  · obtain ⟨x₀⟩ := hne
    have : Nonempty ιX := ⟨x₀⟩
    let U : ιY → ℝ := fun y ↦ ∑ x, K x y * u x
    let V : ιY → ℝ := fun y ↦ ∑ x, K x y * v x
    have hU_pos : ∀ y, 0 < U y := fun y ↦
      Finset.sum_pos (fun x _ ↦ mul_pos (hK_pos x y) (hu x)) Finset.univ_nonempty
    have hV_pos : ∀ y, 0 < V y := fun y ↦
      Finset.sum_pos (fun x _ ↦ mul_pos (hK_pos x y) (hv x)) Finset.univ_nonempty
    have hy_le : ∀ y, U y * Real.log (U y / V y) ≤
        ∑ x, K x y * u x * Real.log (u x / v x) := fun y ↦ by
      let a : ιX → ℝ := fun x ↦ (K x y * u x) / U y
      let b : ιX → ℝ := fun x ↦ (K x y * v x) / V y
      have ha_nn : ∀ x, 0 ≤ a x := fun x ↦
        div_nonneg (mul_nonneg (hK_pos x y).le (hu x).le) (hU_pos y).le
      have hb_nn : ∀ x, 0 ≤ b x := fun x ↦
        div_nonneg (mul_nonneg (hK_pos x y).le (hv x).le) (hV_pos y).le
      have ha_sum : ∑ x, a x = 1 := by
        simp_rw [a, ← Finset.sum_div]; exact div_self (hU_pos y).ne'
      have hb_sum : ∑ x, b x = 1 := by
        simp_rw [b, ← Finset.sum_div]; exact div_self (hV_pos y).ne'
      have hsupp : ∀ x, b x = 0 → a x = 0 := fun x hx ↦
        absurd hx (div_pos (mul_pos (hK_pos x y) (hv x)) (hV_pos y)).ne'
      have hkl := mul_nonneg (hU_pos y).le (discreteKLDiv_nonneg ha_nn hb_nn ha_sum hb_sum hsupp)
      rw [discreteKLDiv_eq_sum, Finset.mul_sum] at hkl
      have hid : ∑ x, U y * (a x * Real.log (a x / b x)) =
          (∑ x, K x y * u x * Real.log (u x / v x)) - U y * Real.log (U y / V y) := by
        have hterm : ∀ x, U y * (a x * Real.log (a x / b x)) =
            K x y * u x * Real.log (u x / v x) - K x y * u x * Real.log (U y / V y) := fun x ↦ by
          have hab_eq : a x / b x = (u x / v x) / (U y / V y) := by
            dsimp only [a, b]
            have := (hK_pos x y).ne'
            field_simp
          have hmul : U y * ((K x y * u x) / U y) = K x y * u x :=
            mul_div_cancel₀ _ (hU_pos y).ne'
          rw [hab_eq, Real.log_div (div_pos (hu x) (hv x)).ne'
            (div_pos (hU_pos y) (hV_pos y)).ne', ← mul_assoc, hmul]
          ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rfl
      linarith
    rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
    refine (Finset.sum_le_sum fun y _ ↦ hy_le y).trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [← Finset.sum_mul, hK_sum x, one_mul]
  · rw [not_nonempty_iff] at hne
    simp [discreteKLDiv_eq_sum]

/-- **Sufficiency of self-consistent equations in the convex regime `β ≤ lam`**: any interior
row-stochastic fixed point `q` of the coupled self-consistent equations globally minimizes
`extendedRateDistortionLagrangian` over the entire open row-simplex. -/
theorem toscSrLagrangian_le_of_selfConsistent
    [Fintype ιX] [Nonempty ιX] [Fintype ιXHat] [Fintype ιY]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    (dR : ιX → ιXHat → ℝ)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX_pos : ∀ x y, 0 < pYGivenX x y)
    (hpYGivenX_sum : ∀ x, ∑ y, pYGivenX x y = 1)
    {pY : ιY → ℝ} (hpY : ∀ y, 0 < pY y)
    {lam : ℝ} (hlam : 0 < lam) {β : ℝ} (hβ_le : β ≤ lam)
    {q : ιX → ιXHat → ℝ} (hq_pos : ∀ x xHat, 0 < q x xHat)
    (hq_sum : ∀ x, ∑ xHat, q x xHat = 1)
    (hq_gibbs : ∀ x xHat, q x xHat = gibbsChannel (channelMarginal pX q) lam⁻¹
      (effectiveSemanticDistortion pX dR pYGivenX β q) x xHat)
    {M : ιX → ιXHat → ℝ} (hM_pos : ∀ x xHat, 0 < M x xHat)
    (hM_sum : ∀ x, ∑ xHat, M x xHat = 1) :
    extendedRateDistortionLagrangian pX dR pYGivenX pY lam β q ≤
      extendedRateDistortionLagrangian pX dR pYGivenX pY lam β M := by
  let dS := effectiveSemanticDistortion pX dR pYGivenX β q
  let rQ := channelMarginal pX q
  let rM := channelMarginal pX M
  let pYHatQ := downstreamCondLaw pX pYGivenX q
  let pYHatM := downstreamCondLaw pX pYGivenX M
  have hrQ_pos : ∀ xHat, 0 < rQ xHat := channelMarginal_pos hpX hq_pos
  have hrM_pos : ∀ xHat, 0 < rM xHat := channelMarginal_pos hpX hM_pos
  have hpYHatQ_pos : ∀ xHat y, 0 < pYHatQ xHat y := downstreamCondLaw_pos hpX hpYGivenX_pos hq_pos
  have hpYHatM_pos : ∀ xHat y, 0 < pYHatM xHat y := downstreamCondLaw_pos hpX hpYGivenX_pos hM_pos
  have hLq := toscSrLagrangian_eq_rateDistortion_sub_const hpX dR hpYGivenX_pos hpY lam β
    hq_pos hq_sum
  have hLM := toscSrLagrangian_eq_rateDistortion_sub_const hpX dR hpYGivenX_pos hpY lam β
    hM_pos hM_sum
  simp_rw [pointwiseSemanticDistortion_def] at hLq hLM
  rw [expectedDistortionKernel_add_smul] at hLq hLM
  have hdS_expand : ∀ N : ιX → ιXHat → ℝ,
      expectedDistortionKernel pX N dS =
        expectedDistortionKernel pX N dR +
          β * expectedDistortionKernel pX N
            (fun x xHat ↦ pointwiseTaskDistortion (pYGivenX x) (pYHatQ xHat)) := fun N ↦ by
    rw [← expectedDistortionKernel_add_smul]
    simp_rw [expectedDistortionKernel_def]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun xHat _ ↦ ?_
    dsimp only [dS, pYHatQ]
    rw [effectiveSemanticDistortion_def, pointwiseSemanticDistortion_def]
  have hdown_diff :
      expectedDistortionKernel pX M dR +
        β * expectedDistortionKernel pX M
          (fun x xHat ↦ pointwiseTaskDistortion (pYGivenX x) (pYHatM xHat)) =
        expectedDistortionKernel pX M dS -
          β * ∑ xHat, rM xHat * discreteKLDiv (pYHatM xHat) (pYHatQ xHat) := by
    rw [hdS_expand M]
    have hkl : (∑ xHat, rM xHat * discreteKLDiv (pYHatM xHat) (pYHatQ xHat)) =
        expectedDistortionKernel pX M (fun x xHat ↦ pointwiseTaskDistortion (pYGivenX x)
          (pYHatQ xHat)) -
        expectedDistortionKernel pX M (fun x xHat ↦ pointwiseTaskDistortion (pYGivenX x)
          (pYHatM xHat)) := by
      simp_rw [expectedDistortionKernel_def, pointwiseTaskDistortion_eq_sum, discreteKLDiv_eq_sum,
        Finset.mul_sum]
      have hcomm1 :
          (∑ x, ∑ xHat, ∑ y, pX x * M x xHat * (pYGivenX x y *
            Real.log (pYGivenX x y / pYHatQ xHat y))) =
          (∑ xHat, ∑ x, ∑ y, pX x * M x xHat * (pYGivenX x y *
            Real.log (pYGivenX x y / pYHatQ xHat y))) :=
        Finset.sum_comm
      have hcomm2 :
          (∑ x, ∑ xHat, ∑ y, pX x * M x xHat * (pYGivenX x y *
            Real.log (pYGivenX x y / pYHatM xHat y))) =
          (∑ xHat, ∑ x, ∑ y, pX x * M x xHat * (pYGivenX x y *
            Real.log (pYGivenX x y / pYHatM xHat y))) :=
        Finset.sum_comm
      rw [hcomm1, hcomm2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun xHat _ ↦ ?_
      have hcomm3 :
          (∑ x, ∑ y, pX x * M x xHat * (pYGivenX x y *
            Real.log (pYGivenX x y / pYHatQ xHat y))) =
          (∑ y, ∑ x, pX x * M x xHat * (pYGivenX x y *
            Real.log (pYGivenX x y / pYHatQ xHat y))) :=
        Finset.sum_comm
      have hcomm4 :
          (∑ x, ∑ y, pX x * M x xHat * (pYGivenX x y *
            Real.log (pYGivenX x y / pYHatM xHat y))) =
          (∑ y, ∑ x, pX x * M x xHat * (pYGivenX x y *
            Real.log (pYGivenX x y / pYHatM xHat y))) :=
        Finset.sum_comm
      rw [hcomm3, hcomm4, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hj : rM xHat * pYHatM xHat y = ∑ x, pX x * M x xHat * pYGivenX x y := by
        dsimp only [pYHatM, rM]
        rw [downstreamCondLaw_def, downstreamJointLaw_def]
        exact mul_div_cancel₀ _ (hrM_pos xHat).ne'
      rw [← mul_assoc (rM xHat), hj, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Real.log_div (hpYHatM_pos xHat y).ne' (hpYHatQ_pos xHat y).ne',
        Real.log_div (hpYGivenX_pos x y).ne' (hpYHatQ_pos xHat y).ne',
        Real.log_div (hpYGivenX_pos x y).ne' (hpYHatM_pos xHat y).ne']
      ring
    rw [hkl]
    ring
  have hgibbsM : ∀ x, lam * discreteKLDiv (M x) rQ + ∑ xHat, M x xHat * dS x xHat =
      lam * discreteKLDiv (M x) (q x) -
        lam * Real.log (∑ xHat, rQ xHat * Real.exp (- lam⁻¹ * dS x xHat)) := fun x ↦ by
    have h := klDiv_add_expectedDistortion_eq_gibbs
      (fun xHat ↦ (hM_pos x xHat).le) (hM_sum x) hrQ_pos dS x hlam
    rwa [show gibbsChannel rQ lam⁻¹ dS x = q x from funext fun xHat ↦ (hq_gibbs x xHat).symm] at h
  have hgibbsQ : ∀ x, lam * discreteKLDiv (q x) rQ + ∑ xHat, q x xHat * dS x xHat =
      - (lam * Real.log (∑ xHat, rQ xHat * Real.exp (- lam⁻¹ * dS x xHat))) := fun x ↦ by
    have h := klDiv_add_expectedDistortion_eq_gibbs
      (fun xHat ↦ (hq_pos x xHat).le) (hq_sum x) hrQ_pos dS x hlam
    rw [show gibbsChannel rQ lam⁻¹ dS x = q x from funext fun xHat ↦ (hq_gibbs x xHat).symm,
      discreteKLDiv_self, mul_zero, zero_sub] at h
    exact h
  have hmiQ := sum_discreteKLDiv_eq_channelMutualInfoSum_add hpX hq_pos hrQ_pos
  have hmiM := sum_discreteKLDiv_eq_channelMutualInfoSum_add hpX hM_pos hrQ_pos
  have hchain : (∑ x, pX x * discreteKLDiv (M x) (q x)) - discreteKLDiv rM rQ =
      ∑ xHat, rM xHat * discreteKLDiv
        (fun x ↦ (pX x * M x xHat) / rM xHat) (fun x ↦ (pX x * q x xHat) / rQ xHat) := by
    simp_rw [discreteKLDiv_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun xHat _ ↦ ?_
    rw [show rM xHat * Real.log (rM xHat / rQ xHat) =
        ∑ x, (pX x * M x xHat) * Real.log (rM xHat / rQ xHat) by
      rw [← Finset.sum_mul, ← channelMarginal_def], ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmul : rM xHat * ((pX x * M x xHat) / rM xHat) = pX x * M x xHat :=
      mul_div_cancel₀ _ (hrM_pos xHat).ne'
    have hdiv : ((pX x * M x xHat) / rM xHat) / ((pX x * q x xHat) / rQ xHat) =
        (M x xHat / q x xHat) / (rM xHat / rQ xHat) := by
      have := (hpX x).ne'
      field_simp
    rw [← mul_assoc (rM xHat), hmul, hdiv,
      Real.log_div (div_pos (hM_pos x xHat) (hq_pos x xHat)).ne'
        (div_pos (hrM_pos xHat) (hrQ_pos xHat)).ne']
    ring
  have hdpi : ∀ xHat, discreteKLDiv (pYHatM xHat) (pYHatQ xHat) ≤
      discreteKLDiv (fun x ↦ (pX x * M x xHat) / rM xHat)
        (fun x ↦ (pX x * q x xHat) / rQ xHat) := fun xHat ↦ by
    have h1 : pYHatM xHat = fun y ↦ ∑ x, pYGivenX x y * ((pX x * M x xHat) / rM xHat) := by
      ext y
      dsimp only [pYHatM, rM]
      rw [downstreamCondLaw_def, downstreamJointLaw_def, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    have h2 : pYHatQ xHat = fun y ↦ ∑ x, pYGivenX x y * ((pX x * q x xHat) / rQ xHat) := by
      ext y
      dsimp only [pYHatQ, rQ]
      rw [downstreamCondLaw_def, downstreamJointLaw_def, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [h1, h2]
    exact klDiv_pushforward_le
      (fun x ↦ div_pos (mul_pos (hpX x) (hM_pos x xHat)) (hrM_pos xHat))
      (fun x ↦ div_pos (mul_pos (hpX x) (hq_pos x xHat)) (hrQ_pos xHat))
      hpYGivenX_pos hpYGivenX_sum
  have hdiff_eq :
      extendedRateDistortionLagrangian pX dR pYGivenX pY lam β M -
        extendedRateDistortionLagrangian pX dR pYGivenX pY lam β q =
      ∑ xHat, rM xHat * (lam * discreteKLDiv
          (fun x ↦ (pX x * M x xHat) / rM xHat) (fun x ↦ (pX x * q x xHat) / rQ xHat) -
        β * discreteKLDiv (pYHatM xHat) (pYHatQ xHat)) := by
    rw [hLM, hLq, ← hdS_expand q, hdown_diff]
    have hsumM : lam * channelMutualInfoSum pX M + expectedDistortionKernel pX M dS =
        (∑ x, pX x * discreteKLDiv (M x) (q x) * lam) -
          (∑ x, pX x * (lam * Real.log (∑ xHat, rQ xHat * Real.exp (- lam⁻¹ * dS x xHat)))) -
          lam * discreteKLDiv rM rQ := by
      rw [expectedDistortionKernel_def]
      have hmiM' : ∑ x, pX x * discreteKLDiv (M x) rQ =
          channelMutualInfoSum pX M + discreteKLDiv rM rQ := hmiM
      have h1 : lam * channelMutualInfoSum pX M =
          lam * (∑ x, pX x * discreteKLDiv (M x) rQ) - lam * discreteKLDiv rM rQ := by
        rw [hmiM', mul_add, add_sub_cancel_right]
      rw [h1, Finset.mul_sum, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
      have h2 : (∑ x, (lam * (pX x * discreteKLDiv (M x) rQ) +
          ∑ xHat, pX x * M x xHat * dS x xHat)) =
          (∑ x, pX x * (lam * discreteKLDiv (M x) rQ + ∑ xHat, M x xHat * dS x xHat)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp_rw [mul_assoc (pX x)]
        rw [← Finset.mul_sum]
        ring
      rw [h2]
      simp_rw [hgibbsM, mul_sub, Finset.sum_sub_distrib]
      rw [show (∑ x, pX x * (lam * discreteKLDiv (M x) (q x))) =
          ∑ x, pX x * discreteKLDiv (M x) (q x) * lam from
        Finset.sum_congr rfl fun x _ ↦ by ring]
    have hsumQ : lam * channelMutualInfoSum pX q + expectedDistortionKernel pX q dS =
        - ∑ x, pX x * (lam * Real.log (∑ xHat, rQ xHat * Real.exp (- lam⁻¹ * dS x xHat))) := by
      rw [expectedDistortionKernel_def]
      have hmiQ' : ∑ x, pX x * discreteKLDiv (q x) rQ = channelMutualInfoSum pX q := by
        have h : ∑ x, pX x * discreteKLDiv (q x) rQ =
            channelMutualInfoSum pX q + discreteKLDiv rQ rQ := hmiQ
        rwa [discreteKLDiv_self, add_zero] at h
      have h1 : lam * channelMutualInfoSum pX q =
          lam * (∑ x, pX x * discreteKLDiv (q x) rQ) := by
        rw [hmiQ']
      rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
      have h2 : (∑ x, (lam * (pX x * discreteKLDiv (q x) rQ) +
          ∑ xHat, pX x * q x xHat * dS x xHat)) =
          (∑ x, pX x * (lam * discreteKLDiv (q x) rQ + ∑ xHat, q x xHat * dS x xHat)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp_rw [mul_assoc (pX x)]
        rw [← Finset.mul_sum]
        ring
      rw [h2]
      simp_rw [hgibbsQ, mul_neg, Finset.sum_neg_distrib]
    have hchain_mul : (∑ x, pX x * discreteKLDiv (M x) (q x) * lam) - lam * discreteKLDiv rM rQ =
        lam * ∑ xHat, rM xHat * discreteKLDiv
          (fun x ↦ (pX x * M x xHat) / rM xHat) (fun x ↦ (pX x * q x xHat) / rQ xHat) := by
      rw [← hchain, mul_sub, Finset.mul_sum]
      exact congrArg (· - lam * discreteKLDiv rM rQ)
        (Finset.sum_congr rfl fun x _ ↦ mul_comm _ _)
    have hrhs_eq :
        (∑ xHat, rM xHat * (lam * discreteKLDiv
            (fun x ↦ (pX x * M x xHat) / rM xHat) (fun x ↦ (pX x * q x xHat) / rQ xHat) -
          β * discreteKLDiv (pYHatM xHat) (pYHatQ xHat))) =
        lam * (∑ xHat, rM xHat * discreteKLDiv
            (fun x ↦ (pX x * M x xHat) / rM xHat) (fun x ↦ (pX x * q x xHat) / rQ xHat)) -
          β * ∑ xHat, rM xHat * discreteKLDiv (pYHatM xHat) (pYHatQ xHat) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      refine congrArg₂ (· - ·)
        (Finset.sum_congr rfl fun xHat _ ↦ by ring)
        (Finset.sum_congr rfl fun xHat _ ↦ by ring)
    rw [hrhs_eq]
    linarith
  have hnonneg : 0 ≤ ∑ xHat, rM xHat * (lam * discreteKLDiv
      (fun x ↦ (pX x * M x xHat) / rM xHat) (fun x ↦ (pX x * q x xHat) / rQ xHat) -
    β * discreteKLDiv (pYHatM xHat) (pYHatQ xHat)) := by
    refine Finset.sum_nonneg fun xHat _ ↦ mul_nonneg (hrM_pos xHat).le ?_
    have hkl_nn : 0 ≤ discreteKLDiv (pYHatM xHat) (pYHatQ xHat) :=
      discreteKLDiv_nonneg
        (fun y ↦ (hpYHatM_pos xHat y).le) (fun y ↦ (hpYHatQ_pos xHat y).le)
        (sum_downstreamCondLaw_eq_one pX hpYGivenX_sum M (hrM_pos xHat).ne')
        (sum_downstreamCondLaw_eq_one pX hpYGivenX_sum q (hrQ_pos xHat).ne')
        (fun y hy ↦ absurd hy (hpYHatQ_pos xHat y).ne')
    nlinarith [hdpi xHat]
  linarith

end SelfConsistentEquations

section BlahutArimotoDescent

variable {ιX ιXHat ιY : Type*}

/-- Three-argument Blahut–Arimoto variational upper-bound surrogate functional
$\mathcal{L}_{\lambda, \beta}(q; r, \tilde{p}_{Y \mid \hat{X}})$ adding marginal and
downstream conditional KL penalties to `extendedRateDistortionLagrangian`. -/
def blahutArimotoSurrogate [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    (pX : ιX → ℝ) (dR : ιX → ιXHat → ℝ) (pYGivenX : ιX → ιY → ℝ) (pY : ιY → ℝ)
    (lam β : ℝ) (q : ιX → ιXHat → ℝ) (r : ιXHat → ℝ) (condDec : ιXHat → ιY → ℝ) : ℝ :=
  extendedRateDistortionLagrangian pX dR pYGivenX pY lam β q +
    lam * discreteKLDiv (channelMarginal pX q) r +
    β * ∑ xHat, channelMarginal pX q xHat *
      discreteKLDiv (downstreamCondLaw pX pYGivenX q xHat) (condDec xHat)

/-- Definitional unfolding of `blahutArimotoSurrogate`. -/
lemma blahutArimotoSurrogate_def [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    (pX : ιX → ℝ) (dR : ιX → ιXHat → ℝ) (pYGivenX : ιX → ιY → ℝ) (pY : ιY → ℝ)
    (lam β : ℝ) (q : ιX → ιXHat → ℝ) (r : ιXHat → ℝ) (condDec : ιXHat → ιY → ℝ) :
    blahutArimotoSurrogate pX dR pYGivenX pY lam β q r condDec =
      extendedRateDistortionLagrangian pX dR pYGivenX pY lam β q +
        lam * discreteKLDiv (channelMarginal pX q) r +
        β * ∑ xHat, channelMarginal pX q xHat *
          discreteKLDiv (downstreamCondLaw pX pYGivenX q xHat) (condDec xHat) := by
  unfold blahutArimotoSurrogate; rfl

/-- Evaluating `blahutArimotoSurrogate` at the induced marginal and downstream conditional laws
recovers `extendedRateDistortionLagrangian` exactly. -/
@[simp]
lemma blahutArimotoSurrogate_self [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    (pX : ιX → ℝ) (dR : ιX → ιXHat → ℝ) (pYGivenX : ιX → ιY → ℝ) (pY : ιY → ℝ)
    (lam β : ℝ) (q : ιX → ιXHat → ℝ) :
    blahutArimotoSurrogate pX dR pYGivenX pY lam β q
      (channelMarginal pX q) (downstreamCondLaw pX pYGivenX q) =
      extendedRateDistortionLagrangian pX dR pYGivenX pY lam β q := by
  simp [blahutArimotoSurrogate_def]

/-- `blahutArimotoSurrogate` upper-bounds `extendedRateDistortionLagrangian` for nonnegative
multipliers `0 ≤ lam, 0 ≤ β`, with exact equality at the induced marginal and downstream
conditional distributions. -/
theorem extendedRateDistortionLagrangian_le_blahutArimotoSurrogate
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    {pX : ιX → ℝ} (hpX_nonneg : ∀ x, 0 ≤ pX x) (hpX_sum : ∑ x, pX x = 1)
    (dR : ιX → ιXHat → ℝ)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX_nonneg : ∀ x y, 0 ≤ pYGivenX x y)
    (hpYGivenX_sum : ∀ x, ∑ y, pYGivenX x y = 1)
    (pY : ιY → ℝ)
    {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 ≤ β)
    {q : ιX → ιXHat → ℝ} (hq_nonneg : ∀ x xHat, 0 ≤ q x xHat)
    (hq_sum : ∀ x, ∑ xHat, q x xHat = 1)
    {r : ιXHat → ℝ} (hr_pos : ∀ xHat, 0 < r xHat) (hr_sum : ∑ xHat, r xHat = 1)
    {condDec : ιXHat → ιY → ℝ} (hcondDec_pos : ∀ xHat y, 0 < condDec xHat y)
    (hcondDec_sum : ∀ xHat, ∑ y, condDec xHat y = 1) :
    extendedRateDistortionLagrangian pX dR pYGivenX pY lam β q ≤
      blahutArimotoSurrogate pX dR pYGivenX pY lam β q r condDec ∧
    blahutArimotoSurrogate pX dR pYGivenX pY lam β q
      (channelMarginal pX q) (downstreamCondLaw pX pYGivenX q) =
      extendedRateDistortionLagrangian pX dR pYGivenX pY lam β q := by
  refine ⟨?_, blahutArimotoSurrogate_self pX dR pYGivenX pY lam β q⟩
  rw [blahutArimotoSurrogate_def]
  have hmarg_kl : 0 ≤ discreteKLDiv (channelMarginal pX q) r :=
    discreteKLDiv_nonneg
      (channelMarginal_nonneg hpX_nonneg hq_nonneg)
      (fun xHat ↦ (hr_pos xHat).le)
      (sum_channelMarginal_eq_one hpX_sum hq_sum)
      hr_sum
      (fun xHat hr0 ↦ absurd hr0 (hr_pos xHat).ne')
  have hcond_kl : 0 ≤ ∑ xHat, channelMarginal pX q xHat *
      discreteKLDiv (downstreamCondLaw pX pYGivenX q xHat) (condDec xHat) := by
    refine Finset.sum_nonneg fun xHat _ ↦ ?_
    by_cases hmarg0 : channelMarginal pX q xHat = 0
    · simp [hmarg0]
    · exact mul_nonneg (channelMarginal_nonneg hpX_nonneg hq_nonneg xHat)
        (discreteKLDiv_nonneg
          (downstreamCondLaw_nonneg hpX_nonneg hpYGivenX_nonneg hq_nonneg xHat)
          (fun y ↦ (hcondDec_pos xHat y).le)
          (sum_downstreamCondLaw_eq_one pX hpYGivenX_sum q hmarg0)
          (hcondDec_sum xHat)
          (fun y hy ↦ absurd hy (hcondDec_pos xHat y).ne'))
  nlinarith

/-- Exact decomposition of `blahutArimotoSurrogate` for fixed downstream decoder `condDec` into
the classical Blahut–Arimoto rate–distortion surrogate with effective distortion
`dR x xHat + β * discreteKLDiv (pYGivenX x) (condDec xHat)` minus a `(q, r)`-independent
constant `- β I(X; Y)`. -/
theorem blahutArimotoSurrogate_eq_rateDistortion_sub_const
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    (dR : ιX → ιXHat → ℝ)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX : ∀ x y, 0 < pYGivenX x y)
    {pY : ιY → ℝ} (hpY : ∀ y, 0 < pY y)
    (lam β : ℝ)
    {q : ιX → ιXHat → ℝ} (hq_pos : ∀ x xHat, 0 < q x xHat)
    (hq_sum : ∀ x, ∑ xHat, q x xHat = 1)
    {r : ιXHat → ℝ}
    {condDec : ιXHat → ιY → ℝ} (hcondDec_pos : ∀ xHat y, 0 < condDec xHat y) :
    blahutArimotoSurrogate pX dR pYGivenX pY lam β q r condDec =
      (lam * (channelMutualInfoSum pX q + discreteKLDiv (channelMarginal pX q) r) +
        expectedDistortionKernel pX q
          (fun x xHat ↦ dR x xHat + β * discreteKLDiv (pYGivenX x) (condDec xHat))) -
      β * ∑ x, ∑ y, pX x * pYGivenX x y * Real.log (pYGivenX x y / pY y) := by
  by_cases hne : Nonempty ιX
  · obtain ⟨x₀⟩ := hne
    have : Nonempty ιX := ⟨x₀⟩
    have hmarg_pos : ∀ xHat, 0 < channelMarginal pX q xHat := channelMarginal_pos hpX hq_pos
    have hcond_pos : ∀ xHat y, 0 < downstreamCondLaw pX pYGivenX q xHat y :=
      downstreamCondLaw_pos hpX hpYGivenX hq_pos
    have hlag := toscSrLagrangian_eq_rateDistortion_sub_const
      hpX dR hpYGivenX hpY lam β hq_pos hq_sum
    have htask_merge :
        expectedDistortionKernel pX q (fun x xHat ↦ pointwiseTaskDistortion (pYGivenX x)
          (downstreamCondLaw pX pYGivenX q xHat)) +
        (∑ xHat, channelMarginal pX q xHat *
          discreteKLDiv (downstreamCondLaw pX pYGivenX q xHat) (condDec xHat)) =
        expectedDistortionKernel pX q (fun x xHat ↦ discreteKLDiv (pYGivenX x) (condDec xHat)) := by
      simp_rw [expectedDistortionKernel_def, pointwiseTaskDistortion_eq_sum, discreteKLDiv_eq_sum,
        Finset.mul_sum]
      have hcomm1 :
          (∑ x, ∑ xHat, ∑ y, pX x * q x xHat * (pYGivenX x y *
            Real.log (pYGivenX x y / downstreamCondLaw pX pYGivenX q xHat y))) =
          (∑ xHat, ∑ x, ∑ y, pX x * q x xHat * (pYGivenX x y *
            Real.log (pYGivenX x y / downstreamCondLaw pX pYGivenX q xHat y))) :=
        Finset.sum_comm
      have hcomm2 :
          (∑ x, ∑ xHat, ∑ y, pX x * q x xHat *
            (pYGivenX x y * Real.log (pYGivenX x y / condDec xHat y))) =
          (∑ xHat, ∑ x, ∑ y, pX x * q x xHat *
            (pYGivenX x y * Real.log (pYGivenX x y / condDec xHat y))) :=
        Finset.sum_comm
      rw [hcomm1, hcomm2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun xHat _ ↦ ?_
      have hcomm3 :
          (∑ x, ∑ y, pX x * q x xHat * (pYGivenX x y *
            Real.log (pYGivenX x y / downstreamCondLaw pX pYGivenX q xHat y))) =
          (∑ y, ∑ x, pX x * q x xHat * (pYGivenX x y *
            Real.log (pYGivenX x y / downstreamCondLaw pX pYGivenX q xHat y))) :=
        Finset.sum_comm
      have hcomm4 :
          (∑ x, ∑ y, pX x * q x xHat *
            (pYGivenX x y * Real.log (pYGivenX x y / condDec xHat y))) =
          (∑ y, ∑ x, pX x * q x xHat *
            (pYGivenX x y * Real.log (pYGivenX x y / condDec xHat y))) :=
        Finset.sum_comm
      have hterm : ∑ y, channelMarginal pX q xHat *
          (downstreamCondLaw pX pYGivenX q xHat y *
            Real.log (downstreamCondLaw pX pYGivenX q xHat y / condDec xHat y)) =
          ∑ y, ∑ x, pX x * q x xHat * pYGivenX x y *
            Real.log (downstreamCondLaw pX pYGivenX q xHat y / condDec xHat y) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hj : channelMarginal pX q xHat * downstreamCondLaw pX pYGivenX q xHat y =
            ∑ x, pX x * q x xHat * pYGivenX x y := by
          rw [downstreamCondLaw_def, downstreamJointLaw_def]
          exact mul_div_cancel₀ _ (hmarg_pos xHat).ne'
        rw [← mul_assoc, hj, Finset.sum_mul]
      rw [hcomm3, hcomm4, hterm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Real.log_div (hpYGivenX x y).ne' (hcond_pos xHat y).ne',
        Real.log_div (hcond_pos xHat y).ne' (hcondDec_pos xHat y).ne',
        Real.log_div (hpYGivenX x y).ne' (hcondDec_pos xHat y).ne']
      ring
    simp_rw [pointwiseSemanticDistortion_def] at hlag
    rw [expectedDistortionKernel_add_smul] at hlag
    rw [blahutArimotoSurrogate_def, hlag, expectedDistortionKernel_add_smul]
    linear_combination β * htask_merge
  · rw [not_nonempty_iff] at hne
    simp [blahutArimotoSurrogate_def, extendedRateDistortionLagrangian_def,
      channelMutualInfoSum_def, expectedDistortionKernel_def, downstreamMutualInfoSum_def,
      downstreamJointLaw_def, channelMarginal_def, discreteKLDiv_eq_sum]

/-- **Blahut–Arimoto encoder update optimality**: replacing `q` by the Gibbs–Boltzmann
channel with reference marginal `r` and effective semantic distortion
`dR x xHat + β * discreteKLDiv (pYGivenX x) (condDec xHat)` decreases (or preserves)
`blahutArimotoSurrogate`. -/
theorem blahutArimoto_encoder_update_le
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    (dR : ιX → ιXHat → ℝ)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX : ∀ x y, 0 < pYGivenX x y)
    {pY : ιY → ℝ} (hpY : ∀ y, 0 < pY y)
    {lam : ℝ} (hlam : 0 < lam) (β : ℝ)
    {q : ιX → ιXHat → ℝ} (hq_pos : ∀ x xHat, 0 < q x xHat)
    (hq_sum : ∀ x, ∑ xHat, q x xHat = 1)
    {r : ιXHat → ℝ} (hr_pos : ∀ xHat, 0 < r xHat)
    {condDec : ιXHat → ιY → ℝ} (hcondDec_pos : ∀ xHat y, 0 < condDec xHat y) :
    blahutArimotoSurrogate pX dR pYGivenX pY lam β
        (gibbsChannel r lam⁻¹
          (fun x xHat ↦ dR x xHat + β * discreteKLDiv (pYGivenX x) (condDec xHat)))
        r condDec ≤
      blahutArimotoSurrogate pX dR pYGivenX pY lam β q r condDec := by
  by_cases hne : Nonempty ιX
  · obtain ⟨x₀⟩ := hne
    have : Nonempty ιXHat := nonempty_of_sum_eq_one (hq_sum x₀)
    let dEff : ιX → ιXHat → ℝ :=
      fun x xHat ↦ dR x xHat + β * discreteKLDiv (pYGivenX x) (condDec xHat)
    let q' := gibbsChannel r lam⁻¹ dEff
    have hq'_pos : ∀ x xHat, 0 < q' x xHat := gibbsChannel_pos hr_pos lam⁻¹ dEff
    have hq'_sum : ∀ x, ∑ xHat, q' x xHat = 1 := sum_gibbsChannel_eq_one hr_pos lam⁻¹ dEff
    have hS_q := blahutArimotoSurrogate_eq_rateDistortion_sub_const
      hpX dR hpYGivenX hpY lam β hq_pos hq_sum (r := r) hcondDec_pos
    have hS_q' := blahutArimotoSurrogate_eq_rateDistortion_sub_const
      hpX dR hpYGivenX hpY lam β hq'_pos hq'_sum (r := r) hcondDec_pos
    have hrow_le : ∀ x,
        ∑ xHat, q' x xHat * dEff x xHat + lam * discreteKLDiv (q' x) r ≤
          ∑ xHat, q x xHat * dEff x xHat + lam * discreteKLDiv (q x) r := fun x ↦
      gibbsChannel_le_klDiv_add_expectedDistortion
        (fun xHat ↦ (hq_pos x xHat).le) (hq_sum x) hr_pos dEff x hlam
    have hsum_le :
        (∑ x, pX x * (∑ xHat, q' x xHat * dEff x xHat + lam * discreteKLDiv (q' x) r)) ≤
          (∑ x, pX x * (∑ xHat, q x xHat * dEff x xHat + lam * discreteKLDiv (q x) r)) :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hrow_le x) (hpX x).le
    have hrewrite : ∀ M : ιX → ιXHat → ℝ,
        (∀ x xHat, 0 < M x xHat) →
        lam * (channelMutualInfoSum pX M + discreteKLDiv (channelMarginal pX M) r) +
          expectedDistortionKernel pX M dEff =
          ∑ x, pX x * (∑ xHat, M x xHat * dEff x xHat + lam * discreteKLDiv (M x) r) :=
      fun M hM ↦ by
        rw [← sum_discreteKLDiv_eq_channelMutualInfoSum_add hpX hM hr_pos,
          expectedDistortionKernel_def, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp_rw [mul_assoc (pX x)]
        rw [← Finset.mul_sum]
        ring
    rw [hS_q', hS_q, hrewrite q' hq'_pos, hrewrite q hq_pos]
    linarith
  · rw [not_nonempty_iff] at hne
    simp [blahutArimotoSurrogate_def, extendedRateDistortionLagrangian_def,
      channelMutualInfoSum_def, expectedDistortionKernel_def, downstreamMutualInfoSum_def,
      downstreamJointLaw_def, channelMarginal_def, discreteKLDiv_eq_sum]

/-- **Blahut–Arimoto marginal and downstream decoder update**: updating `r` and `condDec` to
the induced marginal `channelMarginal pX q'` and downstream conditional law
`downstreamCondLaw pX pYGivenX q'` decreases `blahutArimotoSurrogate` to the exact value of
`extendedRateDistortionLagrangian` at `q'`. -/
theorem blahutArimoto_marginal_and_decoder_update_le
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    {pX : ιX → ℝ} (hpX_nonneg : ∀ x, 0 ≤ pX x) (hpX_sum : ∑ x, pX x = 1)
    (dR : ιX → ιXHat → ℝ)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX_nonneg : ∀ x y, 0 ≤ pYGivenX x y)
    (hpYGivenX_sum : ∀ x, ∑ y, pYGivenX x y = 1)
    (pY : ιY → ℝ)
    {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 ≤ β)
    {q' : ιX → ιXHat → ℝ} (hq'_nonneg : ∀ x xHat, 0 ≤ q' x xHat)
    (hq'_sum : ∀ x, ∑ xHat, q' x xHat = 1)
    {r : ιXHat → ℝ} (hr_pos : ∀ xHat, 0 < r xHat) (hr_sum : ∑ xHat, r xHat = 1)
    {condDec : ιXHat → ιY → ℝ} (hcondDec_pos : ∀ xHat y, 0 < condDec xHat y)
    (hcondDec_sum : ∀ xHat, ∑ y, condDec xHat y = 1) :
    blahutArimotoSurrogate pX dR pYGivenX pY lam β q'
        (channelMarginal pX q') (downstreamCondLaw pX pYGivenX q') =
      extendedRateDistortionLagrangian pX dR pYGivenX pY lam β q' ∧
    blahutArimotoSurrogate pX dR pYGivenX pY lam β q'
        (channelMarginal pX q') (downstreamCondLaw pX pYGivenX q') ≤
      blahutArimotoSurrogate pX dR pYGivenX pY lam β q' r condDec := by
  have hbound := extendedRateDistortionLagrangian_le_blahutArimotoSurrogate
    hpX_nonneg hpX_sum dR hpYGivenX_nonneg hpYGivenX_sum pY hlam hβ
    hq'_nonneg hq'_sum hr_pos hr_sum hcondDec_pos hcondDec_sum
  exact ⟨hbound.2, hbound.2.trans_le hbound.1⟩

/-- **Monotone descent of alternating Blahut–Arimoto updates**: starting from any interior
row-stochastic kernel `q`, one alternating cycle of marginal update `r = channelMarginal pX q`,
downstream conditional update `condDec = downstreamCondLaw pX pYGivenX q`, and Gibbs encoder
update `qNext` decreases (or preserves) `extendedRateDistortionLagrangian`. -/
theorem blahutArimoto_step_monotone_descent
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x) (hpX_sum : ∑ x, pX x = 1)
    (dR : ιX → ιXHat → ℝ)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX_pos : ∀ x y, 0 < pYGivenX x y)
    (hpYGivenX_sum : ∀ x, ∑ y, pYGivenX x y = 1)
    {pY : ιY → ℝ} (hpY : ∀ y, 0 < pY y)
    {lam : ℝ} (hlam : 0 < lam) {β : ℝ} (hβ : 0 ≤ β)
    {q : ιX → ιXHat → ℝ} (hq_pos : ∀ x xHat, 0 < q x xHat)
    (hq_sum : ∀ x, ∑ xHat, q x xHat = 1) :
    extendedRateDistortionLagrangian pX dR pYGivenX pY lam β
        (gibbsChannel (channelMarginal pX q) lam⁻¹
          (fun x xHat ↦ dR x xHat +
            β * discreteKLDiv (pYGivenX x) (downstreamCondLaw pX pYGivenX q xHat))) ≤
      extendedRateDistortionLagrangian pX dR pYGivenX pY lam β q := by
  have : Nonempty ιX := nonempty_of_sum_eq_one hpX_sum
  obtain ⟨x₀⟩ := ‹Nonempty ιX›
  have : Nonempty ιXHat := nonempty_of_sum_eq_one (hq_sum x₀)
  let r := channelMarginal pX q
  let condDec := downstreamCondLaw pX pYGivenX q
  let qNext := gibbsChannel r lam⁻¹
    (fun x xHat ↦ dR x xHat + β * discreteKLDiv (pYGivenX x) (condDec xHat))
  have hr_pos : ∀ xHat, 0 < r xHat := channelMarginal_pos hpX hq_pos
  have hr_sum : ∑ xHat, r xHat = 1 := sum_channelMarginal_eq_one hpX_sum hq_sum
  have hcondDec_pos : ∀ xHat y, 0 < condDec xHat y :=
    downstreamCondLaw_pos hpX hpYGivenX_pos hq_pos
  have hcondDec_sum : ∀ xHat, ∑ y, condDec xHat y = 1 := fun xHat ↦
    sum_downstreamCondLaw_eq_one pX hpYGivenX_sum q (hr_pos xHat).ne'
  have hqNext_nn : ∀ x xHat, 0 ≤ qNext x xHat :=
    gibbsChannel_nonneg (fun xHat ↦ (hr_pos xHat).le) lam⁻¹ _
  have hqNext_sum : ∀ x, ∑ xHat, qNext x xHat = 1 :=
    sum_gibbsChannel_eq_one hr_pos lam⁻¹ _
  have hstep1 := blahutArimoto_encoder_update_le
    hpX dR hpYGivenX_pos hpY hlam β hq_pos hq_sum hr_pos hcondDec_pos
  have hstep2 := (blahutArimoto_marginal_and_decoder_update_le
    (fun x ↦ (hpX x).le) hpX_sum dR (fun x y ↦ (hpYGivenX_pos x y).le) hpYGivenX_sum
    pY hlam.le hβ hqNext_nn hqNext_sum hr_pos hr_sum hcondDec_pos hcondDec_sum).2
  rw [blahutArimotoSurrogate_self] at hstep2
  have hstep0 := blahutArimotoSurrogate_self pX dR pYGivenX pY lam β q
  exact hstep2.trans (hstep1.trans_eq hstep0)

/-- **Fixed-decoder reduction (`arXiv:2201.10929v1`, Section III-B)**: for a fixed downstream
conditional decoder `condDec`, comparing `blahutArimotoSurrogate` across any two interior pairs
`(q₁, r₁)` and `(q₂, r₂)` reduces identically to comparing the classical rate–distortion
double-minimization objective with effective distortion
`dR x xHat + β * discreteKLDiv (pYGivenX x) (condDec xHat)`. -/
theorem blahutArimoto_fixed_decoder_reduction
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    (dR : ιX → ιXHat → ℝ)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX : ∀ x y, 0 < pYGivenX x y)
    {pY : ιY → ℝ} (hpY : ∀ y, 0 < pY y)
    (lam β : ℝ)
    {condDec : ιXHat → ιY → ℝ} (hcondDec_pos : ∀ xHat y, 0 < condDec xHat y)
    {q₁ q₂ : ιX → ιXHat → ℝ} (hq₁_pos : ∀ x xHat, 0 < q₁ x xHat)
    (hq₁_sum : ∀ x, ∑ xHat, q₁ x xHat = 1)
    (hq₂_pos : ∀ x xHat, 0 < q₂ x xHat)
    (hq₂_sum : ∀ x, ∑ xHat, q₂ x xHat = 1)
    {r₁ r₂ : ιXHat → ℝ} :
    blahutArimotoSurrogate pX dR pYGivenX pY lam β q₁ r₁ condDec ≤
      blahutArimotoSurrogate pX dR pYGivenX pY lam β q₂ r₂ condDec ↔
    lam * (channelMutualInfoSum pX q₁ + discreteKLDiv (channelMarginal pX q₁) r₁) +
      expectedDistortionKernel pX q₁
        (fun x xHat ↦ dR x xHat + β * discreteKLDiv (pYGivenX x) (condDec xHat)) ≤
    lam * (channelMutualInfoSum pX q₂ + discreteKLDiv (channelMarginal pX q₂) r₂) +
      expectedDistortionKernel pX q₂
        (fun x xHat ↦ dR x xHat + β * discreteKLDiv (pYGivenX x) (condDec xHat)) := by
  rw [blahutArimotoSurrogate_eq_rateDistortion_sub_const
      hpX dR hpYGivenX hpY lam β hq₁_pos hq₁_sum (r := r₁) hcondDec_pos,
    blahutArimotoSurrogate_eq_rateDistortion_sub_const
      hpX dR hpYGivenX hpY lam β hq₂_pos hq₂_sum (r := r₂) hcondDec_pos,
    sub_le_sub_iff_right]

end BlahutArimotoDescent

section NonVacuityWitness

/-- **Non-vacuity witness on `Bool × Bool`**: concrete non-degenerate instance with Euclidean
pixel distortion on `EuclideanSpace ℝ (Fin 2)` and asymmetric binary label kernel verifying joint
satisfiability of all Theorem 1 hypotheses (including open-simplex
optimality) and all coupled self-consistent equations. -/
theorem exists_bool_toscSr_stationary_witness :
    ∃ (img : Bool → EuclideanSpace ℝ (Fin 2)) (pX : Bool → ℝ) (dR : Bool → Bool → ℝ)
      (pYGivenX : Bool → Bool → ℝ) (pY : Bool → ℝ) (lam β : ℝ) (q : Bool → Bool → ℝ),
      (∀ x xHat, dR x xHat = pixelDistortion 2 (img x) (img xHat)) ∧
      dR false false < dR false true ∧
      pYGivenX false ≠ pYGivenX true ∧
      (∀ x, 0 < pX x) ∧ (∑ x, pX x = 1) ∧
      (∀ x y, 0 < pYGivenX x y) ∧ (∀ x, ∑ y, pYGivenX x y = 1) ∧
      (∀ y, pY y = ∑ x, pX x * pYGivenX x y) ∧
      0 < lam ∧ 0 < β ∧
      (∀ x xHat, 0 < q x xHat) ∧ (∀ x, ∑ xHat, q x xHat = 1) ∧
      (∀ᶠ M in 𝓝 q, (∀ x xHat, 0 < M x xHat) → (∀ x, ∑ xHat, M x xHat = 1) →
        extendedRateDistortionLagrangian pX dR pYGivenX pY lam β q ≤
          extendedRateDistortionLagrangian pX dR pYGivenX pY lam β M) ∧
      (∀ x xHat, q x xHat = gibbsChannel (channelMarginal pX q) lam⁻¹
        (effectiveSemanticDistortion pX dR pYGivenX β q) x xHat) ∧
      (∀ xHat, channelMarginal pX q xHat = ∑ x, pX x * q x xHat) ∧
      (∀ xHat y, downstreamCondLaw pX pYGivenX q xHat y =
        ∑ x, pYGivenX x y * ((q x xHat * pX x) / channelMarginal pX q xHat)) ∧
      (∀ x, 0 < ∑ xHat, channelMarginal pX q xHat *
        Real.exp (- lam⁻¹ * effectiveSemanticDistortion pX dR pYGivenX β q x xHat)) ∧
      (∀ xHat, ∑ y, downstreamCondLaw pX pYGivenX q xHat y = 1) := by
  let img : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then !₂[1, 0] else !₂[0, 0]
  let pX : Bool → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  let dR : Bool → Bool → ℝ := fun x xHat ↦ pixelDistortion 2 (img x) (img xHat)
  let pYGivenX : Bool → Bool → ℝ := fun x y ↦ if x = y then 3 / 4 else 1 / 4
  let pY : Bool → ℝ := fun y ↦ ∑ x, pX x * pYGivenX x y
  let β : ℝ := (2 : ℝ)⁻¹
  let lam : ℝ := (1 + (4 : ℝ)⁻¹ * Real.log (5 / 3)) / Real.log 3
  let q : Bool → Bool → ℝ := fun x xHat ↦ if x = xHat then 3 / 4 else 1 / 4
  have hdR_diag : ∀ x, dR x x = 0 := fun x ↦ (pixelDistortion_eq_zero_iff 2 (img x) (img x)).2 rfl
  have hdR_ft : dR false true = 1 := by
    dsimp only [dR]; rw [pixelDistortion_eq_sum_sq, Fin.sum_univ_two]; simp [img]
  have hdR_tf : dR true false = 1 := by
    dsimp only [dR]; rw [pixelDistortion_eq_sum_sq, Fin.sum_univ_two]; simp [img]
  have hpX_pos : ∀ x, 0 < pX x := fun _ ↦ by norm_num
  have hpX_sum : ∑ x, pX x = 1 := by simp [pX]
  have hpYGivenX_pos : ∀ x y, 0 < pYGivenX x y := fun x y ↦ by
    cases x <;> cases y <;> simp [pYGivenX]
  have hpYGivenX_sum : ∀ x, ∑ y, pYGivenX x y = 1 := fun x ↦ by
    rw [Fintype.sum_bool]; cases x <;> simp [pYGivenX] <;> norm_num
  have hpY_pos : ∀ y, 0 < pY y := fun y ↦ by
    dsimp only [pY]; rw [Fintype.sum_bool]; cases y <;> simp [pX, pYGivenX] <;> norm_num
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_le : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have hlog53_pos : 0 < Real.log (5 / 3) := Real.log_pos (by norm_num)
  have hlam_pos : 0 < lam := div_pos (by positivity) hlog3_pos
  have hβ_pos : 0 < β := by norm_num
  have hβ_le : β ≤ lam := by rw [le_div_iff₀ hlog3_pos]; linarith
  have hq_pos : ∀ x xHat, 0 < q x xHat := fun x xHat ↦ by
    cases x <;> cases xHat <;> simp [q]
  have hq_sum : ∀ x, ∑ xHat, q x xHat = 1 := fun x ↦ by
    rw [Fintype.sum_bool]; cases x <;> simp [q] <;> norm_num
  have hmarg_eq : ∀ xHat, channelMarginal pX q xHat = 2⁻¹ := fun xHat ↦ by
    rw [channelMarginal_def, Fintype.sum_bool]
    cases xHat <;> simp [pX, q] <;> norm_num
  have hcond_eq : ∀ xHat y, downstreamCondLaw pX pYGivenX q xHat y =
      if xHat = y then 5 / 8 else 3 / 8 := fun xHat y ↦ by
    rw [downstreamCondLaw_def, downstreamJointLaw_def, channelMarginal_def,
      Fintype.sum_bool, Fintype.sum_bool]
    cases xHat <;> cases y <;> simp [pX, pYGivenX, q] <;> norm_num
  have hdS_gap : ∀ x,
      effectiveSemanticDistortion pX dR pYGivenX β q x (!x) -
        effectiveSemanticDistortion pX dR pYGivenX β q x x =
      1 + (4 : ℝ)⁻¹ * Real.log (5 / 3) := fun x ↦ by
    simp_rw [effectiveSemanticDistortion_def, pointwiseSemanticDistortion_def,
      pointwiseTaskDistortion_eq_sum, Fintype.sum_bool, hcond_eq]
    have hlog_id :
        ((3 / 4 : ℝ) * Real.log ((3 / 4) / (3 / 8)) +
          (1 / 4 : ℝ) * Real.log ((1 / 4) / (5 / 8))) -
        ((3 / 4 : ℝ) * Real.log ((3 / 4) / (5 / 8)) +
          (1 / 4 : ℝ) * Real.log ((1 / 4) / (3 / 8))) =
        (2 : ℝ)⁻¹ * Real.log (5 / 3) := by
      rw [show ((3 / 4 : ℝ) / (3 / 8)) = 2 by norm_num,
        show ((1 / 4 : ℝ) / (5 / 8)) = 2 * 5⁻¹ by norm_num,
        show ((3 / 4 : ℝ) / (5 / 8)) = 2 * 3 * 5⁻¹ by norm_num,
        show ((1 / 4 : ℝ) / (3 / 8)) = 2 * 3⁻¹ by norm_num,
        show (5 / 3 : ℝ) = 5 * 3⁻¹ by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_inv,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_inv, Real.log_mul (by norm_num) (by norm_num), Real.log_inv,
        Real.log_mul (by norm_num) (by norm_num), Real.log_inv]
      ring
    cases x
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      rw [hdR_diag false, hdR_ft]
      dsimp only [pYGivenX, β]
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      linarith
    · simp only [Bool.not_true, Bool.true_eq_false, ↓reduceIte]
      rw [hdR_diag true, hdR_tf]
      dsimp only [pYGivenX, β]
      simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      linarith
  have hgibbs : ∀ x xHat, q x xHat = gibbsChannel (channelMarginal pX q) lam⁻¹
      (effectiveSemanticDistortion pX dR pYGivenX β q) x xHat := fun x xHat ↦ by
    have hexp_ratio :
        Real.exp (- lam⁻¹ * effectiveSemanticDistortion pX dR pYGivenX β q x (!x)) =
        Real.exp (- lam⁻¹ * effectiveSemanticDistortion pX dR pYGivenX β q x x) / 3 := by
      have harg : - lam⁻¹ * effectiveSemanticDistortion pX dR pYGivenX β q x (!x) =
          - lam⁻¹ * effectiveSemanticDistortion pX dR pYGivenX β q x x - Real.log 3 := by
        have hgap := hdS_gap x
        have hden_ne : (1 + (4 : ℝ)⁻¹ * Real.log (5 / 3)) ≠ 0 := by positivity
        calc - lam⁻¹ * effectiveSemanticDistortion pX dR pYGivenX β q x (!x)
            = - lam⁻¹ * effectiveSemanticDistortion pX dR pYGivenX β q x x -
                lam⁻¹ * (effectiveSemanticDistortion pX dR pYGivenX β q x (!x) -
                  effectiveSemanticDistortion pX dR pYGivenX β q x x) := by ring
          _ = - lam⁻¹ * effectiveSemanticDistortion pX dR pYGivenX β q x x - Real.log 3 := by
            rw [hgap]
            dsimp only [lam]
            rw [inv_div, div_mul_cancel₀ _ hden_ne]
      rw [harg, Real.exp_sub, Real.exp_log (by norm_num)]
    have hZ : (∑ xHat' : Bool, channelMarginal pX q xHat' *
        Real.exp (- lam⁻¹ * effectiveSemanticDistortion pX dR pYGivenX β q x xHat')) =
        (2 / 3 : ℝ) * Real.exp (- lam⁻¹ * effectiveSemanticDistortion pX dR pYGivenX β q x x) := by
      rw [Fintype.sum_bool, hmarg_eq false, hmarg_eq true]
      cases x <;> simp only [Bool.not_false, Bool.not_true] at hexp_ratio <;>
        rw [hexp_ratio] <;> ring
    have hE_ne :
        Real.exp (- lam⁻¹ * effectiveSemanticDistortion pX dR pYGivenX β q x x) ≠ 0 :=
      (Real.exp_pos _).ne'
    have hq_ff : q false false = 3 / 4 := rfl
    have hq_ft : q false true = 1 / 4 := rfl
    have hq_tf : q true false = 1 / 4 := rfl
    have hq_tt : q true true = 3 / 4 := rfl
    rw [gibbsChannel_def, hZ, hmarg_eq xHat]
    cases x <;> cases xHat <;> simp only [Bool.not_false, Bool.not_true] at hexp_ratio
    · rw [hq_ff]; field_simp; norm_num
    · rw [hq_ft, hexp_ratio]; field_simp; norm_num
    · rw [hq_tf, hexp_ratio]; field_simp; norm_num
    · rw [hq_tt]; field_simp; norm_num
  have hmin : ∀ᶠ M in 𝓝 q, (∀ x xHat, 0 < M x xHat) → (∀ x, ∑ xHat, M x xHat = 1) →
      extendedRateDistortionLagrangian pX dR pYGivenX pY lam β q ≤
        extendedRateDistortionLagrangian pX dR pYGivenX pY lam β M :=
    Eventually.of_forall fun M hM_pos hM_sum ↦
      toscSrLagrangian_le_of_selfConsistent hpX_pos dR hpYGivenX_pos hpYGivenX_sum
        hpY_pos hlam_pos hβ_le hq_pos hq_sum hgibbs hM_pos hM_sum
  have hsc := toscSr_selfConsistent_equations hpX_pos dR hpYGivenX_pos hpYGivenX_sum
    (fun _ ↦ rfl) hlam_pos β hq_pos hq_sum hmin
  refine ⟨img, pX, dR, pYGivenX, pY, lam, β, q,
    fun _ _ ↦ rfl,
    by rw [hdR_diag false, hdR_ft]; norm_num,
    fun h ↦ by have := congrFun h false; simp [pYGivenX] at this; norm_num at this,
    hpX_pos, hpX_sum, hpYGivenX_pos, hpYGivenX_sum, fun _ ↦ rfl, hlam_pos, hβ_pos,
    hq_pos, hq_sum, hmin, hsc⟩

end NonVacuityWitness

end Papers.arxiv_2201_10929

end
