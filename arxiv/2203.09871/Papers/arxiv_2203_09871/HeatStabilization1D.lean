module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lassi Paunonen, Jukka-Pekka Humaloja, "On
   Robust Regulation of PDEs: from Abstract Methods to PDE Controllers", arXiv:2203.09871 (v1),
   https://arxiv.org/abs/2203.09871v1, DOI: https://doi.org/10.1109/CDC51059.2022.9993119.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09871.HeatOutputInjection1D

/-!
# Explicit Stabilization and Transmission-Zero Analysis for the 1D Neumann Heat Equation

Constructive verification of `Assumption 2.1` (`FeedbackStabilizable`), `Remark 2.2`, and
`Assumption 2.3` (`NoTransmissionZeros`) for the 1D Neumann boundary-controlled, Dirichlet
boundary-observed heat equation on $\Omega = (a, b)$ (`a < b`) in Section 5
(`lines 785–787, 799–800`) of Paunonen and Humaloja (2022) (`arXiv:2203.09871v1`):

- Complete instantiation of `FeedbackStabilizable` (`heatFeedbackStabilizable1D`) combining
  rank-one distributed state feedback $K_0 \in \mathcal{L}(X, \mathbb{C}^1)$ and rank-one output
  injection $L \in \mathcal{L}(\mathbb{C}^1, X)$, stabilized transfer functions $P_K(\lambda)$,
  $P_{KI}(\lambda)$, and $P_L(\lambda)$, and full Weiss output-injection regularity from
  `HeatOutputInjection1D`.
- Imaginary-axis non-vanishing $p_K(\pm i \omega_0) \neq 0$ (`heatScalarPK1D_imaginary_ne_zero`)
  whenever $\gamma_0 \beta_0 > 0$ and $\gamma_k \beta_k \ge 0$ ($k \ge 1$), yielding
  `NoTransmissionZeros` (`heatNoTransmissionZeros1D` and `heatNoTransmissionZeros1D_symmetric`)
  for arbitrary exosystem frequencies $0 = \omega_0 < \omega_1 < \dots < \omega_q$.

## Main declarations

- `heatPKIProfile1D`, `heatTransferFunPKI1D`, `heatTransferFunPKI1D_spec`.
- `heatFeedbackStabilizable1D`.
- `heatScalarPK1D_imaginary_ne_zero`, `heatNoTransmissionZeros1D`,
  `heatNoTransmissionZeros1D_symmetric`.

## Source correspondence

Compiled source `PauHumCDC22-arXiv-ver2.tex` (`arXiv:2203.09871v1`):
- Section 5 (`lines 785–787, 799–800`): explicit bounded state-feedback and output-injection
  stabilization and absence of imaginary transmission zeros for the 1D Neumann heat equation.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2203_09871

/-- Riesz profile in $\ell^2(\mathbb{N}; \mathbb{C})$ representing $P_{KI}(\lambda)^*(1)$
for the 1D Neumann heat equation under $K_0$. -/
def heatPKIProfile1D (a b : ℝ) (hab : a < b) (ba bb ca cb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) (lambda : ℂ) : HeatState1D :=
  let mK := shiftedHeatMultiplier a b α hα
  let v := heatStateFeedbackMode a b hab ba bb α hα hα_lt
  have hc0 : 0 < min α ((Real.pi / (b - a)) ^ 2) := lt_min hα (pi_div_len_sq_pos hab)
  have hmem_inv := memℓp_inv_add_sq_bound hc0 (fun k _ ↦ shiftedHeatMultiplier_sq_bound hα k)
    (starRingEnd ℂ lambda)
  let c0_corr : ℂ := ∑' k : ℕ, (dirichletObsWeight a b ca cb k : ℂ) *
    (v k * ((lambda + (α : ℂ))⁻¹ - (lambda + (mK k : ℂ))⁻¹))
  ⟨fun k ↦ (if k = 0 then starRingEnd ℂ c0_corr else 0) +
      (dirichletObsWeight a b ca cb k : ℂ) * (starRingEnd ℂ lambda + (mK k : ℂ))⁻¹,
    Memℓp.add
      (by convert lp.memℓp (lp.single (p := 2) (0 : ℕ) (starRingEnd ℂ c0_corr : ℂ) : HeatState1D)
            using 1
          ext k; simp [lp.single_apply, Pi.single_apply])
      (mul_weight_memℓp (abs_dirichletObsWeight_le hab ca cb) hmem_inv)⟩

/-- Rank-one operator $P_{KI}(\lambda) = (C_\Lambda + D K_0) R(\lambda, A + B K_0)$
for the 1D Neumann heat equation. -/
def heatTransferFunPKI1D (a b : ℝ) (hab : a < b) (ba bb ca cb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) (lambda : ℂ) :
    HeatState1D →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
  (innerSL ℂ (heatPKIProfile1D a b hab ba bb ca cb α hα hα_lt lambda)).smulRight scalarOne

private theorem inner_heatPKIProfile1D (a b : ℝ) (hab : a < b) (ba bb ca cb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) (lambda : ℂ) (x : HeatState1D) :
    inner ℂ (heatPKIProfile1D a b hab ba bb ca cb α hα hα_lt lambda) x =
      (∑' k : ℕ, (dirichletObsWeight a b ca cb k : ℂ) *
          ((lambda + (shiftedHeatMultiplier a b α hα k : ℂ))⁻¹ * x k)) +
        x 0 * ∑' k : ℕ, (dirichletObsWeight a b ca cb k : ℂ) *
          (heatStateFeedbackMode a b hab ba bb α hα hα_lt k *
            ((lambda + (α : ℂ))⁻¹ -
              (lambda + (shiftedHeatMultiplier a b α hα k : ℂ))⁻¹)) := by
  let mK := shiftedHeatMultiplier a b α hα
  let v := heatStateFeedbackMode a b hab ba bb α hα hα_lt
  have hc0 : 0 < min α ((Real.pi / (b - a)) ^ 2) := lt_min hα (pi_div_len_sq_pos hab)
  have hmem_inv := memℓp_inv_add_sq_bound hc0 (fun k _ ↦ shiftedHeatMultiplier_sq_bound hα k)
    (starRingEnd ℂ lambda)
  let c0_corr : ℂ := ∑' k : ℕ, (dirichletObsWeight a b ca cb k : ℂ) *
    (v k * ((lambda + (α : ℂ))⁻¹ - (lambda + (mK k : ℂ))⁻¹))
  let g_inv : HeatState1D :=
    ⟨fun k ↦ (dirichletObsWeight a b ca cb k : ℂ) * (starRingEnd ℂ lambda + (mK k : ℂ))⁻¹,
      mul_weight_memℓp (abs_dirichletObsWeight_le hab ca cb) hmem_inv⟩
  have hp_eq : heatPKIProfile1D a b hab ba bb ca cb α hα hα_lt lambda =
      lp.single (p := 2) (0 : ℕ) (starRingEnd ℂ c0_corr) + g_inv := by
    ext k
    simp only [heatPKIProfile1D, g_inv, c0_corr, mK, v, lp.coeFn_add, Pi.add_apply,
      lp.single_apply, Pi.single_apply]
  have hsingle :
      inner ℂ (lp.single (p := 2) (0 : ℕ) (starRingEnd ℂ c0_corr)) x = x 0 * c0_corr := by
    rw [lp.inner_eq_tsum, tsum_eq_single 0]
    · simp [lp.single_apply, RCLike.inner_apply]
    · intro k hk; simp [lp.single_apply, hk]
  have hginv : inner ℂ g_inv x = ∑' k : ℕ, (dirichletObsWeight a b ca cb k : ℂ) *
      ((lambda + (mK k : ℂ))⁻¹ * x k) := by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    simp only [RCLike.inner_apply, g_inv, map_add, map_mul, Complex.conj_ofReal, map_inv₀,
      Complex.conj_conj]; ring
  rw [hp_eq, inner_add_left, hsingle, hginv, add_comm]

theorem heatTransferFunPKI1D_spec (a b : ℝ) (hab : a < b) (ba bb ca cb α : ℝ) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2)
    (G : HeatState1D →ₗ.[ℂ] HeatState1D)
    (hres : ∀ {mu : ℂ}, mu ∈ LinearPMap.resolventSet G → ∀ (z : HeatState1D) (k : ℕ),
      LinearPMap.resolvent G mu z k - LinearPMap.resolvent G mu z 0 *
        heatStateFeedbackMode a b hab ba bb α hα hα_lt k =
      (mu + (shiftedHeatMultiplier a b α hα k : ℂ))⁻¹ *
        (z k - z 0 * heatStateFeedbackMode a b hab ba bb α hα hα_lt k))
    (hdom : ∀ {mu : ℂ}, mu ∈ LinearPMap.resolventSet G →
      ∀ z : HeatState1D,
        LinearPMap.resolvent G mu z ∈ (heatObsLambda1D a b hab ca cb).domain)
    {lambda : ℂ} (hlambda : lambda ∈ LinearPMap.resolventSet G) (x : HeatState1D) :
    heatTransferFunPKI1D a b hab ba bb ca cb α hα hα_lt lambda x =
      heatObsLambda1D a b hab ca cb ⟨LinearPMap.resolvent G lambda x, hdom hlambda x⟩ := by
  let mK := shiftedHeatMultiplier a b α hα
  let v := heatStateFeedbackMode a b hab ba bb α hα hα_lt
  let y := LinearPMap.resolvent G lambda x
  have hy0 : y 0 = (lambda + (α : ℂ))⁻¹ * x 0 := by
    have h0 := hres hlambda x 0
    simp only [heatStateFeedbackMode_zero, shiftedHeatMultiplier_zero, mul_zero,
      sub_zero] at h0
    exact h0
  have hyk (k : ℕ) :
      y k = (lambda + (mK k : ℂ))⁻¹ * x k +
        x 0 * (v k * ((lambda + (α : ℂ))⁻¹ - (lambda + (mK k : ℂ))⁻¹)) := by
    have hk := hres hlambda x k; rw [hy0] at hk; linear_combination hk
  have hv_sum := summable_heatStateFeedbackMode a b hab ba bb α hα hα_lt
  have hc0 : 0 < min α ((Real.pi / (b - a)) ^ 2) := lt_min hα (pi_div_len_sq_pos hab)
  have hmem_inv := memℓp_inv_add_sq_bound hc0 (fun k _ ↦ shiftedHeatMultiplier_sq_bound hα k)
    (starRingEnd ℂ lambda)
  let g_inv : HeatState1D :=
    ⟨fun k ↦ (dirichletObsWeight a b ca cb k : ℂ) * (starRingEnd ℂ lambda + (mK k : ℂ))⁻¹,
      mul_weight_memℓp (abs_dirichletObsWeight_le hab ca cb) hmem_inv⟩
  have hsum_inv : Summable fun k : ℕ ↦
      (dirichletObsWeight a b ca cb k : ℂ) * ((lambda + (mK k : ℂ))⁻¹ * x k) := by
    refine (lp.summable_inner g_inv x).congr fun k ↦ ?_
    simp only [RCLike.inner_apply, g_inv, map_add, map_mul, Complex.conj_ofReal, map_inv₀,
      Complex.conj_conj]; ring
  have hsum_corr : Summable fun k : ℕ ↦
      (dirichletObsWeight a b ca cb k : ℂ) *
        (v k * ((lambda + (α : ℂ))⁻¹ - (lambda + (mK k : ℂ))⁻¹)) := by
    have hbdd : Summable fun k : ℕ ↦
        v k * ((lambda + (α : ℂ))⁻¹ - (lambda + (mK k : ℂ))⁻¹) := by
      have h2 : Summable fun k : ℕ ↦ v k * (lambda + (mK k : ℂ))⁻¹ := by
        refine (lp.summable_inner
          ⟨fun k ↦ (starRingEnd ℂ lambda + (mK k : ℂ))⁻¹, hmem_inv⟩ v).congr fun k ↦ ?_
        simp only [RCLike.inner_apply, map_add, Complex.conj_ofReal, map_inv₀, Complex.conj_conj]
      refine ((hv_sum.mul_right ((lambda + (α : ℂ))⁻¹)).sub h2).congr fun k ↦ ?_
      ring
    exact summable_dirichletObsWeight_mul hab ca cb hbdd
  simp only [heatTransferFunPKI1D, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  refine PiLp.ext fun i ↦ ?_; fin_cases i
  have hobs_lhs : (((inner ℂ (heatPKIProfile1D a b hab ba bb ca cb α hα hα_lt lambda) x) •
      scalarOne) 0) = inner ℂ (heatPKIProfile1D a b hab ba bb ca cb α hα hα_lt lambda) x := by
    rw [PiLp.smul_apply, scalarOne_apply, smul_eq_mul, mul_one]
  have hobs_rhs : (heatObsLambda1D a b hab ca cb ⟨y, hdom hlambda x⟩) 0 =
      ∑' k : ℕ, (dirichletObsWeight a b ca cb k : ℂ) * y k :=
    heatObsLambda1D_apply_zero a b hab ca cb ⟨y, hdom hlambda x⟩
  refine hobs_lhs.trans ((Eq.trans ?_ hobs_rhs.symm))
  rw [inner_heatPKIProfile1D, ← hsum_corr.tsum_mul_left,
    ← hsum_inv.tsum_add (hsum_corr.mul_left (x 0))]
  exact tsum_congr fun k ↦ by rw [hyk k]; ring

theorem heatOutputInjection_domain_le_obsLambda_aux (a b : ℝ) (hab : a < b)
    (ba bb ca cb α : ℝ) (hα : 0 < α) (hα_lt : α < (Real.pi / (b - a)) ^ 2) :
    ((conjSemigroup (lpDiagSemigroup (shiftedHeatMultiplier a b α hα))
      (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm).complexGenerator
      (conjSemigroup_isComplexLinear (lpDiagSemigroup_isComplexLinear _) _)).domain ≤
      (heatRegularSystem1D a b hab ba bb ca cb).obsLambda.domain := by
  intro x hx
  rw [conjSemigroup_mem_complexGenerator_domain_iff
    (lpDiagSemigroup_isComplexLinear (shiftedHeatMultiplier a b α hα)),
    lpDiagSemigroup_complexGenerator_eq, ContinuousLinearEquiv.symm_symm,
    mem_shiftedHeatGenerator_domain_iff] at hx
  have hxy : (fun k : ℕ ↦ x k) =
      (fun k : ℕ ↦ heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt x k) -
        (fun k : ℕ ↦ if k = 0 then heatOutputInjectionFunctional a b hab ca cb α hα hα_lt x
          else 0) :=
    funext fun k ↦ by by_cases hk : k = 0 <;> simp [hk]
  change Summable fun k ↦ x k
  exact hxy ▸ ((summable_of_mem_heatGenerator1D_domain hab hx).sub (summable_single_zero _))

/-- Explicit bounded state-feedback and output-injection stabilization (`Assumption 2.1`,
`\label{ass:StabAss}` and `Remark 2.2`, `lines 785–787, 799–800`) for the 1D Neumann heat
equation on $(a, b)$ whenever $b_a + b_b \neq 0$, $c_a + c_b \neq 0$, and
$0 < \alpha < (\pi/(b-a))^2$. -/
def heatFeedbackStabilizable1D (a b : ℝ) (hab : a < b) {ba bb ca cb α : ℝ}
    (hba : ba + bb ≠ 0) (hca : ca + cb ≠ 0) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) :
    FeedbackStabilizable (heatRegularSystem1D a b hab ba bb ca cb) where
  K0 := heatFeedback1D a b ba bb α
  L := heatOutputInjection1D a b ca cb α
  stateFeedbackSemigroup :=
    conjSemigroup (lpDiagSemigroup (shiftedHeatMultiplier a b α hα))
      (heatStateFeedbackEquiv1D a b hab ba bb α hα hα_lt).symm
  stateFeedback_isComplexLinear :=
    conjSemigroup_isComplexLinear (lpDiagSemigroup_isComplexLinear _) _
  stateFeedback_stable :=
    conjSemigroup_isExponentiallyStable ⟨1, -α, le_rfl, neg_lt_zero.mpr hα,
      lpDiagSemigroup_hasGrowthBound_of_le _ (shiftedHeatMultiplier_ge_alpha hα hα_lt)⟩ _
  stateFeedback_domain_le_obsLambda := by
    intro x hx
    rw [conjSemigroup_mem_complexGenerator_domain_iff
      (lpDiagSemigroup_isComplexLinear (shiftedHeatMultiplier a b α hα)),
      lpDiagSemigroup_complexGenerator_eq, ContinuousLinearEquiv.symm_symm,
      mem_shiftedHeatGenerator_domain_iff] at hx
    have hxy : (fun k : ℕ ↦ x k) =
        (fun k : ℕ ↦ heatStateFeedbackEquiv1D a b hab ba bb α hα hα_lt x k) +
          (fun k : ℕ ↦ x 0 * heatStateFeedbackMode a b hab ba bb α hα hα_lt k) :=
      funext fun k ↦ by simp
    change Summable fun k ↦ x k
    exact hxy ▸ ((summable_of_mem_heatGenerator1D_domain hab hx).add
      ((summable_heatStateFeedbackMode a b hab ba bb α hα hα_lt).mul_left (x 0)))
  stateFeedback_generator_weak := by
    intro x phi
    let eK := (heatStateFeedbackEquiv1D a b hab ba bb α hα hα_lt).symm
    have hx_diag : eK.symm (x : HeatState1D) ∈
        (lpDiagGenerator (shiftedHeatMultiplier a b α hα)).domain := by
      rw [← lpDiagSemigroup_complexGenerator_eq]
      exact (conjSemigroup_mem_complexGenerator_domain_iff
        (lpDiagSemigroup_isComplexLinear (shiftedHeatMultiplier a b α hα)) eK
        (x : HeatState1D)).mp x.property
    have hgen_x :
        (conjSemigroup (lpDiagSemigroup (shiftedHeatMultiplier a b α hα)) eK).complexGenerator
          (conjSemigroup_isComplexLinear (lpDiagSemigroup_isComplexLinear _) eK) x =
          eK ((lpDiagGenerator (shiftedHeatMultiplier a b α hα))
            ⟨eK.symm (x : HeatState1D), hx_diag⟩) := by
      rw [conjSemigroup_complexGenerator_apply
        (lpDiagSemigroup_isComplexLinear (shiftedHeatMultiplier a b α hα)),
        linearPMap_apply_eq (lpDiagSemigroup_complexGenerator_eq _) _
          ⟨eK.symm (x : HeatState1D), hx_diag⟩ rfl]
    have hβ0 : neumannControlWeight a b ba bb 0 ≠ 0 := neumannControlWeight_zero_ne_zero hab hba
    have hcoord (k : ℕ) :
        ((conjSemigroup (lpDiagSemigroup (shiftedHeatMultiplier a b α hα)) eK).complexGenerator
          (conjSemigroup_isComplexLinear (lpDiagSemigroup_isComplexLinear _) eK) x) k =
          -(neumannMultiplier a b k : ℂ) * (x : HeatState1D) k +
            (neumannControlWeight a b ba bb k : ℂ) *
              (heatFeedback1D a b ba bb α (x : HeatState1D) 0) := by
      rw [hgen_x]
      simp only [eK, ContinuousLinearEquiv.symm_symm, heatStateFeedbackEquiv1D_symm_apply,
        heatStateFeedbackEquiv1D_apply, lpDiagGenerator_apply, heatStateFeedbackMode_zero,
        mul_zero, sub_zero, heatFeedback1D_apply_zero]
      by_cases hk : k = 0
      · subst hk
        simp only [shiftedHeatMultiplier_zero, neumannMultiplier_zero, NNReal.coe_zero,
          Complex.ofReal_zero, neg_zero, zero_mul, zero_add]
        push_cast; field_simp [hβ0]; ring
      · rcases Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr hk) with ⟨k', rfl⟩
        have h1k : 1 + k' ≠ 0 := by omega
        simp only [shiftedHeatMultiplier_def, heatStateFeedbackMode_apply, heatModeReal_def, h1k,
          ↓reduceIte]
        have hsub : (neumannMultiplier a b (1 + k') : ℝ) - α ≠ 0 :=
          (sub_pos.mpr (lt_of_lt_of_le hα_lt (neumannMultiplier_ge_first h1k))).ne'
        have hsubC : (neumannMultiplier a b (1 + k') : ℂ) - (α : ℂ) ≠ 0 := by exact_mod_cast hsub
        push_cast
        rw [show (NNReal.toReal ⟨α, hα.le⟩ : ℂ) = (α : ℂ) from rfl]
        field_simp [hβ0, hsubC]; ring
    rw [lp.inner_eq_tsum]
    have hphiProp : (phi : HeatState1D) ∈
        ((heatSemigroup1D a b).complexGenerator
          (heatSemigroup1D_isComplexLinear a b)).adjoint.domain :=
      phi.property
    have hphiA : (phi : HeatState1D) ∈ (heatGenerator1D a b).adjoint.domain :=
      (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ (phi : HeatState1D) ∈ T.adjoint.domain)
        (heatSemigroup1D_complexGenerator_eq a b)).mp hphiProp
    let phiA : (heatGenerator1D a b).adjoint.domain := ⟨(phi : HeatState1D), hphiA⟩
    have hsum1 : Summable fun k : ℕ ↦
        star (-(neumannMultiplier a b k : ℂ) * (x : HeatState1D) k) * (phi : HeatState1D) k := by
      refine (lp.summable_inner (x : HeatState1D) ((heatGenerator1D a b).adjoint phiA)).congr
        fun k ↦ ?_
      simp only [RCLike.inner_apply, heatGenerator1D_adjoint_apply, Complex.star_def, map_mul,
        map_neg, Complex.conj_ofReal]; ring
    have hsum2 : Summable fun k : ℕ ↦
        star ((neumannControlWeight a b ba bb k : ℂ) *
          (heatFeedback1D a b ba bb α (x : HeatState1D) 0)) * (phi : HeatState1D) k := by
      have hadj := lpDiagGenerator_adjoint_eq (neumannMultiplier a b)
      have hmem : (phiA : HeatState1D) ∈ (heatGenerator1D a b).domain :=
        (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ (phiA : HeatState1D) ∈ T.domain)
          hadj).mp phiA.property
      have hphi_sum := summable_neumannControlWeight_mul hab ba bb
        (summable_of_mem_heatGenerator1D_domain hab hmem)
      refine (hphi_sum.mul_left (star (heatFeedback1D a b ba bb α (x : HeatState1D) 0))).congr
        fun k ↦ ?_
      simp [Complex.conj_ofReal]; ring
    have hmain : (∑' k : ℕ, ⟪((conjSemigroup (lpDiagSemigroup (shiftedHeatMultiplier a b α hα))
          eK).complexGenerator
        (conjSemigroup_isComplexLinear (lpDiagSemigroup_isComplexLinear _) eK) x) k,
        (phi : HeatState1D) k⟫_ℂ) =
        ∑' k : ℕ, (star (-(neumannMultiplier a b k : ℂ) * (x : HeatState1D) k) *
          (phi : HeatState1D) k + star ((neumannControlWeight a b ba bb k : ℂ) *
          (heatFeedback1D a b ba bb α (x : HeatState1D) 0)) * (phi : HeatState1D) k) :=
      tsum_congr fun k ↦ by
        rw [hcoord k, RCLike.inner_apply, map_add, ← RCLike.star_def]; ring
    rw [hmain, hsum1.tsum_add hsum2]; congr 1
    · rw [lp.inner_eq_tsum]; refine tsum_congr fun k ↦ ?_
      have hgenEq : (heatRegularSystem1D a b hab ba bb ca cb).generator = heatGenerator1D a b :=
        heatSemigroup1D_complexGenerator_eq a b
      have hadjEq : (heatRegularSystem1D a b hab ba bb ca cb).generator.adjoint =
          (heatGenerator1D a b).adjoint :=
        congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ T.adjoint) hgenEq
      have hadjk := congrArg (fun z : HeatState1D ↦ z k)
        (linearPMap_apply_eq hadjEq phi phiA rfl)
      simp only [RCLike.inner_apply, hadjk, heatGenerator1D_adjoint_apply, Complex.star_def,
        map_mul, map_neg, Complex.conj_ofReal]; ring
    · rw [heatRegularSystem1D_controlAdj, PiLp.inner_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, RCLike.inner_apply]
      change _ = heatControlAdj1D a b hab ba bb phiA 0 *
        (starRingEnd ℂ) ((heatFeedback1D a b ba bb α (x : HeatState1D)) 0)
      rw [heatControlAdj1D_apply_zero, mul_comm, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by simp [Complex.conj_ofReal]; ring
  transferFunPK := fun lambda ↦
    (heatScalarPK1D a b ba bb ca cb α lambda) •
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1))
  transferFunPK_spec := by
    intro lambda hlambda u0 x_lam hweak
    have hβ0 : neumannControlWeight a b ba bb 0 ≠ 0 := neumannControlWeight_zero_ne_zero hab hba
    have hden_all (k : ℕ) : lambda + (shiftedHeatMultiplier a b α hα k : ℂ) ≠ 0 :=
      conj_lpDiagSemigroup_resolvent_den_ne_zero (shiftedHeatMultiplier a b α hα)
        (heatStateFeedbackEquiv1D a b hab ba bb α hα hα_lt).symm hlambda k
    have hne_alpha : lambda + (α : ℂ) ≠ 0 := by
      simpa [shiftedHeatMultiplier_zero] using hden_all 0
    have hne_k (k : ℕ) (hk : k ≠ 0) :
        lambda + (neumannMultiplier a b k : ℂ) ≠ 0 := by
      simpa [shiftedHeatMultiplier_def, hk] using hden_all k
    have hmode_k (k : ℕ) :
        (lambda + (neumannMultiplier a b k : ℂ)) * x_lam k =
          (neumannControlWeight a b ba bb k : ℂ) *
            (u0 0 + heatFeedback1D a b ba bb α x_lam 0) :=
      heatWeakAdjoint_basis_coord hab hweak k
    have hx0 : x_lam 0 = (neumannControlWeight a b ba bb 0 : ℂ) *
        (lambda + (α : ℂ))⁻¹ * u0 0 := by
      have h0 := hmode_k 0
      simp only [neumannMultiplier_zero, NNReal.coe_zero, Complex.ofReal_zero, add_zero,
        heatFeedback1D_apply_zero] at h0
      have hmul : (lambda + (α : ℂ)) * x_lam 0 =
          (neumannControlWeight a b ba bb 0 : ℂ) * u0 0 := by
        calc (lambda + (α : ℂ)) * x_lam 0
            = lambda * x_lam 0 + (α : ℂ) * x_lam 0 := by ring
          _ = (neumannControlWeight a b ba bb 0 : ℂ) *
                (u0 0 + -((α / neumannControlWeight a b ba bb 0 : ℝ) : ℂ) * x_lam 0) +
                (α : ℂ) * x_lam 0 := by rw [h0]
          _ = (neumannControlWeight a b ba bb 0 : ℂ) * u0 0 := by
                push_cast; field_simp [hβ0]; ring
      calc x_lam 0
          = (lambda + (α : ℂ))⁻¹ *
              ((lambda + (α : ℂ)) * x_lam 0) :=
            (inv_mul_cancel_left₀ hne_alpha _).symm
        _ = (lambda + (α : ℂ))⁻¹ *
              ((neumannControlWeight a b ba bb 0 : ℂ) * u0 0) := by rw [hmul]
        _ = (neumannControlWeight a b ba bb 0 : ℂ) *
              (lambda + (α : ℂ))⁻¹ * u0 0 := by ring
    have hw_val : u0 0 + heatFeedback1D a b ba bb α x_lam 0 =
        (lambda * (lambda + (α : ℂ))⁻¹) * u0 0 := by
      simp only [heatFeedback1D_apply_zero, hx0]; push_cast; field_simp [hβ0, hne_alpha]; ring
    have hxk (k : ℕ) (hk : k ≠ 0) :
        x_lam k = (lambda * (lambda + (α : ℂ))⁻¹) *
          ((neumannControlWeight a b ba bb k : ℂ) *
            (lambda + (neumannMultiplier a b k : ℂ))⁻¹) * u0 0 := by
      have hk_eq := hmode_k k; rw [hw_val] at hk_eq
      calc x_lam k
          = (lambda + (neumannMultiplier a b k : ℂ))⁻¹ *
              ((lambda + (neumannMultiplier a b k : ℂ)) * x_lam k) :=
            (inv_mul_cancel_left₀ (hne_k k hk) _).symm
        _ = (lambda + (neumannMultiplier a b k : ℂ))⁻¹ *
              ((neumannControlWeight a b ba bb k : ℂ) *
                (lambda * (lambda + (α : ℂ))⁻¹ * u0 0)) := by
            rw [hk_eq]
        _ = (lambda * (lambda + (α : ℂ))⁻¹) *
              ((neumannControlWeight a b ba bb k : ℂ) *
                (lambda + (neumannMultiplier a b k : ℂ))⁻¹) * u0 0 := by ring
    have hsum_tail : Summable fun k : ℕ ↦
        if k = 0 then (0 : ℂ)
        else (dirichletObsWeight a b ca cb k : ℂ) *
          ((neumannControlWeight a b ba bb k : ℂ) *
            (lambda + (neumannMultiplier a b k : ℂ))⁻¹) := by
      have hs := summable_ite_zero_weight_mul_neumann_inv hab lambda
        (fun k ↦ dirichletObsWeight a b ca cb k * neumannControlWeight a b ba bb k)
        (fun k ↦ by
          rw [abs_mul]
          exact mul_le_mul (abs_dirichletObsWeight_le hab ca cb k)
            (abs_neumannControlWeight_le hab ba bb k) (abs_nonneg _) (by positivity))
      convert hs using 1; ext k; by_cases hk : k = 0 <;> simp [hk, mul_assoc]
    have hmem_obs : x_lam ∈ (heatRegularSystem1D a b hab ba bb ca cb).obsLambda.domain := by
      have htail_b := summable_ite_zero_weight_mul_neumann_inv hab lambda
        (neumannControlWeight a b ba bb) (abs_neumannControlWeight_le hab ba bb)
      have heq : (fun k : ℕ ↦ x_lam k) =
          (fun k : ℕ ↦ if k = 0 then x_lam 0 else 0) +
            ((lambda * (lambda + (α : ℂ))⁻¹) * u0 0) •
              (fun k : ℕ ↦ if k = 0 then (0 : ℂ)
               else (neumannControlWeight a b ba bb k : ℂ) *
                 (lambda + (neumannMultiplier a b k : ℂ))⁻¹) :=
        funext fun k ↦ by
          by_cases hk : k = 0
          · subst hk; simp
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk, ↓reduceIte, zero_add,
              hxk k hk]; ring
      change Summable fun k : ℕ ↦ x_lam k
      exact heq ▸ ((summable_single_zero (x_lam 0)).add (htail_b.mul_left _))
    refine ⟨hmem_obs, ?_⟩
    refine PiLp.ext fun i ↦ ?_
    rw [Fin.eq_zero i]
    simp only [smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
      smul_eq_mul, heatRegularSystem1D_obsLambda, heatRegularSystem1D_feedthrough,
      PiLp.add_apply, heatScalarPK1D_def]
    change (((dirichletObsWeight a b ca cb 0 * neumannControlWeight a b ba bb 0 : ℝ) : ℂ) *
        (lambda + (α : ℂ))⁻¹ +
      lambda * (lambda + (α : ℂ))⁻¹ *
        ∑' k : ℕ, if k = 0 then 0 else (dirichletObsWeight a b ca cb k : ℂ) *
          ((neumannControlWeight a b ba bb k : ℂ) *
            (lambda + (neumannMultiplier a b k : ℂ))⁻¹)) * u0 0 =
      heatObsLambda1D a b hab ca cb ⟨x_lam, hmem_obs⟩ 0 +
        (0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) _ 0
    rw [heatObsLambda1D_apply_zero, zero_apply, PiLp.zero_apply, add_zero,
      (summable_dirichletObsWeight_mul hab ca cb hmem_obs).tsum_eq_zero_add]
    simp only [hx0]
    have htsum_tail : (∑' k : ℕ, (dirichletObsWeight a b ca cb (k + 1) : ℂ) * x_lam (k + 1)) =
        ((lambda * (lambda + (α : ℂ))⁻¹) *
          ∑' k : ℕ, if k = 0 then 0
            else (dirichletObsWeight a b ca cb k : ℂ) *
              ((neumannControlWeight a b ba bb k : ℂ) *
                 (lambda + (neumannMultiplier a b k : ℂ))⁻¹)) * u0 0 := by
      rw [hsum_tail.tsum_eq_zero_add]
      simp only [↓reduceIte, zero_add, ← tsum_mul_left, ← tsum_mul_right]
      exact tsum_congr fun k ↦ by
        rw [hxk (k + 1) (Nat.succ_ne_zero k)]
        simp only [Nat.succ_ne_zero, ↓reduceIte]; ring
    rw [htsum_tail]; push_cast; ring
  transferFunPKI := heatTransferFunPKI1D a b hab ba bb ca cb α hα hα_lt
  transferFunPKI_spec := fun hlambda x ↦ by
    simp only [heatRegularSystem1D_obsLambda, heatRegularSystem1D_feedthrough, zero_apply,
      add_zero]
    exact heatTransferFunPKI1D_spec a b hab ba bb ca cb α hα hα_lt _
      (fun {mu} hmu z k ↦ by
        simpa only [ContinuousLinearEquiv.symm_symm, heatStateFeedbackEquiv1D_apply] using
          conj_lpDiagSemigroup_resolvent_apply (shiftedHeatMultiplier a b α hα)
            (heatStateFeedbackEquiv1D a b hab ba bb α hα hα_lt).symm hmu z k)
      (fun {mu} hmu y ↦ by
        have hy_dom := LinearPMap.resolvent_mem_domain hmu y
        rw [conjSemigroup_mem_complexGenerator_domain_iff
          (lpDiagSemigroup_isComplexLinear (shiftedHeatMultiplier a b α hα)),
          lpDiagSemigroup_complexGenerator_eq, ContinuousLinearEquiv.symm_symm,
          mem_shiftedHeatGenerator_domain_iff] at hy_dom
        set z := LinearPMap.resolvent _ mu y
        have hxy : (fun k : ℕ ↦ z k) =
            (fun k : ℕ ↦ heatStateFeedbackEquiv1D a b hab ba bb α hα hα_lt z k) +
              (fun k : ℕ ↦ z 0 * heatStateFeedbackMode a b hab ba bb α hα hα_lt k) :=
          funext fun k ↦ by simp
        change Summable fun k ↦ z k
        exact hxy ▸ ((summable_of_mem_heatGenerator1D_domain hab hy_dom).add
          ((summable_heatStateFeedbackMode a b hab ba bb α hα hα_lt).mul_left (z 0))))
      hlambda x
  outputInjectionSemigroup :=
    conjSemigroup (lpDiagSemigroup (shiftedHeatMultiplier a b α hα))
      (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm
  outputInjection_isComplexLinear :=
    conjSemigroup_isComplexLinear (lpDiagSemigroup_isComplexLinear _) _
  outputInjection_stable :=
    conjSemigroup_isExponentiallyStable ⟨1, -α, le_rfl, neg_lt_zero.mpr hα,
      lpDiagSemigroup_hasGrowthBound_of_le _ (shiftedHeatMultiplier_ge_alpha hα hα_lt)⟩ _
  outputInjection_domain_le_generator :=
    heatOutputInjection_domain_le_generator a b hab ba bb ca cb α hα hα_lt
  outputInjection_domain_le_obsLambda :=
    heatOutputInjection_domain_le_obsLambda_aux a b hab ba bb ca cb α hα hα_lt
  outputInjection_generator_apply := by
    intro x
    let eL := (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm
    let phi := heatOutputInjectionFunctional a b hab ca cb α hα hα_lt
    have hxProp : (x : HeatState1D) ∈
        ((heatSemigroup1D a b).complexGenerator (heatSemigroup1D_isComplexLinear a b)).domain :=
      x.property
    have hxA : (x : HeatState1D) ∈ (heatGenerator1D a b).domain :=
      (congrArg (fun T : HeatState1D →ₗ.[ℂ] HeatState1D ↦ (x : HeatState1D) ∈ T.domain)
        (heatSemigroup1D_complexGenerator_eq a b)).mp hxProp
    have hx_diag : eL.symm (x : HeatState1D) ∈
        (lpDiagGenerator (shiftedHeatMultiplier a b α hα)).domain :=
      Submodule.add_mem _ ((mem_shiftedHeatGenerator_domain_iff a b α hα _).mpr hxA)
        (Submodule.smul_mem _ _ (heatBasis1D_mem_lpDiagGenerator_domain _ 0))
    have hxL : (x : HeatState1D) ∈
        ((conjSemigroup (lpDiagSemigroup (shiftedHeatMultiplier a b α hα)) eL).complexGenerator
          (conjSemigroup_isComplexLinear
            (lpDiagSemigroup_isComplexLinear (shiftedHeatMultiplier a b α hα)) eL)).domain := by
      rw [conjSemigroup_mem_complexGenerator_domain_iff
        (lpDiagSemigroup_isComplexLinear (shiftedHeatMultiplier a b α hα)),
        lpDiagSemigroup_complexGenerator_eq]
      exact hx_diag
    refine ⟨hxL, ?_⟩
    rw [conjSemigroup_complexGenerator_apply
      (lpDiagSemigroup_isComplexLinear (shiftedHeatMultiplier a b α hα)),
      linearPMap_apply_eq (lpDiagSemigroup_complexGenerator_eq _) _
        ⟨eL.symm (x : HeatState1D), hx_diag⟩ rfl]
    have hγ0 : dirichletObsWeight a b ca cb 0 ≠ 0 := dirichletObsWeight_zero_ne_zero hab hca
    have hweight_eq (j : ℕ) :
        neumannControlWeight a b ca cb j = dirichletObsWeight a b ca cb j := rfl
    have hsum_x := summable_of_mem_heatGenerator1D_domain hab hxA
    have hphi_val : phi (x : HeatState1D) =
        -((α / dirichletObsWeight a b ca cb 0 : ℝ) : ℂ) *
          ∑' k : ℕ, if k = 0 then 0
            else ((dirichletObsWeight a b ca cb k : ℝ) /
              ((neumannMultiplier a b k : ℝ) - α) : ℝ) * (x : HeatState1D) k := by
      dsimp only [phi]; rw [heatOutputInjectionFunctional_def, innerSL_apply_apply,
        lp.inner_eq_tsum, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
      by_cases hk : k = 0
      · subst hk; simp
      · simp only [heatStateFeedbackMode_apply, heatModeReal_def, hk, ↓reduceIte,
          RCLike.inner_apply, Complex.conj_ofReal, hweight_eq]
        push_cast; field_simp [hγ0]
    have hphi_gen : phi ((lpDiagGenerator (shiftedHeatMultiplier a b α hα))
        ⟨eL.symm (x : HeatState1D), hx_diag⟩) =
        -((α / dirichletObsWeight a b ca cb 0 : ℝ) : ℂ) *
          ∑' k : ℕ, if k = 0 then 0
            else -(((dirichletObsWeight a b ca cb k * (neumannMultiplier a b k : ℝ)) /
              ((neumannMultiplier a b k : ℝ) - α) : ℝ) : ℂ) * (x : HeatState1D) k := by
      dsimp only [phi]; rw [heatOutputInjectionFunctional_def, innerSL_apply_apply,
        lp.inner_eq_tsum, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
      by_cases hk : k = 0
      · subst hk; simp
      · simp only [heatStateFeedbackMode_apply, heatModeReal_def, hk, ↓reduceIte,
          RCLike.inner_apply, Complex.conj_ofReal, lpDiagGenerator_apply,
          shiftedHeatMultiplier_def, eL, ContinuousLinearEquiv.symm_symm,
          heatOutputInjectionEquiv1D_apply, heatBasis1D_apply, mul_zero, add_zero, hweight_eq]
        push_cast; field_simp [hγ0]
    have hgen_eq : (heatRegularSystem1D a b hab ba bb ca cb).generator = heatGenerator1D a b :=
      heatSemigroup1D_complexGenerator_eq a b
    ext k; by_cases hk : k = 0
    · subst hk
      have hdiff_sum : Summable fun j : ℕ ↦
          if j = 0 then (0 : ℂ)
          else (dirichletObsWeight a b ca cb j : ℂ) * (x : HeatState1D) j := by
        have hs' := (summable_dirichletObsWeight_mul hab ca cb hsum_x).sub
          (summable_single_zero ((dirichletObsWeight a b ca cb 0 : ℂ) * (x : HeatState1D) 0))
        convert hs' using 1; ext j; by_cases hj : j = 0 <;> simp [hj]
      have hterm1 : Summable fun j : ℕ ↦
          if j = 0 then (0 : ℂ)
          else ((dirichletObsWeight a b ca cb j : ℝ) /
            ((neumannMultiplier a b j : ℝ) - α) : ℝ) * (x : HeatState1D) j := by
        convert (lp.summable_inner (heatStateFeedbackMode a b hab ca cb α hα hα_lt)
          (x : HeatState1D)).mul_left (-((dirichletObsWeight a b ca cb 0 / α : ℝ) : ℂ)) using 1
        ext j; by_cases hj : j = 0
        · simp [hj]
        · simp only [heatStateFeedbackMode_apply, heatModeReal_def, hj, ↓reduceIte,
            RCLike.inner_apply, Complex.conj_ofReal, hweight_eq]
          push_cast; field_simp [hγ0, hα.ne']
      have htsum_rel : (∑' j : ℕ, if j = 0 then (0 : ℂ)
          else -(((dirichletObsWeight a b ca cb j * (neumannMultiplier a b j : ℝ)) /
            ((neumannMultiplier a b j : ℝ) - α) : ℝ) : ℂ) * (x : HeatState1D) j) =
          -(∑' j : ℕ, if j = 0 then (0 : ℂ)
            else (dirichletObsWeight a b ca cb j : ℂ) * (x : HeatState1D) j) -
            (α : ℂ) * ∑' j : ℕ, if j = 0 then (0 : ℂ)
              else ((dirichletObsWeight a b ca cb j : ℝ) /
                ((neumannMultiplier a b j : ℝ) - α) : ℝ) * (x : HeatState1D) j := by
        have h1 : (-(∑' j : ℕ, if j = 0 then (0 : ℂ)
            else (dirichletObsWeight a b ca cb j : ℂ) * (x : HeatState1D) j) -
            (α : ℂ) * ∑' j : ℕ, if j = 0 then (0 : ℂ)
              else ((dirichletObsWeight a b ca cb j : ℝ) /
                ((neumannMultiplier a b j : ℝ) - α) : ℝ) * (x : HeatState1D) j) =
            ∑' j : ℕ, (-(if j = 0 then (0 : ℂ)
              else (dirichletObsWeight a b ca cb j : ℂ) * (x : HeatState1D) j) +
              -((α : ℂ) * (if j = 0 then (0 : ℂ)
                else ((dirichletObsWeight a b ca cb j : ℝ) /
                  ((neumannMultiplier a b j : ℝ) - α) : ℝ) * (x : HeatState1D) j))) := by
          rw [sub_eq_add_neg, ← tsum_neg, ← tsum_mul_left, ← tsum_neg,
            ← hdiff_sum.neg.tsum_add (hterm1.mul_left (α : ℂ)).neg]
        rw [h1]; refine tsum_congr fun j ↦ ?_; by_cases hj : j = 0
        · subst hj; simp
        · simp only [hj, ↓reduceIte]
          have hsub : (neumannMultiplier a b j : ℝ) - α ≠ 0 :=
            (sub_pos.mpr (lt_of_lt_of_le hα_lt (neumannMultiplier_ge_first hj))).ne'
          have hsubC : (neumannMultiplier a b j : ℂ) - (α : ℂ) ≠ 0 := by exact_mod_cast hsub
          push_cast; field_simp [hsubC]; ring
      have htsum_obs : (∑' j : ℕ, (dirichletObsWeight a b ca cb j : ℂ) * (x : HeatState1D) j) =
          (dirichletObsWeight a b ca cb 0 : ℂ) * (x : HeatState1D) 0 +
            ∑' j : ℕ, if j = 0 then (0 : ℂ)
              else (dirichletObsWeight a b ca cb j : ℂ) * (x : HeatState1D) j := by
        rw [(summable_dirichletObsWeight_mul hab ca cb hsum_x).tsum_eq_zero_add,
          hdiff_sum.tsum_eq_zero_add]; simp
      dsimp only [phi, eL] at hphi_val hphi_gen
      simp only [ContinuousLinearEquiv.symm_symm] at hphi_gen
      simp only [eL, ContinuousLinearEquiv.symm_symm, heatOutputInjectionEquiv1D_symm_apply,
        heatOutputInjectionEquiv1D_apply, lpDiagGenerator_apply, shiftedHeatMultiplier_zero,
        heatBasis1D_apply, ↓reduceIte, mul_one, heatRegularSystem1D_obsLambda,
        heatOutputInjection1D_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [heatObsLambda1D_apply_zero, hphi_val, hphi_gen,
        htsum_rel, htsum_obs, linearPMap_apply_eq hgen_eq x ⟨(x : HeatState1D), hxA⟩ rfl]
      simp only [heatGenerator1D_apply, neumannMultiplier_zero, NNReal.coe_zero,
        Complex.ofReal_zero, neg_zero, zero_mul, zero_add]
      push_cast; field_simp [hγ0]; ring
    · simp only [eL, ContinuousLinearEquiv.symm_symm, heatOutputInjectionEquiv1D_symm_apply,
        heatOutputInjectionEquiv1D_apply, lpDiagGenerator_apply, shiftedHeatMultiplier_def, hk,
        ↓reduceIte, heatBasis1D_apply, mul_zero, add_zero, sub_zero,
        heatOutputInjection1D_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [linearPMap_apply_eq hgen_eq x ⟨(x : HeatState1D), hxA⟩ rfl]
      simp [heatGenerator1D_apply]
  outputInjection_unforced_obs_l2 :=
    heatOutputInjection_unforced_obs_l2 a b hab ba bb ca cb α hα hα_lt
  outputInjection_stateInput_obs_l2 :=
    heatOutputInjection_stateInput_obs_l2 a b hab ba bb ca cb α hα hα_lt
  outputInjectionInputMap :=
    heatOutputInjectionInputMap1D a b hab ba bb ca cb α hα hα_lt
  outputInjectionInputMap_nonpos := fun {_} u ht ↦ by
    rw [heatOutputInjectionInputMap1D_def,
      (heatOutputInjectionDiagChannel1D a b hab ba bb ca cb α hα).inputMap_nonpos u ht, map_zero]
  outputInjectionInputMap_congr := fun {_ _ _} ht h ↦ by
    rw [heatOutputInjectionInputMap1D_def, heatOutputInjectionInputMap1D_def]
    exact congrArg _ ((heatOutputInjectionDiagChannel1D a b hab ba bb ca cb α hα).inputMap_congr
      ht h)
  outputInjectionInputMap_add := fun t {_ _} hu1 hu2 ↦ by
    rw [heatOutputInjectionInputMap1D_def, heatOutputInjectionInputMap1D_def,
      heatOutputInjectionInputMap1D_def,
      (heatOutputInjectionDiagChannel1D a b hab ba bb ca cb α hα).inputMap_add t hu1 hu2,
      map_add]
  outputInjectionInputMap_smul := fun t c {_} hu ↦ by
    rw [heatOutputInjectionInputMap1D_def, heatOutputInjectionInputMap1D_def,
      (heatOutputInjectionDiagChannel1D a b hab ba bb ca cb α hα).inputMap_smul t c hu,
      ContinuousLinearEquiv.map_smul]
  outputInjectionInputMap_cocycle := fun {s t u} hs ht hu ↦ by
    rw [heatOutputInjectionInputMap1D_def, heatOutputInjectionInputMap1D_def,
      heatOutputInjectionInputMap1D_def,
      (heatOutputInjectionDiagChannel1D a b hab ba bb ca cb α hα).inputMap_cocycle hs ht hu,
      map_add]
    refine congrArg₂ (· + ·) ?_ rfl
    exact (congrArg (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm
      (congrArg ((lpDiagSemigroup (shiftedHeatMultiplier a b α hα)).realOperator s)
        ((heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm.symm_apply_apply _).symm)).trans
      (conjSemigroup_realOperator (lpDiagSemigroup (shiftedHeatMultiplier a b α hα))
        (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm s _).symm
  outputInjectionInputMap_bound_unit := by
    let eL := (heatOutputInjectionEquiv1D a b hab ca cb α hα hα_lt).symm
    obtain ⟨C_in, hCin_nn, hb_in⟩ :=
      (heatOutputInjectionDiagChannel1D a b hab ba bb ca cb α hα).inputMap_bound_unit
    refine ⟨‖eL.toContinuousLinearMap‖ * C_in, mul_nonneg (norm_nonneg _) hCin_nn,
      fun {t u} ht ht1 hu ↦ ?_⟩
    have h1 := eL.toContinuousLinearMap.le_opNorm
      ((heatOutputInjectionDiagChannel1D a b hab ba bb ca cb α hα).inputMap t u)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow] at hsq
    calc ‖heatOutputInjectionInputMap1D a b hab ba bb ca cb α hα hα_lt t u‖ ^ 2
        ≤ ‖eL.toContinuousLinearMap‖ ^ 2 *
            (C_in ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2) :=
          hsq.trans (mul_le_mul_of_nonneg_left (hb_in ht ht1 hu) (sq_nonneg _))
      _ = (‖eL.toContinuousLinearMap‖ * C_in) ^ 2 * ∫ s in Ioc 0 t, ‖u s‖ ^ 2 := by ring
  outputInjectionInputMap_obs_weak :=
    heatOutputInjectionInputMap_obs_weak a b hab ba bb ca cb α hca hα hα_lt
  outputInjection_obsLambda_tendsto := fun x {_} hε ↦
    heatOutputInjection_obsLambda_tendsto a b hab ba bb ca cb α hα hα_lt
      (fun {_} hr z ↦ heatOutputInjection_domain_le_obsLambda_aux a b hab ba bb ca cb α hα hα_lt
        (LinearPMap.resolvent_mem_domain hr z))
      x hε
  transferFunPL := fun lambda ↦
    (heatScalarPK1D a b ba bb ca cb α lambda) •
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1))
  transferFunPL_spec := fun hlambda u0 x_lam hx hweak ↦
    heatTransferFunPL1D_spec a b hab ba bb ca cb α hca hα hα_lt hlambda u0 x_lam hx hweak
  transferFunPL_tendsto := fun u0 ↦ by
    have h0 : (heatRegularSystem1D a b hab ba bb ca cb).feedthrough u0 = 0 := rfl
    rw [h0]
    simpa only [smul_apply, ContinuousLinearMap.id_apply, zero_smul] using
      (heatScalarPK1D_tendsto_zero a b hab ba bb ca cb α hα).smul_const u0
  transferFunPL_bound_atTop := by
    obtain ⟨R0, hR0⟩ := (Metric.tendsto_atTop.mp
      (heatScalarPK1D_tendsto_zero a b hab ba bb ca cb α hα)) 1 zero_lt_one
    refine ⟨R0, 1, zero_le_one, fun r hr ↦ ?_⟩
    have hlt : ‖heatScalarPK1D a b ba bb ca cb α (r : ℂ)‖ ≤ 1 := by
      have hd := hR0 r hr
      rw [dist_zero_right] at hd
      exact hd.le
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, one_mul]
    calc ‖heatScalarPK1D a b ba bb ca cb α (r : ℂ)‖ * ‖u‖
        ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hlt (norm_nonneg u)
      _ = ‖u‖ := one_mul ‖u‖

@[simp]
theorem heatFeedbackStabilizable1D_transferFunPK (a b : ℝ) (hab : a < b) {ba bb ca cb α : ℝ}
    (hba : ba + bb ≠ 0) (hca : ca + cb ≠ 0) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) (lambda : ℂ) :
    (heatFeedbackStabilizable1D a b hab hba hca hα hα_lt).transferFunPK lambda =
      (heatScalarPK1D a b ba bb ca cb α lambda) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 1)) := rfl

/-- Non-vanishing of the stabilized scalar transfer function $p_K(\pm i \omega_0)$ along the
imaginary axis whenever $\gamma_0 \beta_0 > 0$ and $\gamma_k \beta_k \ge 0$ for all $k \ge 1$
(`Assumption 2.3`). -/
theorem heatScalarPK1D_imaginary_ne_zero {a b ba bb ca cb α : ℝ} (hab : a < b)
    (hα : 0 < α)
    (h0_pos : 0 < dirichletObsWeight a b ca cb 0 * neumannControlWeight a b ba bb 0)
    (hnonneg : ∀ k : ℕ, k ≠ 0 →
      0 ≤ dirichletObsWeight a b ca cb k * neumannControlWeight a b ba bb k)
    (ω₀ : ℝ) :
    heatScalarPK1D a b ba bb ca cb α ((ω₀ : ℂ) * Complex.I) ≠ 0 := by
  intro hp0
  let μ : ℂ := (ω₀ : ℂ) * Complex.I
  have hμ_re : μ.re = 0 := by simp [μ]
  have hμ_add_ne : μ + (α : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hμ_re] at this; linarith
  have hmul0 : (μ + (α : ℂ)) * heatScalarPK1D a b ba bb ca cb α ((ω₀ : ℂ) * Complex.I) = 0 := by
    rw [hp0, mul_zero]
  rw [heatScalarPK1D_def] at hmul0
  change (μ + (α : ℂ)) *
      (((dirichletObsWeight a b ca cb 0 * neumannControlWeight a b ba bb 0 : ℝ) : ℂ) *
        (μ + (α : ℂ))⁻¹ + (μ * (μ + (α : ℂ))⁻¹) *
        ∑' k : ℕ, if k = 0 then 0
          else (dirichletObsWeight a b ca cb k : ℂ) *
            ((neumannControlWeight a b ba bb k : ℂ) *
              (μ + (neumannMultiplier a b k : ℂ))⁻¹)) = 0 at hmul0
  have hcancel : (μ + (α : ℂ)) *
      (((dirichletObsWeight a b ca cb 0 * neumannControlWeight a b ba bb 0 : ℝ) : ℂ) *
        (μ + (α : ℂ))⁻¹ + (μ * (μ + (α : ℂ))⁻¹) *
        ∑' k : ℕ, if k = 0 then 0
          else (dirichletObsWeight a b ca cb k : ℂ) *
            ((neumannControlWeight a b ba bb k : ℂ) *
              (μ + (neumannMultiplier a b k : ℂ))⁻¹)) =
      ((dirichletObsWeight a b ca cb 0 * neumannControlWeight a b ba bb 0 : ℝ) : ℂ) +
        ∑' k : ℕ, if k = 0 then (0 : ℂ)
          else (dirichletObsWeight a b ca cb k : ℂ) *
            ((neumannControlWeight a b ba bb k : ℂ) *
              (μ * (μ + (neumannMultiplier a b k : ℂ))⁻¹)) := by
    rw [mul_add, ← mul_assoc, mul_comm (μ + (α : ℂ)) _, mul_assoc _ (μ + (α : ℂ)) _,
      mul_inv_cancel₀ hμ_add_ne, mul_one, ← mul_assoc,
      show (μ + (α : ℂ)) * (μ * (μ + (α : ℂ))⁻¹) = μ by
        rw [mul_comm (μ + (α : ℂ)) _, mul_assoc, inv_mul_cancel₀ hμ_add_ne, mul_one],
      ← tsum_mul_left]
    congr 1; refine tsum_congr fun k ↦ ?_; by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]; ring
  rw [hcancel] at hmul0
  have hsum_tail : Summable fun k : ℕ ↦
      if k = 0 then (0 : ℂ)
      else (dirichletObsWeight a b ca cb k : ℂ) *
        ((neumannControlWeight a b ba bb k : ℂ) *
          (μ * (μ + (neumannMultiplier a b k : ℂ))⁻¹)) := by
    have hs := summable_ite_zero_weight_mul_neumann_inv hab μ
      (fun k ↦ dirichletObsWeight a b ca cb k * neumannControlWeight a b ba bb k)
      (fun k ↦ by
        rw [abs_mul]
        exact mul_le_mul (abs_dirichletObsWeight_le hab ca cb k)
          (abs_neumannControlWeight_le hab ba bb k) (abs_nonneg _) (by positivity))
    convert hs.mul_left μ using 1; ext k; by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]; push_cast; ring
  have hre0 := congrArg Complex.re hmul0
  rw [add_re, ofReal_re, zero_re, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum_tail] at hre0
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ Complex.reCLM
      (if k = 0 then (0 : ℂ)
       else (dirichletObsWeight a b ca cb k : ℂ) *
         ((neumannControlWeight a b ba bb k : ℂ) *
           (μ * (μ + (neumannMultiplier a b k : ℂ))⁻¹))) := by
    intro k; by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, Complex.reCLM_apply]
      have hre_term : ((dirichletObsWeight a b ca cb k : ℂ) *
          ((neumannControlWeight a b ba bb k : ℂ) *
            (μ * (μ + (neumannMultiplier a b k : ℂ))⁻¹))).re =
          (dirichletObsWeight a b ca cb k * neumannControlWeight a b ba bb k) *
            (μ.im ^ 2 / Complex.normSq (μ + (neumannMultiplier a b k : ℂ))) := by
        rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
        congr 1
        simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.inv_re, Complex.inv_im, hμ_re]
        ring
      rw [hre_term]
      exact mul_nonneg (hnonneg k hk) (div_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
  have htsum_nonneg : 0 ≤ ∑' k : ℕ, Complex.reCLM
      (if k = 0 then (0 : ℂ)
       else (dirichletObsWeight a b ca cb k : ℂ) *
         ((neumannControlWeight a b ba bb k : ℂ) *
           (μ * (μ + (neumannMultiplier a b k : ℂ))⁻¹))) :=
    tsum_nonneg hterm_nonneg
  linarith

/-- Absence of transmission zeros at $\{\pm i\omega_k\}_{k=0}^q$ (`Assumption 2.3`) for the
stabilized 1D Neumann heat equation on $(a, b)$ (`a < b`). -/
theorem heatNoTransmissionZeros1D (a b : ℝ) (hab : a < b) {ba bb ca cb α : ℝ}
    (hba : ba + bb ≠ 0) (hca : ca + cb ≠ 0) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2)
    (h0_pos : 0 < dirichletObsWeight a b ca cb 0 * neumannControlWeight a b ba bb 0)
    (hnonneg : ∀ k : ℕ, k ≠ 0 →
      0 ≤ dirichletObsWeight a b ca cb k * neumannControlWeight a b ba bb k)
    {q : ℕ} (ω : ExosystemFrequencies q) :
    NoTransmissionZeros (heatFeedbackStabilizable1D a b hab hba hca hα hα_lt) ω := by
  have hsurj (ω₀ : ℝ) :
      Function.Surjective ((heatFeedbackStabilizable1D a b hab hba hca hα hα_lt).transferFunPK
        ((ω₀ : ℂ) * Complex.I)) := by
    have hne := heatScalarPK1D_imaginary_ne_zero hab hα h0_pos hnonneg ω₀
    intro y; refine ⟨(heatScalarPK1D a b ba bb ca cb α ((ω₀ : ℂ) * Complex.I))⁻¹ • y, ?_⟩
    rw [heatFeedbackStabilizable1D_transferFunPK]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hne, one_smul]
  refine ⟨le_rfl, fun k ↦ hsurj (ω.freq k), fun k ↦ ?_⟩
  have hneg : -((ω.freq k : ℂ) * Complex.I) = ((-ω.freq k : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hneg]; exact hsurj (-ω.freq k)

/-- Symmetric co-located boundary weights ($b_a = b_b \neq 0$, $c_a = c_b \neq 0$, $b_a c_a > 0$,
such as $b \equiv 1, c \equiv 1$ on $\{a, b\}$) satisfy `Assumption 2.3` (`NoTransmissionZeros`)
for all exosystem frequencies $0 = \omega_0 < \omega_1 < \dots < \omega_q$. -/
theorem heatNoTransmissionZeros1D_symmetric (a b : ℝ) (hab : a < b) {b0 c0 α : ℝ}
    (hb0 : b0 ≠ 0) (hc0 : c0 ≠ 0) (hbc0 : 0 < b0 * c0) (hα : 0 < α)
    (hα_lt : α < (Real.pi / (b - a)) ^ 2) {q : ℕ} (ω : ExosystemFrequencies q) :
    NoTransmissionZeros
      (heatFeedbackStabilizable1D a b hab (fun h : b0 + b0 = 0 ↦ hb0 (by linarith))
        (fun h : c0 + c0 = 0 ↦ hc0 (by linarith)) hα hα_lt) ω := by
  refine heatNoTransmissionZeros1D a b hab (fun h : b0 + b0 = 0 ↦ hb0 (by linarith))
    (fun h : c0 + c0 = 0 ↦ hc0 (by linarith)) hα hα_lt ?_ ?_ ω
  · rw [dirichletObsWeight_zero hab, neumannControlWeight_zero hab]
    have hsqrt : 0 < (Real.sqrt (b - a))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hab))
    have hmul : (c0 + c0) * (Real.sqrt (b - a))⁻¹ * ((b0 + b0) * (Real.sqrt (b - a))⁻¹) =
        4 * (b0 * c0) * ((Real.sqrt (b - a))⁻¹) ^ 2 := by ring
    rw [hmul]; positivity
  · intro k hk
    simp only [dirichletObsWeight_def, neumannControlWeight_def, neumannEigenfunction_left,
      neumannEigenfunction_right hab, hk, ↓reduceIte]
    have hmul : (c0 * Real.sqrt (2 / (b - a)) + c0 * (Real.sqrt (2 / (b - a)) * (-1 : ℝ) ^ k)) *
        (b0 * Real.sqrt (2 / (b - a)) + b0 * (Real.sqrt (2 / (b - a)) * (-1 : ℝ) ^ k)) =
        (b0 * c0) * (Real.sqrt (2 / (b - a)) * (1 + (-1 : ℝ) ^ k)) ^ 2 := by ring
    rw [hmul]; exact mul_nonneg hbc0.le (sq_nonneg _)

end Papers.arxiv_2203_09871
