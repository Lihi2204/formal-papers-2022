module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Zhao, Eric Chung, "Constraint energy
   minimizing generalized multiscale finite element method for convection diffusion equation",
   arXiv:2203.16035, https://arxiv.org/abs/2203.16035. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16035.Convergence

/-!
# A Priori Energy-Norm Error Estimate (Theorem 4.1)

This module formalizes Theorem 4.1 of Lina Zhao and Eric Chung, "Constraint energy minimizing
generalized multiscale finite element method for convection diffusion equation"
(`arXiv:2203.16035`), proving both the general error estimate in terms of `E(k)^{1/2} ‖ũ‖_s`
and the optimal `O(H Λ^{-1/2})` energy-norm convergence bound under logarithmic oversampling.

## Main declarations

* `Papers.arxiv_2203_16035.LocalSpectralSystem.eigenNormFactor`: maximum local auxiliary mode
  count `max_i l_i`, scale-invariant under arbitrary `s_i`-normalization of `φ_j^{(i)}`.
* `Papers.arxiv_2203_16035.LocalSpectralSystem.sNorm_energyProjection_le`: stability bound on
  `‖ũ‖_s` repairing the omitted convection term `-(β · ∇u, ũ)` in `paper2.tex:704, 708`.
* `Papers.arxiv_2203_16035.LocalSpectralSystem.energyNorm_weakSolution_sub_multiscaleSolution_le`:
  Theorem 4.1 general energy-norm error estimate (`paper2.tex:627-630`).
* `Papers.arxiv_2203_16035.LocalSpectralSystem.energyNorm_sub_multiscale_le_of_oversampling`:
  Theorem 4.1 optimal `O(H Λ^{-1/2})` convergence estimate under oversampling
  (`paper2.tex:639-641`).
* `Papers.arxiv_2203_16035.LocalSpectralSystem.exists_oversampling_optimal_convergence`:
  existence of logarithmic oversampling layer count `k = O(log(β₁ κ₁^{1/2} / (H κ₀^{1/2})))`
  achieving optimal `O(H Λ^{-1/2})` convergence (`paper2.tex:631-641`).

## Source correspondence

* `paper2.tex`:
  * Section 4, Theorem 4.1:
    `LocalSpectralSystem.sNorm_energyProjection_le`,
    `LocalSpectralSystem.energyNorm_weakSolution_sub_multiscaleSolution_le`,
    `LocalSpectralSystem.energyNorm_sub_multiscale_le_of_oversampling`,
    `LocalSpectralSystem.exists_oversampling_optimal_convergence`.

## Formalization Notes

* `paper2.tex:704, 708` (proof of Theorem 4.1): writes `a(ũ, ũ) = (f, ũ) - (β · ∇ũ, ũ) = (f, ũ)`
  (confusing `∇u` from `A(u, ũ) = a(u, ũ) + (β · ∇u, ũ) = (f, ũ)` with `∇ũ`), thereby omitting
  `-(β · ∇u, ũ)` and deriving `‖ũ‖_s ≤ H⁻¹ κ₁ κ₀⁻¹ β₁² ‖κ^{-1/2} |β|⁻¹ f‖_{L²(Ω)}` at line 708
  instead of `‖ũ‖_s ≤ H⁻¹ C_P² κ₁ κ₀⁻¹ β₁² (‖κ^{-1/2} |β|⁻¹ f‖_{L²(Ω)} + ‖κ^{-1/2} ∇u‖_{L²(Ω)})`.
  The final Theorem 4.1 bound (`paper2.tex:639-641`) already retains both terms and holds
  unconditionally; see `LocalSpectralSystem.sNorm_energyProjection_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_16035

open MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace Matrix

namespace LocalSpectralSystem

variable {P : ConvectionDiffusionPDE} {G : CoarseMeshHierarchy P} (S : LocalSpectralSystem P G)

/-- Mesh-independent maximum local auxiliary basis count `max_i l_i` (scale-invariant under
arbitrary `s_i`-normalization of `φ_j^{(i)}`). -/
def eigenNormFactor : ℝ :=
  Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero G.hnumCoarse.out)))
    fun i : Fin G.numCoarse ↦ (S.numModes i : ℝ)

theorem eigenNormFactor_nonneg : 0 ≤ S.eigenNormFactor :=
  le_trans (Nat.cast_nonneg _)
    (Finset.le_sup' (fun i : Fin G.numCoarse ↦ (S.numModes i : ℝ))
      (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero G.hnumCoarse.out⟩))

private lemma inv_sq_eq_rpow_neg_two {r : ℝ} (hr : 0 ≤ r) : r⁻¹ ^ 2 = r ^ (-2 : ℝ) := by
  rw [inv_pow, Real.rpow_neg hr, Real.rpow_two]

private lemma dot_self_eq_norm_sq_t41 (v : Domain2D) : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  rfl

private theorem sq_integral_mul_le_omega {A B : Domain2D → ℝ}
    (hA : Integrable (fun x ↦ A x ^ 2) (volume.restrict (P.Omega : Set Domain2D)))
    (hB : Integrable (fun x ↦ B x ^ 2) (volume.restrict (P.Omega : Set Domain2D)))
    (hAB : Integrable (fun x ↦ A x * B x) (volume.restrict (P.Omega : Set Domain2D))) :
    (∫ x in P.Omega, A x * B x) ^ 2 ≤
      (∫ x in P.Omega, A x ^ 2) * (∫ x in P.Omega, B x ^ 2) := by
  have hquad : ∀ t : ℝ,
      0 ≤ (∫ x in P.Omega, A x ^ 2) + 2 * t * (∫ x in P.Omega, A x * B x) +
        t ^ 2 * (∫ x in P.Omega, B x ^ 2) := by
    intro t
    have hint : (∫ x in P.Omega, (A x + t * B x) ^ 2) =
        (∫ x in P.Omega, A x ^ 2) + 2 * t * (∫ x in P.Omega, A x * B x) +
          t ^ 2 * (∫ x in P.Omega, B x ^ 2) := by
      calc
        (∫ x in P.Omega, (A x + t * B x) ^ 2) =
            ∫ x in P.Omega, (A x ^ 2 + 2 * t * (A x * B x)) + t ^ 2 * B x ^ 2 := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
          ring
        _ = (∫ x in P.Omega, (A x ^ 2 + 2 * t * (A x * B x))) +
              (∫ x in P.Omega, t ^ 2 * B x ^ 2) :=
          integral_add (hA.add (hAB.const_mul (2 * t))) (hB.const_mul (t ^ 2))
        _ = (∫ x in P.Omega, A x ^ 2) + 2 * t * (∫ x in P.Omega, A x * B x) +
              t ^ 2 * (∫ x in P.Omega, B x ^ 2) := by
          rw [integral_add hA (hAB.const_mul (2 * t)), integral_const_mul, integral_const_mul]
    rw [← hint]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hB0 : (∫ x in P.Omega, B x ^ 2) = 0
  · by_contra hne
    push Not at hne
    have hAB0 : (∫ x in P.Omega, A x * B x) ≠ 0 := by
      intro h0
      rw [h0, sq, zero_mul, hB0, mul_zero] at hne
      exact lt_irrefl 0 hne
    have hneg := hquad (-((∫ x in P.Omega, A x ^ 2) + 1) / (2 * (∫ x in P.Omega, A x * B x)))
    rw [hB0, mul_zero, add_zero] at hneg
    have halg : (∫ x in P.Omega, A x ^ 2) +
        2 * (-((∫ x in P.Omega, A x ^ 2) + 1) / (2 * (∫ x in P.Omega, A x * B x))) *
          (∫ x in P.Omega, A x * B x) = -1 := by
      field_simp [hAB0]
      ring
    linarith
  · have hB_pos : 0 < ∫ x in P.Omega, B x ^ 2 :=
      lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hB0)
    have hmin := hquad (-(∫ x in P.Omega, A x * B x) / (∫ x in P.Omega, B x ^ 2))
    have halg : (∫ x in P.Omega, B x ^ 2) * ((∫ x in P.Omega, A x ^ 2) +
        2 * (-(∫ x in P.Omega, A x * B x) / (∫ x in P.Omega, B x ^ 2)) *
          (∫ x in P.Omega, A x * B x) +
        (-(∫ x in P.Omega, A x * B x) / (∫ x in P.Omega, B x ^ 2)) ^ 2 *
          (∫ x in P.Omega, B x ^ 2)) =
        (∫ x in P.Omega, A x ^ 2) * (∫ x in P.Omega, B x ^ 2) -
          (∫ x in P.Omega, A x * B x) ^ 2 := by
      field_simp [hB_pos.ne']
      ring
    nlinarith

private def driftFactorA (P : ConvectionDiffusionPDE) (e : H10 P.Omega) (x : Domain2D) : ℝ :=
  Real.sqrt (P.kappa x) * ‖TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2) x‖

private def driftFactorB (P : ConvectionDiffusionPDE) (G : CoarseMeshHierarchy P)
    (d : H10 P.Omega) (x : Domain2D) : ℝ :=
  G.meshSize⁻¹ * Real.sqrt (P.kappa x) * ‖P.beta x‖ *
    |TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2) x|

private theorem integrable_energyA_sq (e : H10 P.Omega) :
    Integrable (fun x ↦ driftFactorA P e x ^ 2) (volume.restrict (P.Omega : Set Domain2D)) := by
  have h1 := TauCeti.PDE.integrable_energyIntegrand_jetField P.memLp_diffIntegrand
    (e : TauCeti.W1p volume P.Omega 2) (e : TauCeti.W1p volume P.Omega 2)
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
  have hk := le_trans P.kappa0_pos.le (P.hkappa_bounds x hxO).1
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    ConvectionDiffusionPDE.diffMatrix_apply, TauCeti.PDE.matrixBilinearForm_apply,
    TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    inner_zero_left, zero_mul, add_zero]
  dsimp only [driftFactorA]
  rw [mul_pow, Real.sq_sqrt hk, ← dot_self_eq_norm_sq_t41]
  simp only [dotProduct, Fin.sum_univ_two]
  ring

private theorem integrable_energyB_sq (d : H10 P.Omega) :
    Integrable (fun x ↦ driftFactorB P G d x ^ 2)
      (volume.restrict (P.Omega : Set Domain2D)) := by
  let C0 : ℝ := G.meshSize ^ (-2 : ℝ) * max P.kappa1 0 * max P.beta1 0 ^ 2
  have haes : AEStronglyMeasurable
      (fun x ↦ G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2)
      (volume.restrict (P.Omega : Set Domain2D)) :=
    (aestronglyMeasurable_const.mul P.hkappa_meas).mul (P.hbeta_meas.norm.pow 2)
  have hmul :=
    (Lp.memLp (TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2))).integrable_sq.bdd_mul
      (c := C0) haes (by
    filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
    have hk := P.hkappa_bounds x hxO
    have hb := P.hbeta_bounds x hxO
    have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hk.1
    have hH_nonneg : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : G.meshSize ^ (-2 : ℝ) * P.kappa x ≤ G.meshSize ^ (-2 : ℝ) * max P.kappa1 0 :=
      mul_le_mul_of_nonneg_left (le_trans hk.2 (le_max_left _ _)) hH_nonneg
    have h2 : ‖P.beta x‖ ^ 2 ≤ max P.beta1 0 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_trans hb.2 (le_max_left _ _)) 2
    exact mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hH_nonneg (le_max_right _ _)))
  refine hmul.congr ?_
  filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
  have hk := le_trans P.kappa0_pos.le (P.hkappa_bounds x hxO).1
  dsimp only [driftFactorB]
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hk, sq_abs, inv_sq_eq_rpow_neg_two G.hmeshSize.le]

private theorem integrable_energyAB (e d : H10 P.Omega) :
    Integrable (fun x ↦ driftFactorA P e x * driftFactorB P G d x)
      (volume.restrict (P.Omega : Set Domain2D)) := by
  have hprod :=
    (Lp.memLp (TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2))).norm.integrable_mul
      (Lp.memLp (TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2))).norm
  let C1 : ℝ := max P.kappa1 0 * (G.meshSize⁻¹ * max P.beta1 0)
  have haes : AEStronglyMeasurable
      (fun x ↦ P.kappa x * (G.meshSize⁻¹ * ‖P.beta x‖))
      (volume.restrict (P.Omega : Set Domain2D)) :=
    P.hkappa_meas.mul (aestronglyMeasurable_const.mul P.hbeta_meas.norm)
  refine (hprod.bdd_mul (c := C1) haes ?_).congr ?_
  · filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
    have hk := P.hkappa_bounds x hxO
    have hb := P.hbeta_bounds x hxO
    have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hk.1
    have hH_nonneg : 0 ≤ G.meshSize⁻¹ := inv_nonneg.mpr G.hmeshSize.le
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : P.kappa x ≤ max P.kappa1 0 := le_trans hk.2 (le_max_left _ _)
    have h2 : G.meshSize⁻¹ * ‖P.beta x‖ ≤ G.meshSize⁻¹ * max P.beta1 0 :=
      mul_le_mul_of_nonneg_left (le_trans hb.2 (le_max_left _ _)) hH_nonneg
    exact mul_le_mul h1 h2 (by positivity) (le_max_right _ _)
  · filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
    have hk := le_trans P.kappa0_pos.le (P.hkappa_bounds x hxO).1
    dsimp only [driftFactorA, driftFactorB, Pi.mul_apply]
    rw [Real.norm_eq_abs]
    calc
      P.kappa x * (G.meshSize⁻¹ * ‖P.beta x‖) *
          (‖TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2) x‖ *
            |TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2) x|) =
          (Real.sqrt (P.kappa x) * Real.sqrt (P.kappa x)) *
            (G.meshSize⁻¹ * ‖P.beta x‖ *
              ‖TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2) x‖ *
              |TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2) x|) := by
        rw [Real.mul_self_sqrt hk]; ring
      _ = _ := by ring

private theorem integrable_drift_val (e d : H10 P.Omega) :
    Integrable (fun x ↦
      (P.beta x ⬝ᵥ TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2) x) *
        TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2) x)
      (volume.restrict (P.Omega : Set Domain2D)) := by
  have h1 := TauCeti.PDE.integrable_energyIntegrand_jetField P.memLp_convDiffIntegrand
    (e : TauCeti.W1p volume P.Omega 2) (d : TauCeti.W1p volume P.Omega 2)
  have h2 := TauCeti.PDE.integrable_energyIntegrand_jetField P.memLp_diffIntegrand
    (e : TauCeti.W1p volume P.Omega 2) (d : TauCeti.W1p volume P.Omega 2)
  refine (h1.sub h2).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    ConvectionDiffusionPDE.diffMatrix_apply, TauCeti.PDE.matrixBilinearForm_apply,
    TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    inner_zero_left, zero_mul, add_zero, Pi.sub_apply]
  rw [real_inner_comm]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  ring

private theorem integral_driftFactorA_sq (e : H10 P.Omega) :
    (∫ x in P.Omega, driftFactorA P e x ^ 2) = P.energyNorm e ^ 2 := by
  rw [P.energyNorm_sq, P.diffBilin_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
  have hk := le_trans P.kappa0_pos.le (P.hkappa_bounds x hxO).1
  dsimp only [driftFactorA]
  rw [mul_pow, Real.sq_sqrt hk, ← dot_self_eq_norm_sq_t41]

private theorem integral_driftFactorB_sq (d : H10 P.Omega) :
    (∫ x in P.Omega, driftFactorB P G d x ^ 2) =
      S.sNorm (TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2)) ^ 2 := by
  rw [S.sNorm_sq, S.globalSBilin_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
  have hk := le_trans P.kappa0_pos.le (P.hkappa_bounds x hxO).1
  dsimp only [driftFactorB]
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hk, sq_abs,
    inv_sq_eq_rpow_neg_two G.hmeshSize.le]
  ring

/-- Drift Cauchy-Schwarz estimate `|∫_Ω (β · ∇e) d| ≤ H κ₀⁻¹ ‖e‖_a ‖d‖_s`. -/
private theorem abs_integral_beta_dot_grad_le (e d : H10 P.Omega) :
    |∫ x in P.Omega,
      (P.beta x ⬝ᵥ TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2) x) *
        TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2) x| ≤
      G.meshSize * P.kappa0⁻¹ * P.energyNorm e *
        S.sNorm (TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2)) := by
  have hA_sq := integral_driftFactorA_sq (P := P) e
  have hB_sq := integral_driftFactorB_sq S d
  have hA_int := integrable_energyA_sq (P := P) e
  have hB_int := integrable_energyB_sq (P := P) (G := G) d
  have hAB_int := integrable_energyAB (P := P) (G := G) e d
  have hdrift_int := integrable_drift_val (P := P) e d
  have habs_le : |∫ x in P.Omega,
      (P.beta x ⬝ᵥ TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2) x) *
        TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2) x| ≤
      (G.meshSize * P.kappa0⁻¹) * ∫ x in P.Omega, driftFactorA P e x * driftFactorB P G d x := by
    rw [← integral_const_mul]
    refine le_trans abs_integral_le_integral_abs
      (integral_mono_ae hdrift_int.norm (hAB_int.const_mul _) ?_)
    filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
    have hk := P.hkappa_bounds x hxO
    have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hk.1
    have hkinv : (P.kappa x)⁻¹ ≤ P.kappa0⁻¹ := inv_anti₀ P.kappa0_pos hk.1
    have hdot : |P.beta x ⬝ᵥ TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2) x| ≤
        ‖P.beta x‖ * ‖TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2) x‖ := by
      have h := abs_real_inner_le_norm (P.beta x)
        (TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2) x)
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
        Fin.sum_univ_two, mul_comm] using h
    change |(P.beta x ⬝ᵥ TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2) x) *
      TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2) x| ≤
      (G.meshSize * P.kappa0⁻¹) * (driftFactorA P e x * driftFactorB P G d x)
    rw [abs_mul]
    dsimp only [driftFactorA, driftFactorB]
    have h1 : |P.beta x ⬝ᵥ TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2) x| *
        |TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2) x| ≤
        (‖P.beta x‖ * ‖TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2) x‖) *
          |TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2) x| :=
      mul_le_mul_of_nonneg_right hdot (abs_nonneg _)
    have h2 : (‖P.beta x‖ * ‖TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2) x‖) *
        |TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2) x| =
        (G.meshSize * (P.kappa x)⁻¹) *
          ((Real.sqrt (P.kappa x) * ‖TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2) x‖) *
            (G.meshSize⁻¹ * Real.sqrt (P.kappa x) * ‖P.beta x‖ *
              |TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2) x|)) := by
      have hk_ne : P.kappa x ≠ 0 := (lt_of_lt_of_le P.kappa0_pos hk.1).ne'
      calc
        _ = (G.meshSize * G.meshSize⁻¹) * ((P.kappa x)⁻¹ * (Real.sqrt (P.kappa x) *
              Real.sqrt (P.kappa x))) *
              (‖P.beta x‖ * ‖TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2) x‖ *
                |TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2) x|) := by
          rw [mul_inv_cancel₀ G.hmeshSize.ne', Real.mul_self_sqrt hk_nonneg,
            inv_mul_cancel₀ hk_ne]
          ring
        _ = _ := by ring
    have hnonneg : 0 ≤
        (Real.sqrt (P.kappa x) * ‖TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2) x‖) *
          (G.meshSize⁻¹ * Real.sqrt (P.kappa x) * ‖P.beta x‖ *
            |TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2) x|) := by
      have := G.hmeshSize.le; positivity
    exact h1.trans (h2.symm ▸
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkinv G.hmeshSize.le) hnonneg)
  have hcs := sq_integral_mul_le_omega hA_int hB_int hAB_int
  rw [hA_sq, hB_sq] at hcs
  have hint_prod : (∫ x in P.Omega, driftFactorA P e x * driftFactorB P G d x) ≤
      P.energyNorm e * S.sNorm (TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2)) := by
    have hsq : (∫ x in P.Omega, driftFactorA P e x * driftFactorB P G d x) ^ 2 ≤
        (P.energyNorm e * S.sNorm (TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2))) ^ 2 := by
      rw [mul_pow]; exact hcs
    have hint_nonneg : 0 ≤ ∫ x in P.Omega, driftFactorA P e x * driftFactorB P G d x := by
      refine integral_nonneg fun _ ↦ ?_
      dsimp only [driftFactorA, driftFactorB]
      have := G.hmeshSize.le
      positivity
    rw [← Real.sqrt_sq hint_nonneg,
      ← Real.sqrt_sq (mul_nonneg (P.energyNorm_nonneg e) (S.sNorm_nonneg _))]
    exact Real.sqrt_le_sqrt hsq
  have hpre : 0 ≤ G.meshSize * P.kappa0⁻¹ := by
    have := G.hmeshSize.le; have := P.kappa0_pos.le; positivity
  calc
    |∫ x in P.Omega,
        (P.beta x ⬝ᵥ TauCeti.W1p.gradient (e : TauCeti.W1p volume P.Omega 2) x) *
          TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2) x| ≤
        (G.meshSize * P.kappa0⁻¹) * ∫ x in P.Omega, driftFactorA P e x * driftFactorB P G d x :=
      habs_le
    _ ≤ (G.meshSize * P.kappa0⁻¹) *
          (P.energyNorm e * S.sNorm (TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2))) :=
        mul_le_mul_of_nonneg_left hint_prod hpre
    _ = G.meshSize * P.kappa0⁻¹ * P.energyNorm e *
          S.sNorm (TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2)) := by ring

private theorem sNorm_sq_le_C_s_mul_norm_value_sq (hk1 : 0 ≤ P.kappa1)
    (u_tilde : H10 P.Omega) :
    S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) ^ 2 ≤
      G.meshSize ^ (-2 : ℝ) * P.kappa1 * P.beta1 ^ 2 *
        ‖TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)‖ ^ 2 := by
  let C_s : ℝ := G.meshSize ^ (-2 : ℝ) * P.kappa1 * P.beta1 ^ 2
  rw [S.sNorm_sq, S.globalSBilin_eq_integral]
  have hval_sq : (∫ x in P.Omega,
      TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2) x ^ 2) =
      ‖TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, sq]
  rw [← hval_sq, ← integral_const_mul]
  have hH_nonneg : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
  have hint1 : Integrable (fun x ↦ G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
      TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2) x *
        TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2) x)
      (volume.restrict (P.Omega : Set Domain2D)) := by
    have hcoeff : AEStronglyMeasurable
        (fun x ↦ G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2)
        (volume.restrict (P.Omega : Set Domain2D)) :=
      (aestronglyMeasurable_const.mul P.hkappa_meas).mul (P.hbeta_meas.norm.pow 2)
    refine ((Lp.memLp (TauCeti.W1p.value
        (u_tilde : TauCeti.W1p volume P.Omega 2))).integrable_sq.bdd_mul
        (c := C_s) hcoeff ?_).congr (Filter.Eventually.of_forall fun _ ↦ ?_)
    · filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
      have hk := P.hkappa_bounds x hxO
      have hb := P.hbeta_bounds x hxO
      have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hk.1
      rw [Real.norm_of_nonneg (by positivity)]
      dsimp only [C_s]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hk.2 hH_nonneg)
        (pow_le_pow_left₀ (norm_nonneg _) hb.2 2) (sq_nonneg _) (mul_nonneg hH_nonneg hk1)
    · ring
  have hint2 : Integrable
      (fun x ↦ C_s * TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2) x ^ 2)
      (volume.restrict (P.Omega : Set Domain2D)) :=
    (Lp.memLp (TauCeti.W1p.value
      (u_tilde : TauCeti.W1p volume P.Omega 2))).integrable_sq.const_mul C_s
  refine integral_mono_ae hint1 hint2 ?_
  filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
  have hk := P.hkappa_bounds x hxO
  have hb := P.hbeta_bounds x hxO
  have hsq : TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2) x *
      TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2) x =
      TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2) x ^ 2 := (sq _).symm
  rw [mul_assoc, hsq]
  have hcoeff_le : G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 ≤
      G.meshSize ^ (-2 : ℝ) * P.kappa1 * P.beta1 ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hk.2 hH_nonneg)
      (pow_le_pow_left₀ (norm_nonneg _) hb.2 2) (sq_nonneg _) (mul_nonneg hH_nonneg hk1)
  exact mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)

private theorem norm_value_sq_le_poincare_energyNorm_sq (u_tilde : H10 P.Omega) :
    ‖TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)‖ ^ 2 ≤
      P.poincareConst ^ 2 * P.kappa0⁻¹ * P.energyNorm u_tilde ^ 2 := by
  have hp := P.hpoincare u_tilde
  have hp2 : ‖TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)‖ ^ 2 ≤
      P.poincareConst ^ 2 *
        ‖TauCeti.W1p.gradient (u_tilde : TauCeti.W1p volume P.Omega 2)‖ ^ 2 := by
    nlinarith [norm_nonneg (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)),
      norm_nonneg (TauCeti.W1p.gradient (u_tilde : TauCeti.W1p volume P.Omega 2)),
      P.hpoincare_pos]
  have hk0 := P.kappa0_mul_norm_gradient_sq_le_diffBilin u_tilde
  rw [← P.energyNorm_sq] at hk0
  have hgrad : ‖TauCeti.W1p.gradient (u_tilde : TauCeti.W1p volume P.Omega 2)‖ ^ 2 ≤
      P.kappa0⁻¹ * P.energyNorm u_tilde ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀' P.kappa0_pos]
    exact hk0
  calc
    ‖TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)‖ ^ 2 ≤
        P.poincareConst ^ 2 *
          ‖TauCeti.W1p.gradient (u_tilde : TauCeti.W1p volume P.Omega 2)‖ ^ 2 := hp2
    _ ≤ P.poincareConst ^ 2 * (P.kappa0⁻¹ * P.energyNorm u_tilde ^ 2) :=
        mul_le_mul_of_nonneg_left hgrad (sq_nonneg _)
    _ = P.poincareConst ^ 2 * P.kappa0⁻¹ * P.energyNorm u_tilde ^ 2 := by ring

private theorem sNorm_energyProjection_aux
    (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) (u u_tilde : H10 P.Omega)
    (hu_eq : u = P.weakSolution f)
    (hut_eq : u_tilde = S.energyProjection (fun i j ↦ S.globalMultiscaleBasis i j) u) :
    S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) ≤
      G.meshSize⁻¹ * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2 *
        (P.weightedSourceNorm f + P.weightedGradNorm u) := by
  by_cases hne : (P.Omega : Set Domain2D).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hkappa1_pos : 0 < P.kappa1 :=
      lt_of_lt_of_le P.kappa0_pos (le_trans (P.hkappa_bounds x₀ hx₀).1 (P.hkappa_bounds x₀ hx₀).2)
    have hbeta1_pos : 0 < P.beta1 :=
      lt_of_lt_of_le P.beta0_pos (le_trans (P.hbeta_bounds x₀ hx₀).1 (P.hbeta_bounds x₀ hx₀).2)
    have hu_mem : u_tilde ∈
        S.globalMultiscaleSubmodule (fun i j ↦ S.globalMultiscaleBasis i j) := by
      rw [hut_eq]; exact S.energyProjection_mem _ u
    have ha_id : P.energyNorm u_tilde ^ 2 =
        (∫ x in P.Omega, f x * TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2) x) -
        (∫ x in P.Omega,
          (P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x) *
            TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2) x) := by
      have hspec : P.diffBilin u_tilde u_tilde = P.diffBilin u u_tilde := by
        conv_lhs => lhs; rw [hut_eq]
        exact S.energyProjection_spec _ u hu_mem
      have hw := P.weakSolution_spec f u_tilde
      rw [← hu_eq, P.convDiffBilin_eq_diffBilin_add] at hw
      rw [P.energyNorm_sq, hspec]
      linarith
    have ha_le : P.energyNorm u_tilde ^ 2 ≤
        G.meshSize * (P.weightedSourceNorm f + P.weightedGradNorm u) *
          S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) := by
      have h1 := le_abs_self
        (∫ x in P.Omega, f x * TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2) x)
      have h2 := neg_le_abs
        (∫ x in P.Omega,
          (P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x) *
            TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2) x)
      have hf := S.abs_integral_mul_le_weightedSourceNorm_mul_sNorm f u_tilde
      have hc := S.abs_integral_beta_dot_grad_mul_le_weightedGradNorm_mul_sNorm u u_tilde
      linarith
    have hC_s_nonneg : 0 ≤ G.meshSize ^ (-2 : ℝ) * P.kappa1 * P.beta1 ^ 2 := by
      have : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
      have := hkappa1_pos.le
      positivity
    have hs_le_ha : S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) ^ 2 ≤
        G.meshSize ^ (-2 : ℝ) * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2 *
          P.energyNorm u_tilde ^ 2 := by
      calc
        S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) ^ 2 ≤
            (G.meshSize ^ (-2 : ℝ) * P.kappa1 * P.beta1 ^ 2) *
              ‖TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)‖ ^ 2 :=
          sNorm_sq_le_C_s_mul_norm_value_sq S hkappa1_pos.le u_tilde
        _ ≤ (G.meshSize ^ (-2 : ℝ) * P.kappa1 * P.beta1 ^ 2) *
              (P.poincareConst ^ 2 * P.kappa0⁻¹ * P.energyNorm u_tilde ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_value_sq_le_poincare_energyNorm_sq u_tilde) hC_s_nonneg
        _ = G.meshSize ^ (-2 : ℝ) * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2 *
              P.energyNorm u_tilde ^ 2 := by ring
    let C_tot : ℝ :=
      G.meshSize⁻¹ * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2 *
        (P.weightedSourceNorm f + P.weightedGradNorm u)
    have hC_tot_nonneg : 0 ≤ C_tot := by
      dsimp only [C_tot]
      have : 0 ≤ G.meshSize⁻¹ := inv_nonneg.mpr G.hmeshSize.le
      have := hkappa1_pos.le
      have : 0 ≤ P.kappa0⁻¹ := inv_nonneg.mpr P.kappa0_pos.le
      have := hbeta1_pos.le
      have := P.weightedSourceNorm_nonneg f
      have := P.weightedGradNorm_nonneg u
      positivity
    by_cases hs0 : S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) = 0
    · rw [hs0]; exact hC_tot_nonneg
    · have hs_pos : 0 < S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) :=
        lt_of_le_of_ne (S.sNorm_nonneg _) (Ne.symm hs0)
      have hH_pow : G.meshSize ^ (-2 : ℝ) * G.meshSize = G.meshSize⁻¹ := by
        have h1 : G.meshSize ^ (-2 : ℝ) * G.meshSize ^ (1 : ℝ) = G.meshSize ^ (-1 : ℝ) := by
          rw [← Real.rpow_add G.hmeshSize]
          norm_num
        simpa only [Real.rpow_one, Real.rpow_neg_one] using h1
      have hpref_nonneg : 0 ≤
          G.meshSize ^ (-2 : ℝ) * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2 := by
        have : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
        have := hkappa1_pos.le
        have : 0 ≤ P.kappa0⁻¹ := inv_nonneg.mpr P.kappa0_pos.le
        have := hbeta1_pos.le
        positivity
      have hmul : S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) ^ 2 ≤
          C_tot * S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) := by
        calc
          S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) ^ 2 ≤
              G.meshSize ^ (-2 : ℝ) * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2 *
                P.energyNorm u_tilde ^ 2 := hs_le_ha
          _ ≤ G.meshSize ^ (-2 : ℝ) * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2 *
                (G.meshSize * (P.weightedSourceNorm f + P.weightedGradNorm u) *
                  S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2))) :=
              mul_le_mul_of_nonneg_left ha_le hpref_nonneg
          _ = (G.meshSize ^ (-2 : ℝ) * G.meshSize) * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ *
                P.beta1 ^ 2 * (P.weightedSourceNorm f + P.weightedGradNorm u) *
                S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) := by ring
          _ = C_tot * S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) := by
              rw [hH_pow]
      exact le_of_mul_le_mul_right
        (by dsimp only [C_tot] at hmul; simpa only [sq] using hmul) hs_pos
  · have hAE_empty : ∀ᵐ _ ∂volume.restrict (P.Omega : Set Domain2D), False := by
      filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
      exact hne ⟨x, hxO⟩
    have hs0 : S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) = 0 := by
      rw [S.sNorm_def, S.globalSBilin_eq_integral,
        integral_eq_zero_of_ae (hAE_empty.mono fun _ h ↦ False.elim h), Real.sqrt_zero]
    have hw1 : P.weightedSourceNorm f = 0 := by
      rw [← sq_eq_zero_iff, P.weightedSourceNorm_sq,
        integral_eq_zero_of_ae (hAE_empty.mono fun _ h ↦ False.elim h)]
    have hw2 : P.weightedGradNorm u = 0 := by
      rw [← sq_eq_zero_iff, P.weightedGradNorm_sq,
        integral_eq_zero_of_ae (hAE_empty.mono fun _ h ↦ False.elim h)]
    rw [hs0, hw1, hw2, add_zero, mul_zero]

/-- Sharp stability bound on `‖ũ‖_s` for the global multiscale energy projection
`ũ = P_{glo}(u)` of `u = weakSolution f`, including both the source term
`‖κ^{-1/2} |β|^{-1} f‖_{L²(Ω)}` and the convection term `‖κ^{-1/2} ∇u‖_{L²(Ω)}`
(repairing the omitted `-(β · ∇u, ũ)` term at `paper2.tex:704, 708`). -/
theorem sNorm_energyProjection_le
    (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.sNorm (TauCeti.W1p.value
      ((S.energyProjection (fun i j ↦ S.globalMultiscaleBasis i j) (P.weakSolution f) :
        H10 P.Omega) : TauCeti.W1p volume P.Omega 2)) ≤
      G.meshSize⁻¹ * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2 *
        (P.weightedSourceNorm f + P.weightedGradNorm (P.weakSolution f)) :=
  sNorm_energyProjection_aux S f (P.weakSolution f)
    (S.energyProjection (fun i j ↦ S.globalMultiscaleBasis i j) (P.weakSolution f)) rfl rfl

private theorem localSBilin_zero_left_t41 (i : Fin G.numCoarse)
    (v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) : S.localSBilin i 0 v = 0 := by
  rw [S.localSBilin_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
    (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with z hz
  rw [hz, Pi.zero_apply, mul_zero, zero_mul]

private theorem localSBilin_finsetSum_left_t41 {ι : Type*} (s : Finset ι)
    (i : Fin G.numCoarse) (f : ι → Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    (v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin i (∑ r ∈ s, f r) v = ∑ r ∈ s, S.localSBilin i (f r) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [localSBilin_zero_left_t41]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, S.localSBilin_add_left, ih, Finset.sum_insert ha]

private theorem localSBilin_finsetSum_right_t41 {ι : Type*} (s : Finset ι)
    (i : Fin G.numCoarse) (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    (f : ι → Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin i u (∑ r ∈ s, f r) = ∑ r ∈ s, S.localSBilin i u (f r) := by
  rw [S.localSBilin_comm, localSBilin_finsetSum_left_t41]
  exact Finset.sum_congr rfl fun r _ ↦ S.localSBilin_comm i (f r) u

/-- Bessel inequality `∑_j s_i(w, φ_j^{(i)})² / s_i(φ_j^{(i)}, φ_j^{(i)}) ≤ s_i(w, w)`. -/
private theorem sum_localSBilin_eigenfun_sq_div_le
    (i : Fin G.numCoarse) (w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    (∑ j : Fin (S.numModes i),
      S.localSBilin i w (S.eigenfunL2 i j) ^ 2 /
        S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)) ≤
      S.localSBilin i w w := by
  let p : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)) := S.localProj i w
  have hnonneg : 0 ≤ S.localSBilin i (w - p) (w - p) := S.localSBilin_self_nonneg i (w - p)
  have hwp : S.localSBilin i w p =
      ∑ j : Fin (S.numModes i),
        S.localSBilin i w (S.eigenfunL2 i j) ^ 2 /
          S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) := by
    dsimp only [p]
    rw [S.localProj_def, localSBilin_finsetSum_right_t41]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [S.localSBilin_comm, S.localSBilin_smul_left, S.localSBilin_comm i (S.eigenfunL2 i j) w]
    ring
  have hcoeff : ∀ j : Fin (S.numModes i),
      S.localSBilin i p (S.eigenfunL2 i j) = S.localSBilin i w (S.eigenfunL2 i j) := by
    intro j
    dsimp only [p]
    rw [S.localProj_def, localSBilin_finsetSum_left_t41, Finset.sum_eq_single j]
    · rw [S.localSBilin_smul_left]
      have hpos : 0 < S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) := by
        rw [S.localSBilin_eigenfunL2_eigenfunL2]
        simpa only [sq, mul_assoc] using S.heigenfun_norm_pos i j
      exact div_mul_cancel₀ _ hpos.ne'
    · intro r _ hrj
      rw [S.localSBilin_smul_left]
      have horth : S.localSBilin i (S.eigenfunL2 i r) (S.eigenfunL2 i j) = 0 := by
        rw [S.localSBilin_eigenfunL2_eigenfunL2]
        simpa only [mul_assoc] using S.heigenfun_orth i hrj
      rw [horth, mul_zero]
    · intro hm
      exact absurd (Finset.mem_univ j) hm
  have hpp : S.localSBilin i p p =
      ∑ j : Fin (S.numModes i),
        S.localSBilin i w (S.eigenfunL2 i j) ^ 2 /
          S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) := by
    conv_lhs => lhs; rw [show p = S.localProj i w from rfl, S.localProj_def]
    rw [localSBilin_finsetSum_left_t41]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [S.localSBilin_smul_left, S.localSBilin_comm i (S.eigenfunL2 i j) p, hcoeff j]
    ring
  have hexp : S.localSBilin i (w - p) (w - p) =
      S.localSBilin i w w - 2 * S.localSBilin i w p + S.localSBilin i p p := by
    rw [S.localSBilin_sub_left, S.localSBilin_comm i w (w - p), S.localSBilin_sub_left,
      S.localSBilin_comm i p (w - p), S.localSBilin_sub_left, S.localSBilin_comm i p w]
    ring
  linarith

private theorem energyNorm_finset_sum_smul_le {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (e : ι → H10 P.Omega) :
    P.energyNorm (∑ j ∈ s, a j • e j) ≤ ∑ j ∈ s, |a j| * P.energyNorm (e j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : P.diffBilin (0 : H10 P.Omega) 0 = 0 := P.diffBilin_zero_left 0
    rw [P.energyNorm_def, h0, Real.sqrt_zero]
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact le_trans (P.energyNorm_add_le _ _)
      (add_le_add (le_of_eq (P.energyNorm_smul _ _)) ih)

private theorem energyNorm_blockError_alg {n : ℕ} {a : Fin n → ℝ} {s_sq e_sq : Fin n → ℝ}
    {sw dec tot : ℝ}
    (hs_pos : ∀ j, 0 < s_sq j)
    (hdec : ∀ j, e_sq j ≤ dec * (s_sq j)⁻¹)
    (hbessel : (∑ j : Fin n, a j ^ 2 / s_sq j) ≤ sw)
    (hdec_nonneg : 0 ≤ dec)
    (hsw_nonneg : 0 ≤ sw)
    (hcard : (n : ℝ) ≤ tot)
    {lhs : ℝ} (hlhs_nonneg : 0 ≤ lhs)
    (hlhs_le : lhs ≤ ∑ j : Fin n, |a j| * Real.sqrt (e_sq j))
    (he_nonneg : ∀ j, 0 ≤ e_sq j) :
    lhs ^ 2 ≤ sw * (dec * tot) := by
  have htri : lhs ≤ ∑ j : Fin n,
      (|a j| / Real.sqrt (s_sq j)) * (Real.sqrt (s_sq j) * Real.sqrt (e_sq j)) := by
    refine hlhs_le.trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hne : Real.sqrt (s_sq j) ≠ 0 := (Real.sqrt_pos.mpr (hs_pos j)).ne'
    rw [← mul_assoc, div_mul_cancel₀ _ hne]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun j ↦ |a j| / Real.sqrt (s_sq j))
    (fun j ↦ Real.sqrt (s_sq j) * Real.sqrt (e_sq j))
  have hsum1 : (∑ j : Fin n, (|a j| / Real.sqrt (s_sq j)) ^ 2) ≤ sw := by
    have heq : (∑ j : Fin n, (|a j| / Real.sqrt (s_sq j)) ^ 2) =
        ∑ j : Fin n, a j ^ 2 / s_sq j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_pow, sq_abs, Real.sq_sqrt (hs_pos j).le]
    exact heq ▸ hbessel
  have hsum2 : (∑ j : Fin n, (Real.sqrt (s_sq j) * Real.sqrt (e_sq j)) ^ 2) ≤ dec * tot := by
    have h1 : (∑ j : Fin n, (Real.sqrt (s_sq j) * Real.sqrt (e_sq j)) ^ 2) ≤
        ∑ _j : Fin n, dec := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hs_pos j).le, Real.sq_sqrt (he_nonneg j)]
      calc
        s_sq j * e_sq j ≤ s_sq j * (dec * (s_sq j)⁻¹) :=
          mul_le_mul_of_nonneg_left (hdec j) (hs_pos j).le
        _ = dec := by rw [mul_left_comm, mul_inv_cancel₀ (hs_pos j).ne', mul_one]
    have hconst : (∑ _j : Fin n, dec) = dec * (n : ℝ) := by
      simp [mul_comm]
    exact h1.trans (hconst ▸ mul_le_mul_of_nonneg_left hcard hdec_nonneg)
  calc
    lhs ^ 2 ≤ (∑ j : Fin n,
        (|a j| / Real.sqrt (s_sq j)) * (Real.sqrt (s_sq j) * Real.sqrt (e_sq j))) ^ 2 :=
      pow_le_pow_left₀ hlhs_nonneg htri 2
    _ ≤ (∑ j : Fin n, (|a j| / Real.sqrt (s_sq j)) ^ 2) *
        (∑ j : Fin n, (Real.sqrt (s_sq j) * Real.sqrt (e_sq j)) ^ 2) := hcs
    _ ≤ sw * (dec * tot) :=
      mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsw_nonneg

private theorem value_h10_sub_t41 (u v : H10 P.Omega) :
    TauCeti.W1p.value ((u - v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) -
        TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) := by
  rw [Submodule.coe_sub]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_sub (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))
      (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)

private theorem energyNorm_cellError_sq_le
    {k : ℕ} (hk : 2 ≤ k) (u_tilde : H10 P.Omega)
    (c : (i : Fin G.numCoarse) → Fin (S.numModes i) → ℝ)
    (hc_eq : ∀ (i : Fin G.numCoarse) (j : Fin (S.numModes i)),
      c i j = S.localSBilin i
        (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) (S.eigenfunL2 i j))
    (i : Fin G.numCoarse) :
    P.energyNorm (∑ j : Fin (S.numModes i),
      c i j • (S.globalMultiscaleBasis i j - S.localMultiscaleBasis i j k)) ^ 2 ≤
    S.localSBilin i (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2))
      (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) *
      (S.decayFactor k * S.eigenNormFactor) := by
  let s_sq (j : Fin (S.numModes i)) : ℝ :=
    S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)
  let e_sq (j : Fin (S.numModes i)) : ℝ :=
    P.energyNorm (S.globalMultiscaleBasis i j - S.localMultiscaleBasis i j k) ^ 2
  have hs_pos : ∀ j, 0 < s_sq j := by
    intro j
    change 0 < S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)
    rw [S.localSBilin_eigenfunL2_eigenfunL2]
    simpa only [sq, mul_assoc] using S.heigenfun_norm_pos i j
  have hdec : ∀ j, e_sq j ≤ S.decayFactor k * (s_sq j)⁻¹ :=
    fun j ↦ S.energyNorm_globalMultiscaleBasis_sub_local_sq_le i j hk
  have hbessel : (∑ j : Fin (S.numModes i), c i j ^ 2 / s_sq j) ≤
      S.localSBilin i (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2))
        (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) := by
    simpa only [s_sq, hc_eq i] using
      sum_localSBilin_eigenfun_sq_div_le S i
        (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2))
  have hcard : (S.numModes i : ℝ) ≤ S.eigenNormFactor :=
    Finset.le_sup' (fun m : Fin G.numCoarse ↦ (S.numModes m : ℝ)) (Finset.mem_univ i)
  have hlhs_le : P.energyNorm (∑ j : Fin (S.numModes i),
      c i j • (S.globalMultiscaleBasis i j - S.localMultiscaleBasis i j k)) ≤
      ∑ j : Fin (S.numModes i), |c i j| * Real.sqrt (e_sq j) := by
    have htri := energyNorm_finset_sum_smul_le Finset.univ (c i)
      (fun j ↦ S.globalMultiscaleBasis i j - S.localMultiscaleBasis i j k)
    refine htri.trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [show Real.sqrt (e_sq j) =
        P.energyNorm (S.globalMultiscaleBasis i j - S.localMultiscaleBasis i j k) from
      Real.sqrt_sq (P.energyNorm_nonneg _)]
  exact energyNorm_blockError_alg hs_pos hdec hbessel (S.decayFactor_nonneg k)
    (S.localSBilin_self_nonneg i (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)))
    hcard (P.energyNorm_nonneg _) hlhs_le (fun _ ↦ sq_nonneg _)

private theorem energyNorm_basisErrorSum_le_aux
    {k : ℕ} (hk : 2 ≤ k) (u u_tilde : H10 P.Omega)
    (hker : u - u_tilde ∈ S.auxKernel) :
    let c : (i : Fin G.numCoarse) → Fin (S.numModes i) → ℝ :=
      fun i j ↦ S.localSBilin i
        (TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2)) (S.eigenfunL2 i j)
    P.energyNorm (S.basisErrorSum k c) ≤
      Real.sqrt (4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
        G.overlapConst * S.eigenNormFactor) *
        ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
        S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) := by
  intro c
  have hc_eq : ∀ (i : Fin G.numCoarse) (j : Fin (S.numModes i)),
      c i j = S.localSBilin i
        (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) (S.eigenfunL2 i j) := by
    intro i j
    have horth := S.localSBilin_eigenfun_eq_zero_of_mem_auxKernel hker i j
    rw [value_h10_sub_t41, S.localSBilin_sub_left] at horth
    dsimp only [c]
    linarith
  have hcell_sq := fun i ↦ energyNorm_cellError_sq_le S hk u_tilde c hc_eq i
  have hlem44 := S.energyNorm_basisErrorSum_sq_le k c
  let C_44 : ℝ :=
    4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) * G.overlapConst * ((k : ℝ) + 1) ^ 2
  have hC_44_nonneg : 0 ≤ C_44 := by
    dsimp only [C_44]
    have := S.rightInverseConst_pos.le
    have : 0 ≤ S.spectralGap⁻¹ := inv_nonneg.mpr S.hspectralGap_pos.le
    have := G.hoverlap_pos.le
    positivity
  have hpre_nonneg : 0 ≤ 4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
      G.overlapConst * S.eigenNormFactor := by
    have := S.rightInverseConst_pos.le
    have : 0 ≤ S.spectralGap⁻¹ := inv_nonneg.mpr S.hspectralGap_pos.le
    have := G.hoverlap_pos.le
    have := S.eigenNormFactor_nonneg
    positivity
  have htot_sq : P.energyNorm (S.basisErrorSum k c) ^ 2 ≤
      (Real.sqrt (4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
        G.overlapConst * S.eigenNormFactor) *
        ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
        S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2))) ^ 2 := by
    calc
      P.energyNorm (S.basisErrorSum k c) ^ 2 ≤
          C_44 * ∑ i : Fin G.numCoarse,
            P.energyNorm (∑ j : Fin (S.numModes i),
              c i j • (S.globalMultiscaleBasis i j - S.localMultiscaleBasis i j k)) ^ 2 := hlem44
      _ ≤ C_44 * ∑ i : Fin G.numCoarse,
            S.localSBilin i (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2))
              (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) *
              (S.decayFactor k * S.eigenNormFactor) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcell_sq i) hC_44_nonneg
      _ = C_44 * (S.decayFactor k * S.eigenNormFactor) *
            S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) ^ 2 := by
          rw [← Finset.sum_mul, ← S.globalSBilin_def, ← S.sNorm_sq]; ring
      _ = (4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
            G.overlapConst * S.eigenNormFactor) *
            ((k : ℝ) + 1) ^ 2 * S.decayFactor k *
            S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) ^ 2 := by
          dsimp only [C_44]; ring
      _ = (Real.sqrt (4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
            G.overlapConst * S.eigenNormFactor) *
            ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
            S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2))) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hpre_nonneg,
            Real.sq_sqrt (S.decayFactor_nonneg k)]
  have hrhs_nonneg : 0 ≤
      Real.sqrt (4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
        G.overlapConst * S.eigenNormFactor) *
        ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
        S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) := by
    have := S.sNorm_nonneg (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2))
    positivity
  rw [← Real.sqrt_sq (P.energyNorm_nonneg _), ← Real.sqrt_sq hrhs_nonneg]
  exact Real.sqrt_le_sqrt htot_sq

private lemma h10_sub_eq_add_sub_t41 (a b c : H10 P.Omega) :
    a - c = (a - b) + (b - c) := by
  apply Subtype.ext
  simp only [Submodule.coe_sub, AddMemClass.coe_add]
  abel

private theorem energyProjection_sub_localSum_eq_basisErrorSum
    (k : ℕ) (u : H10 P.Omega) :
    let c : (i : Fin G.numCoarse) → Fin (S.numModes i) → ℝ :=
      fun i j ↦ S.localSBilin i
        (TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2)) (S.eigenfunL2 i j)
    S.energyProjection (fun i j ↦ S.globalMultiscaleBasis i j) u -
        (∑ i : Fin G.numCoarse, ∑ j : Fin (S.numModes i),
          c i j • S.localMultiscaleBasis i j k) =
      S.basisErrorSum k c := by
  intro c
  have hsp := S.energyProjection_eq_globalBasisExpansion S.globalMultiscaleBasis_spec u
  have hglo_eq :
      S.energyProjection (fun i j ↦ S.globalMultiscaleBasis i j) u =
        ∑ i : Fin G.numCoarse, ∑ j : Fin (S.numModes i),
          c i j • S.globalMultiscaleBasis i j :=
    hsp.trans (S.globalBasisExpansion_def (fun i j ↦ S.globalMultiscaleBasis i j) u)
  rw [hglo_eq]
  apply Subtype.ext
  simp only [S.basisErrorSum_def, Submodule.coe_sub, Submodule.coe_sum, SetLike.val_smul,
    smul_sub, Finset.sum_sub_distrib]

private theorem cea_energyNorm_aux (u u_ms v : H10 P.Omega)
    (hgal : P.convDiffBilin (u - u_ms) (v - u_ms) = 0) :
    P.energyNorm (u - u_ms) ≤
      P.energyNorm (u - v) +
        G.meshSize * P.kappa0⁻¹ *
          S.sNorm (TauCeti.W1p.value ((u - v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2)) := by
  by_cases he0 : P.energyNorm (u - u_ms) = 0
  · rw [he0]
    have : 0 ≤ G.meshSize * P.kappa0⁻¹ := by
      have := G.hmeshSize.le; have := P.kappa0_pos.le; positivity
    have := P.energyNorm_nonneg (u - v)
    have := S.sNorm_nonneg (TauCeti.W1p.value
      ((u - v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
    positivity
  · have he_pos : 0 < P.energyNorm (u - u_ms) :=
      lt_of_le_of_ne (P.energyNorm_nonneg _) (Ne.symm he0)
    have hsplit : u - u_ms = (u - v) + (v - u_ms) := h10_sub_eq_add_sub_t41 u v u_ms
    have h1 : P.convDiffBilin (u - u_ms) (u - u_ms) =
        P.convDiffBilin (u - u_ms) ((u - v) + (v - u_ms)) :=
      congrArg (P.convDiffBilin (u - u_ms)) hsplit
    have h2 : P.convDiffBilin (u - u_ms) ((u - v) + (v - u_ms)) =
        P.convDiffBilin (u - u_ms) (u - v) + P.convDiffBilin (u - u_ms) (v - u_ms) :=
      P.convDiffBilin_add_right (u - u_ms) (u - v) (v - u_ms)
    have hconv_id : P.convDiffBilin (u - u_ms) (u - u_ms) =
        P.convDiffBilin (u - u_ms) (u - v) := by
      linarith [h1, h2, hgal]
    have hid : P.energyNorm (u - u_ms) ^ 2 =
        P.diffBilin (u - u_ms) (u - v) +
          ∫ x in P.Omega,
            (P.beta x ⬝ᵥ TauCeti.W1p.gradient ((u - u_ms : H10 P.Omega) :
              TauCeti.W1p volume P.Omega 2) x) *
              TauCeti.W1p.value ((u - v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) x :=
      (P.energyNorm_sq (u - u_ms)).trans
        ((P.convDiffBilin_self_eq_diffBilin (u - u_ms)).symm.trans
          (hconv_id.trans (P.convDiffBilin_eq_diffBilin_add (u - u_ms) (u - v))))
    have ha := (le_abs_self (P.diffBilin (u - u_ms) (u - v))).trans
      (P.abs_diffBilin_le_energyNorm (u - u_ms) (u - v))
    have hb := (le_abs_self _).trans (abs_integral_beta_dot_grad_le S (u - u_ms) (u - v))
    have hsq : P.energyNorm (u - u_ms) ^ 2 ≤
        (P.energyNorm (u - v) +
          G.meshSize * P.kappa0⁻¹ *
            S.sNorm (TauCeti.W1p.value
              ((u - v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))) *
          P.energyNorm (u - u_ms) := by
      calc
        P.energyNorm (u - u_ms) ^ 2 =
            P.diffBilin (u - u_ms) (u - v) +
              ∫ x in P.Omega,
                (P.beta x ⬝ᵥ TauCeti.W1p.gradient ((u - u_ms : H10 P.Omega) :
                  TauCeti.W1p volume P.Omega 2) x) *
                  TauCeti.W1p.value ((u - v : H10 P.Omega) :
                    TauCeti.W1p volume P.Omega 2) x := hid
        _ ≤ P.energyNorm (u - u_ms) * P.energyNorm (u - v) +
              G.meshSize * P.kappa0⁻¹ * P.energyNorm (u - u_ms) *
                S.sNorm (TauCeti.W1p.value
                  ((u - v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2)) := add_le_add ha hb
        _ = (P.energyNorm (u - v) +
              G.meshSize * P.kappa0⁻¹ *
                S.sNorm (TauCeti.W1p.value
                  ((u - v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))) *
              P.energyNorm (u - u_ms) := by ring
    exact le_of_mul_le_mul_right ((sq _).symm.trans_le hsq) he_pos

private theorem sNorm_le_spectralGap_energyNorm {w : H10 P.Omega} (hw : w ∈ S.auxKernel) :
    S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) ≤
      S.spectralGap ^ (-(1 / 2 : ℝ)) * P.energyNorm w := by
  have hsq := S.sNorm_sq_le_inv_spectralGap_mul_energyNorm_sq hw
  have hlam_nonneg : 0 ≤ S.spectralGap ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg S.hspectralGap_pos.le _
  have hlam_sq : (S.spectralGap ^ (-(1 / 2 : ℝ))) ^ 2 = S.spectralGap⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul S.hspectralGap_pos.le]
    norm_num [Real.rpow_neg_one]
  have hsq2 : S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) ^ 2 ≤
      (S.spectralGap ^ (-(1 / 2 : ℝ)) * P.energyNorm w) ^ 2 := by
    rw [mul_pow, hlam_sq]
    exact hsq
  nlinarith [S.sNorm_nonneg (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)),
    P.energyNorm_nonneg w, mul_nonneg hlam_nonneg (P.energyNorm_nonneg w)]

private theorem theorem41_alg
    {err uv uut utv W su hc lamInv hlam cb0 kfac cb : ℝ}
    (hcea : err ≤ uv + hc * (lamInv * uv))
    (hauv : uv ≤ uut + utv)
    (hlem41 : uut ≤ hlam * W)
    (hbasis : utv ≤ cb0 * kfac * su)
    (hcb1 : 1 ≤ cb) (hcb2 : cb0 ≤ cb)
    (hhc : 0 ≤ hc) (hlamInv : 0 ≤ lamInv) (hkfac : 0 ≤ kfac) (hsu : 0 ≤ su)
    (hlem_nonneg : 0 ≤ hlam * W) :
    err ≤ cb * ((1 + hc * lamInv) * (hlam * W) + (1 + hc * lamInv) * kfac * su) := by
  have hpre : 0 ≤ 1 + hc * lamInv := by positivity
  calc
    err ≤ uv + hc * (lamInv * uv) := hcea
    _ = (1 + hc * lamInv) * uv := by ring
    _ ≤ (1 + hc * lamInv) * (uut + utv) := mul_le_mul_of_nonneg_left hauv hpre
    _ ≤ (1 + hc * lamInv) * (1 * (hlam * W) + cb * (kfac * su)) := by
      refine mul_le_mul_of_nonneg_left (add_le_add (by linarith) ?_) hpre
      exact hbasis.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hcb2 (mul_nonneg hkfac hsu))
    _ ≤ (1 + hc * lamInv) * (cb * (hlam * W) + cb * (kfac * su)) := by
      refine mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hcb1 hlem_nonneg) le_rfl) hpre
    _ = cb * ((1 + hc * lamInv) * (hlam * W) + (1 + hc * lamInv) * kfac * su) := by ring

private theorem energyNorm_weakSolution_sub_multiscaleSolution_aux
    {k : ℕ} (hk : 2 ≤ k)
    (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    (u u_tilde u_ms : H10 P.Omega)
    (c : (i : Fin G.numCoarse) → Fin (S.numModes i) → ℝ)
    (v : H10 P.Omega)
    (hu_eq : u = P.weakSolution f)
    (hut_eq : u_tilde = S.energyProjection (fun i j ↦ S.globalMultiscaleBasis i j) u)
    (hums_eq : u_ms = S.multiscaleSolution (fun i j ↦ S.localMultiscaleBasis i j k) f)
    (hc_eq : c = fun i j ↦ S.localSBilin i
      (TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2)) (S.eigenfunL2 i j))
    (hv_eq : v = ∑ i : Fin G.numCoarse, ∑ j : Fin (S.numModes i),
      c i j • S.localMultiscaleBasis i j k) :
    P.energyNorm (u - u_ms) ≤
      max 1 (Real.sqrt (4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
        G.overlapConst * S.eigenNormFactor)) *
        ((1 + G.meshSize * P.kappa0⁻¹ * S.spectralGap ^ (-(1 / 2 : ℝ))) *
            (G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) *
              (P.weightedSourceNorm f + P.weightedGradNorm u)) +
          (1 + G.meshSize * P.kappa0⁻¹ * S.spectralGap ^ (-(1 / 2 : ℝ))) *
            ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
            S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2))) := by
  have hv_mem : v ∈ S.multiscaleSubmodule (fun i j ↦ S.localMultiscaleBasis i j k) := by
    rw [hv_eq, S.multiscaleSubmodule_def]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, j⟩, rfl⟩)
  have hu_tilde_v : u_tilde - v = S.basisErrorSum k c := by
    rw [hut_eq, hv_eq, hc_eq]
    exact energyProjection_sub_localSum_eq_basisErrorSum S k u
  have hgal : P.convDiffBilin (u - u_ms) (v - u_ms) = 0 := by
    rw [hu_eq, hums_eq]
    exact S.convDiffBilin_sub_multiscaleSolution_eq_zero _ f
      (sub_mem hv_mem (S.multiscaleSolution _ f).2)
  have hcea := cea_energyNorm_aux S u u_ms v hgal
  have h1_ker : u - u_tilde ∈ S.auxKernel := by
    rw [hut_eq]; exact S.sub_energyProjection_mem_auxKernel S.globalMultiscaleBasis_spec u
  have h2_ker : u_tilde - v ∈ S.auxKernel := by
    have hsum_mem :
        (∑ i : Fin G.numCoarse, ∑ j : Fin (S.numModes i),
          c i j • (S.globalMultiscaleBasis i j - S.localMultiscaleBasis i j k)) ∈
          S.auxKernel := by
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
      exact Submodule.smul_mem _ _
        (S.sub_mem_auxKernel_of_isPhiOrthogonal
          (S.isGlobalMultiscaleBasis_iff.mp (S.globalMultiscaleBasis_spec i j)).1
          (S.isLocalMultiscaleBasis_iff.mp (S.localMultiscaleBasis_spec i j k)).2.1)
    exact Eq.mp (congrArg (· ∈ S.auxKernel) (hu_tilde_v.trans (S.basisErrorSum_def k c)).symm)
      hsum_mem
  have hker_uv : u - v ∈ S.auxKernel :=
    Eq.mp (congrArg (· ∈ S.auxKernel) (h10_sub_eq_add_sub_t41 u u_tilde v).symm)
      (add_mem h1_ker h2_ker)
  have hs_uv := sNorm_le_spectralGap_energyNorm S hker_uv
  have hhc : 0 ≤ G.meshSize * P.kappa0⁻¹ := by
    have := G.hmeshSize.le; have := P.kappa0_pos.le; positivity
  have hcea' : P.energyNorm (u - u_ms) ≤
      P.energyNorm (u - v) +
        G.meshSize * P.kappa0⁻¹ *
          (S.spectralGap ^ (-(1 / 2 : ℝ)) * P.energyNorm (u - v)) :=
    hcea.trans (add_le_add_right (mul_le_mul_of_nonneg_left hs_uv hhc) _)
  have ha_uv : P.energyNorm (u - v) ≤
      P.energyNorm (u - u_tilde) + P.energyNorm (u_tilde - v) :=
    (congrArg P.energyNorm (h10_sub_eq_add_sub_t41 u u_tilde v)).trans_le
      (P.energyNorm_add_le (u - u_tilde) (u_tilde - v))
  have hlem41 : P.energyNorm (u - u_tilde) ≤
      G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) *
        (P.weightedSourceNorm f + P.weightedGradNorm u) := by
    rw [hut_eq, hu_eq]
    exact S.energyNorm_sub_energyProjection_le S.globalMultiscaleBasis_spec f
  have hbasis : P.energyNorm (u_tilde - v) ≤
      Real.sqrt (4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
        G.overlapConst * S.eigenNormFactor) *
        (((k : ℝ) + 1) * Real.sqrt (S.decayFactor k)) *
        S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) := by
    have hb : P.energyNorm (S.basisErrorSum k c) ≤
        Real.sqrt (4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
          G.overlapConst * S.eigenNormFactor) *
          ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
          S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) :=
      Eq.mp (congrArg (· ≤ _) (congrArg (fun c' ↦ P.energyNorm (S.basisErrorSum k c')) hc_eq.symm))
        (energyNorm_basisErrorSum_le_aux S hk u u_tilde h1_ker)
    simpa only [mul_assoc] using (congrArg P.energyNorm hu_tilde_v).trans_le hb
  have hlamInv : 0 ≤ S.spectralGap ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg S.hspectralGap_pos.le _
  have hlem_nonneg : 0 ≤ G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) *
      (P.weightedSourceNorm f + P.weightedGradNorm u) := by
    have := G.hmeshSize.le
    have := P.weightedSourceNorm_nonneg f
    have := P.weightedGradNorm_nonneg u
    positivity
  simpa only [mul_assoc] using
    theorem41_alg hcea' ha_uv hlem41 hbasis (le_max_left _ _) (le_max_right _ _)
      hhc hlamInv (by positivity) (S.sNorm_nonneg _) hlem_nonneg

/-- **Theorem 4.1** (, general energy-norm error estimate, `paper2.tex:627-630`):
for `k ≥ 2`, `‖u - u_{ms}‖_a` is controlled by the projection error `O(H Λ^{-1/2})` plus the
exponentially decaying basis truncation term `(1 + k) E(k)^{1/2} ‖ũ‖_s`. -/
theorem energyNorm_weakSolution_sub_multiscaleSolution_le
    {k : ℕ} (hk : 2 ≤ k)
    (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    let u := P.weakSolution f
    let u_tilde := S.energyProjection (fun i j ↦ S.globalMultiscaleBasis i j) u
    let u_ms : H10 P.Omega :=
      S.multiscaleSolution (fun i j ↦ S.localMultiscaleBasis i j k) f
    P.energyNorm (u - u_ms) ≤
      max 1 (Real.sqrt (4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
        G.overlapConst * S.eigenNormFactor)) *
        ((1 + G.meshSize * P.kappa0⁻¹ * S.spectralGap ^ (-(1 / 2 : ℝ))) *
            (G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) *
              (P.weightedSourceNorm f + P.weightedGradNorm u)) +
          (1 + G.meshSize * P.kappa0⁻¹ * S.spectralGap ^ (-(1 / 2 : ℝ))) *
            ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
            S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2))) :=
  energyNorm_weakSolution_sub_multiscaleSolution_aux S hk f
    (P.weakSolution f)
    (S.energyProjection (fun i j ↦ S.globalMultiscaleBasis i j) (P.weakSolution f))
    (S.multiscaleSolution (fun i j ↦ S.localMultiscaleBasis i j k) f)
    (fun i j ↦ S.localSBilin i
      (TauCeti.W1p.value ((P.weakSolution f : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
      (S.eigenfunL2 i j))
    (∑ i : Fin G.numCoarse, ∑ j : Fin (S.numModes i),
      S.localSBilin i
        (TauCeti.W1p.value ((P.weakSolution f : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
        (S.eigenfunL2 i j) • S.localMultiscaleBasis i j k)
    rfl rfl rfl rfl rfl

/-- **Theorem 4.1** (, optimal `O(H Λ^{-1/2})` error estimate under oversampling,
`paper2.tex:639-641`). -/
theorem energyNorm_sub_multiscale_le_of_oversampling
    {k : ℕ} (hk : 2 ≤ k) {C_coarse C_over : ℝ}
    (_hC_coarse : 0 ≤ C_coarse) (hC_over : 0 ≤ C_over)
    (hcoarse : G.meshSize * P.kappa0⁻¹ * S.spectralGap ^ (-(1 / 2 : ℝ)) ≤ C_coarse)
    (hover : ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
      (G.meshSize ^ (-2 : ℝ) * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ *
        P.beta1 ^ 2 * S.spectralGap ^ (1 / 2 : ℝ)) ≤ C_over)
    (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    let u := P.weakSolution f
    let u_ms : H10 P.Omega :=
      S.multiscaleSolution (fun i j ↦ S.localMultiscaleBasis i j k) f
    P.energyNorm (u - u_ms) ≤
      (1 + C_coarse) *
        max 1 (Real.sqrt (4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
          G.overlapConst * S.eigenNormFactor)) *
        (1 + C_over) *
        G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) *
        (P.weightedSourceNorm f + P.weightedGradNorm u) := by
  intro u u_ms
  let u_tilde := S.energyProjection (fun i j ↦ S.globalMultiscaleBasis i j) u
  let C_b : ℝ :=
    max 1 (Real.sqrt (4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
      G.overlapConst * S.eigenNormFactor))
  let W : ℝ := P.weightedSourceNorm f + P.weightedGradNorm u
  have hW_nonneg : 0 ≤ W :=
    add_nonneg (P.weightedSourceNorm_nonneg f) (P.weightedGradNorm_nonneg u)
  have hC_b_nonneg : 0 ≤ C_b := le_trans zero_le_one (le_max_left _ _)
  have hpre_le : 1 + G.meshSize * P.kappa0⁻¹ * S.spectralGap ^ (-(1 / 2 : ℝ)) ≤ 1 + C_coarse :=
    add_le_add_right hcoarse 1
  have hpre_nonneg : 0 ≤ 1 + G.meshSize * P.kappa0⁻¹ * S.spectralGap ^ (-(1 / 2 : ℝ)) := by
    have := G.hmeshSize.le
    have : 0 ≤ P.kappa0⁻¹ := inv_nonneg.mpr P.kappa0_pos.le
    have : 0 ≤ S.spectralGap ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg S.hspectralGap_pos.le _
    positivity
  have hH_pow : G.meshSize * G.meshSize ^ (-2 : ℝ) = G.meshSize⁻¹ := by
    have h1 : G.meshSize ^ (1 : ℝ) * G.meshSize ^ (-2 : ℝ) = G.meshSize ^ (-1 : ℝ) := by
      rw [← Real.rpow_add G.hmeshSize]
      norm_num
    simpa only [Real.rpow_one, Real.rpow_neg_one] using h1
  have hL_pow : S.spectralGap ^ (-(1 / 2 : ℝ)) * S.spectralGap ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add S.hspectralGap_pos]
    norm_num
  have hover_scaled :
      ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
        (G.meshSize⁻¹ * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2) ≤
      C_over * (G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ))) := by
    have hHL_nonneg : 0 ≤ G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) := by
      have := G.hmeshSize.le
      have : 0 ≤ S.spectralGap ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg S.hspectralGap_pos.le _
      positivity
    calc
      ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
          (G.meshSize⁻¹ * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2) =
          (((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
            (G.meshSize ^ (-2 : ℝ) * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ *
              P.beta1 ^ 2 * S.spectralGap ^ (1 / 2 : ℝ))) *
            (G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ))) := by
        calc
          _ = ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
                ((G.meshSize * G.meshSize ^ (-2 : ℝ)) * P.poincareConst ^ 2 * P.kappa1 *
                  P.kappa0⁻¹ * P.beta1 ^ 2 *
                  (S.spectralGap ^ (-(1 / 2 : ℝ)) * S.spectralGap ^ (1 / 2 : ℝ))) := by
              rw [hH_pow, hL_pow, mul_one]
          _ = _ := by ring
      _ ≤ C_over * (G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hover hHL_nonneg
  have hterm2 :
      ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
        S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) ≤
      C_over * (G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) * W) := by
    have hstab := S.sNorm_energyProjection_le f
    have hk_nonneg : 0 ≤ ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) := by positivity
    calc
      ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
          S.sNorm (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)) ≤
          ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
            (G.meshSize⁻¹ * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2 * W) :=
        mul_le_mul_of_nonneg_left hstab hk_nonneg
      _ = (((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
            (G.meshSize⁻¹ * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2)) * W := by
          ring
      _ ≤ (C_over * (G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)))) * W :=
          mul_le_mul_of_nonneg_right hover_scaled hW_nonneg
      _ = C_over * (G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) * W) := by ring
  have hgen := S.energyNorm_weakSolution_sub_multiscaleSolution_le hk f
  have hinner_nonneg : 0 ≤
      (1 + C_over) * (G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) * W) := by
    have := G.hmeshSize.le
    have : 0 ≤ S.spectralGap ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg S.hspectralGap_pos.le _
    positivity
  calc
    P.energyNorm (u - u_ms) ≤
        C_b * ((1 + G.meshSize * P.kappa0⁻¹ * S.spectralGap ^ (-(1 / 2 : ℝ))) *
          (G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) * W) +
          (1 + G.meshSize * P.kappa0⁻¹ * S.spectralGap ^ (-(1 / 2 : ℝ))) *
            (((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
              S.sNorm
                (TauCeti.W1p.value (u_tilde : TauCeti.W1p volume P.Omega 2)))) := by
        simpa only [C_b, W, u_tilde, u, u_ms, mul_assoc] using hgen
    _ ≤ C_b * ((1 + G.meshSize * P.kappa0⁻¹ * S.spectralGap ^ (-(1 / 2 : ℝ))) *
          (G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) * W) +
          (1 + G.meshSize * P.kappa0⁻¹ * S.spectralGap ^ (-(1 / 2 : ℝ))) *
            (C_over * (G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) * W))) := by
        gcongr
    _ = C_b * ((1 + G.meshSize * P.kappa0⁻¹ * S.spectralGap ^ (-(1 / 2 : ℝ))) *
          ((1 + C_over) * (G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) * W))) := by ring
    _ ≤ C_b * ((1 + C_coarse) *
          ((1 + C_over) * (G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) * W))) := by
        gcongr
    _ = (1 + C_coarse) * C_b * (1 + C_over) *
          G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) * W := by ring

/-- **Theorem 4.1** (existence of logarithmic oversampling layer count, `paper2.tex:631-641`):
there exists `k ≥ 2` satisfying `k = O(log(β₁ κ₁^{1/2} / (H κ₀^{1/2})))` such that the
multiscale solution delivers optimal `O(H Λ^{-1/2})` convergence. -/
theorem exists_oversampling_optimal_convergence
    {C_coarse : ℝ} (hC_coarse : 0 ≤ C_coarse)
    (hcoarse : G.meshSize * P.kappa0⁻¹ * S.spectralGap ^ (-(1 / 2 : ℝ)) ≤ C_coarse) :
    let q : ℝ := 1 + Real.sqrt S.spectralGap / (2 * Real.sqrt S.rightInverseConst)
    let C_param : ℝ :=
      Real.sqrt (12 * S.rightInverseConst ^ 2 * (1 + S.spectralGap⁻¹)) *
        (4 / Real.log q) * P.poincareConst ^ 2 * S.spectralGap ^ (1 / 2 : ℝ)
    ∃ k : ℕ, 2 ≤ k ∧
      (k : ℝ) ≤ 4 + (4 / Real.log q) *
        Real.log (max (C_param * (P.beta1 * Real.sqrt P.kappa1 /
          (G.meshSize * Real.sqrt P.kappa0)) ^ 2) 1) ∧
      ∀ f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)),
        let u := P.weakSolution f
        let u_ms : H10 P.Omega :=
          S.multiscaleSolution (fun i j ↦ S.localMultiscaleBasis i j k) f
        P.energyNorm (u - u_ms) ≤
          (1 + C_coarse) *
            max 1 (Real.sqrt (4 * S.rightInverseConst * (1 + S.spectralGap⁻¹) *
              G.overlapConst * S.eigenNormFactor)) *
            2 * G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) *
            (P.weightedSourceNorm f + P.weightedGradNorm u) := by
  intro q C_param
  have hdelta_pos : 0 < Real.sqrt S.spectralGap / (2 * Real.sqrt S.rightInverseConst) := by
    have := S.hspectralGap_pos
    have := S.rightInverseConst_pos
    positivity
  have hq_gt_one : 1 < q := by dsimp only [q]; linarith
  have hq_pos : 0 < q := lt_trans zero_lt_one hq_gt_one
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq_gt_one
  let M : ℝ :=
    max (C_param * (P.beta1 * Real.sqrt P.kappa1 / (G.meshSize * Real.sqrt P.kappa0)) ^ 2) 1
  have hM_ge_one : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM_ge_one
  let x₀ : ℝ := 3 + (4 / Real.log q) * Real.log M
  have hx₀_ge3 : 3 ≤ x₀ := by
    dsimp only [x₀]
    have : 0 ≤ (4 / Real.log q) * Real.log M := by positivity
    linarith
  have hx₀_nonneg : 0 ≤ x₀ := by linarith
  let k : ℕ := max 2 (Nat.ceil x₀)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk_log : (k : ℝ) ≤ 4 + (4 / Real.log q) * Real.log M := by
    rcases le_total (Nat.ceil x₀) 2 with hce | hce
    · rw [show k = 2 from max_eq_left hce]
      have : 0 ≤ (4 / Real.log q) * Real.log M := by positivity
      linarith
    · rw [show k = Nat.ceil x₀ from max_eq_right hce]
      have hlt : (Nat.ceil x₀ : ℝ) < x₀ + 1 := Nat.ceil_lt_add_one hx₀_nonneg
      dsimp only [x₀] at hlt
      linarith
  have hover : ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
      (G.meshSize ^ (-2 : ℝ) * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ *
        P.beta1 ^ 2 * S.spectralGap ^ (1 / 2 : ℝ)) ≤ 1 := by
    by_cases hk1 : P.kappa1 ≤ 0
    · have hk1_nonneg : 0 ≤ ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) := by positivity
      have hH_nonneg : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
      have hk0_nonneg : 0 ≤ P.kappa0⁻¹ := inv_nonneg.mpr P.kappa0_pos.le
      have hL_nonneg : 0 ≤ S.spectralGap ^ (1 / 2 : ℝ) := Real.rpow_nonneg S.hspectralGap_pos.le _
      have hprod_nonpos :
          ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
            (G.meshSize ^ (-2 : ℝ) * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ *
              P.beta1 ^ 2 * S.spectralGap ^ (1 / 2 : ℝ)) ≤ 0 := by
        rw [show ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
            (G.meshSize ^ (-2 : ℝ) * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ *
              P.beta1 ^ 2 * S.spectralGap ^ (1 / 2 : ℝ)) =
            P.kappa1 * (((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
              (G.meshSize ^ (-2 : ℝ) * P.poincareConst ^ 2 * P.kappa0⁻¹ *
                P.beta1 ^ 2 * S.spectralGap ^ (1 / 2 : ℝ))) by ring]
        exact mul_nonpos_of_nonpos_of_nonneg hk1 (by positivity)
      linarith
    · push Not at hk1
      have hpre_decay : S.decayFactor k =
          (12 * S.rightInverseConst ^ 2 * (1 + S.spectralGap⁻¹)) *
            Real.exp ((1 - (k : ℝ)) * Real.log q) := by
        rw [S.decayFactor_def]
        congr 1
        change q ^ (1 - (k : ℤ)) = Real.exp ((1 - (k : ℝ)) * Real.log q)
        rw [← Real.rpow_intCast q (1 - (k : ℤ)), Real.rpow_def_of_pos hq_pos]
        push_cast
        ring_nf
      have hsqrt_exp : Real.sqrt (Real.exp ((1 - (k : ℝ)) * Real.log q)) =
          Real.exp (((1 - (k : ℝ)) / 2) * Real.log q) := by
        rw [← Real.sqrt_sq (Real.exp_pos (((1 - (k : ℝ)) / 2) * Real.log q)).le]
        congr 1
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      have hsqrt_decay : Real.sqrt (S.decayFactor k) =
          Real.sqrt (12 * S.rightInverseConst ^ 2 * (1 + S.spectralGap⁻¹)) *
            Real.exp (((1 - (k : ℝ)) / 2) * Real.log q) := by
        rw [hpre_decay, Real.sqrt_mul (by
          have := S.rightInverseConst_pos.le
          have : 0 ≤ S.spectralGap⁻¹ := inv_nonneg.mpr S.hspectralGap_pos.le
          positivity), hsqrt_exp]
      have hk_exp : (k : ℝ) + 1 ≤
          (4 / Real.log q) * Real.exp ((Real.log q / 4) * ((k : ℝ) + 1)) := by
        have hlin : (Real.log q / 4) * ((k : ℝ) + 1) ≤
            Real.exp ((Real.log q / 4) * ((k : ℝ) + 1)) := by
          linarith [Real.add_one_le_exp ((Real.log q / 4) * ((k : ℝ) + 1))]
        calc
          (k : ℝ) + 1 = (4 / Real.log q) * ((Real.log q / 4) * ((k : ℝ) + 1)) := by
            field_simp [hlogq_pos.ne']
          _ ≤ (4 / Real.log q) * Real.exp ((Real.log q / 4) * ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hlin (by positivity)
      have hk_ge : x₀ ≤ (k : ℝ) :=
        (Nat.le_ceil x₀).trans (Nat.cast_le.mpr (le_max_right 2 (Nat.ceil x₀)))
      have hexp_bound : Real.exp ((Real.log q / 4) * ((k : ℝ) + 1)) *
          Real.exp (((1 - (k : ℝ)) / 2) * Real.log q) ≤ M⁻¹ := by
        rw [← Real.exp_add]
        have hsum_eq : (Real.log q / 4) * ((k : ℝ) + 1) +
            ((1 - (k : ℝ)) / 2) * Real.log q = ((3 - (k : ℝ)) / 4) * Real.log q := by ring
        have h_exp_le : ((3 - (k : ℝ)) / 4) * Real.log q ≤ -Real.log M := by
          dsimp only [x₀] at hk_ge
          have h1 : (4 / Real.log q) * Real.log M ≤ (k : ℝ) - 3 := by linarith
          calc
            ((3 - (k : ℝ)) / 4) * Real.log q = -(Real.log q / 4) * ((k : ℝ) - 3) := by ring
            _ ≤ -(Real.log q / 4) * ((4 / Real.log q) * Real.log M) :=
                mul_le_mul_of_nonpos_left h1 (by linarith)
            _ = -Real.log M := by field_simp [hlogq_pos.ne']
        rw [hsum_eq]
        exact (Real.exp_le_exp.mpr h_exp_le).trans_eq (by rw [Real.exp_neg, Real.exp_log hM_pos])
      have hsq_eq : (P.beta1 * Real.sqrt P.kappa1 / (G.meshSize * Real.sqrt P.kappa0)) ^ 2 =
          G.meshSize ^ (-2 : ℝ) * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hk1.le, Real.sq_sqrt P.kappa0_pos.le,
          div_eq_mul_inv, mul_inv, ← inv_pow, inv_sq_eq_rpow_neg_two G.hmeshSize.le]
        ring
      have hM_ge_C : C_param * (G.meshSize ^ (-2 : ℝ) * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2) ≤
          M := by
        rw [← hsq_eq]
        exact le_max_left _ _
      have hC_nonneg : 0 ≤ C_param *
          (G.meshSize ^ (-2 : ℝ) * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2) := by
        dsimp only [C_param]
        have := S.rightInverseConst_pos.le
        have : 0 ≤ S.spectralGap⁻¹ := inv_nonneg.mpr S.hspectralGap_pos.le
        have : 0 ≤ S.spectralGap ^ (1 / 2 : ℝ) := Real.rpow_nonneg S.hspectralGap_pos.le _
        have : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
        have : 0 ≤ P.kappa0⁻¹ := inv_nonneg.mpr P.kappa0_pos.le
        have := hk1.le
        positivity
      have hcoeff_nonneg : 0 ≤ Real.sqrt (12 * S.rightInverseConst ^ 2 * (1 + S.spectralGap⁻¹)) *
          (G.meshSize ^ (-2 : ℝ) * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2 *
            S.spectralGap ^ (1 / 2 : ℝ)) := by
        have := G.hmeshSize.le
        have : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
        have : 0 ≤ P.kappa0⁻¹ := inv_nonneg.mpr P.kappa0_pos.le
        have : 0 ≤ S.spectralGap ^ (1 / 2 : ℝ) := Real.rpow_nonneg S.hspectralGap_pos.le _
        have := hk1.le
        positivity
      calc
        ((k : ℝ) + 1) * Real.sqrt (S.decayFactor k) *
            (G.meshSize ^ (-2 : ℝ) * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ *
              P.beta1 ^ 2 * S.spectralGap ^ (1 / 2 : ℝ)) =
            ((k : ℝ) + 1) * Real.exp (((1 - (k : ℝ)) / 2) * Real.log q) *
              (Real.sqrt (12 * S.rightInverseConst ^ 2 * (1 + S.spectralGap⁻¹)) *
                (G.meshSize ^ (-2 : ℝ) * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ *
                  P.beta1 ^ 2 * S.spectralGap ^ (1 / 2 : ℝ))) := by
          rw [hsqrt_decay]; ring
        _ ≤ ((4 / Real.log q) * Real.exp ((Real.log q / 4) * ((k : ℝ) + 1)) *
              Real.exp (((1 - (k : ℝ)) / 2) * Real.log q)) *
              (Real.sqrt (12 * S.rightInverseConst ^ 2 * (1 + S.spectralGap⁻¹)) *
                (G.meshSize ^ (-2 : ℝ) * P.poincareConst ^ 2 * P.kappa1 * P.kappa0⁻¹ *
                  P.beta1 ^ 2 * S.spectralGap ^ (1 / 2 : ℝ))) := by
            gcongr
        _ = (C_param * (G.meshSize ^ (-2 : ℝ) * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2)) *
              (Real.exp ((Real.log q / 4) * ((k : ℝ) + 1)) *
                Real.exp (((1 - (k : ℝ)) / 2) * Real.log q)) := by
            dsimp only [C_param]; ring
        _ ≤ (C_param * (G.meshSize ^ (-2 : ℝ) * P.kappa1 * P.kappa0⁻¹ * P.beta1 ^ 2)) * M⁻¹ :=
            mul_le_mul_of_nonneg_left hexp_bound hC_nonneg
        _ ≤ M * M⁻¹ := mul_le_mul_of_nonneg_right hM_ge_C (inv_nonneg.mpr hM_pos.le)
        _ = 1 := mul_inv_cancel₀ hM_pos.ne'
  refine ⟨k, hk2, hk_log, fun f ↦ ?_⟩
  have hopt := S.energyNorm_sub_multiscale_le_of_oversampling hk2 hC_coarse zero_le_one
    hcoarse hover f
  simpa only [show (1 + 1 : ℝ) = 2 by norm_num] using hopt

end LocalSpectralSystem

end Papers.arxiv_2203_16035
