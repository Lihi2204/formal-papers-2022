module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2212_13531.NtkMatrixAndGradientFlow
public import Papers.arxiv_2212_13531.OneLayerArchitecture
public import Papers.arxiv_2212_13531.OneLayerBlowup1D
public import Papers.arxiv_2212_13531.PinnLossesAndOperator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gangal, Luis Kim, Sean P. Carney,
   "Physics informed neural networks for elliptic equations with oscillatory differential
   operators", arXiv:2212.13531, https://arxiv.org/abs/2212.13531. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Single-Layer NTK Blow-Up Non-Vacuity and Counterexamples

This module constructs genuinely non-stationary intended-domain non-vacuity witnesses for both
`oneLayer_gradientFlow_ntk_blowup` and `oneLayer_ntk_blowup_tendsto`, and formalizes two
counterexamples to the unguarded statement of Theorem 3.2 (`ntk_theory.tex:231–274`) in
Arnav Gangal, Luis Kim, and Sean P. Carney, *Physics informed neural networks for elliptic
equations with oscillatory differential operators*, `arXiv:2212.13531v2` (2023). All results are
proved under standard Lean axioms.

## Main declarations

- **Non-vacuity witnesses**:
  `Papers.arxiv_2212_13531.oneLayer_ntk_blowup_nonvacuity`,
  `Papers.arxiv_2212_13531.oneLayer_ntk_blowup_tendsto_nonvacuity`.
- **Counterexamples**:
  `Papers.arxiv_2212_13531.main_thm_zero_collocation_counterexample`,
  `Papers.arxiv_2212_13531.main_thm_non_sequential_counterexample`.

## Source correspondence

- `ntk_theory.tex:231–274, 381–384` (Theorem 3.2): `oneLayer_ntk_blowup_nonvacuity`,
  `oneLayer_ntk_blowup_tendsto_nonvacuity`, `main_thm_zero_collocation_counterexample`,
  `main_thm_non_sequential_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13531

open Filter Matrix Topology

/-! ### Non-Vacuity Witnesses and Sharp Errata Counterexamples -/

section NonVacuityAndCounterexamples

open scoped Matrix.Norms.Frobenius

private noncomputable def oscCosA (y : ℝ) : ℝ := 2 + Real.cos (2 * Real.pi * y)

private lemma contDiff_oscCosA : ContDiff ℝ 1 oscCosA :=
  contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private lemma periodic_oscCosA : Function.Periodic oscCosA 1 := fun y ↦ by
  dsimp [oscCosA]; rw [mul_add, mul_one, Real.cos_add_two_pi]

private lemma deriv_oscCosA (y : ℝ) :
    deriv oscCosA y = -2 * Real.pi * Real.sin (2 * Real.pi * y) := by
  have hcos := (Real.hasDerivAt_cos (2 * Real.pi * y)).comp y
    (by simpa using (hasDerivAt_id y).const_mul (2 * Real.pi))
  exact (((hasDerivAt_const y (2 : ℝ)).add hcos).congr_deriv (by ring)).deriv

private lemma oscCosA_nonconst : ∃ y₁ y₂ : ℝ, oscCosA y₁ ≠ oscCosA y₂ := by
  refine ⟨0, 1 / 2, ?_⟩; dsimp [oscCosA]
  rw [mul_zero, Real.cos_zero, show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
  norm_num

private lemma oscCosA_bounds (y : ℝ) : 1 ≤ oscCosA y ∧ oscCosA y ≤ 3 := by
  have hlo := Real.neg_one_le_cos (2 * Real.pi * y)
  have hhi := Real.cos_le_one (2 * Real.pi * y)
  dsimp [oscCosA]; constructor <;> linarith

private noncomputable def oscSinA (y : ℝ) : ℝ := 2 + Real.sin (2 * Real.pi * y)

private lemma contDiff_oscSinA : ContDiff ℝ 1 oscSinA :=
  contDiff_const.add (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma periodic_oscSinA : Function.Periodic oscSinA 1 := fun y ↦ by
  dsimp [oscSinA]; rw [mul_add, mul_one, Real.sin_add_two_pi]

private lemma deriv_oscSinA (y : ℝ) :
    deriv oscSinA y = 2 * Real.pi * Real.cos (2 * Real.pi * y) := by
  have hsin := (Real.hasDerivAt_sin (2 * Real.pi * y)).comp y
    (by simpa using (hasDerivAt_id y).const_mul (2 * Real.pi))
  exact (((hasDerivAt_const y (2 : ℝ)).add hsin).congr_deriv (by ring)).deriv

private lemma oscSinA_nonconst : ∃ y₁ y₂ : ℝ, oscSinA y₁ ≠ oscSinA y₂ := by
  refine ⟨0, 1 / 4, ?_⟩; dsimp [oscSinA]
  rw [mul_zero, Real.sin_zero,
    show (2 : ℝ) * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

private lemma oscSinA_bounds (y : ℝ) : 1 ≤ oscSinA y ∧ oscSinA y ≤ 3 := by
  have hlo := Real.neg_one_le_sin (2 * Real.pi * y)
  have hhi := Real.sin_le_one (2 * Real.pi * y)
  dsimp [oscSinA]; constructor <;> linarith

private lemma contDiff_tanh_top : ContDiff ℝ ⊤ Real.tanh := Real.contDiff_tanh

private lemma contDiff_tanh_three : ContDiff ℝ 3 Real.tanh := Real.contDiff_tanh

private lemma tanh_neg_eq (z : ℝ) : Real.tanh (-z) = -Real.tanh z := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_neg, Real.cosh_neg, neg_div]

private lemma deriv_tanh_eq (z : ℝ) : deriv Real.tanh z = (Real.cosh z ^ 2)⁻¹ := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  have hid : Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z = 1 := by
    linear_combination Real.cosh_sq_sub_sinh_sq z
  exact (((Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z)
    (Real.cosh_pos z).ne').congr_deriv (by rw [hid, one_div])).deriv

private lemma deriv_tanh_pos (z : ℝ) : 0 < deriv Real.tanh z := by rw [deriv_tanh_eq]; positivity

private lemma deriv_deriv_tanh_zero : deriv (deriv Real.tanh) 0 = 0 := by
  rw [show deriv Real.tanh = fun z ↦ (Real.cosh z ^ 2)⁻¹ from funext deriv_tanh_eq]
  exact (((Real.hasDerivAt_cosh 0).pow 2).inv
    (pow_ne_zero 2 (Real.cosh_pos 0).ne')).congr_deriv (by simp) |>.deriv

private lemma coordDeriv_darcyLoss_zero_of_res_zero {d : ℕ} {ι_c ι_b : Type*}
    [Fintype ι_c] [Fintype ι_b] {a sigma f g : ℝ → ℝ}
    {pts_c : ι_c → ℝ} {pts_b : ι_b → ℝ} {lam eps : ℝ} {th₀ : OneLayerParam d → ℝ}
    (ha : Differentiable ℝ a) (hσ : ContDiff ℝ 3 sigma)
    (hPde : ∀ i, ellipticOp1D a eps (oneLayerRealize sigma th₀) (pts_c i) = f (pts_c i))
    (hB : ∀ j, oneLayerRealize sigma th₀ (pts_b j) = g (pts_b j)) (p : OneLayerParam d) :
    coordDeriv (darcyLoss (ellipticOp1D a eps) (oneLayerRealize sigma) f g pts_c pts_b lam)
      th₀ p = 0 := by
  rw [coordDeriv_darcyLoss_eq
    (fun i ↦ (differentiable_ellipticOp1D_oneLayerRealize ha hσ eps (pts_c i)) th₀)
    (fun j ↦ (differentiable_oneLayerRealize (hσ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
      (pts_b j)) th₀) p]
  simp [residualPde_apply, residualB_apply, hPde, hB]

private def zeroOutParam : OneLayerParam 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
private def unitTanhParam : OneLayerParam 1 → ℝ :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)))

private noncomputable def expDecayParam (τ : ℝ) : OneLayerParam 1 → ℝ :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun _ ↦ Real.exp (-τ))))

private noncomputable def expDecayParamDeriv (τ : ℝ) : OneLayerParam 1 → ℝ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun _ ↦ -Real.exp (-τ))))

private lemma asymp_one_w0 {w : ℝ → ℝ} (hw : ∀ eps, w eps = 1) :
    IsAsympLargerThanEps w ∧ (∀ eps > 0, w eps ≠ 0) ∧
      Tendsto (fun eps ↦ eps / w eps) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨?_, fun eps _ ↦ by rw [hw]; exact one_ne_zero, ?_⟩
  · rw [isAsympLargerThanEps_def]
    simpa [hw] using tendsto_inv_nhdsGT_zero
  · have hfn : (fun eps ↦ eps / w eps) = id := funext fun eps ↦ by rw [hw, div_one]; rfl
    rw [hfn]
    exact tendsto_id.mono_left nhdsWithin_le_nhds

private lemma oneLayerRealize_expDecayParam (τ x : ℝ) :
    oneLayerRealize Real.tanh (expDecayParam τ) x = Real.exp (-τ) := by
  rw [oneLayerRealize_eq, oneLayerB1_def, OneLayerParam.b1_def]
  simp_rw [oneLayerW1_def, OneLayerParam.w1_def]
  simp [expDecayParam]

private lemma hasDerivAt_expDecayParam (τ : ℝ) (p : OneLayerParam 1) :
    HasDerivAt (fun s ↦ expDecayParam s p) (expDecayParamDeriv τ p) τ := by
  rcases p with _ | _ | _ | ⟨⟩
  · simpa [expDecayParam, expDecayParamDeriv] using hasDerivAt_const τ (1 : ℝ)
  · simpa [expDecayParam, expDecayParamDeriv] using hasDerivAt_const τ (0 : ℝ)
  · simpa [expDecayParam, expDecayParamDeriv] using hasDerivAt_const τ (0 : ℝ)
  · dsimp [expDecayParam, expDecayParamDeriv]
    exact ((Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_neg τ)).congr_deriv (by ring)

private lemma coordDeriv_oneLayerRealize_expDecayParam (τ x : ℝ) (p : OneLayerParam 1) :
    coordDeriv (fun w ↦ oneLayerRealize Real.tanh w x) (expDecayParam τ) p =
      match p with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr (Sum.inl _)) => Real.tanh x
      | Sum.inr (Sum.inr (Sum.inr ())) => 1 := by
  rcases p with k | k | k | ⟨⟩
  · have hfn : (fun v ↦ oneLayerRealize Real.tanh
        (Function.update (expDecayParam τ) (Sum.inl k) v) x) = fun _ ↦ Real.exp (-τ) := by
      ext v; rw [oneLayerRealize_eq, Fin.sum_univ_one]
      simp only [oneLayerW1_def, oneLayerB1_def, OneLayerParam.w1_def, OneLayerParam.b1_def]
      rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
      simp only [expDecayParam, Sum.elim_inr, Sum.elim_inl, zero_mul, zero_add]
    rw [coordDeriv_def, hfn, deriv_const]
  · have hfn : (fun v ↦ oneLayerRealize Real.tanh
        (Function.update (expDecayParam τ) (Sum.inr (Sum.inl k)) v) x) = fun _ ↦ Real.exp (-τ) := by
      ext v; rw [oneLayerRealize_eq, Fin.sum_univ_one]
      simp only [oneLayerW1_def, oneLayerB1_def, OneLayerParam.w1_def, OneLayerParam.b1_def]
      rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
      simp only [expDecayParam, Sum.elim_inr, Sum.elim_inl, zero_mul, zero_add]
    rw [coordDeriv_def, hfn, deriv_const]
  · have hk : k = 0 := Fin.eq_zero k
    subst hk
    have hfn : (fun v ↦ oneLayerRealize Real.tanh
        (Function.update (expDecayParam τ) (Sum.inr (Sum.inr (Sum.inl 0))) v) x) =
        fun v ↦ v * Real.tanh x + Real.exp (-τ) := by
      ext v; rw [oneLayerRealize_eq, Fin.sum_univ_one]
      simp only [oneLayerFeature_def, oneLayerW0_def, oneLayerB0_def, oneLayerW1_def,
        oneLayerB1_def, OneLayerParam.w0_def, OneLayerParam.b0_def, OneLayerParam.w1_def,
        OneLayerParam.b1_def]
      rw [Function.update_self, Function.update_of_ne (by simp), Function.update_of_ne (by simp),
        Function.update_of_ne (by simp)]
      simp only [expDecayParam, Sum.elim_inl, Sum.elim_inr, one_mul, add_zero]
    rw [coordDeriv_def, hfn]
    exact (((hasDerivAt_id _).mul_const (Real.tanh x)).add_const (Real.exp (-τ)) |>.congr_deriv
      (by ring)).deriv
  · have hfn : (fun v ↦ oneLayerRealize Real.tanh
        (Function.update (expDecayParam τ) (Sum.inr (Sum.inr (Sum.inr ()))) v) x) =
        fun v ↦ v := by
      ext v; rw [oneLayerRealize_eq, Fin.sum_univ_one]
      simp only [oneLayerW1_def, oneLayerB1_def, OneLayerParam.w1_def, OneLayerParam.b1_def]
      rw [Function.update_of_ne (by simp), Function.update_self]
      simp only [expDecayParam, Sum.elim_inr, Sum.elim_inl, zero_mul, zero_add]
    rw [coordDeriv_def, hfn]
    exact (hasDerivAt_id _).deriv

private lemma expDecayParam_gradFlow {a : ℝ → ℝ} (ha : Differentiable ℝ a)
    (pts_c : Fin 1 → ℝ) (eps τ : ℝ) (p : OneLayerParam 1) :
    expDecayParamDeriv τ p =
      -coordDeriv (darcyLoss (ellipticOp1D a eps) (oneLayerRealize Real.tanh)
        (fun _ ↦ 0) (fun _ ↦ 0) pts_c ![-Real.pi, Real.pi] 1) (expDecayParam τ) p := by
  have hσ2 : ContDiff ℝ 2 Real.tanh := contDiff_tanh_three.of_le (by norm_num)
  rw [coordDeriv_darcyLoss_eq
    (fun i ↦ (differentiable_ellipticOp1D_oneLayerRealize ha contDiff_tanh_three eps (pts_c i)) _)
    (fun j ↦ (differentiable_oneLayerRealize hσ2 _) _) p]
  have hPde : ∀ i : Fin 1, residualPde (ellipticOp1D a eps) (oneLayerRealize Real.tanh)
      (fun _ ↦ 0) (pts_c i) (expDecayParam τ) = 0 := fun i ↦ by
    rw [residualPde_apply,
      show oneLayerRealize Real.tanh (expDecayParam τ) = fun _ ↦ Real.exp (-τ) from
        funext (oneLayerRealize_expDecayParam τ),
      ellipticOp1D_const, sub_zero]
  have hB : ∀ j : Fin 2, residualB (oneLayerRealize Real.tanh) (fun _ ↦ 0)
      ((![-Real.pi, Real.pi] : Fin 2 → ℝ) j) (expDecayParam τ) = Real.exp (-τ) := fun j ↦ by
    rw [residualB_apply, oneLayerRealize_expDecayParam, sub_zero]
  simp_rw [hPde, hB, zero_mul, Finset.sum_const_zero, mul_zero, zero_add,
    coordDeriv_oneLayerRealize_expDecayParam]
  rw [Fin.sum_univ_two, Fintype.card_fin]
  rcases p with _ | _ | _ | ⟨⟩
  · simp [expDecayParamDeriv]
  · simp [expDecayParamDeriv]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, tanh_neg_eq, expDecayParamDeriv,
      Sum.elim_inr, Sum.elim_inl]
    ring
  · simp only [expDecayParamDeriv, Sum.elim_inr]
    push_cast; ring

private lemma expDecayParam_abs_le {τ : ℝ} (hτ : 0 ≤ τ) (p : OneLayerParam 1) :
    |expDecayParam τ p| ≤ 1 := by
  rcases p with _ | _ | _ | ⟨⟩
  · norm_num [expDecayParam]
  · norm_num [expDecayParam]
  · norm_num [expDecayParam]
  · dsimp [expDecayParam]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith)

private lemma expDecayParam_nonzero {a : ℝ → ℝ} (pts_c : Fin 1 → ℝ) (eps τ : ℝ) :
    residualVec (fun w i ↦ ellipticOp1D a eps (oneLayerRealize Real.tanh w) (pts_c i))
        (fun w j ↦ oneLayerRealize Real.tanh w ((![-Real.pi, Real.pi] : Fin 2 → ℝ) j))
        (fun _ ↦ 0) (fun _ ↦ 0) (expDecayParam τ) ≠ 0 ∧
      expDecayParamDeriv τ ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun h (Sum.inr (0 : Fin 2))
    rw [residualVec_inr, oneLayerRealize_expDecayParam] at h0
    simp at h0
  · have h0 := congrFun h OneLayerParam.b1
    simp only [expDecayParamDeriv, OneLayerParam.b1_def, Sum.elim_inr, Pi.zero_apply,
      neg_eq_zero] at h0
    exact Real.exp_ne_zero (-τ) h0

private lemma zeroOutParam_stationary (pts_c : Fin 1 → ℝ) (pts_b : Fin 2 → ℝ) :
    (∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ p : OneLayerParam 1, (0 : ℝ) =
      -coordDeriv (darcyLoss (ellipticOp1D oscCosA eps) (oneLayerRealize Real.tanh)
        (fun _ ↦ 0) (fun _ ↦ 0) pts_c pts_b 1) zeroOutParam p) ∧
    (∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ p : OneLayerParam 1, |zeroOutParam p| < (2 : ℝ)) ∧
    IsAsympLargerThanEps (fun _ ↦ oneLayerW0 zeroOutParam (0 : Fin 1)) ∧
    (∀ eps > (0 : ℝ), oneLayerW0 zeroOutParam (0 : Fin 1) ≠ 0) ∧
    Tendsto (fun eps : ℝ ↦ eps / oneLayerW0 zeroOutParam (0 : Fin 1)) (𝓝[>] 0) (𝓝 0) := by
  have hreal0 : ∀ x, oneLayerRealize Real.tanh zeroOutParam x = 0 := fun x ↦ by
    rw [oneLayerRealize_eq, oneLayerB1_def, OneLayerParam.b1_def]
    simp_rw [oneLayerW1_def, OneLayerParam.w1_def]
    simp [zeroOutParam]
  have hPde0 : ∀ eps x, ellipticOp1D oscCosA eps (oneLayerRealize Real.tanh zeroOutParam) x = 0 :=
    fun eps x ↦ by
      rw [show oneLayerRealize Real.tanh zeroOutParam = fun _ ↦ (0 : ℝ) from funext hreal0,
        ellipticOp1D_const]
  obtain ⟨hl, hne, hdiv⟩ := asymp_one_w0 (w := fun _ ↦ oneLayerW0 zeroOutParam (0 : Fin 1))
    (fun _ ↦ by simp [oneLayerW0_def, OneLayerParam.w0_def, zeroOutParam])
  refine ⟨fun eps _ p ↦ ?_, fun _ _ _ _ p ↦ ?_, hl, hne, hdiv⟩
  · rw [coordDeriv_darcyLoss_zero_of_res_zero (contDiff_oscCosA.differentiable (by norm_num))
      contDiff_tanh_three (fun i ↦ hPde0 eps (pts_c i)) (fun j ↦ hreal0 (pts_b j)) p, neg_zero]
  · rcases p with _ | _ | _ | ⟨⟩ <;> norm_num [zeroOutParam]

private lemma ellipticOp1D_oscCosA_const_at {x eps₁ eps₂ : ℝ}
    (ha_eq : oscCosA (x / eps₁) = oscCosA (x / eps₂))
    (hda₁ : deriv oscCosA (x / eps₁) = 0) (hda₂ : deriv oscCosA (x / eps₂) = 0)
    (w : OneLayerParam 1 → ℝ) :
    ellipticOp1D oscCosA eps₁ (oneLayerRealize Real.tanh w) x =
      ellipticOp1D oscCosA eps₂ (oneLayerRealize Real.tanh w) x := by
  have ha_diff := contDiff_oscCosA.differentiable (by norm_num)
  have hσ2 : ContDiff ℝ 2 Real.tanh := contDiff_tanh_three.of_le (by norm_num)
  rw [ellipticOp1D_oneLayerRealize w (ha_diff _) hσ2,
    ellipticOp1D_oneLayerRealize w (ha_diff _) hσ2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ellipticOp1D_expanded (ha_diff _) (hasDerivAt_deriv_oneLayerFeature w j hσ2).differentiableAt,
    ellipticOp1D_expanded (ha_diff _) (hasDerivAt_deriv_oneLayerFeature w j hσ2).differentiableAt,
    ha_eq, hda₁, hda₂]; simp

private lemma const_norm_ntk_of_op_eq {ι_b : Type*} [Fintype ι_b]
    {a sigma : ℝ → ℝ} (pts_c : Fin 1 → ℝ) (pts_b : ι_b → ℝ) (lam : ℝ)
    (th₀ : OneLayerParam 1 → ℝ) {eps₁ eps₂ : ℝ}
    (hop : ∀ w : OneLayerParam 1 → ℝ,
      ellipticOp1D a eps₁ (oneLayerRealize sigma w) (pts_c 0) =
        ellipticOp1D a eps₂ (oneLayerRealize sigma w) (pts_c 0)) :
    ‖ntkMatrix (Fintype.card (Fin 1) : ℝ) (Fintype.card ι_b : ℝ) lam
      (fun w i ↦ ellipticOp1D a eps₁ (oneLayerRealize sigma w) (pts_c i))
      (fun w j ↦ oneLayerRealize sigma w (pts_b j)) th₀‖ =
    ‖ntkMatrix (Fintype.card (Fin 1) : ℝ) (Fintype.card ι_b : ℝ) lam
      (fun w i ↦ ellipticOp1D a eps₂ (oneLayerRealize sigma w) (pts_c i))
      (fun w j ↦ oneLayerRealize sigma w (pts_b j)) th₀‖ := by
  congr 2; ext w i; rw [Fin.eq_zero i]; exact hop w

/-- Intended-domain non-vacuity witness instantiating every hypothesis and conclusion of
`oneLayer_gradientFlow_ntk_blowup` on a width-`1` `tanh` network with `a(y) = 2 + cos(2π y)`,
interior collocation point `1/3`, boundary points `±π`, and a genuinely non-stationary gradient
flow `u(x; θ(τ)) = exp(-τ)` having nonzero residual and nonzero velocity throughout `[0, 1]`. -/
theorem oneLayer_ntk_blowup_nonvacuity :
    ∃ (a sigma f g : ℝ → ℝ) (pts_c : Fin 1 → ℝ) (pts_b : Fin 2 → ℝ) (lam : ℝ)
      (th th' : ℝ → ℝ → OneLayerParam 1 → ℝ)
      (eps0 T C t : ℝ) (l : Fin 1) (α : Fin 1),
      ContDiff ℝ ⊤ sigma ∧ (∀ z : ℝ, 0 < deriv sigma z) ∧ ContDiff ℝ 1 a ∧
      Function.Periodic a 1 ∧ (∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂) ∧ (∀ y : ℝ, 1 ≤ a y ∧ a y ≤ 3) ∧
      0 < eps0 ∧ 0 < T ∧ t ∈ Set.Icc 0 T ∧
      (∀ i : Fin 1, pts_c i ∈ Set.Ioo (-Real.pi) Real.pi) ∧
      (∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p,
        HasDerivAt (fun s ↦ th eps s p) (th' eps τ p) τ ∧
        th' eps τ p = -coordDeriv (darcyLoss (ellipticOp1D a eps)
          (oneLayerRealize sigma) f g pts_c pts_b lam) (th eps τ) p) ∧
      (∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p, |th eps τ p| ≤ C) ∧
      IsAsympLargerThanEps (fun eps ↦ oneLayerW0 (th eps t) l) ∧ pts_c α ≠ 0 ∧
      (∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T,
        residualVec (fun w i ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
          (fun w j ↦ oneLayerRealize sigma w (pts_b j))
          (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th eps τ) ≠ 0 ∧
        th' eps τ ≠ 0) ∧
      ((∀ eps ∈ Set.Ioo 0 eps0, HasDerivAt
        (fun τ ↦ residualVec (fun w i ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
          (fun w j ↦ oneLayerRealize sigma w (pts_b j))
          (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th eps τ))
        (-(ntkMatrix (Fintype.card (Fin 1) : ℝ) (Fintype.card (Fin 2) : ℝ) lam
            (fun w i ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
            (fun w j ↦ oneLayerRealize sigma w (pts_b j)) (th eps t) *ᵥ
          residualVec (fun w i ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
            (fun w j ↦ oneLayerRealize sigma w (pts_b j))
            (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th eps t))) t) ∧
        ∃ epsSeq : ℕ → ℝ, StrictAnti epsSeq ∧ Tendsto epsSeq atTop (𝓝[>] 0) ∧
          Tendsto (fun k ↦ ntkUU (Fintype.card (Fin 1) : ℝ)
            (fun w i ↦ ellipticOp1D a (epsSeq k) (oneLayerRealize sigma w) (pts_c i))
            (th (epsSeq k) t) α α) atTop atTop ∧
          Tendsto (fun k ↦ ‖ntkMatrix (Fintype.card (Fin 1) : ℝ) (Fintype.card (Fin 2) : ℝ) lam
            (fun w i ↦ ellipticOp1D a (epsSeq k) (oneLayerRealize sigma w) (pts_c i))
            (fun w j ↦ oneLayerRealize sigma w (pts_b j)) (th (epsSeq k) t)‖) atTop atTop) := by
  let pts_c : Fin 1 → ℝ := ![1 / 3]; let pts_b : Fin 2 → ℝ := ![-Real.pi, Real.pi]
  let f : ℝ → ℝ := fun _ ↦ 0
  let th : ℝ → ℝ → OneLayerParam 1 → ℝ := fun _ τ ↦ expDecayParam τ
  let th' : ℝ → ℝ → OneLayerParam 1 → ℝ := fun _ τ ↦ expDecayParamDeriv τ
  have ha_diff : Differentiable ℝ oscCosA := contDiff_oscCosA.differentiable (by norm_num)
  have hflow : ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p : OneLayerParam 1,
      HasDerivAt (fun s ↦ th eps s p) (th' eps τ p) τ ∧
      th' eps τ p = -coordDeriv (darcyLoss (ellipticOp1D oscCosA eps)
        (oneLayerRealize Real.tanh) f f pts_c pts_b 1) (th eps τ) p := fun eps _ τ _ p ↦
    ⟨hasDerivAt_expDecayParam τ p, expDecayParam_gradFlow ha_diff pts_c eps τ p⟩
  have hbd : ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p : OneLayerParam 1,
      |th eps τ p| ≤ (1 : ℝ) := fun _ _ _ hτ p ↦ expDecayParam_abs_le hτ.1 p
  have hl : IsAsympLargerThanEps (fun eps ↦ oneLayerW0 (th eps (1 / 2)) (0 : Fin 1)) :=
    (asymp_one_w0 (fun _ ↦ by simp [th, oneLayerW0_def, OneLayerParam.w0_def, expDecayParam])).1
  have hpts_in : ∀ i : Fin 1, pts_c i ∈ Set.Ioo (-Real.pi) Real.pi := fun i ↦ by
    rw [Fin.eq_zero i]; have hpi := Real.two_le_pi; dsimp [pts_c]; constructor <;> linarith
  have hpt : pts_c 0 ≠ 0 := by norm_num [pts_c]
  have hconc := oneLayer_gradientFlow_ntk_blowup (d := 1) (ι_c := Fin 1) (ι_b := Fin 2)
    (a := oscCosA) (sigma := Real.tanh) (f := f) (g := f) (pts_c := pts_c) (pts_b := pts_b)
    (lam := 1) (th := th) (th' := fun eps ↦ th' eps (1 / 2)) (eps0 := 1) (T := 1) (C := 1)
    (t := 1 / 2) contDiff_tanh_three deriv_tanh_pos contDiff_oscCosA periodic_oscCosA
    oscCosA_nonconst zero_lt_one ⟨by norm_num, by norm_num⟩
    (fun eps heps p ↦ (hflow eps heps (1 / 2) ⟨by norm_num, by norm_num⟩ p).1)
    (fun eps heps p ↦ (hflow eps heps (1 / 2) ⟨by norm_num, by norm_num⟩ p).2) hbd hl hpt
  exact ⟨oscCosA, Real.tanh, f, f, pts_c, pts_b, 1, th, th', 1, 1, 1, 1 / 2, 0, 0,
    contDiff_tanh_top, deriv_tanh_pos, contDiff_oscCosA, periodic_oscCosA, oscCosA_nonconst,
    oscCosA_bounds, zero_lt_one, zero_lt_one, ⟨by norm_num, by norm_num⟩, hpts_in, hflow, hbd, hl,
    hpt, fun eps _ τ _ ↦ expDecayParam_nonzero pts_c eps τ, hconc⟩

/-- Non-vacuity witness instantiating every hypothesis and conclusion of
`oneLayer_ntk_blowup_tendsto` on `a(y) = 2 + sin(2π y)` (`a'(0) = 2π > 0`), smooth `tanh`,
collocation point `0`, boundary points `±π`, and the non-stationary gradient flow
`u(x; θ(τ)) = exp(-τ)`, yielding the full right-hand limit `ε → 0⁺`. -/
theorem oneLayer_ntk_blowup_tendsto_nonvacuity :
    ∃ (a sigma f g : ℝ → ℝ) (pts_c : Fin 1 → ℝ) (pts_b : Fin 2 → ℝ) (lam : ℝ)
      (th th' : ℝ → ℝ → OneLayerParam 1 → ℝ)
      (eps0 T C t : ℝ) (l : Fin 1),
      ContDiff ℝ ⊤ sigma ∧ (∀ z : ℝ, 0 < deriv sigma z) ∧ ContDiff ℝ 1 a ∧
      Function.Periodic a 1 ∧ (∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂) ∧ (∀ y : ℝ, 1 ≤ a y ∧ a y ≤ 3) ∧
      0 < eps0 ∧ 0 < T ∧ t ∈ Set.Icc 0 T ∧
      (∀ i : Fin 1, pts_c i ∈ Set.Ioo (-Real.pi) Real.pi) ∧
      (∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p,
        HasDerivAt (fun s ↦ th eps s p) (th' eps τ p) τ ∧
        th' eps τ p = -coordDeriv (darcyLoss (ellipticOp1D a eps)
          (oneLayerRealize sigma) f g pts_c pts_b lam) (th eps τ) p) ∧
      (∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p, |th eps τ p| ≤ C) ∧
      IsAsympLargerThanEps (fun eps ↦ oneLayerW0 (th eps t) l) ∧
      (∃ α : Fin 1, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ eps in 𝓝[>] 0, δ ≤ |deriv a (pts_c α / eps)|) ∧
      (∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T,
        residualVec (fun w i ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
          (fun w j ↦ oneLayerRealize sigma w (pts_b j))
          (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th eps τ) ≠ 0 ∧
        th' eps τ ≠ 0) ∧
      Tendsto (fun eps ↦ ‖ntkMatrix (Fintype.card (Fin 1) : ℝ) (Fintype.card (Fin 2) : ℝ) lam
        (fun w i ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
        (fun w j ↦ oneLayerRealize sigma w (pts_b j)) (th eps t)‖) (𝓝[>] 0) atTop := by
  let pts_c : Fin 1 → ℝ := ![0]; let pts_b : Fin 2 → ℝ := ![-Real.pi, Real.pi]
  let f : ℝ → ℝ := fun _ ↦ 0
  let th : ℝ → ℝ → OneLayerParam 1 → ℝ := fun _ τ ↦ expDecayParam τ
  let th' : ℝ → ℝ → OneLayerParam 1 → ℝ := fun _ τ ↦ expDecayParamDeriv τ
  have ha_diff : Differentiable ℝ oscSinA := contDiff_oscSinA.differentiable (by norm_num)
  have hflow : ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p : OneLayerParam 1,
      HasDerivAt (fun s ↦ th eps s p) (th' eps τ p) τ ∧
      th' eps τ p = -coordDeriv (darcyLoss (ellipticOp1D oscSinA eps)
        (oneLayerRealize Real.tanh) f f pts_c pts_b 1) (th eps τ) p := fun eps _ τ _ p ↦
    ⟨hasDerivAt_expDecayParam τ p, expDecayParam_gradFlow ha_diff pts_c eps τ p⟩
  have hbd : ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p : OneLayerParam 1,
      |th eps τ p| ≤ (1 : ℝ) := fun _ _ _ hτ p ↦ expDecayParam_abs_le hτ.1 p
  have hl : IsAsympLargerThanEps (fun eps ↦ oneLayerW0 (th eps (1 / 2)) (0 : Fin 1)) :=
    (asymp_one_w0 (fun _ ↦ by simp [th, oneLayerW0_def, OneLayerParam.w0_def, expDecayParam])).1
  have hpts_in : ∀ i : Fin 1, pts_c i ∈ Set.Ioo (-Real.pi) Real.pi := fun i ↦ by
    rw [Fin.eq_zero i]; have hpi := Real.pi_pos; dsimp [pts_c]; constructor <;> linarith
  have hderiv_lb : ∃ α : Fin 1, ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ eps in 𝓝[>] 0, δ ≤ |deriv oscSinA (pts_c α / eps)| := by
    refine ⟨0, 2 * Real.pi, by positivity, Eventually.of_forall fun eps ↦ ?_⟩
    simp [pts_c, deriv_oscSinA, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have htend := oneLayer_ntk_blowup_tendsto (d := 1) (ι_c := Fin 1) (ι_b := Fin 2)
    (Fintype.card (Fin 2) : ℝ) 1 pts_b (N_c := (Fintype.card (Fin 1) : ℝ)) (a := oscSinA)
    (sigma := Real.tanh) (pts_c := pts_c) (th := th) (eps0 := 1) (T := 1) (C := 1) (t := 1 / 2)
    (by norm_num) (contDiff_tanh_three.of_le (by norm_num)) deriv_tanh_pos contDiff_oscSinA
    periodic_oscSinA zero_lt_one ⟨by norm_num, by norm_num⟩ hbd hl hderiv_lb
  exact ⟨oscSinA, Real.tanh, f, f, pts_c, pts_b, 1, th, th', 1, 1, 1, 1 / 2, 0,
    contDiff_tanh_top, deriv_tanh_pos, contDiff_oscSinA, periodic_oscSinA, oscSinA_nonconst,
    oscSinA_bounds, zero_lt_one, zero_lt_one, ⟨by norm_num, by norm_num⟩, hpts_in, hflow, hbd, hl,
    hderiv_lb, fun eps _ τ _ ↦ expDecayParam_nonzero pts_c eps τ, htend⟩

/-- Erratum counterexample for the unguarded 1D blow-up theorem when `pts_c = ![0]`:
every standing hypothesis (`C^∞` `tanh`, `C^1` 1-periodic non-constant `a` with `1 ≤ a ≤ 3`,
interior collocation in `(-π, π)`, global gradient flow `u(x) = tanh x` on `[0, 1]`, strict
uniform bound `C = 2`, `IsAsympLargerThanEps` and `ε / W^{(0)}_l → 0`) holds, yet
`‖ntkMatrix ...‖` is constant in `ε > 0`, refuting both the continuous limit `ε → 0⁺` and
divergence along every sequence `ε_k`. -/
theorem main_thm_zero_collocation_counterexample :
    ∃ (a sigma f g : ℝ → ℝ) (pts_c : Fin 1 → ℝ) (pts_b : Fin 2 → ℝ) (lam : ℝ)
      (th th' : ℝ → ℝ → OneLayerParam 1 → ℝ)
      (eps0 T C t : ℝ) (l : Fin 1),
      ContDiff ℝ ⊤ sigma ∧ (∀ z : ℝ, 0 < deriv sigma z) ∧ ContDiff ℝ 1 a ∧
      Function.Periodic a 1 ∧ (∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂) ∧ (∀ y : ℝ, 1 ≤ a y ∧ a y ≤ 3) ∧
      0 < eps0 ∧ 0 < T ∧ t ∈ Set.Icc 0 T ∧
      (∀ i : Fin 1, pts_c i ∈ Set.Ioo (-Real.pi) Real.pi) ∧
      (∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p,
        HasDerivAt (fun s ↦ th eps s p) (th' eps τ p) τ ∧
        th' eps τ p = -coordDeriv (darcyLoss (ellipticOp1D a eps)
          (oneLayerRealize sigma) f g pts_c pts_b lam) (th eps τ) p) ∧
      (∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p, |th eps τ p| < C) ∧
      IsAsympLargerThanEps (fun eps ↦ oneLayerW0 (th eps t) l) ∧
      ((∀ eps > 0, oneLayerW0 (th eps t) l ≠ 0) ∧
        Tendsto (fun eps ↦ eps / oneLayerW0 (th eps t) l) (𝓝[>] 0) (𝓝 0)) ∧
      ¬ Tendsto (fun eps ↦ ‖ntkMatrix (Fintype.card (Fin 1) : ℝ) (Fintype.card (Fin 2) : ℝ) lam
          (fun w i ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
          (fun w j ↦ oneLayerRealize sigma w (pts_b j)) (th eps t)‖) (𝓝[>] 0) atTop ∧
      ∀ epsSeq : ℕ → ℝ, ¬ Tendsto (fun k ↦
        ‖ntkMatrix (Fintype.card (Fin 1) : ℝ) (Fintype.card (Fin 2) : ℝ) lam
          (fun w i ↦ ellipticOp1D a (epsSeq k) (oneLayerRealize sigma w) (pts_c i))
          (fun w j ↦ oneLayerRealize sigma w (pts_b j)) (th (epsSeq k) t)‖) atTop atTop := by
  have ha_diff := contDiff_oscCosA.differentiable (by norm_num)
  have hσ2 : ContDiff ℝ 2 Real.tanh := contDiff_tanh_three.of_le (by norm_num)
  have hda0 : deriv oscCosA 0 = 0 := by rw [deriv_oscCosA]; simp
  have hop_eq : ∀ eps : ℝ, ∀ w : OneLayerParam 1 → ℝ,
      ellipticOp1D oscCosA eps (oneLayerRealize Real.tanh w) 0 =
        ellipticOp1D oscCosA 1 (oneLayerRealize Real.tanh w) 0 := fun eps ↦
    ellipticOp1D_oscCosA_const_at (by simp) (by simp [hda0]) (by simp [hda0])
  have hreal_th0 : ∀ x, oneLayerRealize Real.tanh unitTanhParam x = Real.tanh x := fun x ↦ by
    rw [oneLayerRealize_eq, Fin.sum_univ_one]
    simp_rw [oneLayerFeature_def, oneLayerW0_def, oneLayerB0_def, oneLayerW1_def,
      oneLayerB1_def, OneLayerParam.w0_def, OneLayerParam.b0_def, OneLayerParam.w1_def,
      OneLayerParam.b1_def]
    simp [unitTanhParam]
  have hPde0 : ∀ eps i,
      ellipticOp1D oscCosA eps (oneLayerRealize Real.tanh unitTanhParam) ((![0] : Fin 1 → ℝ) i) =
        0 := fun eps i ↦ by
    rw [Fin.eq_zero i, show (![0] : Fin 1 → ℝ) 0 = 0 from rfl,
      ellipticOp1D_oneLayerRealize unitTanhParam (ha_diff _) hσ2, Fin.sum_univ_one,
      ellipticOp1D_expanded (ha_diff _)
        (hasDerivAt_deriv_oneLayerFeature unitTanhParam 0 hσ2).differentiableAt,
      deriv_deriv_oneLayerFeature_eq unitTanhParam 0 hσ2, oneLayerB0_def, OneLayerParam.b0_def]
    simp [zero_div, hda0, unitTanhParam, deriv_deriv_tanh_zero]
  have hflow : ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p : OneLayerParam 1,
      HasDerivAt (fun _ ↦ unitTanhParam p) (0 : ℝ) τ ∧
      (0 : ℝ) = -coordDeriv (darcyLoss (ellipticOp1D oscCosA eps) (oneLayerRealize Real.tanh)
        (fun _ ↦ 0) Real.tanh ![0] ![-Real.pi, Real.pi] 1) unitTanhParam p := fun eps _ τ _ p ↦ by
    refine ⟨hasDerivAt_const τ _, ?_⟩
    rw [coordDeriv_darcyLoss_zero_of_res_zero ha_diff contDiff_tanh_three
      (hPde0 eps) (fun j ↦ hreal_th0 _) p, neg_zero]
  have hbd : ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ p : OneLayerParam 1, |unitTanhParam p| < (2 : ℝ) := fun _ _ _ _ p ↦ by
    rcases p with _ | _ | _ | ⟨⟩ <;> norm_num [unitTanhParam]
  have hpts_in : ∀ i : Fin 1, (![0] : Fin 1 → ℝ) i ∈ Set.Ioo (-Real.pi) Real.pi := fun i ↦ by
    rw [Fin.eq_zero i]; have hpi := Real.pi_pos; constructor <;> simp [hpi]
  obtain ⟨hl, hne, hdiv⟩ := asymp_one_w0 (w := fun _ ↦ oneLayerW0 unitTanhParam (0 : Fin 1))
    (fun _ ↦ by simp [oneLayerW0_def, OneLayerParam.w0_def, unitTanhParam])
  refine ⟨oscCosA, Real.tanh, fun _ ↦ 0, Real.tanh, ![0], ![-Real.pi, Real.pi], 1,
    fun _ _ ↦ unitTanhParam, fun _ _ _ ↦ 0, 1, 1, 2, 1 / 2, 0, contDiff_tanh_top,
    deriv_tanh_pos, contDiff_oscCosA, periodic_oscCosA, oscCosA_nonconst, oscCosA_bounds,
    zero_lt_one, zero_lt_one, ⟨by norm_num, by norm_num⟩, hpts_in, hflow, hbd, hl, ⟨hne, hdiv⟩,
    fun htend ↦ ?_, fun epsSeq htend ↦ ?_⟩
  · simp_rw [fun eps ↦ const_norm_ntk_of_op_eq ![0] ![-Real.pi, Real.pi] 1 unitTanhParam
      (hop_eq eps)] at htend
    exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds htend
  · simp_rw [fun k ↦ const_norm_ntk_of_op_eq ![0] ![-Real.pi, Real.pi] 1 unitTanhParam
      (hop_eq (epsSeq k))] at htend
    exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds htend

/-- Erratum counterexample showing the 1D blow-up theorem cannot hold as a full limit `ε → 0⁺`:
every standing hypothesis (`C^∞` `tanh`, `C^1` 1-periodic non-constant `a` with `1 ≤ a ≤ 3`,
nonzero interior collocation point `pts_c = ![1]`, global gradient flow on `[0, 1]`, strict
uniform bound `C = 2`, `IsAsympLargerThanEps` and `ε / W^{(0)}_l → 0`) holds, yet
`ε_k = 1 / (k + 1) → 0⁺` hits zeros of `oscCosA'` and keeps `‖ntkMatrix ...‖` constant,
disproving `Tendsto ... (𝓝[>] 0) atTop`. -/
theorem main_thm_non_sequential_counterexample :
    ∃ (a sigma f g : ℝ → ℝ) (pts_c : Fin 1 → ℝ) (pts_b : Fin 2 → ℝ) (lam : ℝ)
      (th th' : ℝ → ℝ → OneLayerParam 1 → ℝ)
      (eps0 T C t : ℝ) (l : Fin 1) (α : Fin 1),
      ContDiff ℝ ⊤ sigma ∧ (∀ z : ℝ, 0 < deriv sigma z) ∧ ContDiff ℝ 1 a ∧
      Function.Periodic a 1 ∧ (∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂) ∧ (∀ y : ℝ, 1 ≤ a y ∧ a y ≤ 3) ∧
      0 < eps0 ∧ 0 < T ∧ t ∈ Set.Icc 0 T ∧
      (∀ i : Fin 1, pts_c i ∈ Set.Ioo (-Real.pi) Real.pi) ∧
      (∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p,
        HasDerivAt (fun s ↦ th eps s p) (th' eps τ p) τ ∧
        th' eps τ p = -coordDeriv (darcyLoss (ellipticOp1D a eps)
          (oneLayerRealize sigma) f g pts_c pts_b lam) (th eps τ) p) ∧
      (∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p, |th eps τ p| < C) ∧
      IsAsympLargerThanEps (fun eps ↦ oneLayerW0 (th eps t) l) ∧
      ((∀ eps > 0, oneLayerW0 (th eps t) l ≠ 0) ∧
        Tendsto (fun eps ↦ eps / oneLayerW0 (th eps t) l) (𝓝[>] 0) (𝓝 0)) ∧
      pts_c α ≠ 0 ∧
      ¬ Tendsto (fun eps ↦ ‖ntkMatrix (Fintype.card (Fin 1) : ℝ) (Fintype.card (Fin 2) : ℝ) lam
          (fun w i ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
          (fun w j ↦ oneLayerRealize sigma w (pts_b j)) (th eps t)‖) (𝓝[>] 0) atTop := by
  obtain ⟨hgrad, hbd, hl, hne, hdiv⟩ := zeroOutParam_stationary ![1] ![-Real.pi, Real.pi]
  have hpts_in : ∀ i : Fin 1, (![1] : Fin 1 → ℝ) i ∈ Set.Ioo (-Real.pi) Real.pi := fun i ↦ by
    rw [Fin.eq_zero i]; have hpi := Real.two_le_pi; constructor <;> simp <;> linarith
  have hflow : ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p : OneLayerParam 1,
      HasDerivAt (fun _ ↦ zeroOutParam p) (0 : ℝ) τ ∧
      (0 : ℝ) = -coordDeriv (darcyLoss (ellipticOp1D oscCosA eps) (oneLayerRealize Real.tanh)
        (fun _ ↦ 0) (fun _ ↦ 0) ![1] ![-Real.pi, Real.pi] 1) zeroOutParam p :=
    fun eps heps τ _ p ↦ ⟨hasDerivAt_const τ _, hgrad eps heps p⟩
  refine ⟨oscCosA, Real.tanh, fun _ ↦ 0, fun _ ↦ 0, ![1], ![-Real.pi, Real.pi], 1,
    fun _ _ ↦ zeroOutParam, fun _ _ _ ↦ 0, 1, 1, 2, 1 / 2, 0, 0, contDiff_tanh_top,
    deriv_tanh_pos, contDiff_oscCosA, periodic_oscCosA, oscCosA_nonconst, oscCosA_bounds,
    zero_lt_one, zero_lt_one, ⟨by norm_num, by norm_num⟩, hpts_in, hflow, hbd, hl, ⟨hne, hdiv⟩,
    by norm_num, fun htend ↦ ?_⟩
  let epsSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hseq : Tendsto epsSeq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds),
      Eventually.of_forall fun k ↦ div_pos zero_lt_one (by positivity)⟩
  have hop_eq : ∀ k : ℕ, ∀ w : OneLayerParam 1 → ℝ,
      ellipticOp1D oscCosA (epsSeq k) (oneLayerRealize Real.tanh w) 1 =
        ellipticOp1D oscCosA 1 (oneLayerRealize Real.tanh w) 1 := fun k ↦ by
    have hdiv' : 1 / epsSeq k = ((k + 1 : ℕ) : ℝ) := by dsimp [epsSeq]; push_cast; simp
    have hda0 : deriv oscCosA 0 = 0 := by rw [deriv_oscCosA]; simp
    refine ellipticOp1D_oscCosA_const_at ?_ ?_ ?_
    · rw [hdiv', div_one]
      simpa using (periodic_oscCosA.nat_mul (k + 1) 0).trans (periodic_oscCosA.nat_mul 1 0).symm
    · rw [hdiv']; simpa [hda0] using (periodic_oscCosA.deriv.nat_mul (k + 1) 0)
    · rw [div_one]; simpa [hda0] using (periodic_oscCosA.deriv.nat_mul 1 0)
  have hcomp := htend.comp hseq
  simp_rw [Function.comp_def, fun k ↦ const_norm_ntk_of_op_eq ![1] ![-Real.pi, Real.pi] 1
    zeroOutParam (hop_eq k)] at hcomp
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds hcomp

end NonVacuityAndCounterexamples

end Papers.arxiv_2212_13531
