module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2212_13531.MultilayerBlowup
public import Papers.arxiv_2212_13531.MultilayerCalculus
public import Papers.arxiv_2212_13531.MultilayerDefs
public import Papers.arxiv_2212_13531.NtkMatrixAndGradientFlow
public import Papers.arxiv_2212_13531.PinnLossesAndOperator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Frobenius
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
# Multilayer NTK Sign-Cancellation Counterexample and Non-Vacuity Witnesses

This module constructs the width-2 depth-2 sign-cancellation counterexample to the unqualified
multilayer NTK blow-up claim (Theorem 3.3 and Corollary 3.4) and intended-domain non-vacuity
witnesses for `ml_ntk_blowup_consistent_sign`, `ml_gradientFlow_ntk_blowup` (along a genuinely
non-stationary gradient-flow trajectory with nonzero residual and velocity on `[0, 1]`), and
`ml_ntk_blowup_tendsto` (full right-hand limit as `\epsilon \downarrow 0`) in Arnav Gangal,
Luis Kim, and Sean P. Carney, *Physics informed neural networks for elliptic equations with
oscillatory differential operators*, `arXiv:2212.13531v2` (2023). All results are proved under
standard Lean axioms.

## Main declarations

- **Counterexample**: `Papers.arxiv_2212_13531.second_thm_cancellation_counterexample`.
- **Non-vacuity witnesses**:
  `Papers.arxiv_2212_13531.multilayer_ntk_blowup_nonvacuity`,
  `Papers.arxiv_2212_13531.ml_gradientFlow_ntk_blowup_nonvacuity`,
  `Papers.arxiv_2212_13531.ml_ntk_blowup_tendsto_nonvacuity`.

## Source correspondence

- `ntk_theory.tex:575–615` (Theorem 3.3 and Corollary 3.4) & `second_thm_proof.tex:107–122`:
  `second_thm_cancellation_counterexample`, `multilayer_ntk_blowup_nonvacuity`,
  `ml_gradientFlow_ntk_blowup_nonvacuity`, `ml_ntk_blowup_tendsto_nonvacuity`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13531

open Filter Matrix Topology
open scoped Matrix.Norms.Frobenius

/-! ### Width-2 Depth-2 Sign-Cancellation Counterexample and Non-Vacuity Witnesses -/

section CounterexampleAndNonvacuity

private lemma sum_fin_one_eq {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    ∑ i, f i = f ⟨0, by omega⟩ := by subst hn; exact Fin.sum_univ_one f

private lemma sum_fin_two_eq {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    ∑ i, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by subst hn; exact Fin.sum_univ_two f

private abbrev ceDim : Fin 3 → ℕ := ![1, 2, 1]
private lemma ceDim0 : ceDim 0 = 1 := rfl

private def ceParam : MultiLayerParam 2 ceDim → ℝ
  | .weight l _ j => if (l : ℕ) = 0 then 1 else if (j : ℕ) = 0 then 1 else -1
  | _ => 0

private lemma ceParam_abs_le_one (p : MultiLayerParam 2 ceDim) : |ceParam p| ≤ 1 := by
  cases p <;> dsimp only [ceParam] <;> (try split_ifs) <;> norm_num

private lemma ceParam_weight_abs_eq_one (l : Fin 2)
    (i : Fin (ceDim l.succ)) (j : Fin (ceDim l.castSucc)) : |mlWeight ceParam l i j| = 1 := by
  rw [mlWeight_def]; dsimp only [ceParam]; split_ifs <;> norm_num

private lemma ceParam_hiddenEval_two (x : ℝ)
    (i : Fin (ceDim ⟨2, Nat.lt_succ_of_le le_rfl⟩)) :
    mlHiddenEval Real.tanh ceParam 2 le_rfl x i = 0 := by
  have h0 : ∀ j : Fin (ceDim (Fin.castSucc ⟨0, by decide⟩)),
      mlHiddenEval Real.tanh ceParam 0 (by decide) x j = x := fun _ ↦ rfl
  have h1 : ∀ k : Fin (ceDim (Fin.castSucc ⟨1, by decide⟩)),
      mlHiddenEval Real.tanh ceParam 1 (by decide) x k = Real.tanh x := fun k ↦ by
    rw [mlHiddenEval_succ]; dsimp only
    rw [sum_fin_one_eq (by decide), mlWeight_def, mlBias_def, h0]; simp [ceParam]
  rw [mlHiddenEval_succ]; dsimp only
  rw [sum_fin_two_eq (by decide), mlWeight_def, mlWeight_def, mlBias_def, h1, h1]; simp [ceParam]

private lemma ceParam_realize_update (p : MultiLayerParam 2 ceDim) (w y : ℝ) :
    mlRealize Real.tanh ceDim0 (Function.update ceParam p w) y =
      if p = .outBias then w else 0 := by
  rw [mlRealize_eq, sum_fin_one_eq (by decide), mlOutWeight_def, mlOutBias_def]
  cases p with
  | weight _ _ _ | bias _ _ =>
    rw [Function.update_of_ne (by rintro ⟨⟩), Function.update_of_ne (by rintro ⟨⟩)]; simp [ceParam]
  | outWeight γ =>
    obtain rfl : γ = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp γ.isLt)
    rw [Function.update_self, Function.update_of_ne (by rintro ⟨⟩),
      show mlHiddenEval Real.tanh (Function.update ceParam (.outWeight ⟨0, by decide⟩) w) 2
          le_rfl y _ = 0 from (mlHiddenEval_update_outWeight Real.tanh ceParam (⟨0, by decide⟩ :
          Fin (ceDim (Fin.last 2))) w 2 le_rfl y _).trans (ceParam_hiddenEval_two y _)]
    simp [ceParam]
  | outBias => rw [Function.update_of_ne (by rintro ⟨⟩), Function.update_self]; simp [ceParam]

private lemma ceParam_realize_eq_zero (y : ℝ) : mlRealize Real.tanh ceDim0 ceParam y = 0 := by
  have h := ceParam_realize_update .outBias (ceParam .outBias) y
  rw [Function.update_eq_self] at h; simpa [ceParam] using h

private lemma oscConductivity_contDiff {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun y : ℝ ↦ 2 + Real.cos (2 * Real.pi * y)) :=
  contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private lemma oscConductivity_periodic :
    Function.Periodic (fun y : ℝ ↦ 2 + Real.cos (2 * Real.pi * y)) 1 := fun y ↦ by
  dsimp only
  rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring, Real.cos_add_two_pi]

private lemma oscConductivity_bounds (y : ℝ) :
    1 ≤ (fun z : ℝ ↦ 2 + Real.cos (2 * Real.pi * z)) y ∧
      (fun z : ℝ ↦ 2 + Real.cos (2 * Real.pi * z)) y ≤ 3 := by
  dsimp only
  exact ⟨by linarith [Real.neg_one_le_cos (2 * Real.pi * y)],
    by linarith [Real.cos_le_one (2 * Real.pi * y)]⟩

private lemma oscConductivity_nonconst : ∃ y₁ y₂ : ℝ,
    (fun y : ℝ ↦ 2 + Real.cos (2 * Real.pi * y)) y₁ ≠
      (fun y : ℝ ↦ 2 + Real.cos (2 * Real.pi * y)) y₂ :=
  ⟨0, 1 / 2, by dsimp only; norm_num [show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring]⟩

private lemma oscSinConductivity_contDiff {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun y : ℝ ↦ 2 + Real.sin (2 * Real.pi * y)) :=
  contDiff_const.add (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma oscSinConductivity_periodic :
    Function.Periodic (fun y : ℝ ↦ 2 + Real.sin (2 * Real.pi * y)) 1 := fun y ↦ by
  dsimp only
  rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring, Real.sin_add_two_pi]

private lemma oscSinConductivity_bounds (y : ℝ) :
    1 ≤ (fun z : ℝ ↦ 2 + Real.sin (2 * Real.pi * z)) y ∧
      (fun z : ℝ ↦ 2 + Real.sin (2 * Real.pi * z)) y ≤ 3 := by
  dsimp only
  exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * y)],
    by linarith [Real.sin_le_one (2 * Real.pi * y)]⟩

private lemma oscSinConductivity_nonconst : ∃ y₁ y₂ : ℝ,
    (fun y : ℝ ↦ 2 + Real.sin (2 * Real.pi * y)) y₁ ≠
      (fun y : ℝ ↦ 2 + Real.sin (2 * Real.pi * y)) y₂ :=
  ⟨0, 1 / 4, by
    dsimp only
    rw [mul_zero, Real.sin_zero,
      show (2 : ℝ) * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num⟩

private lemma deriv_oscSinConductivity_zero :
    deriv (fun y : ℝ ↦ 2 + Real.sin (2 * Real.pi * y)) 0 = 2 * Real.pi := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
  have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * Real.pi * y))
      (Real.cos (2 * Real.pi * 0) * (2 * Real.pi)) 0 :=
    (Real.hasDerivAt_sin (2 * Real.pi * 0)).comp 0 hlin
  exact (hsin.const_add 2).deriv.trans (by simp)

private lemma rpow_half_tendsto_zero :
    Tendsto (fun eps : ℝ ↦ eps ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun eps : ℝ ↦ eps ^ (1 / 2 : ℝ)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)
  exact (by simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
    (hcont.continuousAt (x := 0)).tendsto :
      Tendsto (fun eps : ℝ ↦ eps ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds

private lemma inv_rpow_half_tendsto_atTop :
    Tendsto (fun eps : ℝ ↦ (eps ^ (1 / (2 : ℝ)))⁻¹) (𝓝[>] 0) atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    rpow_half_tendsto_zero (eventually_mem_nhdsWithin.mono fun _ (heps : 0 < _) ↦
      Real.rpow_pos_of_pos heps _))

/-- Explicit width-2, depth-2 sign-cancellation counterexample to the unqualified multilayer
NTK blow-up claim: all standing regularity (`ContDiff ℝ ⊤ Real.tanh`), coercivity/boundedness
(`1 ≤ a y ≤ 3`), periodicity, interior collocation (`pts_c 0 ∈ (0, 2)` with boundary `{0, 2}`),
strict uniform parameter bound (`|th| ≤ 1 < 2`), exact gradient-flow, and `|W^{(l)}_{ij}| ≫ ε^{1/2}`
assumptions hold on `[0, 1]`, yet sign cancellation in `W^{(2)} = (1, -1)` forces `u^{(2)}_0 ≡ 0`,
so `ntkUU = 0`, `ntkUB = 0`, `ntkBU = 0`, and `‖ntkMatrix ...‖_F = 1` for every `ε > 0`, refuting
both the literal `𝓝[>] 0` limit and every sequential limit. -/
theorem second_thm_cancellation_counterexample :
    ∃ (d : Fin 3 → ℕ) (hd0 : d 0 = 1) (a : ℝ → ℝ) (pts_c : Fin 1 → ℝ) (pts_b : Fin 2 → ℝ)
      (th : ℝ → ℝ → MultiLayerParam 2 d → ℝ),
      d = ![1, 2, 1] ∧ ContDiff ℝ ⊤ Real.tanh ∧ (∀ z : ℝ, 0 < deriv Real.tanh z) ∧
      ContDiff ℝ 1 a ∧ Function.Periodic a 1 ∧ (∀ y : ℝ, 1 ≤ a y ∧ a y ≤ 3) ∧
      (∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂) ∧ pts_c 0 ≠ 0 ∧ pts_c 0 ∈ Set.Ioo (0 : ℝ) 2 ∧
      pts_b = ![0, 2] ∧
      (∀ eps : ℝ, 0 < eps → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : MultiLayerParam 2 d,
        HasDerivAt (fun τ ↦ th eps τ p) 0 t ∧ (0 : ℝ) = -coordDeriv
          (darcyLoss (ellipticOp1D a eps) (mlRealize Real.tanh hd0) 0 0 pts_c pts_b 1)
          (th eps t) p) ∧
      (∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ p : MultiLayerParam 2 d, |th eps t p| ≤ 1 ∧ |th eps t p| < 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (l : Fin 2) (i : Fin (d l.succ)) (j : Fin (d l.castSucc)),
        Tendsto (fun eps ↦ eps ^ (1 / 2 : ℝ) / |mlWeight (th eps t) l i j|) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (l : Fin 2) (i : Fin (d l.succ)) (j : Fin (d l.castSucc)),
        Tendsto (fun eps ↦ |mlWeight (th eps t) l i j| / eps ^ (1 / (2 : ℝ)))
          (𝓝[>] 0) atTop) ∧
      (∀ eps : ℝ, ∀ t : ℝ, ∀ x : ℝ, ∀ i : Fin (d ⟨2, Nat.lt_succ_of_le le_rfl⟩),
        mlHiddenEval Real.tanh (th eps t) 2 le_rfl x i = 0) ∧
      (∀ eps : ℝ, ∀ t : ℝ,
        ntkUU (1 : ℝ) (fun w i ↦ ellipticOp1D a eps (mlRealize Real.tanh hd0 w) (pts_c i))
          (th eps t) = 0 ∧
        ntkUB (2 : ℝ) 1 (fun w i ↦ ellipticOp1D a eps (mlRealize Real.tanh hd0 w) (pts_c i))
          (fun w j ↦ mlRealize Real.tanh hd0 w (pts_b j)) (th eps t) = 0 ∧
        ntkBU (1 : ℝ) (fun w i ↦ ellipticOp1D a eps (mlRealize Real.tanh hd0 w) (pts_c i))
          (fun w j ↦ mlRealize Real.tanh hd0 w (pts_b j)) (th eps t) = 0 ∧
        ‖ntkMatrix (1 : ℝ) (2 : ℝ) 1
          (fun w i ↦ ellipticOp1D a eps (mlRealize Real.tanh hd0 w) (pts_c i))
          (fun w j ↦ mlRealize Real.tanh hd0 w (pts_b j)) (th eps t)‖ = 1) ∧
      (∀ t : ℝ, ¬ Tendsto (fun eps ↦ ‖ntkMatrix (1 : ℝ) (2 : ℝ) 1
          (fun w i ↦ ellipticOp1D a eps (mlRealize Real.tanh hd0 w) (pts_c i))
          (fun w j ↦ mlRealize Real.tanh hd0 w (pts_b j)) (th eps t)‖)
          (𝓝[>] 0) atTop) ∧
      (∀ t : ℝ, ∀ epsSeq : ℕ → ℝ, ¬ Tendsto (fun k ↦ ‖ntkMatrix (1 : ℝ) (2 : ℝ) 1
          (fun w i ↦ ellipticOp1D a (epsSeq k) (mlRealize Real.tanh hd0 w) (pts_c i))
          (fun w j ↦ mlRealize Real.tanh hd0 w (pts_b j)) (th (epsSeq k) t)‖)
          atTop atTop) := by
  let a : ℝ → ℝ := fun y ↦ 2 + Real.cos (2 * Real.pi * y)
  let pts_c : Fin 1 → ℝ := ![1]; let pts_b : Fin 2 → ℝ := ![0, 2]
  let th : ℝ → ℝ → MultiLayerParam 2 ceDim → ℝ := fun _ _ ↦ ceParam
  have hsigma_pos : ∀ z : ℝ, 0 < deriv Real.tanh z := fun z ↦ by rw [Real.deriv_tanh]; positivity
  have hcd_op : ∀ (eps x : ℝ) (p : MultiLayerParam 2 ceDim), coordDeriv
      (fun w ↦ ellipticOp1D a eps (mlRealize Real.tanh ceDim0 w) x) ceParam p = 0 := fun _ x p ↦ by
    rw [coordDeriv_def, show (fun w ↦ ellipticOp1D a _ (mlRealize Real.tanh ceDim0
        (Function.update ceParam p w)) x) = fun _ ↦ 0 from funext fun w ↦ by
      rw [show mlRealize Real.tanh ceDim0 (Function.update ceParam p w) =
          fun _ ↦ if p = .outBias then w else 0 from funext fun y ↦ ceParam_realize_update p w y,
        ellipticOp1D_const], deriv_const]
  have hcd_b : ∀ (x : ℝ) (p : MultiLayerParam 2 ceDim), coordDeriv
      (fun w ↦ mlRealize Real.tanh ceDim0 w x) ceParam p = if p = .outBias then 1 else 0 := by
    intro x p; rw [coordDeriv_def, show (fun w ↦ mlRealize Real.tanh ceDim0
        (Function.update ceParam p w) x) = fun w ↦ if p = .outBias then w else 0 from
      funext fun w ↦ ceParam_realize_update p w x]; split_ifs <;> simp
  have hntk_vals : ∀ eps : ℝ, ∀ t : ℝ,
      ntkUU (1 : ℝ) (fun w i ↦ ellipticOp1D a eps (mlRealize Real.tanh ceDim0 w) (pts_c i))
        (th eps t) = 0 ∧
      ntkUB (2 : ℝ) 1 (fun w i ↦ ellipticOp1D a eps (mlRealize Real.tanh ceDim0 w) (pts_c i))
        (fun w j ↦ mlRealize Real.tanh ceDim0 w (pts_b j)) (th eps t) = 0 ∧
      ntkBU (1 : ℝ) (fun w i ↦ ellipticOp1D a eps (mlRealize Real.tanh ceDim0 w) (pts_c i))
        (fun w j ↦ mlRealize Real.tanh ceDim0 w (pts_b j)) (th eps t) = 0 ∧
      ‖ntkMatrix (1 : ℝ) (2 : ℝ) 1
        (fun w i ↦ ellipticOp1D a eps (mlRealize Real.tanh ceDim0 w) (pts_c i))
        (fun w j ↦ mlRealize Real.tanh ceDim0 w (pts_b j)) (th eps t)‖ = 1 := fun eps t ↦ by
    have huu : ntkUU (1 : ℝ) (fun w i ↦ ellipticOp1D a eps (mlRealize Real.tanh ceDim0 w)
        (pts_c i)) (th eps t) = 0 := by ext i j; simp [ntkUU_apply, th, hcd_op]
    have hub : ntkUB (2 : ℝ) 1 (fun w i ↦ ellipticOp1D a eps (mlRealize Real.tanh ceDim0 w)
        (pts_c i)) (fun w j ↦ mlRealize Real.tanh ceDim0 w (pts_b j)) (th eps t) = 0 := by
      ext i j; simp [ntkUB_apply, th, hcd_op]
    have hbu : ntkBU (1 : ℝ) (fun w i ↦ ellipticOp1D a eps (mlRealize Real.tanh ceDim0 w)
        (pts_c i)) (fun w j ↦ mlRealize Real.tanh ceDim0 w (pts_b j)) (th eps t) = 0 := by
      ext i j; simp [ntkBU_apply, th, hcd_op]
    have hbb : ∀ i j : Fin 2, ntkBB (2 : ℝ) 1 (fun w k ↦ mlRealize Real.tanh ceDim0 w
        (pts_b k)) (th eps t) i j = 1 / 2 := fun i j ↦ by
      rw [ntkBB_apply]; dsimp only [th]; simp_rw [hcd_b]; simp
    refine ⟨huu, hub, hbu, ?_⟩; rw [Matrix.frobenius_norm_def, ntkMatrix_def]
    simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, huu, hub, hbu, Matrix.zero_apply,
      norm_zero, Real.rpow_two, hbb]; norm_num
  refine ⟨ceDim, ceDim0, a, pts_c, pts_b, th, rfl, Real.contDiff_tanh, hsigma_pos,
    oscConductivity_contDiff, oscConductivity_periodic, oscConductivity_bounds,
    oscConductivity_nonconst, by norm_num [pts_c], ⟨by norm_num [pts_c], by norm_num [pts_c]⟩, rfl,
    fun eps _ t _ p ↦ ⟨hasDerivAt_const t (ceParam p), ?_⟩,
    fun _ _ _ _ p ↦ ⟨ceParam_abs_le_one p, lt_of_le_of_lt (ceParam_abs_le_one p) (by norm_num)⟩,
    fun t _ l i j ↦ ?_, fun t _ l i j ↦ ?_,
    fun _ _ x i ↦ ceParam_hiddenEval_two x i, hntk_vals, fun t htop ↦ ?_, fun t epsSeq htop ↦ ?_⟩
  · have hgrad := coordDeriv_darcyLoss_eq (fun _ ↦ differentiable_ellipticOp1D_mlRealize_param
        ceDim0 Real.contDiff_tanh (oscConductivity_contDiff.differentiable one_ne_zero _) ceParam)
      (fun j ↦ differentiable_mlRealize_param ceDim0 ((Real.contDiff_tanh (n := 1)).differentiable
        one_ne_zero) (pts_b j) ceParam) p (L_op := ellipticOp1D a eps)
      (u := mlRealize Real.tanh ceDim0) (f := 0) (g := 0) (pts_c := pts_c)
      (pts_b := pts_b) (lam := 1)
    have hrp : ∀ i : Fin 1, residualPde (ellipticOp1D a eps) (mlRealize Real.tanh ceDim0) 0
        (pts_c i) ceParam = 0 := fun i ↦ by
      rw [residualPde_apply, Pi.zero_apply, sub_zero, show mlRealize Real.tanh ceDim0 ceParam =
        fun _ ↦ 0 from funext ceParam_realize_eq_zero, ellipticOp1D_const]
    have hrb : ∀ j : Fin 2, residualB (mlRealize Real.tanh ceDim0) 0 (pts_b j) ceParam = 0 :=
      fun j ↦ by rw [residualB_apply, Pi.zero_apply, sub_zero, ceParam_realize_eq_zero]
    dsimp only [th]; rw [hgrad]
    simp only [hrp, hrb, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, neg_zero]
  · rw [show (fun eps : ℝ ↦ eps ^ (1 / 2 : ℝ) / |mlWeight (th eps t) l i j|) =
        fun eps : ℝ ↦ eps ^ (1 / 2 : ℝ) from funext fun eps ↦ by
      dsimp only [th]; rw [ceParam_weight_abs_eq_one l i j, div_one]]; exact rpow_half_tendsto_zero
  · rw [show (fun eps : ℝ ↦ |mlWeight (th eps t) l i j| / eps ^ (1 / (2 : ℝ))) =
        fun eps : ℝ ↦ (eps ^ (1 / (2 : ℝ)))⁻¹ from funext fun eps ↦ by
      dsimp only [th]; rw [ceParam_weight_abs_eq_one l i j, one_div]]
    exact inv_rpow_half_tendsto_atTop
  · rw [show (fun eps : ℝ ↦ ‖ntkMatrix (1 : ℝ) (2 : ℝ) 1
        (fun w i ↦ ellipticOp1D a eps (mlRealize Real.tanh ceDim0 w) (pts_c i))
        (fun w j ↦ mlRealize Real.tanh ceDim0 w (pts_b j)) (th eps t)‖) = fun _ ↦ 1 from
      funext fun eps ↦ (hntk_vals eps t).2.2.2] at htop
    obtain ⟨_, hle⟩ := (tendsto_atTop.mp htop 2).exists; linarith
  · rw [show (fun k : ℕ ↦ ‖ntkMatrix (1 : ℝ) (2 : ℝ) 1
        (fun w i ↦ ellipticOp1D a (epsSeq k) (mlRealize Real.tanh ceDim0 w) (pts_c i))
        (fun w j ↦ mlRealize Real.tanh ceDim0 w (pts_b j)) (th (epsSeq k) t)‖) = fun _ ↦ 1 from
      funext fun k ↦ (hntk_vals (epsSeq k) t).2.2.2] at htop
    obtain ⟨_, hle⟩ := (tendsto_atTop.mp htop 2).exists; linarith

private def nvParam : MultiLayerParam 2 ceDim → ℝ
  | .weight _ _ _ | .outWeight _ => 1
  | .bias _ _ | .outBias => 0

private lemma nvParam_abs_le_one (p : MultiLayerParam 2 ceDim) : |nvParam p| ≤ 1 := by
  cases p <;> simp [nvParam]

private lemma nvParam_weight_eq_one (l : Fin 2)
    (i : Fin (ceDim l.succ)) (j : Fin (ceDim l.castSucc)) : mlWeight nvParam l i j = 1 := rfl

/-- Intended-domain non-vacuity witness instantiating `ml_ntk_blowup_consistent_sign` on a
width-2 depth-2 `Real.tanh` network with strictly positive weights, oscillatory conductivity
`a(y) = 2 + cos(2π y)`, and collocation point `x_0 = 1 / 3 ≠ 0`. -/
theorem multilayer_ntk_blowup_nonvacuity :
    ∃ (d : Fin 3 → ℕ) (hd0 : d 0 = 1) (a : ℝ → ℝ) (pts_c : Fin 1 → ℝ) (pts_b : Fin 2 → ℝ)
      (th : ℝ → ℝ → MultiLayerParam 2 d → ℝ) (epsSeq : ℕ → ℝ),
      d = ![1, 2, 1] ∧ a = (fun y ↦ 2 + Real.cos (2 * Real.pi * y)) ∧ pts_c = ![1 / 3] ∧
      (∀ eps t l i j, mlWeight (th eps t) l i j = 1) ∧
      StrictAnti epsSeq ∧ Tendsto epsSeq atTop (𝓝[>] 0) ∧
      Tendsto (fun k ↦ ‖ntkMatrix (1 : ℝ) (2 : ℝ) 1
        (fun w i ↦ ellipticOp1D a (epsSeq k) (mlRealize Real.tanh hd0 w) (pts_c i))
        (fun w j ↦ mlRealize Real.tanh hd0 w (pts_b j)) (th (epsSeq k) 0)‖) atTop atTop := by
  have hd_pos : ∀ l : Fin 3, 0 < ceDim l := fun l ↦ by fin_cases l <;> decide
  let a : ℝ → ℝ := fun y ↦ 2 + Real.cos (2 * Real.pi * y)
  let pts_c : Fin 1 → ℝ := ![1 / 3]; let pts_b : Fin 2 → ℝ := ![0, 1]
  let th : ℝ → ℝ → MultiLayerParam 2 ceDim → ℝ := fun _ _ ↦ nvParam
  have hsigma_pos : ∀ z : ℝ, 0 < deriv Real.tanh z := fun z ↦ by rw [Real.deriv_tanh]; positivity
  have hbd : ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ p : MultiLayerParam 2 ceDim, |th eps t p| ≤ 1 := fun _ _ _ _ p ↦ nvParam_abs_le_one p
  have hsign : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ l : Fin 2, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ (i : Fin (ceDim l.succ)) (j : Fin (ceDim l.castSucc)),
        0 < s * mlWeight (th eps 0) l i j := Eventually.of_forall fun eps l ↦ ⟨1, Or.inl rfl,
    fun i j ↦ by rw [show mlWeight (th eps 0) l i j = 1 from nvParam_weight_eq_one l i j]; norm_num⟩
  have hdom : ∀ (l : Fin 2) (i : Fin (ceDim l.succ)) (j : Fin (ceDim l.castSucc)), Tendsto
      (fun eps ↦ |mlWeight (th eps 0) l i j| / eps ^ (1 / (2 : ℝ))) (𝓝[>] (0 : ℝ)) atTop := by
    intro l i j
    rw [show (fun eps : ℝ ↦ |mlWeight (th eps 0) l i j| / eps ^ (1 / (2 : ℝ))) =
        fun eps : ℝ ↦ (eps ^ (1 / (2 : ℝ)))⁻¹ from funext fun eps ↦ by
      rw [show mlWeight (th eps 0) l i j = 1 from nvParam_weight_eq_one l i j, abs_one, one_div]]
    exact inv_rpow_half_tendsto_atTop
  obtain ⟨epsSeq, hanti, heps_tend, hblow⟩ := ml_ntk_blowup_consistent_sign (Λ := 2)
    (by decide) hd_pos ceDim0 Real.contDiff_tanh hsigma_pos oscConductivity_contDiff
    oscConductivity_periodic oscConductivity_nonconst zero_lt_one hbd
    ⟨le_rfl, zero_le_one⟩ pts_c pts_b 1 0 (by norm_num [pts_c]) hsign hdom
  simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat] at hblow
  exact ⟨ceDim, ceDim0, a, pts_c, pts_b, th, epsSeq, rfl, rfl, rfl,
    fun _ _ l i j ↦ nvParam_weight_eq_one l i j, hanti, heps_tend, hblow⟩

private noncomputable def nvFlowParam (τ : ℝ) : MultiLayerParam 2 ceDim → ℝ
  | .weight _ _ _ => 1
  | .bias _ _ => 0
  | .outWeight _ => 0
  | .outBias => Real.exp (-τ)

private noncomputable def nvFlowParamDeriv (τ : ℝ) : MultiLayerParam 2 ceDim → ℝ
  | .outBias => -Real.exp (-τ)
  | _ => 0

private lemma nvFlowParam_abs_le_one {τ : ℝ} (hτ : 0 ≤ τ) (p : MultiLayerParam 2 ceDim) :
    |nvFlowParam τ p| ≤ 1 := by
  cases p with
  | weight _ _ _ | bias _ _ | outWeight _ => simp [nvFlowParam]
  | outBias =>
    simp only [nvFlowParam, abs_of_pos (Real.exp_pos (-τ)), Real.exp_le_one_iff]
    linarith

private lemma nvFlowParam_weight_eq_one (τ : ℝ) (l : Fin 2)
    (i : Fin (ceDim l.succ)) (j : Fin (ceDim l.castSucc)) :
    mlWeight (nvFlowParam τ) l i j = 1 := rfl

private lemma hasDerivAt_nvFlowParam (τ : ℝ) (p : MultiLayerParam 2 ceDim) :
    HasDerivAt (fun s ↦ nvFlowParam s p) (nvFlowParamDeriv τ p) τ := by
  cases p with
  | weight _ _ _ | bias _ _ | outWeight _ =>
    exact hasDerivAt_const τ _
  | outBias =>
    simpa [Function.comp_def, nvFlowParam, nvFlowParamDeriv] using
      ((Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_neg τ)).congr_deriv (by ring)

private lemma mlHiddenEval_tanh_neg_of_bias_zero {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {w : MultiLayerParam Λ d → ℝ} (hb : ∀ (l : Fin Λ) (i : Fin (d l.succ)), mlBias w l i = 0) :
    ∀ (l : ℕ) (hl : l ≤ Λ) (x : ℝ) (i : Fin (d ⟨l, Nat.lt_succ_of_le hl⟩)),
      mlHiddenEval Real.tanh w l hl (-x) i = -mlHiddenEval Real.tanh w l hl x i
  | 0, _, _, _ => rfl
  | l + 1, hl, x, i => by
    rw [mlHiddenEval_succ, mlHiddenEval_succ]; dsimp only
    rw [hb, add_zero, add_zero]
    simp_rw [mlHiddenEval_tanh_neg_of_bias_zero hb l (Nat.le_of_lt hl) x, mul_neg,
      Finset.sum_neg_distrib, Real.tanh_neg]

private lemma nvFlowParam_realize_eq (τ y : ℝ) :
    mlRealize Real.tanh ceDim0 (nvFlowParam τ) y = Real.exp (-τ) := by
  rw [mlRealize_eq, mlOutBias_def]
  simp_rw [mlOutWeight_def]
  simp [nvFlowParam]

private lemma nvFlowParam_realize_update (τ : ℝ) (p : MultiLayerParam 2 ceDim) (v y : ℝ) :
    mlRealize Real.tanh ceDim0 (Function.update (nvFlowParam τ) p v) y =
      match p with
      | .weight _ _ _ | .bias _ _ => Real.exp (-τ)
      | .outWeight γ => v * mlHiddenEval Real.tanh (nvFlowParam τ) 2 le_rfl y γ + Real.exp (-τ)
      | .outBias => v := by
  rw [mlRealize_eq, sum_fin_one_eq (by decide), mlOutWeight_def, mlOutBias_def]
  cases p with
  | weight _ _ _ | bias _ _ =>
    rw [Function.update_of_ne (by rintro ⟨⟩), Function.update_of_ne (by rintro ⟨⟩)]
    simp [nvFlowParam]
  | outWeight γ =>
    obtain rfl : γ = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp γ.isLt)
    rw [Function.update_self, Function.update_of_ne (by rintro ⟨⟩),
      show mlHiddenEval Real.tanh (Function.update (nvFlowParam τ) (.outWeight ⟨0, by decide⟩) v) 2
          le_rfl y _ = mlHiddenEval Real.tanh (nvFlowParam τ) 2 le_rfl y _ from
        mlHiddenEval_update_outWeight Real.tanh (nvFlowParam τ)
          (⟨0, by decide⟩ : Fin (ceDim (Fin.last 2))) v 2 le_rfl y _]
    simp [nvFlowParam]
  | outBias =>
    rw [Function.update_of_ne (by rintro ⟨⟩), Function.update_self]
    simp [nvFlowParam]

private lemma nvFlowParam_coordDeriv_realize (τ x : ℝ) (p : MultiLayerParam 2 ceDim) :
    coordDeriv (fun w ↦ mlRealize Real.tanh ceDim0 w x) (nvFlowParam τ) p =
      match p with
      | .weight _ _ _ | .bias _ _ => 0
      | .outWeight γ => mlHiddenEval Real.tanh (nvFlowParam τ) 2 le_rfl x γ
      | .outBias => 1 := by
  rw [coordDeriv_def, show (fun v ↦ mlRealize Real.tanh ceDim0
      (Function.update (nvFlowParam τ) p v) x) = fun v ↦ match p with
        | .weight _ _ _ | .bias _ _ => Real.exp (-τ)
        | .outWeight γ => v * mlHiddenEval Real.tanh (nvFlowParam τ) 2 le_rfl x γ + Real.exp (-τ)
        | .outBias => v from funext fun v ↦ nvFlowParam_realize_update τ p v x]
  cases p with
  | weight _ _ _ | bias _ _ | outWeight _ | outBias => simp

/-- Intended-domain non-stationary gradient-flow non-vacuity witness instantiating every
hypothesis and conclusion of `ml_gradientFlow_ntk_blowup` on a width-2 depth-2 `Real.tanh`
network with oscillatory conductivity `a(y) = 2 + cos(2π y) ∈ [1, 3]`, interior collocation
point `x_0 = 1 / 3 ∈ (-π, π)`, boundary `{-π, π}`, and exponentially decaying output bias
`b^{(3)}(τ) = exp(-τ)` solving exact gradient flow with nonzero residual and velocity on all of
`[0, 1]`. -/
theorem ml_gradientFlow_ntk_blowup_nonvacuity :
    ∃ (d : Fin 3 → ℕ) (hd0 : d 0 = 1) (a sigma f g : ℝ → ℝ)
      (pts_c : Fin 1 → ℝ) (pts_b : Fin 2 → ℝ) (lam : ℝ)
      (th th' : ℝ → ℝ → MultiLayerParam 2 d → ℝ)
      (eps0 T C t : ℝ) (α : Fin 1),
      d = ![1, 2, 1] ∧ (∀ l : Fin 3, 0 < d l) ∧ ContDiff ℝ ⊤ sigma ∧
      (∀ z : ℝ, 0 < deriv sigma z) ∧ ContDiff ℝ 1 a ∧ Function.Periodic a 1 ∧
      (∀ y : ℝ, 1 ≤ a y ∧ a y ≤ 3) ∧ (∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂) ∧
      0 < eps0 ∧ t ∈ Set.Icc 0 T ∧
      (∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p,
        HasDerivAt (fun s ↦ th eps s p) (th' eps τ p) τ) ∧
      (∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p,
        th' eps τ p = -coordDeriv (darcyLoss (ellipticOp1D a eps)
          (mlRealize sigma hd0) f g pts_c pts_b lam) (th eps τ) p) ∧
      (∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p, |th eps τ p| ≤ C) ∧
      (∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T,
        residualVec (fun w i ↦ ellipticOp1D a eps (mlRealize sigma hd0 w) (pts_c i))
          (fun w j ↦ mlRealize sigma hd0 w (pts_b j))
          (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th eps τ) ≠ 0) ∧
      (∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, th' eps τ ≠ 0) ∧
      pts_c α ≠ 0 ∧ pts_c α ∈ Set.Ioo (-Real.pi) Real.pi ∧ pts_b = ![-Real.pi, Real.pi] ∧
      (∀ᶠ eps in 𝓝[>] 0, ∀ l : Fin 2, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ (i : Fin (d l.succ)) (j : Fin (d l.castSucc)), 0 < s * mlWeight (th eps t) l i j) ∧
      (∀ (l : Fin 2) (i : Fin (d l.succ)) (j : Fin (d l.castSucc)),
        Tendsto (fun eps ↦ |mlWeight (th eps t) l i j| / eps ^ (1 / (2 : ℝ)))
          (𝓝[>] 0) atTop) ∧
      ((∀ eps ∈ Set.Ioo 0 eps0, HasDerivAt (fun τ ↦ residualVec
          (fun w i ↦ ellipticOp1D a eps (mlRealize sigma hd0 w) (pts_c i))
          (fun w j ↦ mlRealize sigma hd0 w (pts_b j))
          (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th eps τ))
        (-(ntkMatrix (Fintype.card (Fin 1) : ℝ) (Fintype.card (Fin 2) : ℝ) lam
            (fun w i ↦ ellipticOp1D a eps (mlRealize sigma hd0 w) (pts_c i))
            (fun w j ↦ mlRealize sigma hd0 w (pts_b j)) (th eps t) *ᵥ
          residualVec (fun w i ↦ ellipticOp1D a eps (mlRealize sigma hd0 w) (pts_c i))
            (fun w j ↦ mlRealize sigma hd0 w (pts_b j))
            (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th eps t))) t) ∧
      (∃ epsSeq : ℕ → ℝ, StrictAnti epsSeq ∧ Tendsto epsSeq atTop (𝓝[>] 0) ∧
        Tendsto (fun k ↦ ‖ntkMatrix (Fintype.card (Fin 1) : ℝ) (Fintype.card (Fin 2) : ℝ) lam
          (fun w i ↦ ellipticOp1D a (epsSeq k) (mlRealize sigma hd0 w) (pts_c i))
          (fun w j ↦ mlRealize sigma hd0 w (pts_b j)) (th (epsSeq k) t)‖) atTop atTop)) := by
  have hd_pos : ∀ l : Fin 3, 0 < ceDim l := fun l ↦ by fin_cases l <;> decide
  let a : ℝ → ℝ := fun y ↦ 2 + Real.cos (2 * Real.pi * y)
  let pts_c : Fin 1 → ℝ := ![1 / 3]; let pts_b : Fin 2 → ℝ := ![-Real.pi, Real.pi]
  let th : ℝ → ℝ → MultiLayerParam 2 ceDim → ℝ := fun _ τ ↦ nvFlowParam τ
  let th' : ℝ → ℝ → MultiLayerParam 2 ceDim → ℝ := fun _ τ ↦ nvFlowParamDeriv τ
  have hsigma_pos : ∀ z : ℝ, 0 < deriv Real.tanh z := fun z ↦ by rw [Real.deriv_tanh]; positivity
  have hdiff_global : ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ p : MultiLayerParam 2 ceDim, HasDerivAt (fun s ↦ th eps s p) (th' eps τ p) τ :=
    fun _ _ τ _ p ↦ hasDerivAt_nvFlowParam τ p
  have hgrad_global : ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ p : MultiLayerParam 2 ceDim, th' eps τ p = -coordDeriv (darcyLoss (ellipticOp1D a eps)
        (mlRealize Real.tanh ceDim0) 0 0 pts_c pts_b 1) (th eps τ) p := fun eps _ τ _ p ↦ by
    have hg := coordDeriv_darcyLoss_eq (fun _ ↦ differentiable_ellipticOp1D_mlRealize_param
        ceDim0 Real.contDiff_tanh (oscConductivity_contDiff.differentiable one_ne_zero _)
        (nvFlowParam τ))
      (fun j ↦ differentiable_mlRealize_param ceDim0 ((Real.contDiff_tanh (n := 1)).differentiable
        one_ne_zero) (pts_b j) (nvFlowParam τ)) p (L_op := ellipticOp1D a eps)
      (u := mlRealize Real.tanh ceDim0) (f := 0) (g := 0) (pts_c := pts_c)
      (pts_b := pts_b) (lam := 1)
    have hrp : ∀ i : Fin 1, residualPde (ellipticOp1D a eps) (mlRealize Real.tanh ceDim0)
        0 (pts_c i) (nvFlowParam τ) = 0 := fun i ↦ by
      rw [residualPde_apply, Pi.zero_apply, sub_zero,
        show mlRealize Real.tanh ceDim0 (nvFlowParam τ) = fun _ ↦ Real.exp (-τ) from
          funext (nvFlowParam_realize_eq τ), ellipticOp1D_const]
    have hrb : ∀ j : Fin 2, residualB (mlRealize Real.tanh ceDim0) 0 (pts_b j)
        (nvFlowParam τ) = Real.exp (-τ) := fun j ↦ by
      rw [residualB_apply, Pi.zero_apply, sub_zero, nvFlowParam_realize_eq]
    have hodd : ∀ γ : Fin (ceDim (Fin.last 2)),
        mlHiddenEval Real.tanh (nvFlowParam τ) 2 le_rfl (-Real.pi) γ =
          -mlHiddenEval Real.tanh (nvFlowParam τ) 2 le_rfl Real.pi γ := fun γ ↦
      mlHiddenEval_tanh_neg_of_bias_zero (fun _ _ ↦ rfl) 2 le_rfl Real.pi γ
    dsimp only [th, th']; rw [hg]
    simp only [hrp, hrb, zero_mul, Finset.sum_const_zero, mul_zero, zero_add,
      Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, nvFlowParam_coordDeriv_realize]
    cases p with
    | weight _ _ _ | bias _ _ => simp [nvFlowParamDeriv]
    | outWeight γ =>
      dsimp only [pts_b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [hodd γ]; simp [nvFlowParamDeriv]
    | outBias => simp [nvFlowParamDeriv]; ring
  have hbd : ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ p : MultiLayerParam 2 ceDim, |th eps τ p| ≤ 1 :=
    fun _ _ _ hτ p ↦ nvFlowParam_abs_le_one hτ.1 p
  have hres_ne : ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      residualVec (fun w i ↦ ellipticOp1D a eps (mlRealize Real.tanh ceDim0 w) (pts_c i))
        (fun w j ↦ mlRealize Real.tanh ceDim0 w (pts_b j))
        (fun i ↦ (0 : ℝ → ℝ) (pts_c i)) (fun j ↦ (0 : ℝ → ℝ) (pts_b j)) (th eps τ) ≠ 0 := by
    intro eps _ τ _ h0
    have hval := congrFun h0 (Sum.inr (0 : Fin 2))
    simp only [residualVec_inr, Pi.zero_apply, sub_zero, th, nvFlowParam_realize_eq] at hval
    exact (Real.exp_pos (-τ)).ne' hval
  have hvel_ne : ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1, th' eps τ ≠ 0 := by
    intro eps _ τ _ h0
    have hval := congrFun h0 .outBias
    simp only [th', nvFlowParamDeriv, Pi.zero_apply, neg_eq_zero] at hval
    exact (Real.exp_pos (-τ)).ne' hval
  have hpts : pts_c 0 ≠ 0 := by norm_num [pts_c]
  have hpts_ioo : pts_c 0 ∈ Set.Ioo (-Real.pi) Real.pi := by
    refine ⟨?_, ?_⟩ <;> dsimp only [pts_c, Matrix.cons_val_zero] <;> linarith [Real.pi_gt_three]
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsign : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ l : Fin 2, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ (i : Fin (ceDim l.succ)) (j : Fin (ceDim l.castSucc)),
        0 < s * mlWeight (th eps (1 / 2)) l i j := Eventually.of_forall fun eps l ↦ ⟨1, Or.inl rfl,
    fun i j ↦ by
      rw [show mlWeight (th eps (1 / 2)) l i j = 1 from nvFlowParam_weight_eq_one (1 / 2) l i j]
      norm_num⟩
  have hdom : ∀ (l : Fin 2) (i : Fin (ceDim l.succ)) (j : Fin (ceDim l.castSucc)), Tendsto
      (fun eps ↦ |mlWeight (th eps (1 / 2)) l i j| / eps ^ (1 / (2 : ℝ)))
      (𝓝[>] (0 : ℝ)) atTop := by
    intro l i j
    rw [show (fun eps : ℝ ↦ |mlWeight (th eps (1 / 2)) l i j| / eps ^ (1 / (2 : ℝ))) =
        fun eps : ℝ ↦ (eps ^ (1 / (2 : ℝ)))⁻¹ from funext fun eps ↦ by
      rw [show mlWeight (th eps (1 / 2)) l i j = 1 from nvFlowParam_weight_eq_one (1 / 2) l i j,
        abs_one, one_div]]
    exact inv_rpow_half_tendsto_atTop
  have hconc := ml_gradientFlow_ntk_blowup (Λ := 2) (by decide) hd_pos ceDim0 Real.contDiff_tanh
    hsigma_pos oscConductivity_contDiff oscConductivity_periodic oscConductivity_nonconst
    zero_lt_one hbd ht pts_c pts_b 1 (fun eps heps p ↦ hdiff_global eps heps (1 / 2) ht p)
    (fun eps heps p ↦ hgrad_global eps heps (1 / 2) ht p) 0 hpts hsign hdom
  exact ⟨ceDim, ceDim0, a, Real.tanh, 0, 0, pts_c, pts_b, 1, th, th', 1, 1, 1, 1 / 2, 0,
    rfl, hd_pos, Real.contDiff_tanh, hsigma_pos, oscConductivity_contDiff,
    oscConductivity_periodic, oscConductivity_bounds, oscConductivity_nonconst,
    zero_lt_one, ht, hdiff_global, hgrad_global, hbd, hres_ne, hvel_ne, hpts, hpts_ioo, rfl,
    hsign, hdom, hconc⟩

private lemma nvParam_deriv_hiddenEval_two_zero
    (γ : Fin (ceDim ⟨2, Nat.lt_succ_of_le le_rfl⟩)) :
    deriv (fun y ↦ mlHiddenEval Real.tanh nvParam 2 le_rfl y γ) 0 = 2 := by
  have h0_val : ∀ j : Fin (ceDim (Fin.castSucc ⟨0, by decide⟩)),
      mlHiddenEval Real.tanh nvParam 0 (by decide) 0 j = 0 := fun _ ↦ rfl
  have h0_deriv : ∀ j : Fin (ceDim (Fin.castSucc ⟨0, by decide⟩)),
      deriv (fun y ↦ mlHiddenEval Real.tanh nvParam 0 (by decide) y j) 0 = 1 := fun _ ↦ by
    change deriv (fun y : ℝ ↦ y) 0 = 1
    simp
  have h1_val : ∀ k : Fin (ceDim (Fin.castSucc ⟨1, by decide⟩)),
      mlHiddenEval Real.tanh nvParam 1 (by decide) 0 k = 0 := fun k ↦ by
    rw [mlHiddenEval_succ]; dsimp only
    rw [sum_fin_one_eq (by decide), mlWeight_def, mlBias_def, h0_val]
    simp [nvParam]
  have h1_deriv : ∀ k : Fin (ceDim (Fin.castSucc ⟨1, by decide⟩)),
      deriv (fun y ↦ mlHiddenEval Real.tanh nvParam 1 (by decide) y k) 0 = 1 := fun k ↦ by
    rw [deriv_mlHiddenEval_succ Real.contDiff_tanh nvParam (by decide) k 0]
    rw [sum_fin_one_eq (by decide), sum_fin_one_eq (by decide), mlWeight_def, mlBias_def,
      h0_val, h0_deriv, Real.deriv_tanh]
    simp [nvParam]
  rw [deriv_mlHiddenEval_succ Real.contDiff_tanh nvParam le_rfl γ 0]
  rw [sum_fin_two_eq (by decide), sum_fin_two_eq (by decide), mlWeight_def, mlWeight_def,
    mlBias_def, h1_val, h1_val, h1_deriv, h1_deriv, Real.deriv_tanh]
  simp [nvParam]
  norm_num

/-- Intended-domain non-vacuity witness instantiating every hypothesis and the full right-hand
limit conclusion of `ml_ntk_blowup_tendsto` on a width-2 depth-2 `Real.tanh` network with
oscillatory conductivity `a(y) = 2 + sin(2π y) ∈ [1, 3]` (`deriv a 0 = 2π > 0`), interior
collocation point `x_0 = 0 ∈ (-π, π)`, and boundary `{-π, π}`. -/
theorem ml_ntk_blowup_tendsto_nonvacuity :
    ∃ (d : Fin 3 → ℕ) (hd0 : d 0 = 1) (a sigma : ℝ → ℝ)
      (pts_c : Fin 1 → ℝ) (pts_b : Fin 2 → ℝ) (lam : ℝ)
      (th : ℝ → ℝ → MultiLayerParam 2 d → ℝ)
      (eps0 T C δ t : ℝ) (α : Fin 1) (γ : Fin (d (Fin.last 2))),
      d = ![1, 2, 1] ∧ (∀ l : Fin 3, 0 < d l) ∧ ContDiff ℝ ⊤ sigma ∧
      (∀ z : ℝ, 0 < deriv sigma z) ∧ ContDiff ℝ 1 a ∧ Function.Periodic a 1 ∧
      (∀ y : ℝ, 1 ≤ a y ∧ a y ≤ 3) ∧ (∃ y₁ y₂ : ℝ, a y₁ ≠ a y₂) ∧
      0 < eps0 ∧ 0 < δ ∧ t ∈ Set.Icc 0 T ∧
      pts_c α ∈ Set.Ioo (-Real.pi) Real.pi ∧ pts_b = ![-Real.pi, Real.pi] ∧
      (∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p, |th eps τ p| ≤ C) ∧
      (∀ᶠ eps in 𝓝[>] 0, δ ≤ |deriv a (pts_c α / eps)|) ∧
      Tendsto (fun eps ↦
        |deriv (fun y ↦ mlHiddenEval sigma (th eps t) 2 le_rfl y γ) (pts_c α)| / eps)
        (𝓝[>] 0) atTop ∧
      Tendsto (fun eps ↦ ‖ntkMatrix (Fintype.card (Fin 1) : ℝ) (Fintype.card (Fin 2) : ℝ) lam
        (fun w i ↦ ellipticOp1D a eps (mlRealize sigma hd0 w) (pts_c i))
        (fun w j ↦ mlRealize sigma hd0 w (pts_b j)) (th eps t)‖) (𝓝[>] 0) atTop := by
  have hd_pos : ∀ l : Fin 3, 0 < ceDim l := fun l ↦ by fin_cases l <;> decide
  let a : ℝ → ℝ := fun y ↦ 2 + Real.sin (2 * Real.pi * y)
  let pts_c : Fin 1 → ℝ := ![0]; let pts_b : Fin 2 → ℝ := ![-Real.pi, Real.pi]
  let th : ℝ → ℝ → MultiLayerParam 2 ceDim → ℝ := fun _ _ ↦ nvParam
  let γ : Fin (ceDim (Fin.last 2)) := ⟨0, by decide⟩
  have hsigma_pos : ∀ z : ℝ, 0 < deriv Real.tanh z := fun z ↦ by rw [Real.deriv_tanh]; positivity
  have hδ : 0 < 2 * Real.pi := by positivity
  have ht : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hpts_ioo : pts_c 0 ∈ Set.Ioo (-Real.pi) Real.pi := by
    refine ⟨?_, ?_⟩ <;> dsimp only [pts_c, Matrix.cons_val_zero] <;> linarith [Real.pi_pos]
  have hbd : ∀ eps ∈ Set.Ioo (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ p : MultiLayerParam 2 ceDim, |th eps τ p| ≤ 1 := fun _ _ _ _ p ↦ nvParam_abs_le_one p
  have ha_lb : ∀ᶠ eps in 𝓝[>] (0 : ℝ), 2 * Real.pi ≤ |deriv a (pts_c 0 / eps)| :=
    Eventually.of_forall fun eps ↦ by
      dsimp only [pts_c, Matrix.cons_val_zero, a]
      rw [zero_div, deriv_oscSinConductivity_zero, abs_of_pos hδ]
  have hdom : Tendsto (fun eps ↦
      |deriv (fun y ↦ mlHiddenEval Real.tanh (th eps 0) 2 le_rfl y γ) (pts_c 0)| / eps)
      (𝓝[>] (0 : ℝ)) atTop := by
    have hfun : (fun eps : ℝ ↦
        |deriv (fun y ↦ mlHiddenEval Real.tanh (th eps 0) 2 le_rfl y γ) (pts_c 0)| / eps) =
        fun eps : ℝ ↦ 2 * eps⁻¹ := funext fun eps ↦ by
      dsimp only [th, pts_c, Matrix.cons_val_zero]
      rw [nvParam_deriv_hiddenEval_two_zero γ, abs_of_pos (by norm_num), div_eq_mul_inv]
    rw [hfun]
    exact Tendsto.const_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero
  have hconc := ml_ntk_blowup_tendsto ceDim0 Real.contDiff_tanh oscSinConductivity_contDiff
    oscSinConductivity_periodic zero_lt_one hδ hbd ht pts_c pts_b 1 0 γ ha_lb hdom
  exact ⟨ceDim, ceDim0, a, Real.tanh, pts_c, pts_b, 1, th, 1, 1, 1, 2 * Real.pi, 0, 0, γ,
    rfl, hd_pos, Real.contDiff_tanh, hsigma_pos, oscSinConductivity_contDiff,
    oscSinConductivity_periodic, oscSinConductivity_bounds, oscSinConductivity_nonconst,
    zero_lt_one, hδ, ht, hpts_ioo, rfl, hbd, ha_lb, hdom, hconc⟩

end CounterexampleAndNonvacuity

end Papers.arxiv_2212_13531
