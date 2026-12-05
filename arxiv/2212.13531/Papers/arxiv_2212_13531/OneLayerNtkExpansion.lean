module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2212_13531.MultilayerCalculus
public import Papers.arxiv_2212_13531.MultilayerDefs
public import Papers.arxiv_2212_13531.NtkGradientFlowWitnesses
public import Papers.arxiv_2212_13531.NtkMatrixAndGradientFlow
public import Papers.arxiv_2212_13531.OneLayerArchitecture
public import Papers.arxiv_2212_13531.PinnLossesAndOperator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Output-Bias Invariance and Single-Layer $K^\epsilon_{uu}$ Expansion

This module formalizes output-bias invariance (`coordDeriv_ellipticOp1D_oneLayerB1`,
`coordDeriv_ellipticOp1D_mlOutBias`), the corrected 1-hidden-layer expansion of `ntkUU`
(`ntkUU_oneLayer_eq`), and a formal counterexample (`numerical_ntk_uu_missing_scale_counterexample`)
to the unscaled display in Section 4.1 (`numerical_results.tex:49–54`) of Arnav Gangal, Luis Kim,
and Sean P. Carney, *Physics informed neural networks for elliptic equations with oscillatory
differential operators*, `arXiv:2212.13531v2` (2023). All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2212_13531.coordDeriv_ellipticOp1D_oneLayerB1`
- `Papers.arxiv_2212_13531.coordDeriv_ellipticOp1D_mlOutBias`
- `Papers.arxiv_2212_13531.ntkUU_oneLayer_eq`
- `Papers.arxiv_2212_13531.ntkUUNoScale`
- `Papers.arxiv_2212_13531.numerical_ntk_uu_missing_scale_counterexample`

## Source correspondence

- `numerical_results.tex:45–54`: `coordDeriv_ellipticOp1D_oneLayerB1`,
  `coordDeriv_ellipticOp1D_mlOutBias`, `ntkUU_oneLayer_eq`, `ntkUUNoScale`,
  `numerical_ntk_uu_missing_scale_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13531

open Filter Matrix Module Topology

/-! ### Output-Bias Invariance and 1-Layer $K^\epsilon_{uu}$ Expansion -/

section OutputBiasAndExpansion

/-- Differentiating `L^ε u(x; θ)` with respect to the 1-hidden-layer output bias `b^{(1)}`
vanishes identically because `L^ε` annihilates additive constants. -/
theorem coordDeriv_ellipticOp1D_oneLayerB1 {d : ℕ} (a sigma : ℝ → ℝ)
    (th : OneLayerParam d → ℝ) (eps x : ℝ) :
    coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) x) th
      OneLayerParam.b1 = 0 := by
  rw [coordDeriv_def]
  have hconst : ∀ w : ℝ, ellipticOp1D a eps
      (oneLayerRealize sigma (Function.update th OneLayerParam.b1 w)) x =
      ellipticOp1D a eps (oneLayerRealize sigma th) x := fun w ↦ by
    have hfun : oneLayerRealize sigma (Function.update th OneLayerParam.b1 w) =
        fun y ↦ oneLayerRealize sigma th y + (w - oneLayerB1 th) := by
      ext y
      rw [oneLayerRealize_eq, oneLayerRealize_eq, oneLayerB1_def,
        show (Function.update th OneLayerParam.b1 w) OneLayerParam.b1 = w from
          Function.update_self _ _ _]
      have hfeat : ∀ k : Fin d, oneLayerFeature sigma
          (Function.update th OneLayerParam.b1 w) k y = oneLayerFeature sigma th k y :=
        fun k ↦ by
          rw [oneLayerFeature_def, oneLayerFeature_def, oneLayerW0_def, oneLayerW0_def,
            oneLayerB0_def, oneLayerB0_def]
          rw [Function.update_of_ne
                (by rw [OneLayerParam.w0_def, OneLayerParam.b1_def]; simp),
            Function.update_of_ne
                (by rw [OneLayerParam.b0_def, OneLayerParam.b1_def]; simp)]
      have hw1 : ∀ k : Fin d, oneLayerW1 (Function.update th OneLayerParam.b1 w) k =
          oneLayerW1 th k := fun k ↦ by
        rw [oneLayerW1_def, oneLayerW1_def]
        exact Function.update_of_ne
          (by rw [OneLayerParam.w1_def, OneLayerParam.b1_def]; simp) _ _
      simp_rw [hfeat, hw1]; ring
    have hd : deriv (oneLayerRealize sigma (Function.update th OneLayerParam.b1 w)) =
        deriv (oneLayerRealize sigma th) := by
      ext y; rw [hfun, deriv_add_const]
    rw [ellipticOp1D_def, ellipticOp1D_def, hd]
  rw [show (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma
      (Function.update th OneLayerParam.b1 w)) x) = fun _ ↦
      ellipticOp1D a eps (oneLayerRealize sigma th) x from funext hconst, deriv_const]

/-- Differentiating `L^ε u(x; θ)` with respect to the multilayer output bias `b^{(Λ+1)}` vanishes
identically. -/
theorem coordDeriv_ellipticOp1D_mlOutBias {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (hd0 : d 0 = 1)
    (a sigma : ℝ → ℝ) (th : MultiLayerParam Λ d → ℝ) (eps x : ℝ) :
    coordDeriv (fun w ↦ ellipticOp1D a eps (mlRealize sigma hd0 w) x) th
      mlOutBiasParam = 0 := by
  rw [coordDeriv_def]
  have hconst : ∀ w : ℝ, ellipticOp1D a eps
      (mlRealize sigma hd0 (Function.update th mlOutBiasParam w)) x =
      ellipticOp1D a eps (mlRealize sigma hd0 th) x := fun w ↦ by
    have hfun : mlRealize sigma hd0 (Function.update th mlOutBiasParam w) =
        fun y ↦ mlRealize sigma hd0 th y + (w - mlOutBias th) := by
      ext y
      rw [mlRealize_eq, mlRealize_eq, mlOutBias_update_outBias]
      simp_rw [mlOutWeight_update_outBias, mlHiddenEval_update_outBias]
      ring
    have hd : deriv (mlRealize sigma hd0 (Function.update th mlOutBiasParam w)) =
        deriv (mlRealize sigma hd0 th) := by
      ext y; rw [hfun, deriv_add_const]
    rw [ellipticOp1D_def, ellipticOp1D_def, hd]
  rw [show (fun w ↦ ellipticOp1D a eps (mlRealize sigma hd0
      (Function.update th mlOutBiasParam w)) x) = fun _ ↦
      ellipticOp1D a eps (mlRealize sigma hd0 th) x from funext hconst, deriv_const]

/-- Exact 1-hidden-layer expansion of `ntkUU` splitting out `W^{(1)}_k`, `W^{(0)}_k`, and
`b^{(0)}_k` (with the `b^{(1)}` term dropping out and the `N_c⁻¹` scaling intact). -/
theorem ntkUU_oneLayer_eq {d : ℕ} {ι_c : Type*} (a sigma : ℝ → ℝ) (N_c eps : ℝ)
    (pts_c : ι_c → ℝ) (th : OneLayerParam d → ℝ) (i j : ι_c) :
    ntkUU N_c (fun w m ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c m)) th i j =
      N_c⁻¹ * ∑ k : Fin d,
        (coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
            th (OneLayerParam.w1 k) *
          coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c j))
            th (OneLayerParam.w1 k) +
         coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
            th (OneLayerParam.w0 k) *
          coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c j))
            th (OneLayerParam.w0 k) +
         coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
            th (OneLayerParam.b0 k) *
          coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c j))
            th (OneLayerParam.b0 k)) := by
  rw [ntkUU_apply]
  congr 1
  simp only [Fintype.sum_sum_type, Fintype.sum_unique]
  have hb1 : coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
      th (Sum.inr (Sum.inr (Sum.inr (default : Unit)))) = 0 :=
    coordDeriv_ellipticOp1D_oneLayerB1 a sigma th eps (pts_c i)
  rw [hb1, zero_mul, add_zero, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← OneLayerParam.w0_def, ← OneLayerParam.b0_def, ← OneLayerParam.w1_def]
  ring

/-- Unscaled 1-hidden-layer collocation NTK matrix omitting the `1 / N_c` factor. -/
noncomputable def ntkUUNoScale {d : ℕ} {ι_c : Type*} (a sigma : ℝ → ℝ) (eps : ℝ)
    (pts_c : ι_c → ℝ) (th : OneLayerParam d → ℝ) : Matrix ι_c ι_c ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin d,
    (coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
        th (OneLayerParam.w1 k) *
      coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c j))
        th (OneLayerParam.w1 k) +
     coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
        th (OneLayerParam.w0 k) *
      coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c j))
        th (OneLayerParam.w0 k) +
     coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
        th (OneLayerParam.b0 k) *
      coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c j))
        th (OneLayerParam.b0 k))

lemma ntkUUNoScale_def {d : ℕ} {ι_c : Type*} (a sigma : ℝ → ℝ) (eps : ℝ)
    (pts_c : ι_c → ℝ) (th : OneLayerParam d → ℝ) :
    ntkUUNoScale a sigma eps pts_c th = Matrix.of fun i j ↦ ∑ k : Fin d,
      (coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
          th (OneLayerParam.w1 k) *
        coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c j))
          th (OneLayerParam.w1 k) +
       coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
          th (OneLayerParam.w0 k) *
        coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c j))
          th (OneLayerParam.w0 k) +
       coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c i))
          th (OneLayerParam.b0 k) *
        coordDeriv (fun w ↦ ellipticOp1D a eps (oneLayerRealize sigma w) (pts_c j))
          th (OneLayerParam.b0 k)) := rfl

private lemma oneLayer1D_to_fin4_equiv_op (th : OneLayerParam 1 → ℝ) (x : ℝ) :
    oneLayerRealize Real.tanh th x =
      oneHiddenTanh ![oneLayerW0 th 0, oneLayerB0 th 0, oneLayerW1 th 0, oneLayerB1 th] x := by
  rw [oneLayerRealize_eq, Fin.sum_univ_one, oneHiddenTanh_eq, oneLayerFeature_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma ellipticOp1D_tanh_width1_val (th : OneLayerParam 1 → ℝ) (x : ℝ) :
    ellipticOp1D (fun _ ↦ 1) 1 (oneLayerRealize Real.tanh th) x =
      2 * oneLayerW1 th 0 * oneLayerW0 th 0 ^ 2 *
        Real.tanh (oneLayerW0 th 0 * x + oneLayerB0 th 0) *
        (1 - Real.tanh (oneLayerW0 th 0 * x + oneLayerB0 th 0) ^ 2) := by
  have hfun : oneLayerRealize Real.tanh th =
      oneHiddenTanh ![oneLayerW0 th 0, oneLayerB0 th 0, oneLayerW1 th 0, oneLayerB1 th] :=
    funext (oneLayer1D_to_fin4_equiv_op th)
  rw [hfun, ellipticOp1D_oneHiddenTanh]
  simp

private def ce1Param : OneLayerParam 1 → ℝ :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)))

private lemma ce1_realize_update (p : OneLayerParam 1) (w x : ℝ) :
    oneLayerRealize Real.tanh (Function.update ce1Param p w) x =
      match p with
      | Sum.inr (Sum.inr (Sum.inl _)) => w * Real.tanh x
      | Sum.inr (Sum.inr (Sum.inr _)) => w
      | _ => 0 := by
  rw [oneLayerRealize_eq, Fin.sum_univ_one, oneLayerB1_def]
  simp_rw [oneLayerFeature_def, oneLayerW0_def, oneLayerB0_def, oneLayerW1_def]
  simp only [OneLayerParam.w0_def, OneLayerParam.b0_def, OneLayerParam.w1_def,
    OneLayerParam.b1_def]
  rcases p with k | k | k | ⟨⟩
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    simp [ce1Param]
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    simp [ce1Param]
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    simp [ce1Param]
  · simp [ce1Param]

private lemma contDiff_tanh_three_exp : ContDiff ℝ 3 Real.tanh := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- Erratum counterexample for the 1-layer $K^\epsilon_{uu}$ display with omitted `1 / N_c`
scaling factor: for `N_c = 2`, `ntkUUNoScale` differs from `ntkUU` and breaks the NTK residual
gradient-flow ODE on a concrete width-1 `Real.tanh` network. -/
theorem numerical_ntk_uu_missing_scale_counterexample :
    ∃ (pts_c : Fin 2 → ℝ) (pts_b : Fin 2 → ℝ) (th : ℝ → OneLayerParam 1 → ℝ)
      (th' : OneLayerParam 1 → ℝ),
      (∀ p, HasDerivAt (fun τ ↦ th τ p) (th' p) 0) ∧
      (∀ p, th' p = -coordDeriv (darcyLoss (ellipticOp1D (fun _ ↦ 1) 1)
        (oneLayerRealize Real.tanh) (fun _ ↦ 1) 0 pts_c pts_b 1) (th 0) p) ∧
      ntkUUNoScale (fun _ ↦ 1) Real.tanh 1 pts_c (th 0) ≠
        ntkUU 2 (fun w i ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneLayerRealize Real.tanh w) (pts_c i))
          (th 0) ∧
      -(Matrix.fromBlocks
          (ntkUUNoScale (fun _ ↦ 1) Real.tanh 1 pts_c (th 0))
          (ntkUB 2 1 (fun w i ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneLayerRealize Real.tanh w)
            (pts_c i)) (fun w j ↦ oneLayerRealize Real.tanh w (pts_b j)) (th 0))
          (ntkBU 2 (fun w i ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneLayerRealize Real.tanh w)
            (pts_c i)) (fun w j ↦ oneLayerRealize Real.tanh w (pts_b j)) (th 0))
          (ntkBB 2 1 (fun w j ↦ oneLayerRealize Real.tanh w (pts_b j)) (th 0)) *ᵥ
        residualVec (fun w i ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneLayerRealize Real.tanh w)
          (pts_c i)) (fun w j ↦ oneLayerRealize Real.tanh w (pts_b j)) (fun _ ↦ 1) 0 (th 0)) ≠
      deriv (fun τ ↦ residualVec (fun w i ↦ ellipticOp1D (fun _ ↦ 1) 1
        (oneLayerRealize Real.tanh w) (pts_c i)) (fun w j ↦ oneLayerRealize Real.tanh w (pts_b j))
        (fun _ ↦ 1) 0 (th τ)) 0 := by
  let pts_c : Fin 2 → ℝ := ![1 / 2, 1]
  let pts_b : Fin 2 → ℝ := ![0, 1]
  let f : ℝ → ℝ := fun _ ↦ 1
  let L_op := ellipticOp1D (fun _ ↦ 1) 1
  let th' : OneLayerParam 1 → ℝ := fun p ↦
    -coordDeriv (darcyLoss L_op (oneLayerRealize Real.tanh) f 0 pts_c pts_b 1) ce1Param p
  let th : ℝ → OneLayerParam 1 → ℝ := fun τ ↦ ce1Param + τ • th'
  have hdiff_th : ∀ p, HasDerivAt (fun τ ↦ th τ p) (th' p) 0 := fun p ↦ by
    rw [show (fun τ ↦ th τ p) = fun τ ↦ ce1Param p + τ * th' p from funext fun τ ↦ by
      simp [th]]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (th' p)).const_add (ce1Param p)
  have hth0 : th 0 = ce1Param := by simp [th]
  have hgrad : ∀ p, th' p = -coordDeriv
      (darcyLoss L_op (oneLayerRealize Real.tanh) f 0 pts_c pts_b 1) (th 0) p :=
    fun p ↦ by rw [hth0]
  have hode := ntk_residual_evolution hdiff_th hgrad
    (fun i ↦ (differentiable_ellipticOp1D_oneLayerRealize (differentiable_const (1 : ℝ))
      contDiff_tanh_three_exp 1 (pts_c i)).differentiableAt)
    (fun j ↦ (differentiable_oneLayerRealize
      (contDiff_tanh_three_exp.of_le (by norm_num)) (pts_b j)).differentiableAt)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hode
  have hc0 : ∀ i : Fin 2, ellipticOp1D (fun _ ↦ 1) 1 (oneLayerRealize Real.tanh ce1Param)
      (pts_c i) = 0 := fun i ↦ by
    rw [ellipticOp1D_tanh_width1_val, oneLayerW1_def, OneLayerParam.w1_def]
    simp [ce1Param]
  have hb0 : ∀ j : Fin 2, oneLayerRealize Real.tanh ce1Param (pts_b j) = 0 := fun j ↦ by
    have h := ce1_realize_update (OneLayerParam.w1 0) 0 (pts_b j)
    have hupd : Function.update ce1Param (OneLayerParam.w1 0) 0 = ce1Param :=
      Function.update_eq_self_iff.mpr rfl
    rw [hupd] at h
    simpa [OneLayerParam.w1_def] using h
  have hcd_w1 : ∀ i : Fin 2, coordDeriv (fun w ↦ ellipticOp1D (fun _ ↦ 1) 1
      (oneLayerRealize Real.tanh w) (pts_c i)) ce1Param (OneLayerParam.w1 0) =
      2 * Real.tanh (pts_c i) * (1 - Real.tanh (pts_c i) ^ 2) := fun i ↦ by
    rw [coordDeriv_def]
    have hfn : (fun w ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneLayerRealize Real.tanh
        (Function.update ce1Param (OneLayerParam.w1 0) w)) (pts_c i)) =
        fun w ↦ w * (2 * Real.tanh (pts_c i) * (1 - Real.tanh (pts_c i) ^ 2)) := by
      ext w
      rw [ellipticOp1D_tanh_width1_val, oneLayerW1_update_w1, oneLayerW0_update_w1,
        oneLayerB0_update_w1, oneLayerW0_def, oneLayerB0_def]
      dsimp only [ce1Param]
      simp only [↓reduceIte, OneLayerParam.w0_def, OneLayerParam.b0_def,
        Sum.elim_inl, Sum.elim_inr, one_mul, add_zero]
      ring
    rw [hfn]; simp
  have hcd_other : ∀ (i : Fin 2) (p : OneLayerParam 1), p ≠ OneLayerParam.w1 0 →
      coordDeriv (fun w ↦ ellipticOp1D (fun _ ↦ 1) 1
        (oneLayerRealize Real.tanh w) (pts_c i)) ce1Param p = 0 := fun i p hp ↦ by
    rw [coordDeriv_def]
    have hfn : (fun w ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneLayerRealize Real.tanh
        (Function.update ce1Param p w)) (pts_c i)) = fun _ ↦ 0 := by
      ext w; rw [ellipticOp1D_tanh_width1_val, oneLayerW1_def]
      rw [Function.update_of_ne (by simpa [OneLayerParam.w1_def] using hp.symm)]
      simp [OneLayerParam.w1_def, ce1Param]
    rw [hfn, deriv_const]
  have hnos : ∀ i j : Fin 2, ntkUUNoScale (fun _ ↦ 1) Real.tanh 1 pts_c ce1Param i j =
      coordDeriv (fun w ↦ ellipticOp1D (fun _ ↦ 1) 1
        (oneLayerRealize Real.tanh w) (pts_c i)) ce1Param (OneLayerParam.w1 0) *
      coordDeriv (fun w ↦ ellipticOp1D (fun _ ↦ 1) 1
        (oneLayerRealize Real.tanh w) (pts_c j)) ce1Param (OneLayerParam.w1 0) := fun i j ↦ by
    rw [ntkUUNoScale_def, Matrix.of_apply, Fin.sum_univ_one]
    rw [hcd_other i (OneLayerParam.w0 0) (by decide),
      hcd_other i (OneLayerParam.b0 0) (by decide)]
    ring
  have huu : ∀ i j : Fin 2, ntkUU 2 (fun w m ↦ ellipticOp1D (fun _ ↦ 1) 1
      (oneLayerRealize Real.tanh w) (pts_c m)) ce1Param i j =
      (2 : ℝ)⁻¹ * ntkUUNoScale (fun _ ↦ 1) Real.tanh 1 pts_c ce1Param i j := fun i j ↦ by
    rw [ntkUU_oneLayer_eq, Fin.sum_univ_one]
    rw [hcd_other i (OneLayerParam.w0 0) (by decide),
      hcd_other i (OneLayerParam.b0 0) (by decide), hnos i j]
    ring
  have hpos0 : 0 < 2 * Real.tanh (pts_c 0) * (1 - Real.tanh (pts_c 0) ^ 2) := by
    have ht : 0 < Real.tanh (pts_c 0) := by
      simpa [pts_c] using Real.tanh_strictMono (by norm_num : (0 : ℝ) < 1 / 2)
    have h1 : 0 < 1 - Real.tanh (pts_c 0) ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
    positivity
  have hpos1 : 0 < 2 * Real.tanh (pts_c 1) * (1 - Real.tanh (pts_c 1) ^ 2) := by
    have ht : 0 < Real.tanh (pts_c 1) := by
      simpa [pts_c] using Real.tanh_strictMono (by norm_num : (0 : ℝ) < 1)
    have h1 : 0 < 1 - Real.tanh (pts_c 1) ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
    positivity
  refine ⟨pts_c, pts_b, th, th', hdiff_th, hgrad, ?_, ?_⟩
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [hth0, huu 0 0, hnos 0 0, hcd_w1 0] at h00
    nlinarith [sq_pos_of_pos hpos0]
  · intro hbad
    have hode_row := congrFun hode.deriv (Sum.inl 0)
    have hbad_row := congrFun hbad (Sum.inl 0)
    have hode_eq : -(ntkMatrix (2 : ℝ) (2 : ℝ) 1
        (fun w i ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneLayerRealize Real.tanh w) (pts_c i))
        (fun w j ↦ oneLayerRealize Real.tanh w (pts_b j)) (th 0) *ᵥ
        residualVec (fun w i ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneLayerRealize Real.tanh w)
          (pts_c i)) (fun w j ↦ oneLayerRealize Real.tanh w (pts_b j)) (fun _ ↦ 1) 0 (th 0))
        (Sum.inl 0) =
      deriv (fun τ ↦ residualVec
        (fun w i ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneLayerRealize Real.tanh w) (pts_c i))
        (fun w j ↦ oneLayerRealize Real.tanh w (pts_b j)) (fun _ ↦ 1) 0 (th τ)) 0 (Sum.inl 0) :=
      hode_row.symm
    rw [← hode_eq, ntkMatrix_def, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec,
      Pi.neg_apply, Sum.elim_inl, Sum.elim_inl, hth0] at hbad_row
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Function.comp_apply,
      residualVec_inl, residualVec_inr, Pi.zero_apply, sub_zero, hb0, hc0, zero_sub, mul_zero,
      Finset.sum_const_zero, add_zero, mul_neg, mul_one, Fin.sum_univ_two] at hbad_row
    rw [huu 0 0, huu 0 1, hnos 0 0, hnos 0 1, hcd_w1 0, hcd_w1 1] at hbad_row
    nlinarith [sq_pos_of_pos hpos0, mul_pos hpos0 hpos1]

end OutputBiasAndExpansion

end Papers.arxiv_2212_13531
