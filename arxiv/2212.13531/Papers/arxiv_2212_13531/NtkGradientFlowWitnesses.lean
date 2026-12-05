module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Papers.arxiv_2212_13531.NtkMatrixAndGradientFlow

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
# NTK Gradient-Flow Non-Vacuity Witness and Lemma 3.1 Counterexamples

This module constructs a width-1 `Real.tanh` network (`oneHiddenNet1D` / `oneHiddenTanh`) on
`NeuralNetwork.ANN.singleHiddenLayer1D`, proves an intended-domain non-vacuity witness for
`ntk_residual_evolution`, verifies a formal counterexample (`lem_ntk_Kbu_formula_counterexample`)
to the unguarded `K^\epsilon_{bu}` display in Lemma 3.1 of Arnav Gangal, Luis Kim, and Sean P.
Carney, *Physics informed neural networks for elliptic equations with oscillatory differential
operators*, `arXiv:2212.13531v2` (2023), and includes `lem_ntk_Kbb_missing_scale_counterexample`
as a sensitivity witness showing that omitting `\lambda / N_b` in `K_{bb}` (which is already
included in the staged `v2` manuscript) would violate the gradient-flow ODE. All results are
proved under standard Lean axioms.

## Main declarations

- **Width-1 `tanh` network**:
  `Papers.arxiv_2212_13531.oneHiddenNet1D`,
  `Papers.arxiv_2212_13531.oneHiddenTanh`,
  `Papers.arxiv_2212_13531.oneHiddenTanh_eq`,
  `Papers.arxiv_2212_13531.ellipticOp1D_oneHiddenTanh`.
- **Non-vacuity and Lemma 3.1 counterexamples**:
  `Papers.arxiv_2212_13531.ntk_residual_evolution_nonvacuity`,
  `Papers.arxiv_2212_13531.ntkBBRaw`,
  `Papers.arxiv_2212_13531.lem_ntk_Kbb_missing_scale_counterexample`,
  `Papers.arxiv_2212_13531.lem_ntk_Kbu_formula_counterexample`.

## Source correspondence

- `ntk_theory.tex:104–123` & `lemma_proof.tex:33–36` (Lemma 3.1):
  `ntk_residual_evolution_nonvacuity`, `lem_ntk_Kbu_formula_counterexample`, and the
  unscaled-`K_{bb}` sensitivity check `ntkBBRaw` / `lem_ntk_Kbb_missing_scale_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13531

open Matrix

/-! ### Non-Vacuity Witness and Errata Counterexamples -/

section ConcreteNetworkAndCounterexamples

/-- Width-1 single-hidden-layer 1D neural network constructed on
`NeuralNetwork.ANN.singleHiddenLayer1D` with parameter vector `th = (w₁, b₁, w₂, b₂) : Fin 4 → ℝ`.
-/
def oneHiddenNet1D (th : Fin 4 → ℝ) : NeuralNetwork.ANN :=
  NeuralNetwork.ANN.singleHiddenLayer1D (fun _ : Fin 1 ↦ th 0) (fun _ : Fin 1 ↦ th 1)
    (fun _ : Fin 1 ↦ th 2) (th 3)

lemma oneHiddenNet1D_def (th : Fin 4 → ℝ) :
    oneHiddenNet1D th = NeuralNetwork.ANN.singleHiddenLayer1D (fun _ : Fin 1 ↦ th 0)
      (fun _ : Fin 1 ↦ th 1) (fun _ : Fin 1 ↦ th 2) (th 3) := rfl

@[simp, grind =]
lemma inDim_oneHiddenNet1D (th : Fin 4 → ℝ) : (oneHiddenNet1D th).inDim = 1 := rfl

@[simp, grind =]
lemma outDim_oneHiddenNet1D (th : Fin 4 → ℝ) : (oneHiddenNet1D th).outDim = 1 := rfl

/-- `outDim` of `oneHiddenNet1D th` is `1 ≠ 0`. -/
instance instNeZeroOutDimOneHiddenNet1D (th : Fin 4 → ℝ) :
    NeZero (oneHiddenNet1D th).outDim := ⟨Nat.one_ne_zero⟩

/-- Scalar `Real.tanh`-activated realization of `oneHiddenNet1D th` at `x : ℝ`. -/
noncomputable def oneHiddenTanh (th : Fin 4 → ℝ) (x : ℝ) : ℝ :=
  (oneHiddenNet1D th).realize Real.tanh (fun _ ↦ x) 0

lemma oneHiddenTanh_def (th : Fin 4 → ℝ) (x : ℝ) :
    oneHiddenTanh th x = (oneHiddenNet1D th).realize Real.tanh (fun _ ↦ x) 0 := rfl

/-- Closed-form evaluation of `oneHiddenTanh`. -/
theorem oneHiddenTanh_eq (th : Fin 4 → ℝ) (x : ℝ) :
    oneHiddenTanh th x = th 2 * Real.tanh (th 0 * x + th 1) + th 3 := by
  change (NeuralNetwork.ANN.singleHiddenLayer1D (fun _ : Fin 1 ↦ th 0)
    (fun _ : Fin 1 ↦ th 1) (fun _ : Fin 1 ↦ th 2) (th 3)).realize Real.tanh (fun _ ↦ x) 0 = _
  rw [NeuralNetwork.ANN.realize_singleHiddenLayer1D, Fin.sum_univ_one]

private lemma hasDerivAt_oneHiddenTanh (th : Fin 4 → ℝ) (x : ℝ) :
    HasDerivAt (oneHiddenTanh th)
      (th 2 * th 0 * (1 - Real.tanh (th 0 * x + th 1) ^ 2)) x := by
  have hfun : oneHiddenTanh th = fun y ↦ th 2 * Real.tanh (th 0 * y + th 1) + th 3 :=
    funext (oneHiddenTanh_eq th)
  rw [hfun]
  have hlin : HasDerivAt (fun y : ℝ ↦ th 0 * y + th 1) (th 0) x := by
    simpa using ((hasDerivAt_id x).const_mul (th 0)).add_const (th 1)
  have htanh : HasDerivAt (fun y : ℝ ↦ Real.tanh (th 0 * y + th 1))
      ((1 / Real.cosh (th 0 * x + th 1) ^ 2) * th 0) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_tanh (th 0 * x + th 1)).comp x hlin
  refine ((htanh.const_mul (th 2)).add_const (th 3)).congr_deriv ?_
  rw [← Real.one_sub_tanh_sq]
  ring

/-- Closed-form evaluation of `ellipticOp1D (fun _ ↦ 1) 1` on `oneHiddenTanh th`. -/
theorem ellipticOp1D_oneHiddenTanh (th : Fin 4 → ℝ) (x : ℝ) :
    ellipticOp1D (fun _ ↦ 1) 1 (oneHiddenTanh th) x =
      2 * th 2 * th 0 ^ 2 * Real.tanh (th 0 * x + th 1) *
        (1 - Real.tanh (th 0 * x + th 1) ^ 2) := by
  have hderiv_fun : deriv (oneHiddenTanh th) =
      fun y ↦ th 2 * th 0 * (1 - Real.tanh (th 0 * y + th 1) ^ 2) :=
    funext fun y ↦ (hasDerivAt_oneHiddenTanh th y).deriv
  have hlin : HasDerivAt (fun y : ℝ ↦ th 0 * y + th 1) (th 0) x := by
    simpa using ((hasDerivAt_id x).const_mul (th 0)).add_const (th 1)
  have htanh : HasDerivAt (fun y : ℝ ↦ Real.tanh (th 0 * y + th 1))
      ((1 - Real.tanh (th 0 * x + th 1) ^ 2) * th 0) x := by
    simpa [Function.comp_def, Real.one_sub_tanh_sq] using
      (Real.hasDerivAt_tanh (th 0 * x + th 1)).comp x hlin
  have hd2 : HasDerivAt (deriv (oneHiddenTanh th))
      (-2 * th 2 * th 0 ^ 2 * Real.tanh (th 0 * x + th 1) *
        (1 - Real.tanh (th 0 * x + th 1) ^ 2)) x := by
    rw [hderiv_fun]
    refine (((htanh.pow 2).const_sub 1).const_mul (th 2 * th 0)).congr_deriv ?_
    ring
  rw [ellipticOp1D_expanded (differentiableAt_const (1 : ℝ)) hd2.differentiableAt,
    hd2.deriv, deriv_const]
  ring

private lemma differentiable_tanh : Differentiable ℝ Real.tanh :=
  fun z ↦ (Real.hasDerivAt_tanh z).differentiableAt

private lemma differentiable_oneHiddenTanh (x : ℝ) :
    Differentiable ℝ (fun th : Fin 4 → ℝ ↦ oneHiddenTanh th x) := by
  have hfun : (fun th : Fin 4 → ℝ ↦ oneHiddenTanh th x) =
      fun th ↦ th 2 * Real.tanh (th 0 * x + th 1) + th 3 :=
    funext fun th ↦ oneHiddenTanh_eq th x
  rw [hfun]
  have h0 : Differentiable ℝ (fun th : Fin 4 → ℝ ↦ th 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).differentiable
  have h1 : Differentiable ℝ (fun th : Fin 4 → ℝ ↦ th 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiable
  have h2 : Differentiable ℝ (fun th : Fin 4 → ℝ ↦ th 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).differentiable
  have h3 : Differentiable ℝ (fun th : Fin 4 → ℝ ↦ th 3) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).differentiable
  exact (h2.mul (differentiable_tanh.comp ((h0.mul_const x).add h1))).add h3

private lemma differentiable_opOneHidden (x : ℝ) :
    Differentiable ℝ (fun th : Fin 4 → ℝ ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneHiddenTanh th) x) := by
  have hfun : (fun th : Fin 4 → ℝ ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneHiddenTanh th) x) =
      fun th ↦ 2 * th 2 * th 0 ^ 2 * Real.tanh (th 0 * x + th 1) *
        (1 - Real.tanh (th 0 * x + th 1) ^ 2) :=
    funext fun th ↦ ellipticOp1D_oneHiddenTanh th x
  rw [hfun]
  have h0 : Differentiable ℝ (fun th : Fin 4 → ℝ ↦ th 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).differentiable
  have h1 : Differentiable ℝ (fun th : Fin 4 → ℝ ↦ th 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).differentiable
  have h2 : Differentiable ℝ (fun th : Fin 4 → ℝ ↦ th 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).differentiable
  have hz : Differentiable ℝ (fun th : Fin 4 → ℝ ↦ Real.tanh (th 0 * x + th 1)) :=
    differentiable_tanh.comp ((h0.mul_const x).add h1)
  exact ((((h2.const_mul 2).mul (h0.pow 2)).mul hz).mul ((hz.pow 2).const_sub 1))

private noncomputable def oneHiddenLinFlow (f g : ℝ → ℝ) (pts_c : Fin 1 → ℝ)
    (pts_b : Fin 2 → ℝ) (lam : ℝ) (th₀ : Fin 4 → ℝ) (τ : ℝ) : Fin 4 → ℝ :=
  th₀ + τ • fun l ↦ -coordDeriv
    (darcyLoss (ellipticOp1D (fun _ ↦ 1) 1) oneHiddenTanh f g pts_c pts_b lam) th₀ l

private lemma oneHiddenTanh_linear_flow_ode (f g : ℝ → ℝ) (pts_c : Fin 1 → ℝ)
    (pts_b : Fin 2 → ℝ) (lam : ℝ) (th₀ : Fin 4 → ℝ) :
    let L_op := ellipticOp1D (fun _ ↦ 1) 1
    let th' : Fin 4 → ℝ :=
      fun l ↦ -coordDeriv (darcyLoss L_op oneHiddenTanh f g pts_c pts_b lam) th₀ l
    let th := oneHiddenLinFlow f g pts_c pts_b lam th₀
    th 0 = th₀ ∧
    (∀ l, HasDerivAt (fun τ ↦ th τ l) (th' l) 0) ∧
    (∀ l, th' l = -coordDeriv (darcyLoss L_op oneHiddenTanh f g pts_c pts_b lam) (th 0) l) ∧
    HasDerivAt
      (fun τ ↦ residualVec (fun w i ↦ L_op (oneHiddenTanh w) (pts_c i))
        (fun w j ↦ oneHiddenTanh w (pts_b j))
        (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th τ))
      (-(ntkMatrix (1 : ℝ) (2 : ℝ) lam
          (fun w i ↦ L_op (oneHiddenTanh w) (pts_c i))
          (fun w j ↦ oneHiddenTanh w (pts_b j)) (th 0) *ᵥ
        residualVec (fun w i ↦ L_op (oneHiddenTanh w) (pts_c i))
          (fun w j ↦ oneHiddenTanh w (pts_b j))
          (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th 0)))
      0 := by
  intro L_op th' th
  have hth0 : th 0 = th₀ := by simp [th, oneHiddenLinFlow]
  have hdiff_th : ∀ l, HasDerivAt (fun τ ↦ th τ l) (th' l) 0 := fun l ↦ by
    have hfun : (fun τ ↦ th τ l) = fun τ ↦ th₀ l + τ * th' l := funext fun τ ↦ by
      dsimp only [th, th', L_op, oneHiddenLinFlow]
      simp
    rw [hfun]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (th' l)).const_add (th₀ l)
  have hgrad : ∀ l, th' l =
      -coordDeriv (darcyLoss L_op oneHiddenTanh f g pts_c pts_b lam) (th 0) l :=
    fun l ↦ by rw [hth0]
  have hop_diff : ∀ i : Fin 1,
      DifferentiableAt ℝ (fun w ↦ L_op (oneHiddenTanh w) (pts_c i)) (th 0) :=
    fun i ↦ (differentiable_opOneHidden (pts_c i)).differentiableAt
  have hb_diff : ∀ j : Fin 2,
      DifferentiableAt ℝ (fun w ↦ oneHiddenTanh w (pts_b j)) (th 0) :=
    fun j ↦ (differentiable_oneHiddenTanh (pts_b j)).differentiableAt
  have hode := ntk_residual_evolution hdiff_th hgrad hop_diff hb_diff
  simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat] at hode
  exact ⟨hth0, hdiff_th, hgrad, hode⟩

/-- Intended-domain non-vacuity witness instantiating `ntk_residual_evolution` on a concrete
1-hidden-layer `NeuralNetwork.ANN.singleHiddenLayer1D` network with `Real.tanh` activation,
`N_c = 1`, `N_b = 2`, constant conductivity `a ≡ 1`, nonzero boundary weight `lam = 1`, and a
non-degenerate residual and NTK matrix. -/
theorem ntk_residual_evolution_nonvacuity :
    ∃ (L_op : (ℝ → ℝ) → ℝ → ℝ) (u : (Fin 4 → ℝ) → ℝ → ℝ) (f g : ℝ → ℝ)
      (pts_c : Fin 1 → ℝ) (pts_b : Fin 2 → ℝ) (lam : ℝ)
      (th : ℝ → (Fin 4 → ℝ)) (th' : Fin 4 → ℝ),
      L_op = ellipticOp1D (fun _ ↦ 1) 1 ∧
      u = oneHiddenTanh ∧
      (∀ l, HasDerivAt (fun τ ↦ th τ l) (th' l) 0) ∧
      (∀ l, th' l = -coordDeriv (darcyLoss L_op u f g pts_c pts_b lam) (th 0) l) ∧
      HasDerivAt
        (fun τ ↦ residualVec (fun w i ↦ L_op (u w) (pts_c i)) (fun w j ↦ u w (pts_b j))
          (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th τ))
        (-(ntkMatrix (1 : ℝ) (2 : ℝ) lam
            (fun w i ↦ L_op (u w) (pts_c i)) (fun w j ↦ u w (pts_b j)) (th 0) *ᵥ
          residualVec (fun w i ↦ L_op (u w) (pts_c i)) (fun w j ↦ u w (pts_b j))
            (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th 0)))
        0 ∧
      residualVec (fun w i ↦ L_op (u w) (pts_c i)) (fun w j ↦ u w (pts_b j))
        (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th 0) ≠ 0 ∧
      ntkMatrix (1 : ℝ) (2 : ℝ) lam
        (fun w i ↦ L_op (u w) (pts_c i)) (fun w j ↦ u w (pts_b j)) (th 0) ≠ 0 := by
  let L_op : (ℝ → ℝ) → ℝ → ℝ := ellipticOp1D (fun _ ↦ 1) 1
  let th₀ : Fin 4 → ℝ := ![1, 0, 1, 0]
  let pts_c : Fin 1 → ℝ := ![1 / 2]
  let pts_b : Fin 2 → ℝ := ![0, 1]
  let th' : Fin 4 → ℝ :=
    fun l ↦ -coordDeriv (darcyLoss L_op oneHiddenTanh 0 0 pts_c pts_b 1) th₀ l
  let th := oneHiddenLinFlow 0 0 pts_c pts_b 1 th₀
  obtain ⟨hth0, hdiff_th, hgrad, hode⟩ := oneHiddenTanh_linear_flow_ode 0 0 pts_c pts_b 1 th₀
  have hth0' : th 0 = th₀ := hth0
  have hres_ne :
      residualVec (fun w i ↦ L_op (oneHiddenTanh w) (pts_c i))
        (fun w j ↦ oneHiddenTanh w (pts_b j)) (fun i ↦ (0 : ℝ → ℝ) (pts_c i))
        (fun j ↦ (0 : ℝ → ℝ) (pts_b j)) (th 0) ≠ 0 := by
    intro h0
    have hval := congrFun h0 (Sum.inr 1)
    rw [residualVec_inr, hth0', oneHiddenTanh_eq] at hval
    simp only [th₀, pts_b, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.zero_apply, sub_zero] at hval
    norm_num at hval
    have hpos : 0 < Real.tanh 1 := by simpa using Real.tanh_strictMono zero_lt_one
    linarith
  have hntk_ne :
      ntkMatrix (1 : ℝ) (2 : ℝ) 1 (fun w i ↦ L_op (oneHiddenTanh w) (pts_c i))
        (fun w j ↦ oneHiddenTanh w (pts_b j)) (th 0) ≠ 0 := by
    intro h0
    have hval := congrFun (congrFun h0 (Sum.inr 0)) (Sum.inr 0)
    rw [ntkMatrix_def, Matrix.fromBlocks_apply₂₂, ntkBB_apply] at hval
    have hcd3 : coordDeriv (fun w ↦ oneHiddenTanh w (pts_b 0)) (th 0) 3 = 1 := by
      rw [coordDeriv_def, hth0']
      have hfn : (fun w ↦ oneHiddenTanh (Function.update th₀ 3 w) (pts_b 0)) =
          fun w ↦ 1 * Real.tanh 0 + w := by
        ext w
        rw [oneHiddenTanh_eq]
        simp [th₀, pts_b]
      rw [hfn]
      simp
    have hsum_pos : 0 < ∑ l : Fin 4,
        coordDeriv (fun w ↦ oneHiddenTanh w (pts_b 0)) (th 0) l *
          coordDeriv (fun w ↦ oneHiddenTanh w (pts_b 0)) (th 0) l := by
      have hnonneg : ∀ l ∈ (Finset.univ : Finset (Fin 4)),
          0 ≤ coordDeriv (fun w ↦ oneHiddenTanh w (pts_b 0)) (th 0) l *
            coordDeriv (fun w ↦ oneHiddenTanh w (pts_b 0)) (th 0) l :=
        fun l _ ↦ mul_self_nonneg _
      have h3_le := Finset.single_le_sum hnonneg (Finset.mem_univ (3 : Fin 4))
      rw [hcd3, one_mul] at h3_le
      linarith
    simp only [Matrix.zero_apply] at hval
    linarith
  exact ⟨L_op, oneHiddenTanh, 0, 0, pts_c, pts_b, 1, th, th', rfl, rfl, hdiff_th, hgrad,
    hode, hres_ne, hntk_ne⟩

/-- Unweighted boundary-boundary NTK block `(K_bb^raw)_{ij} = ∑_l ∂_{θ_l} u(s_i) ∂_{θ_l} u(s_j)`
missing the `λ / N_b` scaling factor. -/
noncomputable def ntkBBRaw {ι_b ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (bPts : (ι_p → ℝ) → ι_b → ℝ) (th : ι_p → ℝ) : Matrix ι_b ι_b ℝ :=
  Matrix.of fun i j ↦
    ∑ l : ι_p, coordDeriv (fun w ↦ bPts w i) th l * coordDeriv (fun w ↦ bPts w j) th l

lemma ntkBBRaw_def {ι_b ι_p : Type*} [Fintype ι_p] [DecidableEq ι_p]
    (bPts : (ι_p → ℝ) → ι_b → ℝ) (th : ι_p → ℝ) :
    ntkBBRaw bPts th =
      Matrix.of fun i j ↦
        ∑ l : ι_p, coordDeriv (fun w ↦ bPts w i) th l *
          coordDeriv (fun w ↦ bPts w j) th l := rfl

/-- Sensitivity witness showing that omitting `λ / N_b` in `K_bb` (via `ntkBBRaw`) violates the
NTK residual gradient-flow ODE on a concrete `ANN.singleHiddenLayer1D` network (`N_c = 1`,
`N_b = 2`, `λ = 4`, `a ≡ 1`). In `arXiv:2212.13531v2`, Lemma 3.1 already includes `λ / N_b` in
`K_bb`. -/
theorem lem_ntk_Kbb_missing_scale_counterexample :
    ∃ (L_op : (ℝ → ℝ) → ℝ → ℝ) (u : (Fin 4 → ℝ) → ℝ → ℝ) (f g : ℝ → ℝ)
      (pts_c : Fin 1 → ℝ) (pts_b : Fin 2 → ℝ) (lam : ℝ)
      (th : ℝ → (Fin 4 → ℝ)) (th' : Fin 4 → ℝ),
      L_op = ellipticOp1D (fun _ ↦ 1) 1 ∧
      u = oneHiddenTanh ∧
      lam = 4 ∧
      (∀ l, HasDerivAt (fun τ ↦ th τ l) (th' l) 0) ∧
      (∀ l, th' l = -coordDeriv (darcyLoss L_op u f g pts_c pts_b lam) (th 0) l) ∧
      -(Matrix.fromBlocks
          (ntkUU (1 : ℝ) (fun w i ↦ L_op (u w) (pts_c i)) (th 0))
          (ntkUB (2 : ℝ) lam
            (fun w i ↦ L_op (u w) (pts_c i)) (fun w j ↦ u w (pts_b j)) (th 0))
          (ntkBU (1 : ℝ) (fun w i ↦ L_op (u w) (pts_c i)) (fun w j ↦ u w (pts_b j)) (th 0))
          (ntkBBRaw (fun w j ↦ u w (pts_b j)) (th 0)) *ᵥ
        residualVec (fun w i ↦ L_op (u w) (pts_c i)) (fun w j ↦ u w (pts_b j))
          (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th 0)) ≠
      deriv (fun τ ↦ residualVec (fun w i ↦ L_op (u w) (pts_c i))
        (fun w j ↦ u w (pts_b j)) (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th τ)) 0 := by
  let L_op : (ℝ → ℝ) → ℝ → ℝ := ellipticOp1D (fun _ ↦ 1) 1
  let th₀ : Fin 4 → ℝ := ![0, 0, 0, 1]
  let pts_c : Fin 1 → ℝ := ![1 / 2]
  let pts_b : Fin 2 → ℝ := ![0, 1]
  let th' : Fin 4 → ℝ :=
    fun l ↦ -coordDeriv (darcyLoss L_op oneHiddenTanh 0 0 pts_c pts_b 4) th₀ l
  let th := oneHiddenLinFlow 0 0 pts_c pts_b 4 th₀
  obtain ⟨hth0, hdiff_th, hgrad, hode⟩ := oneHiddenTanh_linear_flow_ode 0 0 pts_c pts_b 4 th₀
  have hth0' : th 0 = th₀ := hth0
  have hcd_op : ∀ l : Fin 4,
      coordDeriv (fun w ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneHiddenTanh w) (pts_c 0)) th₀ l = 0 :=
    fun l ↦ by
    rw [coordDeriv_def]
    have hzero : (fun w ↦ ellipticOp1D (fun _ ↦ 1) 1
        (oneHiddenTanh (Function.update th₀ l w)) (pts_c 0)) = fun _ ↦ 0 := by
      ext w
      rw [ellipticOp1D_oneHiddenTanh]
      fin_cases l <;> simp [th₀]
    rw [hzero, deriv_const]
  have hcd_b : ∀ j : Fin 2, ∀ l : Fin 4,
      coordDeriv (fun w ↦ oneHiddenTanh w (pts_b j)) th₀ l = if l = 3 then 1 else 0 := by
    intro j l
    have h0 : coordDeriv (fun w ↦ oneHiddenTanh w (pts_b j)) th₀ 0 = 0 := by
      rw [coordDeriv_def]
      have hfn : (fun w ↦ oneHiddenTanh (Function.update th₀ 0 w) (pts_b j)) = fun _ ↦ 1 := by
        ext w; rw [oneHiddenTanh_eq]; simp [th₀]
      rw [hfn, deriv_const]
    have h1 : coordDeriv (fun w ↦ oneHiddenTanh w (pts_b j)) th₀ 1 = 0 := by
      rw [coordDeriv_def]
      have hfn : (fun w ↦ oneHiddenTanh (Function.update th₀ 1 w) (pts_b j)) = fun _ ↦ 1 := by
        ext w; rw [oneHiddenTanh_eq]; simp [th₀]
      rw [hfn, deriv_const]
    have h2 : coordDeriv (fun w ↦ oneHiddenTanh w (pts_b j)) th₀ 2 = 0 := by
      rw [coordDeriv_def]
      have hfn : (fun w ↦ oneHiddenTanh (Function.update th₀ 2 w) (pts_b j)) = fun _ ↦ 1 := by
        ext w; rw [oneHiddenTanh_eq]; simp [th₀]
      rw [hfn, deriv_const]
    have h3 : coordDeriv (fun w ↦ oneHiddenTanh w (pts_b j)) th₀ 3 = 1 := by
      rw [coordDeriv_def]
      have hfn : (fun w ↦ oneHiddenTanh (Function.update th₀ 3 w) (pts_b j)) = id := by
        ext w; rw [oneHiddenTanh_eq]; simp [th₀]
      rw [hfn]
      simp
    fin_cases l
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hval_b : ∀ j : Fin 2, oneHiddenTanh th₀ (pts_b j) = 1 := fun j ↦ by
    rw [oneHiddenTanh_eq]
    simp [th₀]
  have hderiv_eq := hode.deriv
  refine ⟨L_op, oneHiddenTanh, 0, 0, pts_c, pts_b, 4, th, th', rfl, rfl, rfl, hdiff_th, hgrad,
    ?_⟩
  intro hbad
  have hrow := congrFun hbad (Sum.inr 0)
  dsimp only [L_op, th] at hrow
  rw [hderiv_eq, Pi.neg_apply, Pi.neg_apply, ntkMatrix_def,
    Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec, Sum.elim_inr, Sum.elim_inr] at hrow
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Function.comp_apply, hth0,
    residualVec_inl, residualVec_inr, Pi.zero_apply, sub_zero, ntkBU_apply, ntkBB_apply,
    ntkBBRaw_def, Matrix.of_apply, hcd_op, hcd_b, hval_b, Fin.sum_univ_one, Fin.sum_univ_two,
    Fin.sum_univ_four] at hrow
  norm_num at hrow

/-- Counterexample at `λ = 0` showing that `ntkUB` vanishes identically while `ntkBU` is nonzero
on a concrete `ANN.singleHiddenLayer1D` network (`N_c = 1`, `N_b = 2`, `a ≡ 1`, `f ≡ 1`, `g ≡ 0`),
so for every real scalar `c`, the scaled transpose `c • (ntkUB)ᵀ` differs from `ntkBU` and
violates the NTK residual gradient-flow ODE. -/
theorem lem_ntk_Kbu_formula_counterexample :
    ∃ (L_op : (ℝ → ℝ) → ℝ → ℝ) (u : (Fin 4 → ℝ) → ℝ → ℝ) (f g : ℝ → ℝ)
      (pts_c : Fin 1 → ℝ) (pts_b : Fin 2 → ℝ) (lam : ℝ)
      (th : ℝ → (Fin 4 → ℝ)) (th' : Fin 4 → ℝ),
      L_op = ellipticOp1D (fun _ ↦ 1) 1 ∧
      u = oneHiddenTanh ∧
      lam = 0 ∧
      (∀ l, HasDerivAt (fun τ ↦ th τ l) (th' l) 0) ∧
      (∀ l, th' l = -coordDeriv (darcyLoss L_op u f g pts_c pts_b lam) (th 0) l) ∧
      ntkUB (2 : ℝ) lam (fun w i ↦ L_op (u w) (pts_c i))
          (fun w j ↦ u w (pts_b j)) (th 0) = 0 ∧
      ntkBU (1 : ℝ) (fun w i ↦ L_op (u w) (pts_c i))
          (fun w j ↦ u w (pts_b j)) (th 0) ≠ 0 ∧
      ∀ c : ℝ,
        c • (ntkUB (2 : ℝ) lam (fun w i ↦ L_op (u w) (pts_c i))
              (fun w j ↦ u w (pts_b j)) (th 0)).transpose ≠
            ntkBU (1 : ℝ) (fun w i ↦ L_op (u w) (pts_c i))
              (fun w j ↦ u w (pts_b j)) (th 0) ∧
        -(Matrix.fromBlocks
            (ntkUU (1 : ℝ) (fun w i ↦ L_op (u w) (pts_c i)) (th 0))
            (ntkUB (2 : ℝ) lam
              (fun w i ↦ L_op (u w) (pts_c i)) (fun w j ↦ u w (pts_b j)) (th 0))
            (c • (ntkUB (2 : ℝ) lam (fun w i ↦ L_op (u w) (pts_c i))
              (fun w j ↦ u w (pts_b j)) (th 0)).transpose)
            (ntkBB (2 : ℝ) lam (fun w j ↦ u w (pts_b j)) (th 0)) *ᵥ
          residualVec (fun w i ↦ L_op (u w) (pts_c i)) (fun w j ↦ u w (pts_b j))
            (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th 0)) ≠
        deriv (fun τ ↦ residualVec (fun w i ↦ L_op (u w) (pts_c i))
          (fun w j ↦ u w (pts_b j)) (fun i ↦ f (pts_c i)) (fun j ↦ g (pts_b j)) (th τ)) 0 := by
  let L_op : (ℝ → ℝ) → ℝ → ℝ := ellipticOp1D (fun _ ↦ 1) 1
  let th₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
  let pts_c : Fin 1 → ℝ := ![1 / 2]
  let pts_b : Fin 2 → ℝ := ![0, 1]
  let f : ℝ → ℝ := fun _ ↦ 1
  let th' : Fin 4 → ℝ :=
    fun l ↦ -coordDeriv (darcyLoss L_op oneHiddenTanh f 0 pts_c pts_b 0) th₀ l
  let th := oneHiddenLinFlow f 0 pts_c pts_b 0 th₀
  obtain ⟨hth0, hdiff_th, hgrad, hode⟩ := oneHiddenTanh_linear_flow_ode f 0 pts_c pts_b 0 th₀
  have hth0' : th 0 = th₀ := hth0
  have hcd_op : ∀ l : Fin 4,
      coordDeriv (fun w ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneHiddenTanh w) (pts_c 0)) th₀ l =
        if l = 2 then 2 * Real.tanh (1 / 2) * (1 - Real.tanh (1 / 2) ^ 2) else 0 := by
    intro l
    have h0 : coordDeriv (fun w ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneHiddenTanh w) (pts_c 0))
        th₀ 0 = 0 := by
      rw [coordDeriv_def]
      have hfn : (fun w ↦ ellipticOp1D (fun _ ↦ 1) 1
          (oneHiddenTanh (Function.update th₀ 0 w)) (pts_c 0)) = fun _ ↦ 0 := by
        ext w; rw [ellipticOp1D_oneHiddenTanh]; simp [th₀]
      rw [hfn, deriv_const]
    have h1 : coordDeriv (fun w ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneHiddenTanh w) (pts_c 0))
        th₀ 1 = 0 := by
      rw [coordDeriv_def]
      have hfn : (fun w ↦ ellipticOp1D (fun _ ↦ 1) 1
          (oneHiddenTanh (Function.update th₀ 1 w)) (pts_c 0)) = fun _ ↦ 0 := by
        ext w; rw [ellipticOp1D_oneHiddenTanh]; simp [th₀]
      rw [hfn, deriv_const]
    have h2 : coordDeriv (fun w ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneHiddenTanh w) (pts_c 0))
        th₀ 2 = 2 * Real.tanh (1 / 2) * (1 - Real.tanh (1 / 2) ^ 2) := by
      rw [coordDeriv_def]
      have hfn : (fun w ↦ ellipticOp1D (fun _ ↦ 1) 1
          (oneHiddenTanh (Function.update th₀ 2 w)) (pts_c 0)) =
          fun w ↦ w * (2 * Real.tanh (1 / 2) * (1 - Real.tanh (1 / 2) ^ 2)) := by
        ext w
        rw [ellipticOp1D_oneHiddenTanh]
        simp only [th₀, pts_c, Matrix.cons_val_zero]
        norm_num
        ring
      rw [hfn]
      simp
    have h3 : coordDeriv (fun w ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneHiddenTanh w) (pts_c 0))
        th₀ 3 = 0 := by
      rw [coordDeriv_def]
      have hfn : (fun w ↦ ellipticOp1D (fun _ ↦ 1) 1
          (oneHiddenTanh (Function.update th₀ 3 w)) (pts_c 0)) = fun _ ↦ 0 := by
        ext w; rw [ellipticOp1D_oneHiddenTanh]; simp [th₀]
      rw [hfn, deriv_const]
    fin_cases l
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hcd_b2 : coordDeriv (fun w ↦ oneHiddenTanh w (pts_b 1)) th₀ 2 = Real.tanh 1 := by
    rw [coordDeriv_def]
    have hfn : (fun w ↦ oneHiddenTanh (Function.update th₀ 2 w) (pts_b 1)) =
        fun w ↦ w * Real.tanh 1 := by
      ext w
      rw [oneHiddenTanh_eq]
      simp [th₀, pts_b]
    rw [hfn]
    simp
  have hbu_val :
      ntkBU (1 : ℝ) (fun w i ↦ ellipticOp1D (fun _ ↦ 1) 1 (oneHiddenTanh w) (pts_c i))
          (fun w j ↦ oneHiddenTanh w (pts_b j)) th₀ 1 0 =
        2 * Real.tanh (1 / 2) * (1 - Real.tanh (1 / 2) ^ 2) * Real.tanh 1 := by
    rw [ntkBU_apply, Fin.sum_univ_four]
    simp only [hcd_op, hcd_b2, Fin.isValue]
    norm_num
    ring
  have hbu_pos : 0 < 2 * Real.tanh (1 / 2) * (1 - Real.tanh (1 / 2) ^ 2) * Real.tanh 1 := by
    have hhalf : 0 < Real.tanh (1 / 2) := by
      simpa using Real.tanh_strictMono (by norm_num : (0 : ℝ) < 1 / 2)
    have h1 : 0 < Real.tanh 1 := by simpa using Real.tanh_strictMono zero_lt_one
    have h2 : 0 < 1 - Real.tanh (1 / 2) ^ 2 := by
      rw [Real.one_sub_tanh_sq]
      positivity
    positivity
  have hub_zero :
      ntkUB (2 : ℝ) 0 (fun w i ↦ L_op (oneHiddenTanh w) (pts_c i))
        (fun w j ↦ oneHiddenTanh w (pts_b j)) (th 0) = 0 :=
    ntkUB_zero_lam (2 : ℝ) _ _ _
  have hbu_ne :
      ntkBU (1 : ℝ) (fun w i ↦ L_op (oneHiddenTanh w) (pts_c i))
        (fun w j ↦ oneHiddenTanh w (pts_b j)) (th 0) ≠ 0 := by
    dsimp only [L_op]
    rw [hth0']
    intro h0
    have h10 := congrFun (congrFun h0 1) 0
    rw [hbu_val, Matrix.zero_apply] at h10
    linarith
  have hres_c : ellipticOp1D (fun _ ↦ 1) 1 (oneHiddenTanh th₀) (pts_c 0) - f (pts_c 0) = -1 := by
    rw [ellipticOp1D_oneHiddenTanh]
    simp [th₀, f]
  have hderiv_eq := hode.deriv
  refine ⟨L_op, oneHiddenTanh, f, 0, pts_c, pts_b, 0, th, th', rfl, rfl, rfl, hdiff_th, hgrad,
    hub_zero, hbu_ne, fun c ↦ ⟨?_, ?_⟩⟩
  · rw [hub_zero, Matrix.transpose_zero, smul_zero]
    exact hbu_ne.symm
  · intro hbad
    rw [hub_zero, Matrix.transpose_zero, smul_zero] at hbad
    have hrow := congrFun hbad (Sum.inr 1)
    dsimp only [L_op, th] at hrow
    rw [hderiv_eq, Pi.neg_apply, Pi.neg_apply, ntkMatrix_def,
      Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec, Sum.elim_inr, Sum.elim_inr] at hrow
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Function.comp_apply, hth0,
      residualVec_inl, Fin.sum_univ_one, Matrix.zero_apply, hbu_val, ntkBB_apply, zero_div,
      zero_mul, Finset.sum_const_zero, hres_c] at hrow
    linarith

end ConcreteNetworkAndCounterexamples

end Papers.arxiv_2212_13531
