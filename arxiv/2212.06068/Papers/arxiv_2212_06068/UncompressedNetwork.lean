module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borong Zhang, Leonardo Zepeda-Núñez, Qin
   Li, "Solving the Wide-band Inverse Scattering Problem via Equivariant Neural Networks",
   arXiv:2212.06068 (v3), https://arxiv.org/abs/2212.06068, DOI:
   https://doi.org/10.1016/j.cam.2024.116050. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2212_06068.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Tactic.Linarith

/-!
# Single-Frequency and Wide-Band Uncompressed Equivariant Networks

Periodic 2D convolutional layers and networks, polar-to-Cartesian interpolation, single-frequency
(Algorithm 1) and wide-band multi-frequency (Algorithm 2, Figure 4) uncompressed equivariant
networks, asymptotic complexity bounds (Section 3.1, Table 1), and `Fin 4` / `Fin 80` witnesses
from Borong Zhang, Leonardo Zepeda-Núñez, and Qin Li, *Solving the wide-band inverse scattering
problem via equivariant neural networks* (`arXiv:2212.06068v3`,
`revision_clean.tex`).

## Main declarations (`namespace Papers.arxiv_2212_06068`)

* `gridTranslate2D`, `ConvLayer2D`, `ConvNet2D`, `PolarToCartesianInterp`, `nearestPolarInterp`
* `UncompressedInverseNet`, `WideBandUncompressedNet` (`channelConcatEval`, `sharedFilterEval`,
  `eval`, `backScatter_cyclicShift`, `sharedFilterEval_translate`, `paramCount_eq`,
  `singleFreqEquiv`, `eval_singleFreq`)
* `dyadicFreqCount`, `cnnFilter_paramCount_isBigO`, `cnnFilter_flops_isBigO`,
  `uncompressedModel_paramCount_isBigO`, `uncompressedModel_flops_isBigO`
* `figFourInverseNet`, `figFour_hermitian_nondegenerate`, `figFour_nonHermitian_im_ne_zero`,
  `fin80InverseNet`, `fin80WideBandUncompressedNet`, `fin80WideBandUncompressedNet_nondegenerate`

## Source correspondence (`revision_clean.tex`)

* Sections 2.2, 3 & 3.1, Algorithms 1 & 2, Figure 4, and Table 1
  (`\label{tab:complexity}`, lines 322–338, 540–603, 635–726, 810–826): `gridTranslate2D`–
  `uncompressedModel_flops_isBigO`.
* Figure 5 (`\label{fig:visualization}`, line 637), Section 3 (line 602), and Table 4
  (`\label{tab:comparison_NNs}`, line 1112): `figFourInverseNet`–
  `fin80WideBandUncompressedNet_nondegenerate`.

## Formalization Notes

* Section 3.1 line 665 equates complex discrete back-projection with the real
  four-term sum; `figFour_nonHermitian_im_ne_zero` exhibits a $4 \times 4$ non-Hermitian complex
  data matrix with non-zero imaginary part under Implementation I. Algorithms 1 & 2 (lines 548,
  587) write $\mathbb{R}^{n_\eta \times n_\rho}$ for $\eta$; `eval` outputs
  `Matrix (Fin n_eta) (Fin n_eta) ℝ` per Section 2.2 (line 327).
-/

public section
open scoped BigOperators Matrix
namespace Papers.arxiv_2212_06068

/-! ### 1. Periodic 2D Convolutional Filtering Layers and Networks (`Sections 2.1, 2.2, 3.1`) -/
section Conv2D
section GridTranslate
variable {C n_eta : ℕ}
/-- Periodic 2D grid translation by $h = (h_1, h_2)$ across all feature channels. -/
def gridTranslate2D (h : Fin n_eta × Fin n_eta) (x : Fin C → Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    Fin C → Matrix (Fin n_eta) (Fin n_eta) ℝ := fun c ↦ Matrix.of fun a b ↦ x c (a - h.1) (b - h.2)
theorem gridTranslate2D_def (h : Fin n_eta × Fin n_eta)
    (x : Fin C → Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    gridTranslate2D h x = fun c ↦ Matrix.of fun a b ↦ x c (a - h.1) (b - h.2) := by rfl
@[simp, grind =] theorem gridTranslate2D_apply (h : Fin n_eta × Fin n_eta)
    (x : Fin C → Matrix (Fin n_eta) (Fin n_eta) ℝ) (c : Fin C) (a b : Fin n_eta) :
    gridTranslate2D h x c a b = x c (a - h.1) (b - h.2) := by rfl
@[simp] theorem gridTranslate2D_zero [NeZero n_eta]
    (x : Fin C → Matrix (Fin n_eta) (Fin n_eta) ℝ) : gridTranslate2D (0, 0) x = x := by
  ext c a b; simp
/-- Composition of two periodic 2D grid translations adds shift vectors modulo $n_\eta$. -/
theorem gridTranslate2D_add (h₁ h₂ : Fin n_eta × Fin n_eta)
    (x : Fin C → Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    gridTranslate2D h₁ (gridTranslate2D h₂ x) =
      gridTranslate2D (h₁.1 + h₂.1, h₁.2 + h₂.2) x := by
  ext c a b; have : NeZero n_eta := ⟨a.pos.ne'⟩; simp [sub_sub]
end GridTranslate

/-- 2D convolutional layer mapping `c_in` to `c_out` channels with `k_h × k_w` kernels. -/
@[ext] structure ConvLayer2D (c_in c_out k_h k_w : ℕ) where
  /-- Spatial kernel weights. -/ kernel : Fin c_out → Fin c_in → Fin k_h → Fin k_w → ℝ
  /-- Output channel bias vector. -/ bias : Fin c_out → ℝ

namespace ConvLayer2D
section Eval
variable {c_in c_out k_h k_w n_eta : ℕ} [NeZero n_eta] (L : ConvLayer2D c_in c_out k_h k_w)
/-- Applies a 2D periodic convolutional layer on an $n_\eta \times n_\eta$ grid with $\sigma$. -/
noncomputable def eval (σ : ℝ → ℝ) (x : Fin c_in → Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    Fin c_out → Matrix (Fin n_eta) (Fin n_eta) ℝ :=
  fun cOut ↦ Matrix.of fun a b ↦ σ (L.bias cOut + ∑ c : Fin c_in, ∑ δ₁ : Fin k_h, ∑ δ₂ : Fin k_w,
    L.kernel cOut c δ₁ δ₂ * x c (a + Fin.ofNat n_eta δ₁.val) (b + Fin.ofNat n_eta δ₂.val))
theorem eval_def (σ : ℝ → ℝ) (x : Fin c_in → Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    L.eval σ x = fun cOut ↦ Matrix.of fun a b ↦ σ (L.bias cOut + ∑ c : Fin c_in, ∑ δ₁ : Fin k_h,
      ∑ δ₂ : Fin k_w, L.kernel cOut c δ₁ δ₂ *
        x c (a + Fin.ofNat n_eta δ₁.val) (b + Fin.ofNat n_eta δ₂.val)) := by rfl
@[simp, grind =] theorem eval_apply (σ : ℝ → ℝ) (x : Fin c_in → Matrix (Fin n_eta) (Fin n_eta) ℝ)
    (cOut : Fin c_out) (a b : Fin n_eta) : L.eval σ x cOut a b = σ (L.bias cOut +
      ∑ c : Fin c_in, ∑ δ₁ : Fin k_h, ∑ δ₂ : Fin k_w, L.kernel cOut c δ₁ δ₂ *
        x c (a + Fin.ofNat n_eta δ₁.val) (b + Fin.ofNat n_eta δ₂.val)) := by rfl
/-- Exact 2D translational equivariance of `ConvLayer2D.eval` for arbitrary weights and $\sigma$. -/
theorem eval_translate (σ : ℝ → ℝ) (h : Fin n_eta × Fin n_eta)
    (x : Fin c_in → Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    L.eval σ (gridTranslate2D h x) = gridTranslate2D h (L.eval σ x) := by
  ext cOut a b; simp [eval_apply, gridTranslate2D_apply, add_sub_right_comm]
end Eval
/-- Canonical scalar parameter index type for `ConvLayer2D c_in c_out k_h k_w`. -/
abbrev ParamIndex (c_in c_out k_h k_w : ℕ) : Type :=
  (Fin c_out × Fin c_in × Fin k_h × Fin k_w) ⊕ Fin c_out
/-- Equivalence between `ConvLayer2D c_in c_out k_h k_w` and real functions on `ParamIndex`. -/
def coordEquiv (c_in c_out k_h k_w : ℕ) :
    ConvLayer2D c_in c_out k_h k_w ≃ (ParamIndex c_in c_out k_h k_w → ℝ) where
  toFun L idx := match idx with
    | .inl (cOut, cIn, δ₁, δ₂) => L.kernel cOut cIn δ₁ δ₂ | .inr cOut => L.bias cOut
  invFun f := { kernel := fun cOut cIn δ₁ δ₂ ↦ f (.inl (cOut, cIn, δ₁, δ₂))
                bias := fun cOut ↦ f (.inr cOut) }
  left_inv L := by ext <;> rfl
  right_inv f := by funext idx; rcases idx with ⟨cOut, cIn, δ₁, δ₂⟩ | cOut <;> rfl
/-- Number of scalar trainable parameters in `ConvLayer2D c_in c_out k_h k_w`. -/
def paramCount (c_in c_out k_h k_w : ℕ) : ℕ := Fintype.card (ParamIndex c_in c_out k_h k_w)
theorem paramCount_def (c_in c_out k_h k_w : ℕ) :
    paramCount c_in c_out k_h k_w = Fintype.card (ParamIndex c_in c_out k_h k_w) := by rfl
/-- Exact scalar parameter count: $c_{\mathrm{out}} c_{\mathrm{in}} k_h k_w + c_{\mathrm{out}}$. -/
theorem paramCount_eq (c_in c_out k_h k_w : ℕ) :
    paramCount c_in c_out k_h k_w = c_out * c_in * k_h * k_w + c_out := by
  simp only [paramCount, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
/-- Scalar FLOP count ($2$ ops per multiply-add plus $1$ activation) on an $n_\eta \times n_\eta$
grid. -/
def flops (c_in c_out k_h k_w n_eta : ℕ) : ℕ := n_eta ^ 2 * c_out * (2 * c_in * k_h * k_w + 1)
theorem flops_def (c_in c_out k_h k_w n_eta : ℕ) :
    flops c_in c_out k_h k_w n_eta = n_eta ^ 2 * c_out * (2 * c_in * k_h * k_w + 1) := by rfl
end ConvLayer2D

/-- Sequential chain of 2D convolutional layers with kernel shape `(k_h, k_w)`. -/
inductive ConvNet2D (k_h k_w : ℕ) : ℕ → ℕ → Type where
  /-- Empty convolutional network. -/ | nil {c : ℕ} : ConvNet2D k_h k_w c c
  /-- Layer `c_in → c_mid` followed by `c_mid → c_out`. -/
  | cons {c_in c_mid c_out : ℕ} :
      ConvLayer2D c_in c_mid k_h k_w → ConvNet2D k_h k_w c_mid c_out → ConvNet2D k_h k_w c_in c_out

namespace ConvNet2D
variable {k_h k_w c c_in c_mid c_out n_eta : ℕ}
/-- Evaluates a `ConvNet2D` sequentially with pointwise activation $\sigma$ at each layer. -/
noncomputable def eval [NeZero n_eta] : {c₁ c₂ : ℕ} → ConvNet2D k_h k_w c₁ c₂ → (ℝ → ℝ) →
    (Fin c₁ → Matrix (Fin n_eta) (Fin n_eta) ℝ) → (Fin c₂ → Matrix (Fin n_eta) (Fin n_eta) ℝ)
  | _, _, .nil, _, x => x | _, _, .cons L rest, σ, x => rest.eval σ (L.eval σ x)
@[simp] theorem eval_nil [NeZero n_eta] (σ : ℝ → ℝ) (x : Fin c → Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    (ConvNet2D.nil (k_h := k_h) (k_w := k_w)).eval σ x = x := by rfl
@[simp] theorem eval_cons [NeZero n_eta] (L : ConvLayer2D c_in c_mid k_h k_w)
    (rest : ConvNet2D k_h k_w c_mid c_out) (σ : ℝ → ℝ)
    (x : Fin c_in → Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    (ConvNet2D.cons L rest).eval σ x = rest.eval σ (L.eval σ x) := by rfl
/-- Total number of scalar trainable parameters in a `ConvNet2D`. -/
def paramCount : {c₁ c₂ : ℕ} → ConvNet2D k_h k_w c₁ c₂ → ℕ
  | _, _, .nil => 0
  | _, _, .cons (c_in := c₁) (c_mid := c₂) _ rest =>
      ConvLayer2D.paramCount c₁ c₂ k_h k_w + rest.paramCount
@[simp] theorem paramCount_nil :
    (ConvNet2D.nil (k_h := k_h) (k_w := k_w) (c := c)).paramCount = 0 := by rfl
@[simp] theorem paramCount_cons (L : ConvLayer2D c_in c_mid k_h k_w)
    (rest : ConvNet2D k_h k_w c_mid c_out) : (ConvNet2D.cons L rest).paramCount =
      ConvLayer2D.paramCount c_in c_mid k_h k_w + rest.paramCount := by rfl
/-- Total scalar FLOPs to evaluate a `ConvNet2D` on an $n_\eta \times n_\eta$ spatial grid. -/
def flops : {c₁ c₂ : ℕ} → ConvNet2D k_h k_w c₁ c₂ → ℕ → ℕ
  | _, _, .nil, _ => 0
  | _, _, .cons (c_in := c₁) (c_mid := c₂) _ rest, m =>
      ConvLayer2D.flops c₁ c₂ k_h k_w m + rest.flops m
@[simp] theorem flops_nil (m : ℕ) :
    (ConvNet2D.nil (k_h := k_h) (k_w := k_w) (c := c)).flops m = 0 := by rfl
@[simp] theorem flops_cons (L : ConvLayer2D c_in c_mid k_h k_w)
    (rest : ConvNet2D k_h k_w c_mid c_out) (m : ℕ) : (ConvNet2D.cons L rest).flops m =
      ConvLayer2D.flops c_in c_mid k_h k_w m + rest.flops m := by rfl
/-- Number of convolutional layers in a `ConvNet2D`. -/
def depth : {c₁ c₂ : ℕ} → ConvNet2D k_h k_w c₁ c₂ → ℕ
  | _, _, .nil => 0 | _, _, .cons _ rest => rest.depth + 1
@[simp] theorem depth_nil : (ConvNet2D.nil (k_h := k_h) (k_w := k_w) (c := c)).depth = 0 := by rfl
@[simp] theorem depth_cons (L : ConvLayer2D c_in c_mid k_h k_w)
    (rest : ConvNet2D k_h k_w c_mid c_out) :
    (ConvNet2D.cons L rest).depth = rest.depth + 1 := by
  rfl
/-- Inductive width bound: every layer in `N` has input and output channel counts $\le C$. -/
def ChannelBounded (C : ℕ) : {c₁ c₂ : ℕ} → ConvNet2D k_h k_w c₁ c₂ → Prop
  | _, _, .nil => True
  | c₁, _, .cons (c_mid := c₂) _ rest => c₁ ≤ C ∧ c₂ ≤ C ∧ rest.ChannelBounded C
/-- Quadratic-in-channel parameter bound (Section 3.1, line 720): $\le D (C^2 k_h k_w + C)$. -/
theorem paramCount_le_of_width {C : ℕ} (N : ConvNet2D k_h k_w c_in c_out)
    (hW : N.ChannelBounded C) : N.paramCount ≤ N.depth * (C * C * k_h * k_w + C) := by
  induction N with
  | nil => simp
  | @cons c₁ c₂ _ L rest ih =>
      rcases hW with ⟨hin, hmid, hrest⟩
      have hL : ConvLayer2D.paramCount c₁ c₂ k_h k_w ≤ C * C * k_h * k_w + C := by
        rw [ConvLayer2D.paramCount_eq]; gcongr
      exact (Nat.add_le_add hL (ih hrest)).trans_eq (by simp; ring)
/-- Quadratic-in-channel FLOP bound (line 720): $\le D n_\eta^2 C (2 C k_h k_w + 1)$. -/
theorem flops_le_of_width {C : ℕ} (N : ConvNet2D k_h k_w c_in c_out) (hW : N.ChannelBounded C)
    (m : ℕ) : N.flops m ≤ N.depth * (m ^ 2 * C * (2 * C * k_h * k_w + 1)) := by
  induction N with
  | nil => simp
  | @cons c₁ c₂ _ L rest ih =>
      rcases hW with ⟨hin, hmid, hrest⟩
      have hL : ConvLayer2D.flops c₁ c₂ k_h k_w m ≤ m ^ 2 * C * (2 * C * k_h * k_w + 1) := by
        rw [ConvLayer2D.flops_def]; gcongr
      exact (Nat.add_le_add hL (ih hrest)).trans_eq (by simp; ring)
/-- Exact 2D translational equivariance of an arbitrary-depth periodic `ConvNet2D`. -/
theorem eval_translate [NeZero n_eta] (N : ConvNet2D k_h k_w c_in c_out) (σ : ℝ → ℝ)
    (h : Fin n_eta × Fin n_eta) (x : Fin c_in → Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    N.eval σ (gridTranslate2D h x) = gridTranslate2D h (N.eval σ x) := by
  induction N with | nil => rfl | cons L rest ih => simp [ConvLayer2D.eval_translate, ih]
end ConvNet2D
end Conv2D

/-! ### 2. Polar-to-Cartesian Interpolation & Single-Frequency Pipeline (Algorithm 1) -/
section UncompressedPipeline
/-- Linear stencil operator interpolating $\mathbb{R}^{n_\theta \times n_\rho}$ onto an
$n_\eta \times n_\eta$ Cartesian mesh (Section 2.2, lines 331–338; Algorithm 1, line 551). -/
@[ext] structure PolarToCartesianInterp (n_theta n_rho n_eta : ℕ) where
  /-- Stencil weights. -/ weights : Fin n_eta → Fin n_eta → Fin n_theta → Fin n_rho → ℝ

namespace PolarToCartesianInterp
variable {n_theta n_rho n_eta : ℕ} (interp : PolarToCartesianInterp n_theta n_rho n_eta)
/-- Evaluates the polar-to-Cartesian interpolation operator on a polar field $\alpha$. -/
noncomputable def eval (α : Matrix (Fin n_theta) (Fin n_rho) ℝ) :
    Matrix (Fin n_eta) (Fin n_eta) ℝ :=
  Matrix.of fun a b ↦ ∑ j : Fin n_theta, ∑ i : Fin n_rho, interp.weights a b j i * α j i
theorem eval_def (α : Matrix (Fin n_theta) (Fin n_rho) ℝ) : interp.eval α = Matrix.of fun a b ↦
    ∑ j : Fin n_theta, ∑ i : Fin n_rho, interp.weights a b j i * α j i := by rfl
@[simp, grind =] theorem eval_apply (α : Matrix (Fin n_theta) (Fin n_rho) ℝ) (a b : Fin n_eta) :
    interp.eval α a b =
      ∑ j : Fin n_theta, ∑ i : Fin n_rho, interp.weights a b j i * α j i := by rfl
/-- Additivity of polar-to-Cartesian interpolation. -/
theorem eval_add (α β : Matrix (Fin n_theta) (Fin n_rho) ℝ) :
    interp.eval (α + β) = interp.eval α + interp.eval β := by
  ext a b; simp [mul_add, Finset.sum_add_distrib]
/-- Scalar homogeneity of polar-to-Cartesian interpolation. -/
theorem eval_smul (c : ℝ) (α : Matrix (Fin n_theta) (Fin n_rho) ℝ) :
    interp.eval (c • α) = c • interp.eval α := by
  ext a b; simp only [eval_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
end PolarToCartesianInterp

/-- Normalized polar angle in $[0, 1)$ for a Cartesian point $(x, y)$. -/
noncomputable def polarAngle01 (x y : ℝ) : ℝ :=
  let θ := Complex.arg ((x : ℂ) + (y : ℂ) * Complex.I)
  (if 0 ≤ θ then θ else θ + 2 * Real.pi) / (2 * Real.pi)
private lemma polarAngle01_mem_Ico (x y : ℝ) :
    0 ≤ polarAngle01 x y ∧ polarAngle01 x y < 1 := by
  dsimp only [polarAngle01]; have hpi : 0 < 2 * Real.pi := by positivity
  have hlt := Complex.neg_pi_lt_arg ((x : ℂ) + (y : ℂ) * Complex.I)
  have hle := Complex.arg_le_pi ((x : ℂ) + (y : ℂ) * Complex.I)
  refine ⟨?_, by rw [div_lt_one hpi]; split_ifs with h <;> linarith [Real.pi_pos]⟩
  split_ifs with h <;> [exact div_nonneg h hpi.le; exact div_nonneg (by linarith) hpi.le]
/-- Nearest angular grid index in $[0, 2\pi)$ for Cartesian cell center `(a, b)`. -/
noncomputable def nearestThetaIdx (n_theta : ℕ) [NeZero n_theta] {n_eta : ℕ}
    (a b : Fin n_eta) : Fin n_theta :=
  ⟨Nat.floor ((n_theta : ℝ) * polarAngle01 (cellCenterCoord a) (cellCenterCoord b)), by
    have ⟨h0, h1⟩ := polarAngle01_mem_Ico (cellCenterCoord a) (cellCenterCoord b)
    rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n_theta) h0)]
    nlinarith [show (0 : ℝ) < (n_theta : ℝ) from Nat.cast_pos.mpr (NeZero.pos n_theta)]⟩
/-- Nearest radial grid index along $\rho_i = i / (2 n_\rho)$ for `(a, b)`. -/
noncomputable def nearestRhoIdx (n_rho : ℕ) [NeZero n_rho] {n_eta : ℕ}
    (a b : Fin n_eta) : Fin n_rho :=
  let r := Real.sqrt (cellCenterCoord a ^ 2 + cellCenterCoord b ^ 2)
  ⟨min (n_rho - 1) (Nat.floor (2 * (n_rho : ℝ) * r)),
    lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (NeZero.pos n_rho) Nat.one_pos)⟩
/-- Concrete nearest-grid polar-to-Cartesian stencil interpolator on $\Omega = [-0.5, 0.5]^2$. -/
noncomputable def nearestPolarInterp (n_theta n_rho n_eta : ℕ) [NeZero n_theta] [NeZero n_rho] :
    PolarToCartesianInterp n_theta n_rho n_eta where
  weights a b j i := if j = nearestThetaIdx n_theta a b ∧ i = nearestRhoIdx n_rho a b then 1 else 0
theorem nearestPolarInterp_eval {n_theta n_rho n_eta : ℕ} [NeZero n_theta] [NeZero n_rho]
    (α : Matrix (Fin n_theta) (Fin n_rho) ℝ) (a b : Fin n_eta) :
    (nearestPolarInterp n_theta n_rho n_eta).eval α a b =
      α (nearestThetaIdx n_theta a b) (nearestRhoIdx n_rho a b) := by
  simp [PolarToCartesianInterp.eval_apply, nearestPolarInterp, ite_and]
@[simp] theorem nearestPolarInterp_weights_sum_one {n_theta n_rho n_eta : ℕ}
    [NeZero n_theta] [NeZero n_rho] (a b : Fin n_eta) :
    ∑ j : Fin n_theta, ∑ i : Fin n_rho,
      (nearestPolarInterp n_theta n_rho n_eta).weights a b j i = 1 := by
  simpa using nearestPolarInterp_eval (n_theta := n_theta) (n_rho := n_rho)
    (n_eta := n_eta) (Matrix.of fun _ _ ↦ (1 : ℝ)) a b

/-- Single-frequency uncompressed equivariant architecture (Algorithm 1). -/
@[ext] structure UncompressedInverseNet (n_sc n_rho n_eta k_h k_w c_hidden : ℕ) where
  /-- Back-scattering weights. -/ backScatter : UncompressedBackScatterWeights n_sc n_rho
  /-- Polar-to-Cartesian stencil. -/ interp : PolarToCartesianInterp n_sc n_rho n_eta
  /-- Lifting CNN layer `1 → c_hidden`. -/ liftFilter : ConvLayer2D 1 c_hidden k_h k_w
  /-- Hidden `c_hidden → c_hidden` CNN stack. -/ hiddenFilter : ConvNet2D k_h k_w c_hidden c_hidden
  /-- Projection CNN layer `c_hidden → 1`. -/ projFilter : ConvLayer2D c_hidden 1 k_h k_w

namespace UncompressedInverseNet
variable {n_sc n_rho n_eta k_h k_w c_hidden : ℕ}
  (net : UncompressedInverseNet n_sc n_rho n_eta k_h k_w c_hidden)
/-- Filtering sub-network acting on the Cartesian interpolated back-projection field. -/
noncomputable def filterEval [NeZero n_eta] (σ : ℝ → ℝ)
    (cart : Matrix (Fin n_eta) (Fin n_eta) ℝ) : Matrix (Fin n_eta) (Fin n_eta) ℝ :=
  (net.projFilter.eval id (net.hiddenFilter.eval σ (net.liftFilter.eval σ (fun _ ↦ cart)))) 0
theorem filterEval_def [NeZero n_eta] (σ : ℝ → ℝ) (cart : Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    net.filterEval σ cart = (net.projFilter.eval id
      (net.hiddenFilter.eval σ (net.liftFilter.eval σ (fun _ ↦ cart)))) 0 := by rfl
/-- Full single-frequency uncompressed inverse scattering forward pass (Algorithm 1). -/
noncomputable def eval [NeZero n_eta] (σ : ℝ → ℝ) (Λ : Matrix (Fin n_sc) (Fin n_sc) ℂ) :
    Matrix (Fin n_eta) (Fin n_eta) ℝ := net.filterEval σ (net.interp.eval (net.backScatter.eval Λ))
theorem eval_def [NeZero n_eta] (σ : ℝ → ℝ) (Λ : Matrix (Fin n_sc) (Fin n_sc) ℂ) :
    net.eval σ Λ = net.filterEval σ (net.interp.eval (net.backScatter.eval Λ)) := by rfl
/-- Rotational equivariance of the back-scattering stage inside `UncompressedInverseNet`. -/
theorem backScatter_cyclicShift (k : Fin n_sc) (Λ : Matrix (Fin n_sc) (Fin n_sc) ℂ) :
    net.backScatter.eval (cyclicShiftMat (-k) Λ) =
      cyclicShiftRows (-k) (net.backScatter.eval Λ) :=
  net.backScatter.eval_cyclicShift k Λ
/-- Translational equivariance of `filterEval` for every activation $\sigma$ and shift $h$. -/
theorem filterEval_translate [NeZero n_eta] (σ : ℝ → ℝ) (h : Fin n_eta × Fin n_eta)
    (cart : Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    net.filterEval σ (Matrix.of fun a b ↦ cart (a - h.1) (b - h.2)) =
      Matrix.of fun a b ↦ net.filterEval σ cart (a - h.1) (b - h.2) := by
  have h1 : (fun _ : Fin 1 ↦ Matrix.of fun a b ↦ cart (a - h.1) (b - h.2)) =
      gridTranslate2D h (fun _ : Fin 1 ↦ cart) := by ext c a b; rfl
  simp only [filterEval, h1, ConvLayer2D.eval_translate, ConvNet2D.eval_translate]; ext a b; rfl
/-- Total number of trainable scalar parameters in the single-frequency uncompressed model. -/
def paramCount : ℕ :=
  UncompressedBackScatterWeights.paramCount n_sc n_rho +
    ConvLayer2D.paramCount 1 c_hidden k_h k_w + net.hiddenFilter.paramCount +
    ConvLayer2D.paramCount c_hidden 1 k_h k_w
/-- Exact parameter count formula for `UncompressedInverseNet`. -/
theorem paramCount_eq : net.paramCount = (2 * n_sc * n_rho + 4 * n_sc) +
    (c_hidden * k_h * k_w + c_hidden) + net.hiddenFilter.paramCount +
      (c_hidden * k_h * k_w + 1) := by
  simp only [paramCount, uncompressedBackScatter_paramCount, ConvLayer2D.paramCount_eq]; ring
end UncompressedInverseNet
end UncompressedPipeline

/-! ### 3. Wide-Band Multi-Frequency Uncompressed Network (Algorithm 2 & Figure 4) -/
section WideBandNetwork
/-- Multi-frequency wide-band uncompressed equivariant network (Algorithm 2, Figure 4). -/
@[ext] structure WideBandUncompressedNet (n_freq n_sc n_rho n_eta k_h k_w c_hidden : ℕ) where
  /-- Per-frequency back-scattering weights. -/
  backScatter : Fin n_freq → UncompressedBackScatterWeights n_sc n_rho
  /-- Polar-to-Cartesian stencil. -/ interp : PolarToCartesianInterp n_sc n_rho n_eta
  /-- Lifting CNN layer `n_freq → c_hidden`. -/ liftFilter : ConvLayer2D n_freq c_hidden k_h k_w
  /-- Shared hidden CNN stack. -/ hiddenFilter : ConvNet2D k_h k_w c_hidden c_hidden
  /-- Projection CNN layer `c_hidden → 1`. -/ projFilter : ConvLayer2D c_hidden 1 k_h k_w

namespace WideBandUncompressedNet
section Methods
variable {n_freq n_sc n_rho n_eta k_h k_w c_hidden : ℕ}
  (net : WideBandUncompressedNet n_freq n_sc n_rho n_eta k_h k_w c_hidden)
/-- Per-frequency back-projection and Cartesian interpolation concatenated along the channel
dimension: $\mathbf{a}[:, :, \omega] = \alpha^\omega$ (Algorithm 2, lines 589–596). -/
noncomputable def channelConcatEval (Λ : Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ) :
    Fin n_freq → Matrix (Fin n_eta) (Fin n_eta) ℝ :=
  fun ω ↦ net.interp.eval ((net.backScatter ω).eval (Λ ω))
theorem channelConcatEval_def (Λ : Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ) :
    net.channelConcatEval Λ = fun ω ↦ net.interp.eval ((net.backScatter ω).eval (Λ ω)) := by rfl
@[simp, grind =] theorem channelConcatEval_apply (Λ : Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ)
    (ω : Fin n_freq) :
    net.channelConcatEval Λ ω = net.interp.eval ((net.backScatter ω).eval (Λ ω)) := by rfl
/-- Shared multi-frequency 2D CNN filter outputting $\eta \in \mathbb{R}^{n_\eta \times n_\eta}$. -/
noncomputable def sharedFilterEval [NeZero n_eta] (σ : ℝ → ℝ)
    (a : Fin n_freq → Matrix (Fin n_eta) (Fin n_eta) ℝ) : Matrix (Fin n_eta) (Fin n_eta) ℝ :=
  (net.projFilter.eval id (net.hiddenFilter.eval σ (net.liftFilter.eval σ a))) 0
theorem sharedFilterEval_def [NeZero n_eta] (σ : ℝ → ℝ)
    (a : Fin n_freq → Matrix (Fin n_eta) (Fin n_eta) ℝ) : net.sharedFilterEval σ a =
      (net.projFilter.eval id (net.hiddenFilter.eval σ (net.liftFilter.eval σ a))) 0 := by rfl
/-- Full wide-band multi-frequency uncompressed forward pass $\Phi_\Theta(\{\Lambda^\omega\})$. -/
noncomputable def eval [NeZero n_eta] (σ : ℝ → ℝ)
    (Λ : Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ) : Matrix (Fin n_eta) (Fin n_eta) ℝ :=
  net.sharedFilterEval σ (net.channelConcatEval Λ)
theorem eval_def [NeZero n_eta] (σ : ℝ → ℝ) (Λ : Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ) :
    net.eval σ Λ = net.sharedFilterEval σ (net.channelConcatEval Λ) := by rfl
/-- Total number of trainable scalar parameters in `WideBandUncompressedNet`. -/
def paramCount : ℕ :=
  n_freq * UncompressedBackScatterWeights.paramCount n_sc n_rho +
    ConvLayer2D.paramCount n_freq c_hidden k_h k_w + net.hiddenFilter.paramCount +
    ConvLayer2D.paramCount c_hidden 1 k_h k_w
/-- Exact multi-frequency parameter count formula for `WideBandUncompressedNet`. -/
theorem paramCount_eq : net.paramCount = n_freq * (2 * n_sc * n_rho + 4 * n_sc) +
    (c_hidden * n_freq * k_h * k_w + c_hidden) + net.hiddenFilter.paramCount +
      (c_hidden * k_h * k_w + 1) := by
  simp only [paramCount, uncompressedBackScatter_paramCount, ConvLayer2D.paramCount_eq]; ring
/-- Total scalar FLOPs across all `n_freq` back-scattering layers and the shared CNN filter. -/
def flops : ℕ :=
  n_freq * uncompressedBackScatterFlops n_sc n_rho +
    ConvLayer2D.flops n_freq c_hidden k_h k_w n_eta + net.hiddenFilter.flops n_eta +
    ConvLayer2D.flops c_hidden 1 k_h k_w n_eta
theorem flops_def : net.flops = n_freq * uncompressedBackScatterFlops n_sc n_rho +
    ConvLayer2D.flops n_freq c_hidden k_h k_w n_eta + net.hiddenFilter.flops n_eta +
      ConvLayer2D.flops c_hidden 1 k_h k_w n_eta := by rfl
/-- Per-frequency rotational equivariance across all frequency channels `ω`. -/
theorem backScatter_cyclicShift (k : Fin n_sc) (Λ : Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ)
    (ω : Fin n_freq) : (net.backScatter ω).eval (cyclicShiftMat (-k) (Λ ω)) =
      cyclicShiftRows (-k) ((net.backScatter ω).eval (Λ ω)) :=
  (net.backScatter ω).eval_cyclicShift k (Λ ω)
/-- Translational equivariance of `sharedFilterEval` across all frequency channels. -/
theorem sharedFilterEval_translate [NeZero n_eta] (σ : ℝ → ℝ) (h : Fin n_eta × Fin n_eta)
    (a : Fin n_freq → Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    net.sharedFilterEval σ (gridTranslate2D h a) =
      Matrix.of fun x y ↦ net.sharedFilterEval σ a (x - h.1) (y - h.2) := by
  simp only [sharedFilterEval, ConvLayer2D.eval_translate, ConvNet2D.eval_translate]; ext x y; rfl
end Methods
/-- Canonical equivalence between `WideBandUncompressedNet 1` and `UncompressedInverseNet`. -/
def singleFreqEquiv (n_sc n_rho n_eta k_h k_w c_hidden : ℕ) :
    WideBandUncompressedNet 1 n_sc n_rho n_eta k_h k_w c_hidden ≃
      UncompressedInverseNet n_sc n_rho n_eta k_h k_w c_hidden where
  toFun wnet := { backScatter := wnet.backScatter 0, interp := wnet.interp
                  liftFilter := wnet.liftFilter, hiddenFilter := wnet.hiddenFilter
                  projFilter := wnet.projFilter }
  invFun net := { backScatter := fun _ ↦ net.backScatter, interp := net.interp
                  liftFilter := net.liftFilter, hiddenFilter := net.hiddenFilter
                  projFilter := net.projFilter }
  left_inv wnet := by
    cases wnet; simp only [mk.injEq, and_true]; funext ω; rw [Subsingleton.elim ω 0]
  right_inv net := by cases net; rfl
/-- Single-frequency specialization (`n_freq = 1`, line 542): forward pass and parameter count
agree identically with `UncompressedInverseNet`. -/
theorem eval_singleFreq {n_sc n_rho n_eta k_h k_w c_hidden : ℕ} [NeZero n_eta]
    (wnet : WideBandUncompressedNet 1 n_sc n_rho n_eta k_h k_w c_hidden) (σ : ℝ → ℝ)
    (Λ : Fin 1 → Matrix (Fin n_sc) (Fin n_sc) ℂ) :
    wnet.eval σ Λ = (singleFreqEquiv n_sc n_rho n_eta k_h k_w c_hidden wnet).eval σ (Λ 0) ∧
      wnet.paramCount =
        (singleFreqEquiv n_sc n_rho n_eta k_h k_w c_hidden wnet).paramCount := by
  refine ⟨?_, by simp [paramCount, UncompressedInverseNet.paramCount, singleFreqEquiv]⟩
  have hch : wnet.channelConcatEval Λ =
      fun _ : Fin 1 ↦ wnet.interp.eval ((wnet.backScatter 0).eval (Λ 0)) := by
    funext ω; rw [Subsingleton.elim ω 0]; rfl
  rw [eval_def, hch]; rfl
end WideBandUncompressedNet
end WideBandNetwork

/-! ### 4. Asymptotic Complexity Bounds (`Section 3.1`, lines 718–724, & Table 1) -/
section Complexity
/-- Dyadic frequency count $\lfloor \log_2 n_{\mathrm{sc}} \rfloor + 1$ (lines 602, 718). -/
def dyadicFreqCount (n_sc : ℕ) : ℕ := Nat.log 2 n_sc + 1
theorem dyadicFreqCount_def (n_sc : ℕ) : dyadicFreqCount n_sc = Nat.log 2 n_sc + 1 := by rfl

private lemma dyadicFreqCount_le_log {n : ℕ} (hn : 2 ≤ n) :
    (dyadicFreqCount n : ℝ) ≤ (2 / Real.log 2) * Real.log (n : ℝ) ∧
      1 ≤ (2 / Real.log 2) * Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hnatlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_pow 2 (Nat.log 2 n)]; exact Real.log_le_log (by positivity) hpow
  refine ⟨by rw [div_mul_eq_mul_div, le_div_iff₀ hlog2, dyadicFreqCount_def]; push_cast; linarith,
    by rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith, ?_⟩
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) by positivity)]

private lemma cnn_stat_isBigO (p a k_h k_w c_D c_C : ℕ) (f : ℕ → ℕ)
    (hf : ∀ n, 2 ≤ n → f n ≤ c_D * n ^ p *
      (a * (c_C * dyadicFreqCount n) ^ 2 * k_h * k_w + c_C * dyadicFreqCount n)) :
    (fun n ↦ (f n : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ p * (Real.log (n : ℝ)) ^ 2 := by
  set α : ℝ := 2 / Real.log 2
  refine Asymptotics.IsBigO.of_bound
    ((c_D : ℝ) * ((a : ℝ) * (c_C : ℝ) ^ 2 * k_h * k_w + c_C) * α ^ 2)
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  obtain ⟨hdyad, h1, _⟩ := dyadicFreqCount_le_log hn
  have hα : 0 < α := div_pos zero_lt_two (Real.log_pos (by norm_num))
  have hL : 0 ≤ Real.log (n : ℝ) := by nlinarith
  let W : ℝ := (c_C : ℝ) * (dyadicFreqCount n : ℝ)
  have hW0 : 0 ≤ W := by positivity
  have hWR : W ≤ (c_C : ℝ) * (α * Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hdyad (Nat.cast_nonneg c_C)
  have hW2 : W ^ 2 ≤ (c_C : ℝ) ^ 2 * α ^ 2 * Real.log (n : ℝ) ^ 2 := by nlinarith
  have hsum : (a : ℝ) * W ^ 2 * k_h * k_w + W ≤
      ((a : ℝ) * (c_C : ℝ) ^ 2 * k_h * k_w + c_C) * α ^ 2 * Real.log (n : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hW2 (by positivity : 0 ≤ (a : ℝ) * k_h * k_w)]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact (Nat.cast_le.mpr (hf n hn)).trans (by
    push_cast; rw [show ((c_D : ℝ) * ((a : ℝ) * (c_C : ℝ) ^ 2 * k_h * k_w + c_C) * α ^ 2) *
      ((n : ℝ) ^ p * Real.log (n : ℝ) ^ 2) = ((c_D : ℝ) * (n : ℝ) ^ p) *
        (((a : ℝ) * (c_C : ℝ) ^ 2 * k_h * k_w + c_C) * α ^ 2 * Real.log (n : ℝ) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hsum (by positivity))

section CnnFilter
variable {k_h k_w c_D c_C : ℕ}
/-- **CNN filter parameter complexity** (`Section 3.1`, line 720):
$O(n_{\mathrm{sc}} (\log n_{\mathrm{sc}})^2)$ parameters. -/
theorem cnnFilter_paramCount_isBigO {c_in c_out : ℕ → ℕ}
    (net : ∀ n_sc : ℕ, ConvNet2D k_h k_w (c_in n_sc) (c_out n_sc))
    (hD : ∀ n_sc, (net n_sc).depth ≤ c_D * n_sc)
    (hW : ∀ n_sc, (net n_sc).ChannelBounded (c_C * dyadicFreqCount n_sc)) :
    (fun n_sc ↦ ((net n_sc).paramCount : ℝ)) =O[Filter.atTop]
      fun n_sc ↦ (n_sc : ℝ) * (Real.log (n_sc : ℝ)) ^ 2 :=
  (cnn_stat_isBigO 1 1 k_h k_w c_D c_C (fun n ↦ (net n).paramCount) fun n _ ↦
    (ConvNet2D.paramCount_le_of_width (net n) (hW n)).trans
      ((Nat.mul_le_mul_right _ (hD n)).trans_eq (by ring))).congr (fun _ ↦ rfl) (by simp)

/-- **CNN filter inference FLOP complexity** (`Section 3.1`, line 720):
$O(n_{\mathrm{sc}}^3 (\log n_{\mathrm{sc}})^2)$ ops on an $n_{\mathrm{sc}} \times n_{\mathrm{sc}}$
grid. -/
theorem cnnFilter_flops_isBigO {c_in c_out : ℕ → ℕ}
    (net : ∀ n_sc : ℕ, ConvNet2D k_h k_w (c_in n_sc) (c_out n_sc))
    (hD : ∀ n_sc, (net n_sc).depth ≤ c_D * n_sc)
    (hW : ∀ n_sc, (net n_sc).ChannelBounded (c_C * dyadicFreqCount n_sc)) :
    (fun n_sc ↦ ((net n_sc).flops n_sc : ℝ)) =O[Filter.atTop]
      fun n_sc ↦ (n_sc : ℝ) ^ 3 * (Real.log (n_sc : ℝ)) ^ 2 :=
  cnn_stat_isBigO 3 2 k_h k_w c_D c_C (fun n ↦ (net n).flops n) fun n _ ↦
    (ConvNet2D.flops_le_of_width (net n) (hW n) n).trans
      ((Nat.mul_le_mul_right _ (hD n)).trans_eq (by ring))
end CnnFilter

private lemma pow_log_sq_isBigO_succ_pow_log (p : ℕ) :
    (fun n : ℕ ↦ (n : ℝ) ^ p * (Real.log (n : ℝ)) ^ 2) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (p + 1) * Real.log (n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  obtain ⟨_, h1, hln⟩ := dyadicFreqCount_le_log hn
  have hα : 0 < 2 / Real.log 2 := div_pos zero_lt_two (Real.log_pos (by norm_num))
  have hL : 0 ≤ Real.log (n : ℝ) := by nlinarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
    pow_succ (n : ℝ) p, sq]
  linarith [mul_le_mul_of_nonneg_left hln (by positivity : 0 ≤ (n : ℝ) ^ p * Real.log (n : ℝ))]

private lemma dyadic_mul_isBigO (p M : ℕ) (g : ℕ → ℕ)
    (hg : ∀ n, 2 ≤ n → (g n : ℝ) ≤ M * (n : ℝ) ^ p) :
    (fun n ↦ ((dyadicFreqCount n * g n : ℕ) : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ p * Real.log (n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound ((M : ℝ) * (2 / Real.log 2))
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  obtain ⟨hdyad, h1, _⟩ := dyadicFreqCount_le_log hn
  have hα : 0 < 2 / Real.log 2 := div_pos zero_lt_two (Real.log_pos (by norm_num))
  have hL : 0 ≤ Real.log (n : ℝ) := by nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]; push_cast
  linarith [mul_le_mul hdyad (hg n hn) (Nat.cast_nonneg _) (by positivity)]

private lemma layer_bound_aux {c_C : ℕ} {c₁ c₂ : ℕ → ℕ}
    (h₁ : ∀ n, c₁ n ≤ (c_C + 1) * dyadicFreqCount n)
    (h₂ : ∀ n, c₂ n ≤ (c_C + 1) * dyadicFreqCount n) (k_h k_w : ℕ) :
    ((fun n ↦ (ConvLayer2D.paramCount (c₁ n) (c₂ n) k_h k_w : ℝ)) =O[Filter.atTop]
        fun n ↦ (n : ℝ) ^ 2 * Real.log (n : ℝ)) ∧
      ((fun n ↦ (ConvLayer2D.flops (c₁ n) (c₂ n) k_h k_w n : ℝ)) =O[Filter.atTop]
        fun n ↦ (n : ℝ) ^ 4 * Real.log (n : ℝ)) := by
  refine ⟨(cnn_stat_isBigO 1 1 k_h k_w 1 (c_C + 1) _ fun n hn ↦ ?_).trans
      ((pow_log_sq_isBigO_succ_pow_log 1).congr (by simp) (fun _ ↦ rfl)),
    (cnn_stat_isBigO 3 2 k_h k_w 1 (c_C + 1) _ fun n hn ↦ ?_).trans
      (pow_log_sq_isBigO_succ_pow_log 3)⟩
  · rw [ConvLayer2D.paramCount_eq, one_mul, pow_one, one_mul]
    exact (Nat.le_mul_of_pos_left _ (by omega)).trans
      (Nat.mul_le_mul_left n (by have := h₁ n; have := h₂ n; rw [sq]; gcongr))
  · rw [ConvLayer2D.flops_def, one_mul]
    have hle : n ^ 2 * c₂ n * (2 * c₁ n * k_h * k_w + 1) ≤
        n ^ 2 * ((c_C + 1) * dyadicFreqCount n) *
          (2 * ((c_C + 1) * dyadicFreqCount n) * k_h * k_w + 1) := by
      have := h₁ n; have := h₂ n; gcongr
    exact hle.trans (by
      rw [show n ^ 2 * ((c_C + 1) * dyadicFreqCount n) *
          (2 * ((c_C + 1) * dyadicFreqCount n) * k_h * k_w + 1) =
        n ^ 2 * (2 * ((c_C + 1) * dyadicFreqCount n) ^ 2 * k_h * k_w +
          (c_C + 1) * dyadicFreqCount n) by ring]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide)))

private lemma boundary_layers_isBigO {c_C k_h k_w : ℕ} {c_hidden : ℕ → ℕ}
    (hC : ∀ n, c_hidden n ≤ c_C * dyadicFreqCount n) :
    ((fun n ↦ (ConvLayer2D.paramCount (dyadicFreqCount n) (c_hidden n) k_h k_w : ℝ))
        =O[Filter.atTop] fun n ↦ (n : ℝ) ^ 2 * Real.log (n : ℝ)) ∧
      ((fun n ↦ (ConvLayer2D.paramCount (c_hidden n) 1 k_h k_w : ℝ)) =O[Filter.atTop]
        fun n ↦ (n : ℝ) ^ 2 * Real.log (n : ℝ)) ∧
      ((fun n ↦ (ConvLayer2D.flops (dyadicFreqCount n) (c_hidden n) k_h k_w n : ℝ))
        =O[Filter.atTop] fun n ↦ (n : ℝ) ^ 4 * Real.log (n : ℝ)) ∧
      ((fun n ↦ (ConvLayer2D.flops (c_hidden n) 1 k_h k_w n : ℝ)) =O[Filter.atTop]
        fun n ↦ (n : ℝ) ^ 4 * Real.log (n : ℝ)) := by
  have hC1 : ∀ n, c_hidden n ≤ (c_C + 1) * dyadicFreqCount n := fun n ↦
    (hC n).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hl := layer_bound_aux (c_C := c_C) (c₁ := dyadicFreqCount) (c₂ := c_hidden)
    (fun n ↦ by nlinarith) hC1 k_h k_w
  have hp := layer_bound_aux (c_C := c_C) (c₁ := c_hidden) (c₂ := fun _ ↦ 1) hC1
    (fun n ↦ by have : 1 ≤ dyadicFreqCount n := Nat.succ_pos _; nlinarith) k_h k_w
  exact ⟨hl.1, hp.1, hl.2, hp.2⟩

/-- **Table 1 uncompressed model parameter complexity** (`Section 3.1`, lines 718, 723;
`\label{tab:complexity}`): $O(n_{\mathrm{sc}}^2 \log n_{\mathrm{sc}})$ parameters. -/
theorem uncompressedModel_paramCount_isBigO {k_h k_w c_D c_C : ℕ} {c_hidden : ℕ → ℕ}
    (net : ∀ n : ℕ, WideBandUncompressedNet (dyadicFreqCount n) n n n k_h k_w (c_hidden n))
    (hD : ∀ n, (net n).hiddenFilter.depth ≤ c_D * n)
    (hC : ∀ n, c_hidden n ≤ c_C * dyadicFreqCount n)
    (hW : ∀ n, (net n).hiddenFilter.ChannelBounded (c_C * dyadicFreqCount n)) :
    (fun n_sc ↦ ((net n_sc).paramCount : ℝ)) =O[Filter.atTop]
      fun n_sc ↦ (n_sc : ℝ) ^ 2 * Real.log (n_sc : ℝ) := by
  have hbs := dyadic_mul_isBigO 2 6 (fun n ↦ UncompressedBackScatterWeights.paramCount n n)
    fun n hn ↦ by
      rw [uncompressedBackScatter_paramCount]; push_cast
      nlinarith [show (1 : ℝ) ≤ n from by exact_mod_cast (show 1 ≤ n by omega)]
  obtain ⟨hl, hp, _, _⟩ := boundary_layers_isBigO (k_h := k_h) (k_w := k_w) hC
  have hh := (cnnFilter_paramCount_isBigO (fun n ↦ (net n).hiddenFilter) hD hW).trans
    ((pow_log_sq_isBigO_succ_pow_log 1).congr (by simp) (fun _ ↦ rfl))
  exact (((hbs.add hl).add hh).add hp).congr
    (fun n ↦ by simp [WideBandUncompressedNet.paramCount]) (fun _ ↦ rfl)

/-- **Table 1 uncompressed model inference FLOP complexity** (`Section 3.1`, lines 718, 723;
`\label{tab:complexity}`): $O(n_{\mathrm{sc}}^4 \log n_{\mathrm{sc}})$ FLOPs. -/
theorem uncompressedModel_flops_isBigO {k_h k_w c_D c_C : ℕ} {c_hidden : ℕ → ℕ}
    (net : ∀ n : ℕ, WideBandUncompressedNet (dyadicFreqCount n) n n n k_h k_w (c_hidden n))
    (hD : ∀ n, (net n).hiddenFilter.depth ≤ c_D * n)
    (hC : ∀ n, c_hidden n ≤ c_C * dyadicFreqCount n)
    (hW : ∀ n, (net n).hiddenFilter.ChannelBounded (c_C * dyadicFreqCount n)) :
    (fun n_sc ↦ ((net n_sc).flops : ℝ)) =O[Filter.atTop]
      fun n_sc ↦ (n_sc : ℝ) ^ 4 * Real.log (n_sc : ℝ) := by
  have hbs := dyadic_mul_isBigO 4 23 (fun n ↦ uncompressedBackScatterFlops n n) fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hn3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
      linarith [mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ (n : ℝ) ^ 2 * n)]
    rw [uncompressedBackScatterFlops_def]; push_cast; linarith
  obtain ⟨_, _, hl, hp⟩ := boundary_layers_isBigO (k_h := k_h) (k_w := k_w) hC
  have hh := (cnnFilter_flops_isBigO (fun n ↦ (net n).hiddenFilter) hD hW).trans
    (pow_log_sq_isBigO_succ_pow_log 3)
  exact (((hbs.add hl).add hh).add hp).congr
    (fun n ↦ by simp [WideBandUncompressedNet.flops_def]) (fun _ ↦ rfl)
end Complexity

/-! ### 5. Non-Vacuity & Sharpness Witnesses (`Fin 4` Figure 5 & `Fin 80` Benchmark) -/
section Witnesses
private noncomputable def sampleBackScatter (ω : ℝ) (n_sc n_rho : ℕ) :
    UncompressedBackScatterWeights n_sc n_rho :=
  { O₁ := fun _ ↦ 1, O₂ := fun _ ↦ 1, O₃ := fun _ ↦ 1, O₄ := fun _ ↦ -1
    C := helmholtzC ω (uniformPolarRho n_rho) (uniformPolarTheta n_sc)
    S := helmholtzS ω (uniformPolarRho n_rho) (uniformPolarTheta n_sc) }
private noncomputable def sampleHidden (c : ℕ) : ConvNet2D 3 3 c c := ConvNet2D.cons
  { kernel := fun cOut cIn δ₁ δ₂ ↦ if cOut = cIn ∧ δ₁ = 1 ∧ δ₂ = 1 then 1 / 2 else 1 / 18
    bias := fun _ ↦ 0 } ConvNet2D.nil
private noncomputable def sampleProj (c : ℕ) : ConvLayer2D c 1 3 3 :=
  { kernel := fun _ cIn δ₁ δ₂ ↦ ((cIn.val + δ₁.val + δ₂.val + 1 : ℕ) : ℝ) / 18, bias := fun _ ↦ 0 }
private lemma sampleBackScatter_col_zero (ω : ℝ) (n_sc n_rho : ℕ) [NeZero n_rho] (m : Fin n_sc) :
    (sampleBackScatter ω n_sc n_rho).C m 0 = 1 ∧
      (sampleBackScatter ω n_sc n_rho).S m 0 = 0 :=
  ⟨by simp [sampleBackScatter], by simp [sampleBackScatter]⟩
private lemma sampleBackScatter_eval_ones (ω : ℝ) (n_sc n_rho : ℕ) [NeZero n_sc] [NeZero n_rho] :
    (sampleBackScatter ω n_sc n_rho).eval
      (complexSplit (Matrix.of fun _ _ ↦ (1 : ℝ)) 0) 0 0 = (n_sc : ℝ) ^ 2 := by
  have hC := fun m ↦ (sampleBackScatter_col_zero ω n_sc n_rho m).1
  have hS := fun m ↦ (sampleBackScatter_col_zero ω n_sc n_rho m).2
  have hO₁ : ∀ m : Fin n_sc, (sampleBackScatter ω n_sc n_rho).O₁ m = 1 := fun _ ↦ rfl
  simp only [UncompressedBackScatterWeights.eval_apply, cyclicShiftMat_zero, complexSplit_re,
    complexSplit_im, fourTermRealBackScatter_apply, hC, hS, hO₁, Matrix.zero_apply, mul_zero,
    zero_mul, one_mul, Finset.sum_const_zero, add_zero, Matrix.of_apply]
  simp [Finset.sum_const, Finset.card_univ]; ring

/-- Canonical `3 × 3` sample single-frequency uncompressed network at frequency $\omega = 2.5$. -/
noncomputable def sampleInverseNet (n_sc n_rho n_eta c_hidden : ℕ) [NeZero n_sc] [NeZero n_rho] :
    UncompressedInverseNet n_sc n_rho n_eta 3 3 c_hidden where
  backScatter := sampleBackScatter (5 / 2) n_sc n_rho
  interp := nearestPolarInterp n_sc n_rho n_eta
  liftFilter := { kernel := fun cOut _ δ₁ δ₂ ↦ ((cOut.val + δ₁.val + δ₂.val + 1 : ℕ) : ℝ) / 9
                  bias := fun cOut ↦ ((cOut.val : ℝ) + 1) / 4 }
  hiddenFilter := sampleHidden c_hidden
  projFilter := sampleProj c_hidden
/-- Figure 5 network ($n_{\mathrm{sc}} = n_\rho = n_\theta = n_\eta = 4$, `3 × 3` CNN; line 635). -/
noncomputable def figFourInverseNet : UncompressedInverseNet 4 4 4 3 3 2 := sampleInverseNet 4 4 4 2
/-- Concrete non-diagonal Hermitian complex scattering matrix on `Fin 4`. -/
noncomputable def figFourHermitianData : Matrix (Fin 4) (Fin 4) ℂ :=
  complexSplit (Matrix.of fun m p ↦ if m = p then (2 : ℝ) else 1)
    (Matrix.of fun m p ↦ (p.val : ℝ) - (m.val : ℝ))
/-- Non-Hermitian complex data matrix on `Fin 4` witnessing sharpness of `IsHermitian`. -/
noncomputable def figFourNonHermitianData : Matrix (Fin 4) (Fin 4) ℂ :=
  complexSplit (0 : Matrix (Fin 4) (Fin 4) ℝ) (Matrix.of fun _ _ ↦ (1 : ℝ))
/-- Verification that `figFourHermitianData` is genuinely Hermitian. -/
theorem figFourHermitianData_isHermitian : figFourHermitianData.IsHermitian := by
  rw [figFourHermitianData, isHermitian_complexSplit_iff]
  constructor <;> ext m p <;> simp [eq_comm]

/-- Non-degeneracy and Hermitian agreement on `Fin 4` (`20 ≠ 0`) plus parameter count (`125`). -/
theorem figFour_hermitian_nondegenerate :
    implOne (csCombine figFourInverseNet.backScatter.C figFourInverseNet.backScatter.S)
      figFourHermitianData 0 = (20 : ℂ) ∧
    (figFourInverseNet.backScatter.eval figFourHermitianData) 0 0 = 20 ∧
    figFourInverseNet.paramCount = 125 := by
  have hC0 : ∀ m : Fin 4, figFourInverseNet.backScatter.C m 0 = 1 :=
    fun m ↦ (sampleBackScatter_col_zero (5 / 2) 4 4 m).1
  have hS0 : ∀ m : Fin 4, figFourInverseNet.backScatter.S m 0 = 0 :=
    fun m ↦ (sampleBackScatter_col_zero (5 / 2) 4 4 m).2
  have hfour : fourTermRealBackScatter 1 1 1 (-1)
      figFourInverseNet.backScatter.C figFourInverseNet.backScatter.S
      (Matrix.of fun m p ↦ if m = p then (2 : ℝ) else 1)
      (Matrix.of fun m p ↦ (p.val : ℝ) - (m.val : ℝ)) 0 = 20 := by
    simp only [fourTermRealBackScatter_apply, hC0, hS0, Pi.one_apply, Pi.neg_apply, mul_zero,
      zero_mul, one_mul, Finset.sum_const_zero, add_zero, Matrix.of_apply]
    simp [Fin.sum_univ_four]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [figFourHermitianData,
      implOne_eq_fourTerm_of_isHermitian _ _ _ _ figFourHermitianData_isHermitian, hfour]; norm_num
  · rw [UncompressedBackScatterWeights.eval_apply, cyclicShiftMat_zero, figFourHermitianData,
      complexSplit_re, complexSplit_im]
    simpa [figFourInverseNet, sampleInverseNet, sampleBackScatter] using hfour
  · rw [UncompressedInverseNet.paramCount_eq]
    simp [figFourInverseNet, sampleInverseNet, sampleHidden, ConvLayer2D.paramCount_eq]

/-- Sharpness witness on `Fin 4`: dropping `IsHermitian` gives nonzero imaginary part (`16`). -/
theorem figFour_nonHermitian_im_ne_zero :
    (implOne (csCombine figFourInverseNet.backScatter.C figFourInverseNet.backScatter.S)
      figFourNonHermitianData 0).im ≠ 0 := by
  have hC0 : ∀ m : Fin 4, figFourInverseNet.backScatter.C m 0 = 1 :=
    fun m ↦ (sampleBackScatter_col_zero (5 / 2) 4 4 m).1
  have hS0 : ∀ m : Fin 4, figFourInverseNet.backScatter.S m 0 = 0 :=
    fun m ↦ (sampleBackScatter_col_zero (5 / 2) 4 4 m).2
  rw [figFourNonHermitianData, im_implOne_csCombine]
  simp only [hC0, hS0, Matrix.zero_apply, Matrix.of_apply]; norm_num

/-- Single-frequency benchmark network ($n_{\mathrm{sc}} = n_\rho = n_\eta = 80$, width `4`). -/
noncomputable def fin80InverseNet : UncompressedInverseNet 80 80 80 3 3 4 :=
  sampleInverseNet 80 80 80 4
/-- Non-degeneracy, parameter count (`13345`), and equivariance witness for `fin80InverseNet`. -/
theorem fin80InverseNet_nondegenerate (k : Fin 80) :
    let Λ₈₀ : Matrix (Fin 80) (Fin 80) ℂ := complexSplit (Matrix.of fun _ _ ↦ (1 : ℝ)) 0
    fin80InverseNet.paramCount = 13345 ∧ (fin80InverseNet.backScatter.eval Λ₈₀) 0 0 = 6400 ∧
      fin80InverseNet.backScatter.eval (cyclicShiftMat (-k) Λ₈₀) =
        cyclicShiftRows (-k) (fin80InverseNet.backScatter.eval Λ₈₀) := by
  intro Λ₈₀; refine ⟨?_, ?_, fin80InverseNet.backScatter_cyclicShift k Λ₈₀⟩
  · rw [UncompressedInverseNet.paramCount_eq]
    simp [fin80InverseNet, sampleInverseNet, sampleHidden, ConvLayer2D.paramCount_eq]
  · dsimp only [Λ₈₀, fin80InverseNet, sampleInverseNet]
    rw [sampleBackScatter_eval_ones]; norm_num

/-- Dyadic 3-frequency benchmark schedule `(2.5, 5.0, 10.0)` Hz at $n_{\mathrm{sc}} = 80$. -/
noncomputable def fin80SourceFreqs : Fin 3 → ℝ := ![5 / 2, 5, 10]
/-- Multi-frequency wide-band uncompressed benchmark network on `Fin 80` across `2.5, 5, 10` Hz. -/
noncomputable def fin80WideBandUncompressedNet : WideBandUncompressedNet 3 80 80 80 3 3 4 where
  backScatter ω := sampleBackScatter (fin80SourceFreqs ω) 80 80
  interp := nearestPolarInterp 80 80 80
  liftFilter :=
    { kernel := fun cOut cIn δ₁ δ₂ ↦ ((cOut.val + cIn.val + δ₁.val + δ₂.val + 1 : ℕ) : ℝ) / 27
      bias := fun cOut ↦ ((cOut.val : ℝ) + 1) / 4 }
  hiddenFilter := sampleHidden 4
  projFilter := sampleProj 4
/-- Exact parameter count (`39657`), non-degenerate evaluation (`6400`), per-frequency rotational
equivariance, and shared-filter 2D translational equivariance for `fin80WideBandUncompressedNet`. -/
theorem fin80WideBandUncompressedNet_nondegenerate (k : Fin 80) (ω : Fin 3) (σ : ℝ → ℝ)
    (h : Fin 80 × Fin 80) (Λ : Fin 3 → Matrix (Fin 80) (Fin 80) ℂ)
    (a : Fin 3 → Matrix (Fin 80) (Fin 80) ℝ) :
    let Λ₈₀ : Matrix (Fin 80) (Fin 80) ℂ := complexSplit (Matrix.of fun _ _ ↦ (1 : ℝ)) 0
    fin80WideBandUncompressedNet.paramCount = 39657 ∧
      ((fin80WideBandUncompressedNet.backScatter ω).eval Λ₈₀) 0 0 = 6400 ∧
      (fin80WideBandUncompressedNet.backScatter ω).eval (cyclicShiftMat (-k) (Λ ω)) =
        cyclicShiftRows (-k) ((fin80WideBandUncompressedNet.backScatter ω).eval (Λ ω)) ∧
      fin80WideBandUncompressedNet.sharedFilterEval σ (gridTranslate2D h a) =
        Matrix.of fun x y ↦
          fin80WideBandUncompressedNet.sharedFilterEval σ a (x - h.1) (y - h.2) := by
  intro Λ₈₀
  refine ⟨?_, ?_, fin80WideBandUncompressedNet.backScatter_cyclicShift k Λ ω,
    fin80WideBandUncompressedNet.sharedFilterEval_translate σ h a⟩
  · rw [WideBandUncompressedNet.paramCount_eq]
    simp [fin80WideBandUncompressedNet, sampleHidden, ConvLayer2D.paramCount_eq]
  · dsimp only [Λ₈₀, fin80WideBandUncompressedNet]
    rw [sampleBackScatter_eval_ones]; norm_num
end Witnesses
end Papers.arxiv_2212_06068
