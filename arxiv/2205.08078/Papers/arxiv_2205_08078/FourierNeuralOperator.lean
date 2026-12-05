module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Sahiner, Tolga Ergen, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Unraveling Attention via Convex Duality: Analysis
   and Interpretations of Vision Transformers", arXiv:2205.08078 (v1),
   https://arxiv.org/abs/2205.08078. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Analysis.Fourier.RectangularDFT
public import Papers.arxiv_2205_08078.GatedReluDuality

/-!
# Fourier Neural Operator (FNO) and Block-Diagonal FNO (B-FNO) Convex Duality

Spectral circular-convolution reductions and convex-duality theorems for Fourier Neural Operators
(FNO) and Block-Diagonal FNO (B-FNO) in *Unraveling Attention via Convex Duality: Analysis and
Interpretations of Vision Transformers* (`arXiv:2205.08078v1`, §4.2, Appendices A.7–A.12,
Appendices C.2.3–C.2.4).

## Main declarations

- `circShiftMat`, `dft2DMat`, `invDft2DMat`, `dft2D_conv2D`, `fnoSpectralForward`, `lem_fno`,
  `lem_fno_merged_surjective`, `bfnoSpectralForward`, `lem_bfno`, `bfnoParamEquiv`: 2D Kronecker DFT
  unitarity/convolution and exact FNO / B-FNO circular-shift representations.
- `theo_linear_fno`, `theo_linear_fno_four_way_duality`, `fnoLinear_exists_primal_of_convex`,
  `theo_relu_fno`, `theo_relu_fno_four_way_duality`, `fnoRelu_exists_optimal_primal`,
  `fnoRelu_primal_of_cone_factorization`, `fnoGated_multiplicity_eq_convex`: FNO convex duality.
- `theo_linear_bfno`, `bfnoLinear_exists_primal_of_convex`, `theo_relu_bfno`,
  `bfnoGated_convex_le_primal`, `bfnoGated_multiplicity_eq_convex`: B-FNO convex duality.

## Source correspondence

- `eq:fno_full_problem_def`, `lem:fno` (`eq:fno_simplified`), `theo:linear_fno`
  (`eq:fno_linear_convex`), `theo:relu_fno` (`eq:fno_relu_convex`), `eq:bfno_model`, `lem:bfno`
  (`eq:bfno_fn`), `theo:linear_bfno` (`eq:bfno_linear_convex`), `theo:relu_bfno`
  (`eq:bfno_relu_convex`) (`icml2022.tex:392–508`); Appendices A.7–A.12 (`icml2022.tex:946–1128`);
  Appendices C.2.3–C.2.4 (`eq:fno_gated_relu_convex`, `eq:bfno_gated_relu_convex`,
  `icml2022.tex:1361–1449`).

## Formalization Notes

Repairs the hyperplane-count bound, the ReLU FNO / B-FNO head-count thresholds (`n * s * c ≤ m` and
`n * s * c_blk ≤ m` per block), and Gated-ReLU gate multiplicity; see
`README.md#formalization-notes`.
-/

@[expose] public section
namespace Papers.arxiv_2205_08078
open scoped Matrix BigOperators Kronecker Pointwise NNReal ENNReal InnerProductSpace

/-! ### 1. 2D Kronecker DFT Matrix and Circular-Shift Convolution (`lem:fno` & `lem:bfno`) -/
section SpectralConvolution
/-- Spatial circular-shift matrix stacking all shifts of `X` along its first index. -/
def circShiftMat {S d : Type*} [Sub S] (X : Matrix S d ℝ) : Matrix S (S × d) ℝ :=
  Matrix.of fun p ua ↦ X (p - ua.1) ua.2
theorem circShiftMat_def {S d : Type*} [Sub S] (X : Matrix S d ℝ) :
    circShiftMat X = Matrix.of fun p ua ↦ X (p - ua.1) ua.2 := rfl
@[simp, grind =] theorem circShiftMat_apply {S d : Type*} [Sub S] (X : Matrix S d ℝ) (p : S)
    (ua : S × d) : circShiftMat X p ua = X (p - ua.1) ua.2 := rfl
/-- Reshaped spatial kernel matrix stacking `L_ker u` vertically across spatial shifts `u : S`. -/
def fnoReshapedKernel {S d₁ d₂ : Type*} (L_ker : S → Matrix d₁ d₂ ℝ) : Matrix (S × d₁) d₂ ℝ :=
  Matrix.of fun ua b ↦ L_ker ua.1 ua.2 b
theorem fnoReshapedKernel_def {S d₁ d₂ : Type*} (L_ker : S → Matrix d₁ d₂ ℝ) :
    fnoReshapedKernel L_ker = Matrix.of fun ua b ↦ L_ker ua.1 ua.2 b := rfl
@[simp, grind =] theorem fnoReshapedKernel_apply {S d₁ d₂ : Type*} (L_ker : S → Matrix d₁ d₂ ℝ)
    (ua : S × d₁) (b : d₂) : fnoReshapedKernel L_ker ua b = L_ker ua.1 ua.2 b := rfl
/-- Channel-block-diagonal matrix assembly over product index sets `B × α` and `B × β`. -/
def bfnoBlockDiag {B α β : Type*} [DecidableEq B] (M : B → Matrix α β ℝ) :
    Matrix (B × α) (B × β) ℝ := Matrix.of fun ba bβ ↦ if ba.1 = bβ.1 then M ba.1 ba.2 bβ.2 else 0
theorem bfnoBlockDiag_def {B α β : Type*} [DecidableEq B] (M : B → Matrix α β ℝ) :
    bfnoBlockDiag M = Matrix.of fun ba bβ ↦ if ba.1 = bβ.1 then M ba.1 ba.2 bβ.2 else 0 := rfl
@[simp, grind =] theorem bfnoBlockDiag_apply {B α β : Type*} [DecidableEq B] (M : B → Matrix α β ℝ)
    (ba : B × α) (bβ : B × β) :
    bfnoBlockDiag M ba bβ = if ba.1 = bβ.1 then M ba.1 ba.2 bβ.2 else 0 := rfl
/-- One-dimensional discrete Fourier transform matrix on `ZMod N`. -/
noncomputable def dft1DMat (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun q p ↦ ZMod.stdAddChar (-(p * q))
theorem dft1DMat_def (N : ℕ) [NeZero N] :
    dft1DMat N = Matrix.of fun q p ↦ ZMod.stdAddChar (-(p * q)) := rfl
@[simp, grind =] theorem dft1DMat_apply (N : ℕ) [NeZero N] (q p : ZMod N) :
    dft1DMat N q p = ZMod.stdAddChar (-(p * q)) := rfl
/-- Two-dimensional Kronecker discrete Fourier transform matrix `dft1DMat h ⊗ₖ dft1DMat w`. -/
noncomputable def dft2DMat (h w : ℕ) [NeZero h] [NeZero w] :
    Matrix (ZMod h × ZMod w) (ZMod h × ZMod w) ℂ := dft1DMat h ⊗ₖ dft1DMat w
theorem dft2DMat_def (h w : ℕ) [NeZero h] [NeZero w] :
    dft2DMat h w = dft1DMat h ⊗ₖ dft1DMat w := rfl
@[simp, grind =] theorem dft2DMat_apply (h w : ℕ) [NeZero h] [NeZero w] (q p : ZMod h × ZMod w) :
    dft2DMat h w q p = ZMod.stdAddChar (-(p.1 * q.1)) * ZMod.stdAddChar (-(p.2 * q.2)) := by
  rw [dft2DMat_def, Matrix.kronecker_apply, dft1DMat_apply, dft1DMat_apply]
/-- Inverse two-dimensional discrete Fourier transform matrix on `ZMod h × ZMod w`. -/
noncomputable def invDft2DMat (h w : ℕ) [NeZero h] [NeZero w] :
    Matrix (ZMod h × ZMod w) (ZMod h × ZMod w) ℂ := Matrix.of fun p q ↦
  ((h * w : ℕ) : ℂ)⁻¹ * (ZMod.stdAddChar (p.1 * q.1) * ZMod.stdAddChar (p.2 * q.2))
theorem invDft2DMat_def (h w : ℕ) [NeZero h] [NeZero w] : invDft2DMat h w = Matrix.of fun p q ↦
    ((h * w : ℕ) : ℂ)⁻¹ * (ZMod.stdAddChar (p.1 * q.1) * ZMod.stdAddChar (p.2 * q.2)) := rfl
@[simp, grind =] theorem invDft2DMat_apply (h w : ℕ) [NeZero h] [NeZero w]
    (p q : ZMod h × ZMod w) : invDft2DMat h w p q =
      ((h * w : ℕ) : ℂ)⁻¹ * (ZMod.stdAddChar (p.1 * q.1) * ZMod.stdAddChar (p.2 * q.2)) := rfl
/-- Matrix-vector multiplication by `dft2DMat h w` coincides with `ZMod.dft2D`. -/
theorem dft2DMat_mulVec_eq_dft2D (h w : ℕ) [NeZero h] [NeZero w] (f : ZMod h × ZMod w → ℂ) :
    dft2DMat h w *ᵥ f = ZMod.dft2D f := by
  ext q; rw [ZMod.dft2D_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [dft2DMat_apply, smul_eq_mul]
/-- Matrix-vector multiplication by `invDft2DMat h w` coincides with `ZMod.dft2D.symm`. -/
theorem invDft2DMat_mulVec_eq_dft2D_symm (h w : ℕ) [NeZero h] [NeZero w]
    (g : ZMod h × ZMod w → ℂ) : invDft2DMat h w *ᵥ g = ZMod.dft2D.symm g := by
  ext p; rw [ZMod.dft2D_symm_apply, smul_eq_mul, Finset.mul_sum, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [invDft2DMat_apply, smul_eq_mul, mul_assoc]
private lemma matrix_eq_one_of_mulVec_eq {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : ∀ f : α → ℂ, M *ᵥ f = f) : M = 1 := by
  ext p q; simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using
    congr_fun (hM (Pi.single q 1)) p
/-- Left-inverse identity `invDft2DMat h w * dft2DMat h w = 1`. -/
@[simp] theorem invDft2DMat_mul_dft2DMat (h w : ℕ) [NeZero h] [NeZero w] :
    invDft2DMat h w * dft2DMat h w = 1 := matrix_eq_one_of_mulVec_eq fun f ↦ by
  rw [← Matrix.mulVec_mulVec, dft2DMat_mulVec_eq_dft2D, invDft2DMat_mulVec_eq_dft2D_symm]; simp
/-- Right-inverse identity `dft2DMat h w * invDft2DMat h w = 1`. -/
@[simp] theorem dft2DMat_mul_invDft2DMat (h w : ℕ) [NeZero h] [NeZero w] :
    dft2DMat h w * invDft2DMat h w = 1 := matrix_eq_one_of_mulVec_eq fun g ↦ by
  rw [← Matrix.mulVec_mulVec, invDft2DMat_mulVec_eq_dft2D_symm, dft2DMat_mulVec_eq_dft2D]; simp
section Grid2D
variable {h w : ℕ} [NeZero h] [NeZero w]
/-- Two-dimensional circular convolution theorem on `ZMod h × ZMod w`. -/
theorem dft2D_conv2D (f g : ZMod h × ZMod w → ℂ) (q : ZMod h × ZMod w) :
    ZMod.dft2D (fun p ↦ ∑ u : ZMod h × ZMod w, f (p - u) * g u) q =
      ZMod.dft2D f q * ZMod.dft2D g q := by
  simp only [ZMod.dft2D_apply, smul_eq_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.addRight u), Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, Prod.fst_add, Prod.snd_add]
  rw [show -((v.1 + u.1) * q.1) = -(v.1 * q.1) + -(u.1 * q.1) by ring,
    show -((v.2 + u.2) * q.2) = -(v.2 * q.2) + -(u.2 * q.2) by ring,
    AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]; ring
/-- Frequency-space token weight matrices obtained via `ZMod.dft2D` along the spatial index. -/
noncomputable def fnoFreqWeights {d₁ d₂ : Type*} (L_ker : ZMod h × ZMod w → Matrix d₁ d₂ ℝ)
    (q : ZMod h × ZMod w) : Matrix d₁ d₂ ℂ :=
  Matrix.of fun a b ↦ ZMod.dft2D (fun u ↦ (L_ker u a b : ℂ)) q
theorem fnoFreqWeights_def {d₁ d₂ : Type*} (L_ker : ZMod h × ZMod w → Matrix d₁ d₂ ℝ)
    (q : ZMod h × ZMod w) :
    fnoFreqWeights L_ker q = Matrix.of fun a b ↦ ZMod.dft2D (fun u ↦ (L_ker u a b : ℂ)) q := rfl
@[simp, grind =] theorem fnoFreqWeights_apply {d₁ d₂ : Type*}
    (L_ker : ZMod h × ZMod w → Matrix d₁ d₂ ℝ) (q : ZMod h × ZMod w) (a : d₁) (b : d₂) :
    fnoFreqWeights L_ker q a b = ZMod.dft2D (fun u ↦ (L_ker u a b : ℂ)) q := rfl
/-- Complex pre-activation identity equating spectral token multiplication with circular shift. -/
theorem fno_spectral_preact_eq_circShift {d₁ d₂ : Type*} [Fintype d₁]
    (X_i : Matrix (ZMod h × ZMod w) d₁ ℝ) (L_ker : ZMod h × ZMod w → Matrix d₁ d₂ ℝ) :
    invDft2DMat h w * Matrix.of (fun q b ↦ ∑ a : d₁,
        (dft2DMat h w * X_i.map Complex.ofReal) q a * fnoFreqWeights L_ker q a b) =
      (circShiftMat X_i * fnoReshapedKernel L_ker).map Complex.ofReal := by
  ext p b
  have hfreq : (fun q ↦ ∑ a : d₁, (dft2DMat h w * X_i.map Complex.ofReal) q a *
        fnoFreqWeights L_ker q a b) =
      ZMod.dft2D (fun p' ↦ ∑ a : d₁, ∑ u, (X_i (p' - u) a : ℂ) * (L_ker u a b : ℂ)) := by
    rw [show (fun p' ↦ ∑ a : d₁, ∑ u, (X_i (p' - u) a : ℂ) * (L_ker u a b : ℂ)) =
      ∑ a : d₁, fun p' ↦ ∑ u, (X_i (p' - u) a : ℂ) * (L_ker u a b : ℂ) by ext; simp, map_sum]
    ext q; rw [Finset.sum_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show (dft2DMat h w * X_i.map Complex.ofReal) q a = ZMod.dft2D (fun p' ↦ (X_i p' a : ℂ)) q
      by simp [Matrix.mul_apply, ZMod.dft2D_apply], fnoFreqWeights_apply, ← dft2D_conv2D]
  change (invDft2DMat h w *ᵥ (fun q ↦ ∑ a : d₁,
    (dft2DMat h w * X_i.map Complex.ofReal) q a * fnoFreqWeights L_ker q a b)) p = _
  rw [hfreq, invDft2DMat_mulVec_eq_dft2D_symm, ZMod.dft2D.symm_apply_apply, Matrix.map_apply,
    Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [circShiftMat_apply, fnoReshapedKernel_apply]; push_cast; exact Finset.sum_comm
/-- Spectral-domain forward pass of a two-layer Fourier Neural Operator block. -/
noncomputable def fnoSpectralForward {d c : Type*} [Fintype d] {m : ℕ} (σ : ℝ → ℝ)
    (X_i : Matrix (ZMod h × ZMod w) d ℝ) (L_ker : ZMod h × ZMod w → Matrix d d ℝ)
    (W₁_orig : Matrix d (Fin m) ℝ) (W₂ : Matrix (Fin m) c ℝ) : Matrix (ZMod h × ZMod w) c ℝ :=
  (((invDft2DMat h w * Matrix.of fun q b ↦ ∑ a : d,
      (dft2DMat h w * X_i.map Complex.ofReal) q a * fnoFreqWeights L_ker q a b).map
    Complex.re) * W₁_orig).map σ * W₂
theorem fnoSpectralForward_def {d c : Type*} [Fintype d] {m : ℕ} (σ : ℝ → ℝ)
    (X_i : Matrix (ZMod h × ZMod w) d ℝ) (L_ker : ZMod h × ZMod w → Matrix d d ℝ)
    (W₁_orig : Matrix d (Fin m) ℝ) (W₂ : Matrix (Fin m) c ℝ) :
    fnoSpectralForward σ X_i L_ker W₁_orig W₂ =
      (((invDft2DMat h w * Matrix.of fun q b ↦ ∑ a : d,
          (dft2DMat h w * X_i.map Complex.ofReal) q a * fnoFreqWeights L_ker q a b).map
        Complex.re) * W₁_orig).map σ * W₂ := rfl
/-- Spatial circular-convolution simplification of the FNO forward pass via merged weights. -/
theorem lem_fno {d c : Type*} [Fintype d] {m : ℕ} (σ : ℝ → ℝ) (X_i : Matrix (ZMod h × ZMod w) d ℝ)
    (L_ker : ZMod h × ZMod w → Matrix d d ℝ) (W₁_orig : Matrix d (Fin m) ℝ)
    (W₂ : Matrix (Fin m) c ℝ) :
    let w₁_merged := fnoReshapedKernel L_ker * W₁_orig
    fnoSpectralForward σ X_i L_ker W₁_orig W₂ = ∑ j : Fin m, Matrix.vecMulVec
      (fun p ↦ σ ((circShiftMat X_i *ᵥ fun ua ↦ w₁_merged ua j) p)) (fun c₀ ↦ W₂ j c₀) := by
  intro w₁_merged; rw [fnoSpectralForward_def, fno_spectral_preact_eq_circShift]
  rw [show ((circShiftMat X_i * fnoReshapedKernel L_ker).map Complex.ofReal).map Complex.re =
    circShiftMat X_i * fnoReshapedKernel L_ker by ext; simp, Matrix.mul_assoc]; ext p c₀
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, w₁_merged]
/-- Spectral-domain forward pass of a Block-Diagonal Fourier Neural Operator (B-FNO). -/
noncomputable def bfnoSpectralForward {B d_blk c_blk : Type*} [Fintype B] [DecidableEq B]
    [Fintype d_blk] {m : ℕ} (σ : ℝ → ℝ) (X_i_blk : B → Matrix (ZMod h × ZMod w) d_blk ℝ)
    (L_blk : ZMod h × ZMod w → B → Matrix d_blk (Fin m) ℝ) (W₂_blk : B → Matrix (Fin m) c_blk ℝ) :
    Matrix (ZMod h × ZMod w) (B × c_blk) ℝ :=
  (((invDft2DMat h w * Matrix.of fun q bj ↦ ∑ ba : B × d_blk,
      (dft2DMat h w * (blockColConcat X_i_blk).map Complex.ofReal) q ba *
        fnoFreqWeights (fun u ↦ bfnoBlockDiag fun b ↦ L_blk u b) q ba bj).map
    Complex.re).map σ) * bfnoBlockDiag W₂_blk
theorem bfnoSpectralForward_def {B d_blk c_blk : Type*} [Fintype B] [DecidableEq B] [Fintype d_blk]
    {m : ℕ} (σ : ℝ → ℝ) (X_i_blk : B → Matrix (ZMod h × ZMod w) d_blk ℝ)
    (L_blk : ZMod h × ZMod w → B → Matrix d_blk (Fin m) ℝ) (W₂_blk : B → Matrix (Fin m) c_blk ℝ) :
    bfnoSpectralForward σ X_i_blk L_blk W₂_blk =
      (((invDft2DMat h w * Matrix.of fun q bj ↦ ∑ ba : B × d_blk,
          (dft2DMat h w * (blockColConcat X_i_blk).map Complex.ofReal) q ba *
            fnoFreqWeights (fun u ↦ bfnoBlockDiag fun b ↦ L_blk u b) q ba bj).map
        Complex.re).map σ) * bfnoBlockDiag W₂_blk := rfl
/-- Exact complex pre-activation identity for B-FNO. -/
theorem bfno_spectral_preact_eq_circShift {B d_blk : Type*} [Fintype B] [DecidableEq B]
    [Fintype d_blk] {m : ℕ} (X_i_blk : B → Matrix (ZMod h × ZMod w) d_blk ℝ)
    (L_blk : ZMod h × ZMod w → B → Matrix d_blk (Fin m) ℝ) :
    invDft2DMat h w * Matrix.of (fun q bj ↦ ∑ ba : B × d_blk,
        (dft2DMat h w * (blockColConcat X_i_blk).map Complex.ofReal) q ba *
          fnoFreqWeights (fun u ↦ bfnoBlockDiag fun b ↦ L_blk u b) q ba bj) =
      (Matrix.of fun p (bj : B × Fin m) ↦
        (circShiftMat (X_i_blk bj.1) *ᵥ fun ua ↦ L_blk ua.1 bj.1 ua.2 bj.2) p).map
          Complex.ofReal := by
  rw [fno_spectral_preact_eq_circShift]; ext p ⟨b, j⟩
  rw [Matrix.map_apply, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type (f := fun ua : (ZMod h × ZMod w) × (B × d_blk) ↦ _)]
  congr 1; rw [Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type (f := fun ua : (ZMod h × ZMod w) × d_blk ↦ _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]; simp [mul_ite]
/-- Unconditional group-wise circular-convolution simplification of the B-FNO forward pass. -/
theorem lem_bfno {B d_blk c_blk : Type*} [Fintype B] [DecidableEq B] [Fintype d_blk] {m : ℕ}
    (σ : ℝ → ℝ) (X_i_blk : B → Matrix (ZMod h × ZMod w) d_blk ℝ)
    (L_blk : ZMod h × ZMod w → B → Matrix d_blk (Fin m) ℝ) (W₂_blk : B → Matrix (Fin m) c_blk ℝ) :
    bfnoSpectralForward σ X_i_blk L_blk W₂_blk = blockColConcat fun b ↦ ∑ j : Fin m,
      Matrix.vecMulVec (fun p ↦ σ ((circShiftMat (X_i_blk b) *ᵥ fun ua ↦ L_blk ua.1 b ua.2 j) p))
        (fun c₀ ↦ W₂_blk b j c₀) := by
  rw [bfnoSpectralForward_def, bfno_spectral_preact_eq_circShift]; ext p ⟨b, c₀⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp [mul_ite, Matrix.sum_apply, Matrix.vecMulVec_apply]
end Grid2D
/-- Surjectivity of the merged FNO first-layer parameterization when `m ≤ Fintype.card d`. -/
theorem lem_fno_merged_surjective {S d : Type*} [Fintype d] {m : ℕ} (hm : m ≤ Fintype.card d) :
    {W : Matrix (S × d) (Fin m) ℝ | ∃ (L_ker : S → Matrix d d ℝ) (W₁_orig : Matrix d (Fin m) ℝ),
      fnoReshapedKernel L_ker * W₁_orig = W} = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun W ↦ ?_
  let emb : Fin m ↪ d := (Fin.castLEEmb hm).trans (Fintype.equivFin d).symm.toEmbedding
  refine ⟨fun u ↦ Matrix.of fun a b ↦ if h : ∃ j : Fin m, emb j = b then W (u, a) h.choose else 0,
    Matrix.of fun b j ↦ if b = emb j then 1 else 0, ?_⟩
  ext ua j; have hex : ∃ j' : Fin m, emb j' = emb j := ⟨j, rfl⟩
  simp only [Matrix.mul_apply, fnoReshapedKernel_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hex, ↓reduceDIte,
    emb.injective hex.choose_spec]
/-- Exact expressivity bijection between block-diagonal spatial/output weights and vector heads. -/
def bfnoParamEquiv (S B d_blk c_blk : Type*) (m : ℕ) :
    ((S → B → Matrix d_blk (Fin m) ℝ) × (B → Matrix (Fin m) c_blk ℝ)) ≃
      ((B → Fin m → S × d_blk → ℝ) × (B → Fin m → c_blk → ℝ)) where
  toFun P := (fun b j ua ↦ P.1 ua.1 b ua.2 j, fun b j c₀ ↦ P.2 b j c₀)
  invFun Q := (fun u b ↦ Matrix.of fun a j ↦ Q.1 b j (u, a),
    fun b ↦ Matrix.of fun j c₀ ↦ Q.2 b j c₀)
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
@[simp, grind =] theorem bfnoParamEquiv_apply {S B d_blk c_blk : Type*} {m : ℕ}
    (P : (S → B → Matrix d_blk (Fin m) ℝ) × (B → Matrix (Fin m) c_blk ℝ)) :
    bfnoParamEquiv S B d_blk c_blk m P =
      (fun b j ua ↦ P.1 ua.1 b ua.2 j, fun b j c₀ ↦ P.2 b j c₀) := rfl
@[simp, grind =] theorem bfnoParamEquiv_symm_apply {S B d_blk c_blk : Type*} {m : ℕ}
    (Q : (B → Fin m → S × d_blk → ℝ) × (B → Fin m → c_blk → ℝ)) :
    (bfnoParamEquiv S B d_blk c_blk m).symm Q = (fun u b ↦ Matrix.of fun a j ↦ Q.1 b j (u, a),
      fun b ↦ Matrix.of fun j c₀ ↦ Q.2 b j c₀) := rfl
end SpectralConvolution

/-! ### 2. Standard FNO Convex Duality (§4.2 `theo:linear_fno`, `theo:relu_fno`, App. C.2.3) -/
section FnoConvexDuality
private def vecColEquiv (α : Type*) : α ≃ α × Unit := (Equiv.prodPUnit α).symm
private def vecRowEquiv (α : Type*) : α ≃ Unit × α := (Equiv.punitProd α).symm
private def piColEquiv (κ α : Type*) : (κ → α → ℝ) ≃ (κ → Matrix α Unit ℝ) :=
  Equiv.piCongrRight fun _ ↦ (matFlattenEquiv (vecColEquiv α)).symm.toEquiv
private def piRowEquiv (κ α : Type*) : (κ → α → ℝ) ≃ (κ → Matrix Unit α ℝ) :=
  Equiv.piCongrRight fun _ ↦ (matFlattenEquiv (vecRowEquiv α)).symm.toEquiv
@[simp] private lemma piColEquiv_apply {κ α : Type*} (w : κ → α → ℝ) (k : κ) (a : α) (u : Unit) :
    piColEquiv κ α w k a u = w k a := rfl
@[simp] private lemma piRowEquiv_apply {κ α : Type*} (w : κ → α → ℝ) (k : κ) (u : Unit) (a : α) :
    piRowEquiv κ α w k u a = w k a := rfl
@[simp] private lemma frobNorm_piColEquiv {κ α : Type*} [Fintype α] (w : κ → α → ℝ) (k : κ) :
    frobNorm (piColEquiv κ α w k) = ‖WithLp.toLp 2 (w k)‖ :=
  (norm_toLp_matFlattenEquiv (vecColEquiv α) _).symm
@[simp] private lemma frobNorm_piRowEquiv {κ α : Type*} [Fintype α] (w : κ → α → ℝ) (k : κ) :
    frobNorm (piRowEquiv κ α w k) = ‖WithLp.toLp 2 (w k)‖ :=
  (norm_toLp_matFlattenEquiv (vecRowEquiv α) _).symm
@[simp] private lemma norm_colMat_toLp {α : Type*} [Fintype α] (M : Matrix α Unit ℝ) :
    ‖WithLp.toLp 2 (fun a ↦ M a ())‖ = frobNorm M := norm_toLp_matFlattenEquiv (vecColEquiv α) M
@[simp] private lemma norm_rowMat_toLp {α : Type*} [Fintype α] (M : Matrix Unit α ℝ) :
    ‖WithLp.toLp 2 (fun a ↦ M () a)‖ = frobNorm M := norm_toLp_matFlattenEquiv (vecRowEquiv α) M
private lemma iInf_equiv_congr {α β : Type*} (e : α ≃ β) {f : α → EReal} {g : β → EReal}
    (h : ∀ a, f a = g (e a)) : (⨅ a, f a) = ⨅ b, g b :=
  le_antisymm (le_iInf fun b ↦ iInf_le_of_le (e.symm b) (by rw [h, e.apply_symm_apply]))
    (le_iInf fun a ↦ iInf_le_of_le (e a) (h a).ge)
private lemma mul_vecMulVec {α β γ : Type*} [Fintype β] (A : Matrix α β ℝ) (u : β → ℝ)
    (v : γ → ℝ) : A * Matrix.vecMulVec u v = Matrix.vecMulVec (A *ᵥ u) v := by
  ext r' c'; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, mul_assoc]
/-- Vertically stacked circular-shift data matrix across all training samples `i : ι`. -/
def fnoStackedCirc {ι S d : Type*} [Sub S] (X : ι → Matrix S d ℝ) : Matrix (ι × S) (S × d) ℝ :=
  Matrix.of fun ip ua ↦ circShiftMat (X ip.1) ip.2 ua
theorem fnoStackedCirc_def {ι S d : Type*} [Sub S] (X : ι → Matrix S d ℝ) :
    fnoStackedCirc X = Matrix.of fun ip ua ↦ circShiftMat (X ip.1) ip.2 ua := rfl
@[simp, grind =] theorem fnoStackedCirc_apply {ι S d : Type*} [Sub S] (X : ι → Matrix S d ℝ)
    (ip : ι × S) (ua : S × d) : fnoStackedCirc X ip ua = circShiftMat (X ip.1) ip.2 ua := rfl
section Operators
variable {ι J S d c : Type*} [Fintype S] [Sub S] [Fintype d]
/-- Sample linear map `Z ↦ circShiftMat (X i) * Z` of a linear FNO. -/
def fnoLinearMap (X : ι → Matrix S d ℝ) (i : ι) : Matrix (S × d) c ℝ →ₗ[ℝ] Matrix S c ℝ where
  toFun Z := circShiftMat (X i) * Z
  map_add' := Matrix.mul_add _; map_smul' _ _ := by simp [Matrix.mul_smul]
@[simp, grind =] theorem fnoLinearMap_apply (X : ι → Matrix S d ℝ) (i : ι)
    (Z : Matrix (S × d) c ℝ) : fnoLinearMap X i Z = circShiftMat (X i) * Z := rfl
/-- Single-neuron circular-shift activation map `W₁ ↦ circShiftMat X_i * W₁` for linear FNO. -/
def fnoLinearAct (X_i : Matrix S d ℝ) (W₁ : Matrix (S × d) Unit ℝ) : Matrix S Unit ℝ :=
  circShiftMat X_i * W₁
theorem fnoLinearAct_def (X_i : Matrix S d ℝ) (W₁ : Matrix (S × d) Unit ℝ) :
    fnoLinearAct X_i W₁ = circShiftMat X_i * W₁ := rfl
/-- Sample-slice linear map `Z ↦ D_j^{(i)} circShiftMat(X i) Z` for ReLU FNO. -/
def fnoReluLinearMap [DecidableEq S] (X : ι → Matrix S d ℝ) (i : ι) (pat : ι × S → Bool) :
    Matrix (S × d) c ℝ →ₗ[ℝ] Matrix S c ℝ where
  toFun Z := diagMask (fun p ↦ pat (i, p)) * circShiftMat (X i) * Z
  map_add' := Matrix.mul_add _; map_smul' _ _ := by simp [Matrix.mul_smul]
@[simp, grind =] theorem fnoReluLinearMap_apply [DecidableEq S] (X : ι → Matrix S d ℝ) (i : ι)
    (pat : ι × S → Bool) (Z : Matrix (S × d) c ℝ) :
    fnoReluLinearMap X i pat Z = diagMask (fun p ↦ pat (i, p)) * circShiftMat (X i) * Z := rfl
/-- Single-neuron ReLU circular-shift activation map `W₁ ↦ reluMatrix (circShiftMat X_i * W₁)`. -/
def fnoReluAct (X_i : Matrix S d ℝ) (W₁ : Matrix (S × d) Unit ℝ) : Matrix S Unit ℝ :=
  reluMatrix (circShiftMat X_i * W₁)
theorem fnoReluAct_def (X_i : Matrix S d ℝ) (W₁ : Matrix (S × d) Unit ℝ) :
    fnoReluAct X_i W₁ = reluMatrix (circShiftMat X_i * W₁) := rfl
/-- Sample-slice gated linear map for Gated-ReLU FNO. -/
noncomputable def fnoGatedLinearMap [DecidableEq S] (X : ι → Matrix S d ℝ)
    (gates : J → S × d → ℝ) (j : J) (i : ι) : Matrix (S × d) c ℝ →ₗ[ℝ] Matrix S c ℝ where
  toFun Z := gatedMask (circShiftMat (X i)) (gates j) * circShiftMat (X i) * Z
  map_add' := Matrix.mul_add _; map_smul' _ _ := by simp [Matrix.mul_smul]
@[simp, grind =] theorem fnoGatedLinearMap_apply [DecidableEq S] (X : ι → Matrix S d ℝ)
    (gates : J → S × d → ℝ) (j : J) (i : ι) (Z : Matrix (S × d) c ℝ) :
    fnoGatedLinearMap X gates j i Z =
      gatedMask (circShiftMat (X i)) (gates j) * circShiftMat (X i) * Z := rfl
/-- Sample slice `(i, ·)` of the stacked gate mask on `fnoStackedCirc X` equals `gatedMask`. -/
theorem gatedMask_circShiftMat_eq_diagMask_fnoStackedCirc [DecidableEq S]
    (X : ι → Matrix S d ℝ) (h : S × d → ℝ) (i : ι) :
    gatedMask (circShiftMat (X i)) h =
      diagMask (fun p ↦ signPatternOf (fnoStackedCirc X) h (i, p)) := by
  rw [gatedMask_def]; apply congr_arg diagMask; ext p
  cases hp : signPatternOf (fnoStackedCirc X) h (i, p)
  · exact (signPatternOf_eq_false_iff _ _ _).mpr
      (by simpa [Matrix.mulVec, dotProduct] using (signPatternOf_eq_false_iff _ _ _).mp hp)
  · exact (signPatternOf_eq_true_iff _ _ _).mpr
      (by simpa [Matrix.mulVec, dotProduct] using (signPatternOf_eq_true_iff _ _ _).mp hp)
/-- Cover–Sauer–Shelah rank bound on the hyperplane sign patterns of `fnoStackedCirc X`. -/
theorem fno_card_hyperplanePatterns_le [Fintype ι] (X : ι → Matrix S d ℝ) :
    (hyperplanePatterns (fnoStackedCirc X)).card ≤
      ∑ k ∈ Finset.Iic (fnoStackedCirc X).rank, (Fintype.card ι * Fintype.card S).choose k := by
  simpa only [Fintype.card_prod] using card_hyperplanePatterns_le_sum_choose (fnoStackedCirc X)
private lemma fnoLinear_hΦ (X : ι → Matrix S d ℝ) (i : ι) (W₁ : Matrix (S × d) Unit ℝ)
    (W₂ : Matrix Unit c ℝ) :
    fnoLinearMap X i (Matrix.vecMulVec (matFlattenEquiv (vecColEquiv (S × d)) W₁)
      (matFlattenEquiv (vecRowEquiv c) W₂)) =
      Matrix.vecMulVec (circShiftMat (X i) *ᵥ fun ua ↦ W₁ ua ()) (fun c₀ ↦ W₂ () c₀) := by
  rw [fnoLinearMap_apply, mul_vecMulVec]; rfl
private lemma fnoRelu_hΨ [Fintype ι] [DecidableEq ι] [DecidableEq S] (X : ι → Matrix S d ℝ)
    (pat : ι × S → Bool) (W₁ : Matrix (S × d) Unit ℝ) (W₂ : Matrix Unit c ℝ)
    (hcone : ∀ idx, 0 ≤
      (constraintMatrix pat (fnoStackedCirc X) *ᵥ matFlattenEquiv (vecColEquiv (S × d)) W₁) idx)
    (i : ι) : fnoReluLinearMap X i pat (Matrix.vecMulVec (matFlattenEquiv (vecColEquiv (S × d)) W₁)
      (matFlattenEquiv (vecRowEquiv c) W₂)) = Matrix.vecMulVec
        (reluVec (circShiftMat (X i) *ᵥ fun ua ↦ W₁ ua ())) (fun c₀ ↦ W₂ () c₀) := by
  rw [fnoReluLinearMap_apply]; exact (vecMulVec_reluVec_mulVec_eq_of_cone_nonneg _ fun p ↦ by
    simpa [constraintMatrix_mulVec_apply, Matrix.mulVec, dotProduct] using hcone (i, p)).symm
private lemma fnoGated_hΦ [DecidableEq S] (X : ι → Matrix S d ℝ) (gates : J → S × d → ℝ) (j : J)
    (i : ι) (W₁ : Matrix (S × d) Unit ℝ) (W₂ : Matrix Unit c ℝ) :
    fnoGatedLinearMap X gates j i (Matrix.vecMulVec (matFlattenEquiv (vecColEquiv (S × d)) W₁)
      (matFlattenEquiv (vecRowEquiv c) W₂)) = Matrix.vecMulVec (gatedMask (circShiftMat (X i))
        (gates j) *ᵥ (circShiftMat (X i) *ᵥ fun ua ↦ W₁ ua ())) (fun c₀ ↦ W₂ () c₀) := by
  rw [fnoGatedLinearMap_apply, Matrix.mul_assoc, mul_vecMulVec, mul_vecMulVec]; rfl
end Operators
/-- Primal weight-decay objective of an FNO with head index `J` and per-head activation `act`. -/
noncomputable def fnoPrimalObj {ι J S d c : Type*} [Fintype ι] [Fintype J] [Fintype S] [Fintype d]
    [Fintype c] (act : ι → J → (S × d → ℝ) → S → ℝ) (Y : ι → Matrix S c ℝ)
    (L : Matrix S c ℝ → Matrix S c ℝ → ℝ) (β : ℝ) (w₁ : J → S × d → ℝ) (w₂ : J → c → ℝ) : ℝ :=
  ∑ i : ι, L (∑ j : J, Matrix.vecMulVec (act i j (w₁ j)) (w₂ j)) (Y i) +
    (β / 2) * ∑ j : J, (‖WithLp.toLp 2 (w₁ j)‖ ^ 2 + ‖WithLp.toLp 2 (w₂ j)‖ ^ 2)
theorem fnoPrimalObj_def {ι J S d c : Type*} [Fintype ι] [Fintype J] [Fintype S] [Fintype d]
    [Fintype c] (act : ι → J → (S × d → ℝ) → S → ℝ) (Y : ι → Matrix S c ℝ)
    (L : Matrix S c ℝ → Matrix S c ℝ → ℝ) (β : ℝ) (w₁ : J → S × d → ℝ) (w₂ : J → c → ℝ) :
    fnoPrimalObj act Y L β w₁ w₂ =
      ∑ i : ι, L (∑ j : J, Matrix.vecMulVec (act i j (w₁ j)) (w₂ j)) (Y i) +
        (β / 2) * ∑ j : J, (‖WithLp.toLp 2 (w₁ j)‖ ^ 2 + ‖WithLp.toLp 2 (w₂ j)‖ ^ 2) := rfl
private lemma fnoPrimal_iInf_eq_linearArch {ι S d c : Type*} [Fintype ι] [Fintype S] [Fintype d]
    [Fintype c] (act : ι → (S × d → ℝ) → S → ℝ) (Y : ι → Matrix S c ℝ)
    (L : Matrix S c ℝ → Matrix S c ℝ → ℝ) (β : ℝ) (m : ℕ) :
    (⨅ P : (Fin m → S × d → ℝ) × (Fin m → c → ℝ),
      (fnoPrimalObj (fun i _ ↦ act i) Y L β P.1 P.2 : EReal)) =
      linearArchPrimalVal (fun i (W₁ : Matrix (S × d) Unit ℝ) (W₂ : Matrix Unit c ℝ) ↦
        Matrix.vecMulVec (act i fun ua ↦ W₁ ua ()) (fun c₀ ↦ W₂ () c₀)) Y L β m := by
  rw [linearArchPrimalVal_def]
  exact iInf_equiv_congr ((piColEquiv (Fin m) (S × d)).prodCongr (piRowEquiv (Fin m) c)) fun P ↦
    EReal.coe_eq_coe_iff.mpr (by rw [fnoPrimalObj_def, linearArchPrimalObj_def]; simp)
private lemma fnoPrimal_iInf_eq_gatedArch {ι J S d c : Type*} [Fintype ι] [Fintype J] [Fintype S]
    [Fintype d] [Fintype c] (act : ι → J → (S × d → ℝ) → S → ℝ) (Y : ι → Matrix S c ℝ)
    (L : Matrix S c ℝ → Matrix S c ℝ → ℝ) (β : ℝ) :
    (⨅ P : (J → S × d → ℝ) × (J → c → ℝ), (fnoPrimalObj act Y L β P.1 P.2 : EReal)) =
      gatedArchPrimalVal (fun j i (W₁ : Matrix (S × d) Unit ℝ) (W₂ : Matrix Unit c ℝ) ↦
        Matrix.vecMulVec (act i j fun ua ↦ W₁ ua ()) (fun c₀ ↦ W₂ () c₀)) Y L β := by
  rw [gatedArchPrimalVal_def]
  exact iInf_equiv_congr ((piColEquiv J (S × d)).prodCongr (piRowEquiv J c)) fun P ↦
    EReal.coe_eq_coe_iff.mpr (by rw [fnoPrimalObj_def, gatedArchPrimalObj_def]; simp)
section FnoModels
variable {ι S d c : Type*} [Fintype ι] [Fintype S] [Sub S] [Fintype d] [Fintype c] [DecidableEq c]
  (X : ι → Matrix S d ℝ) (Y : ι → Matrix S c ℝ) (L : Matrix S c ℝ → Matrix S c ℝ → ℝ)
/-- Exact primal–convex equivalence for linear-activation FNO. -/
theorem theo_linear_fno {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : min (Fintype.card S * Fintype.card d) (Fintype.card c) ≤ m) :
    (⨅ P : (Fin m → S × d → ℝ) × (Fin m → c → ℝ),
      (fnoPrimalObj (fun i _ w ↦ circShiftMat (X i) *ᵥ w) Y L β P.1 P.2 : EReal)) =
      ⨅ Z : Matrix (S × d) c ℝ,
        ((∑ i : ι, L (circShiftMat (X i) * Z) (Y i) + β * Z.nuclearNorm : ℝ) : EReal) := by
  rw [fnoPrimal_iInf_eq_linearArch, linearArchPrimalVal_eq_convexVal (vecColEquiv (S × d))
    (vecRowEquiv c) (fnoLinear_hΦ X) Y L hβ (by rwa [Fintype.card_prod]), linearArchConvexVal_def]
  exact iInf_congr fun Z ↦ by rw [linearArchConvexObj_def]; simp [fnoLinearMap_apply]
/-- Four-way strong duality for linear-activation FNO. -/
theorem theo_linear_fno_four_way_duality (hL : ∀ i, ConvexOn ℝ Set.univ (fun R ↦ L R (Y i)))
    {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : min (Fintype.card S * Fintype.card d) (Fintype.card c) ≤ m) :
    primalWeightDecayVal fnoLinearAct X Y L β m = primalRescaledVal fnoLinearAct X Y L β m ∧
      primalRescaledVal fnoLinearAct X Y L β m = linearArchConvexVal (fnoLinearMap X) Y L β ∧
      linearArchConvexVal (fnoLinearMap X) Y L β = fenchelDualVal fnoLinearAct X Y L β := by
  refine lem_duality_linear (vecColEquiv (S × d)) (vecRowEquiv c)
    (fun _ _ _ _ ↦ by rw [fnoLinearAct_def, fnoLinearAct_def, Matrix.mul_smul]) X
    (fun i W₁ W₂ ↦ ?_) Y L hL hβ (by rwa [Fintype.card_prod])
  rw [fnoLinear_hΦ, fnoLinearAct_def]; ext p c₀
  simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
/-- Compact-SVD primal weight recovery for linear-activation FNO from any `Z` with `Z.rank ≤ m`. -/
theorem fnoLinear_exists_primal_of_convex (β : ℝ) (Z : Matrix (S × d) c ℝ) {m : ℕ}
    (hm : Z.rank ≤ m) :
    ∃ (w₁ : Fin m → S × d → ℝ) (w₂ : Fin m → c → ℝ),
      (∑ j : Fin m, Matrix.vecMulVec (w₁ j) (w₂ j)) = Z ∧
      (∀ i : ι, ∑ j : Fin m, Matrix.vecMulVec (circShiftMat (X i) *ᵥ w₁ j) (w₂ j) =
        circShiftMat (X i) * Z) ∧
      fnoPrimalObj (fun i _ w ↦ circShiftMat (X i) *ᵥ w) Y L β w₁ w₂ =
        ∑ i : ι, L (circShiftMat (X i) * Z) (Y i) + β * Z.nuclearNorm := by
  obtain ⟨W₁, W₂, hptc, hpred, hreg⟩ := exists_primal_of_convexLinear_of_rank_le
    (vecColEquiv (S × d)) (vecRowEquiv c) (fnoLinear_hΦ X) Z hm
  refine ⟨fun j ua ↦ W₁ j ua (), fun j c₀ ↦ W₂ j () c₀,
    by rwa [primalToConvexLinear_def] at hptc, fun i ↦ by simpa using hpred i, ?_⟩
  rw [fnoPrimalObj_def]; simp_rw [show ∀ i : ι,
      (∑ j : Fin m, Matrix.vecMulVec (circShiftMat (X i) *ᵥ fun ua ↦ W₁ j ua ())
        (fun c₀ ↦ W₂ j () c₀)) = circShiftMat (X i) * Z from fun i ↦ by simpa using hpred i,
    norm_colMat_toLp, norm_rowMat_toLp]; linear_combination β * hreg
/-- Exact primal–convex equivalence for ReLU-activation FNO. -/
theorem theo_relu_fno [DecidableEq ι] [DecidableEq S] {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : Fintype.card ι * Fintype.card S * Fintype.card c ≤ m) :
    (⨅ P : (Fin m → S × d → ℝ) × (Fin m → c → ℝ),
      (fnoPrimalObj (fun i _ w ↦ reluVec (circShiftMat (X i) *ᵥ w)) Y L β P.1 P.2 : EReal)) =
      reluArchConvexVal (fnoReluLinearMap X) (fnoStackedCirc X) Y L β := by
  rw [fnoPrimal_iInf_eq_linearArch]
  exact reluArchPrimalVal_eq_convexVal (vecColEquiv (S × d)) (vecRowEquiv c) (fnoStackedCirc X)
    (fnoRelu_hΨ X) Y L hβ hm
/-- Four-way strong duality for ReLU-activation FNO. -/
theorem theo_relu_fno_four_way_duality [DecidableEq ι] [DecidableEq S]
    (hL : ∀ i, ConvexOn ℝ Set.univ (fun R ↦ L R (Y i))) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : Fintype.card ι * Fintype.card S * Fintype.card c ≤ m) :
    primalWeightDecayVal fnoReluAct X Y L β m = primalRescaledVal fnoReluAct X Y L β m ∧
      primalRescaledVal fnoReluAct X Y L β m =
        reluArchConvexVal (fnoReluLinearMap X) (fnoStackedCirc X) Y L β ∧
      reluArchConvexVal (fnoReluLinearMap X) (fnoStackedCirc X) Y L β =
        fenchelDualVal fnoReluAct X Y L β := by
  refine lem_duality_relu (vecColEquiv (S × d)) (vecRowEquiv c) (fnoStackedCirc X)
    (fun _ _ _ hα ↦ by
      rw [fnoReluAct_def, fnoReluAct_def, Matrix.mul_smul, reluMatrix_smul_of_nonneg hα.le])
    X (fun pat W₁ W₂ hcone i ↦ ?_) Y L hL hβ hm
  rw [fnoRelu_hΨ X pat W₁ W₂ hcone i, fnoReluAct_def]; ext p c₀
  simp [Matrix.vecMulVec_apply, reluVec_apply, Matrix.mul_apply, reluMatrix_apply, Matrix.mulVec,
    dotProduct]
/-- Global optimal primal weight recovery from any optimal convex solution `Z_opt` of ReLU FNO. -/
theorem fnoRelu_exists_optimal_primal [DecidableEq ι] [DecidableEq S] {β : ℝ} (hβ : 0 ≤ β)
    {Z_opt : hyperplanePatterns (fnoStackedCirc X) → Matrix (S × d) c ℝ}
    (hZ_cone : Z_opt ∈ reluArchCone (q := c) (fnoStackedCirc X))
    (hZ_min : ∀ Z ∈ reluArchCone (q := c) (fnoStackedCirc X),
      reluArchConvexObj (fnoReluLinearMap X) (fnoStackedCirc X) Y L β Z_opt ≤
        reluArchConvexObj (fnoReluLinearMap X) (fnoStackedCirc X) Y L β Z)
    {m : ℕ} (hm : Fintype.card ι * Fintype.card S * Fintype.card c ≤ m) :
    ∃ (w₁ : Fin m → S × d → ℝ) (w₂ : Fin m → c → ℝ),
      (∀ i : ι, ∑ k : Fin m, Matrix.vecMulVec (reluVec (circShiftMat (X i) *ᵥ w₁ k)) (w₂ k) =
        ∑ j : hyperplanePatterns (fnoStackedCirc X), fnoReluLinearMap X i j.1 (Z_opt j)) ∧
      fnoPrimalObj (fun i _ w ↦ reluVec (circShiftMat (X i) *ᵥ w)) Y L β w₁ w₂ =
        reluArchConvexObj (fnoReluLinearMap X) (fnoStackedCirc X) Y L β Z_opt ∧
      (∀ (w₁' : Fin m → S × d → ℝ) (w₂' : Fin m → c → ℝ),
        fnoPrimalObj (fun i _ w ↦ reluVec (circShiftMat (X i) *ᵥ w)) Y L β w₁ w₂ ≤
          fnoPrimalObj (fun i _ w ↦ reluVec (circShiftMat (X i) *ᵥ w)) Y L β w₁' w₂') := by
  obtain ⟨W₁, W₂, hpred, hval, hopt⟩ := exists_optimal_primal_of_optimal_reluConvex
    (vecColEquiv (S × d)) (vecRowEquiv c) (fnoStackedCirc X) (fnoRelu_hΨ X) Y L hβ hZ_cone hZ_min hm
  have hW : fnoPrimalObj (fun i _ w ↦ reluVec (circShiftMat (X i) *ᵥ w)) Y L β
      (fun k ua ↦ W₁ k ua ()) (fun k c₀ ↦ W₂ k () c₀) = linearArchPrimalObj
        (fun i A B ↦ Matrix.vecMulVec (reluVec (circShiftMat (X i) *ᵥ fun ua ↦ A ua ()))
          (fun c₀ ↦ B () c₀)) Y L β W₁ W₂ := by rw [fnoPrimalObj_def, linearArchPrimalObj_def]; simp
  refine ⟨fun k ua ↦ W₁ k ua (), fun k c₀ ↦ W₂ k () c₀, hpred, hW.trans hval, fun w₁' w₂' ↦
    hW.le.trans ((hopt (piColEquiv _ _ w₁') (piRowEquiv _ _ w₂')).trans_eq ?_)⟩
  rw [fnoPrimalObj_def, linearArchPrimalObj_def]; simp
/-- Explicit cone-factorization weight reconstruction for ReLU-activation FNO. -/
theorem fnoRelu_primal_of_cone_factorization [DecidableEq ι] [DecidableEq S] (β : ℝ)
    (Z : hyperplanePatterns (fnoStackedCirc X) → Matrix (S × d) c ℝ)
    (r : hyperplanePatterns (fnoStackedCirc X) → ℕ) (σ : ∀ j, Fin (r j) → ℝ)
    (u : ∀ j, Fin (r j) → S × d → ℝ) (v : ∀ j, Fin (r j) → c → ℝ) (hσ : ∀ j x, 0 ≤ σ j x)
    (hKu : ∀ j x idx, 0 ≤ (constraintMatrix j.1 (fnoStackedCirc X) *ᵥ u j x) idx)
    (hu : ∀ j x, ‖WithLp.toLp 2 (u j x)‖ = 1) (hv : ∀ j x, ‖WithLp.toLp 2 (v j x)‖ = 1)
    (hZ_eq : ∀ j, Z j = ∑ x : Fin (r j), σ j x • Matrix.vecMulVec (u j x) (v j x))
    (hnorm_eq : ∀ j, constrainedNuclearNorm (constraintMatrix j.1 (fnoStackedCirc X)) (Z j) =
      ∑ x : Fin (r j), σ j x)
    {m : ℕ} (e : (Σ j : hyperplanePatterns (fnoStackedCirc X), Fin (r j)) ↪ Fin m) :
    ∃ (w₁ : Fin m → S × d → ℝ) (w₂ : Fin m → c → ℝ),
      (∀ j x, w₁ (e ⟨j, x⟩) = Real.sqrt (σ j x) • u j x) ∧
      (∀ j x, w₂ (e ⟨j, x⟩) = Real.sqrt (σ j x) • v j x) ∧
      fnoPrimalObj (fun i _ w ↦ reluVec (circShiftMat (X i) *ᵥ w)) Y L β w₁ w₂ =
        reluArchConvexObj (fnoReluLinearMap X) (fnoStackedCirc X) Y L β Z := by
  obtain ⟨W₁, W₂, hW₁, hW₂, hval⟩ := primal_of_cone_factorization (vecColEquiv (S × d))
    (vecRowEquiv c) (fnoStackedCirc X) (fnoRelu_hΨ X) Y L β Z r σ u v hσ hKu hu hv hZ_eq hnorm_eq e
  refine ⟨fun k ua ↦ W₁ k ua (), fun k c₀ ↦ W₂ k () c₀,
    fun j x ↦ by ext ua; simp [hW₁ j x, vecColEquiv],
    fun j x ↦ by ext c₀; simp [hW₂ j x, vecRowEquiv], ?_⟩
  rw [← hval, fnoPrimalObj_def, linearArchPrimalObj_def]; simp
/-- Unconditional convex lower bound for Gated-ReLU FNO across arbitrary fixed gates `J`. -/
theorem fnoGated_convex_le_primal {J : Type*} [Fintype J] [DecidableEq S] {β : ℝ} (hβ : 0 ≤ β)
    (gates : J → S × d → ℝ) : gatedArchConvexVal (fnoGatedLinearMap X gates) Y L β ≤
      ⨅ P : (J → S × d → ℝ) × (J → c → ℝ), (fnoPrimalObj (fun i j w ↦
        gatedMask (circShiftMat (X i)) (gates j) *ᵥ (circShiftMat (X i) *ᵥ w)) Y L β P.1 P.2 :
          EReal) := by
  rw [fnoPrimal_iInf_eq_gatedArch]
  exact gatedArchConvexVal_le_primalVal (vecColEquiv (S × d)) (vecRowEquiv c)
    (fnoGated_hΦ X gates) Y L hβ
/-- Exact Fenchel dual equivalence for the Gated-ReLU FNO nuclear-norm convex program. -/
theorem fnoGated_convex_eq_dual {J : Type*} [Fintype J] [DecidableEq S]
    (hL : ∀ i, ConvexOn ℝ Set.univ (fun R ↦ L R (Y i))) {β : ℝ} (hβ : 0 ≤ β)
    (gates : J → S × d → ℝ) : gatedArchConvexVal (fnoGatedLinearMap X gates) Y L β =
      gatedArchDualVal (fnoGatedLinearMap X gates) Y L β :=
  gatedArchConvexVal_eq_dualVal (fnoGatedLinearMap X gates) Y L hL hβ
/-- Unit-multiplicity primal–convex equivalence for Gated-ReLU FNO when `min(|S|·|d|, |c|) ≤ 1`. -/
theorem fnoGated_primal_eq_convex_of_card_le_one {J : Type*} [Fintype J] [DecidableEq S] {β : ℝ}
    (hβ : 0 ≤ β) (hcard : min (Fintype.card S * Fintype.card d) (Fintype.card c) ≤ 1)
    (gates : J → S × d → ℝ) : (⨅ P : (J → S × d → ℝ) × (J → c → ℝ), (fnoPrimalObj (fun i j w ↦
      gatedMask (circShiftMat (X i)) (gates j) *ᵥ (circShiftMat (X i) *ᵥ w)) Y L β P.1 P.2 :
        EReal)) = gatedArchConvexVal (fnoGatedLinearMap X gates) Y L β := by
  rw [fnoPrimal_iInf_eq_gatedArch]
  exact gatedArchPrimalVal_eq_convexVal_of_card_le_one (vecColEquiv (S × d)) (vecRowEquiv c)
    (fnoGated_hΦ X gates) Y L hβ (by rwa [Fintype.card_prod])
/-- Multiplicity strong duality for Gated-ReLU FNO when `min(|S|·|d|, |c|) ≤ r`. -/
theorem fnoGated_multiplicity_eq_convex {G : Type*} [Fintype G] [DecidableEq S] {β : ℝ}
    (hβ : 0 ≤ β) {r : ℕ} (hr : min (Fintype.card S * Fintype.card d) (Fintype.card c) ≤ r)
    (gates : G → S × d → ℝ) :
    (⨅ P : (G → Fin r → S × d → ℝ) × (G → Fin r → c → ℝ),
      ((∑ i : ι, L (∑ g : G, ∑ k : Fin r, Matrix.vecMulVec
          (gatedMask (circShiftMat (X i)) (gates g) *ᵥ (circShiftMat (X i) *ᵥ P.1 g k))
          (P.2 g k)) (Y i) + (β / 2) * ∑ g : G, ∑ k : Fin r,
          (‖WithLp.toLp 2 (P.1 g k)‖ ^ 2 + ‖WithLp.toLp 2 (P.2 g k)‖ ^ 2) : ℝ) : EReal)) =
      gatedArchConvexVal (fnoGatedLinearMap X gates) Y L β := by
  have heq := gatedMultiPrimalVal_eq_convexVal (vecColEquiv (S × d)) (vecRowEquiv c)
    (fnoGated_hΦ X gates) Y L hβ (r := r) (by rwa [Fintype.card_prod])
  rw [gatedMultiPrimalVal_def] at heq
  exact (iInf_equiv_congr ((Equiv.piCongrRight fun _ ↦ piColEquiv (Fin r) (S × d)).prodCongr
    (Equiv.piCongrRight fun _ ↦ piRowEquiv (Fin r) c)) fun P ↦
    EReal.coe_eq_coe_iff.mpr (by rw [gatedMultiPrimalObj_def]; simp)).trans heq
end FnoModels
end FnoConvexDuality

/-! ### 3. Block-Diagonal FNO Convex Duality (§4.2.1 `theo:linear_bfno`, `theo:relu_bfno`, C.2.4) -/
section BfnoConvexDuality
/-- Per-block Cover–Sauer–Shelah rank bound on the hyperplane sign patterns of B-FNO. -/
theorem bfno_card_hyperplanePatterns_le {ι B S d_blk : Type*} [Fintype ι] [Fintype S] [Sub S]
    [Fintype d_blk] (X_blk : ι → B → Matrix S d_blk ℝ) (b : B) :
    (hyperplanePatterns (fnoStackedCirc fun i ↦ X_blk i b)).card ≤
      ∑ k ∈ Finset.Iic (fnoStackedCirc fun i ↦ X_blk i b).rank,
        (Fintype.card ι * Fintype.card S).choose k :=
  fno_card_hyperplanePatterns_le fun i ↦ X_blk i b
/-- Primal weight-decay objective of a `B`-block FNO with per-block head index `J`. -/
noncomputable def bfnoPrimalObj {ι B J S d_blk c_blk : Type*} [Fintype ι] [Fintype B] [Fintype J]
    [Fintype S] [Fintype d_blk] [Fintype c_blk] (act : B → ι → J → (S × d_blk → ℝ) → S → ℝ)
    (Y : ι → Matrix S (B × c_blk) ℝ) (L : Matrix S (B × c_blk) ℝ → Matrix S (B × c_blk) ℝ → ℝ)
    (β : ℝ) (w₁ : B → J → S × d_blk → ℝ) (w₂ : B → J → c_blk → ℝ) : ℝ :=
  ∑ i : ι, L (blockColConcat fun b ↦ ∑ j : J, Matrix.vecMulVec (act b i j (w₁ b j)) (w₂ b j))
      (Y i) +
    (β / 2) * ∑ b : B, ∑ j : J, (‖WithLp.toLp 2 (w₁ b j)‖ ^ 2 + ‖WithLp.toLp 2 (w₂ b j)‖ ^ 2)
theorem bfnoPrimalObj_def {ι B J S d_blk c_blk : Type*} [Fintype ι] [Fintype B] [Fintype J]
    [Fintype S] [Fintype d_blk] [Fintype c_blk] (act : B → ι → J → (S × d_blk → ℝ) → S → ℝ)
    (Y : ι → Matrix S (B × c_blk) ℝ) (L : Matrix S (B × c_blk) ℝ → Matrix S (B × c_blk) ℝ → ℝ)
    (β : ℝ) (w₁ : B → J → S × d_blk → ℝ) (w₂ : B → J → c_blk → ℝ) : bfnoPrimalObj act Y L β w₁ w₂ =
      ∑ i : ι, L (blockColConcat fun b ↦ ∑ j : J, Matrix.vecMulVec (act b i j (w₁ b j)) (w₂ b j))
        (Y i) + (β / 2) * ∑ b : B, ∑ j : J,
          (‖WithLp.toLp 2 (w₁ b j)‖ ^ 2 + ‖WithLp.toLp 2 (w₂ b j)‖ ^ 2) := rfl
section BfnoModels
variable {ι B S d_blk c_blk : Type*} [Fintype ι] [Fintype B] [Fintype S] [Sub S]
  [Fintype d_blk] [Fintype c_blk] [DecidableEq c_blk] (X_blk : ι → B → Matrix S d_blk ℝ)
  (Y : ι → Matrix S (B × c_blk) ℝ) (L : Matrix S (B × c_blk) ℝ → Matrix S (B × c_blk) ℝ → ℝ)
/-- Per-block compact-SVD primal weight recovery for linear-activation B-FNO. -/
theorem bfnoLinear_exists_primal_of_convex (β : ℝ) (Z : B → Matrix (S × d_blk) c_blk ℝ) {m : ℕ}
    (hm : ∀ b : B, (Z b).rank ≤ m) :
    ∃ (w₁ : B → Fin m → S × d_blk → ℝ) (w₂ : B → Fin m → c_blk → ℝ),
      (∀ b : B, (∑ j : Fin m, Matrix.vecMulVec (w₁ b j) (w₂ b j)) = Z b) ∧
      (∀ i : ι, blockColConcat (fun b ↦ ∑ j : Fin m,
          Matrix.vecMulVec (circShiftMat (X_blk i b) *ᵥ w₁ b j) (w₂ b j)) =
        blockColConcat fun b ↦ circShiftMat (X_blk i b) * Z b) ∧
      bfnoPrimalObj (fun b i _ w ↦ circShiftMat (X_blk i b) *ᵥ w) Y L β w₁ w₂ =
        ∑ i : ι, L (blockColConcat fun b ↦ circShiftMat (X_blk i b) * Z b) (Y i) +
          β * ∑ b : B, (Z b).nuclearNorm := by
  choose W₁ W₂ hptc hpred hreg using fun b ↦ exists_primal_of_convexLinear_of_rank_le
    (vecColEquiv (S × d_blk)) (vecRowEquiv c_blk) (fnoLinear_hΦ fun i ↦ X_blk i b) (Z b) (hm b)
  let w₁ : B → Fin m → S × d_blk → ℝ := fun b j ua ↦ W₁ b j ua ()
  let w₂ : B → Fin m → c_blk → ℝ := fun b j c₀ ↦ W₂ b j () c₀
  have hconcat (i : ι) : blockColConcat (fun b ↦ ∑ j : Fin m,
        Matrix.vecMulVec (circShiftMat (X_blk i b) *ᵥ w₁ b j) (w₂ b j)) =
      blockColConcat fun b ↦ circShiftMat (X_blk i b) * Z b :=
    congr_arg blockColConcat (funext fun b ↦ by simpa [w₁, w₂] using hpred b i)
  refine ⟨w₁, w₂, fun b ↦ by rw [← hptc b, primalToConvexLinear_def]; rfl, hconcat, ?_⟩
  rw [bfnoPrimalObj_def]; simp_rw [hconcat]
  have hsum : (1 / 2 : ℝ) * ∑ b : B, ∑ j : Fin m,
      (‖WithLp.toLp 2 (w₁ b j)‖ ^ 2 + ‖WithLp.toLp 2 (w₂ b j)‖ ^ 2) =
      ∑ b : B, (Z b).nuclearNorm := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    simpa only [w₁, w₂, norm_colMat_toLp, norm_rowMat_toLp] using hreg b
  linear_combination β * hsum
/-- Exact primal–convex equivalence for linear-activation B-FNO. -/
theorem theo_linear_bfno {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : min (Fintype.card S * Fintype.card d_blk) (Fintype.card c_blk) ≤ m) :
    (⨅ P : (B → Fin m → S × d_blk → ℝ) × (B → Fin m → c_blk → ℝ),
      (bfnoPrimalObj (fun b i _ w ↦ circShiftMat (X_blk i b) *ᵥ w) Y L β P.1 P.2 : EReal)) =
      ⨅ Z : B → Matrix (S × d_blk) c_blk ℝ,
        ((∑ i : ι, L (blockColConcat fun b ↦ circShiftMat (X_blk i b) * Z b) (Y i) +
          β * ∑ b : B, (Z b).nuclearNorm : ℝ) : EReal) := by
  refine le_antisymm (le_iInf fun Z ↦ ?_) (le_iInf fun P ↦ ?_)
  · obtain ⟨w₁, w₂, _, _, hobj⟩ := bfnoLinear_exists_primal_of_convex (m := m) X_blk Y L β Z
      fun b ↦ (matrix_rank_le_min_card (Z b)).trans (by rwa [Fintype.card_prod])
    exact iInf_le_of_le (w₁, w₂) (EReal.coe_le_coe_iff.mpr hobj.le)
  · let W₁ := fun b ↦ piColEquiv (Fin m) (S × d_blk) (P.1 b)
    let W₂ := fun b ↦ piRowEquiv (Fin m) c_blk (P.2 b)
    let Z := fun b ↦
      primalToConvexLinear (vecColEquiv (S × d_blk)) (vecRowEquiv c_blk) (W₁ b) (W₂ b)
    refine iInf_le_of_le Z (EReal.coe_le_coe_iff.mpr ?_); rw [bfnoPrimalObj_def]
    have hspec (b : B) := primalToConvexLinear_spec (vecColEquiv (S × d_blk)) (vecRowEquiv c_blk)
      (fnoLinear_hΦ fun i ↦ X_blk i b) (W₁ b) (W₂ b)
    have hconcat (i : ι) : blockColConcat (fun b ↦ circShiftMat (X_blk i b) * Z b) =
        blockColConcat fun b ↦ ∑ j : Fin m,
          Matrix.vecMulVec (circShiftMat (X_blk i b) *ᵥ P.1 b j) (P.2 b j) :=
      congr_arg blockColConcat (funext fun b ↦ by simpa [Z, W₁, W₂] using (hspec b).1 i)
    have hreg : ∑ b : B, (Z b).nuclearNorm ≤ (1 / 2 : ℝ) * ∑ b : B, ∑ j : Fin m,
        (‖WithLp.toLp 2 (P.1 b j)‖ ^ 2 + ‖WithLp.toLp 2 (P.2 b j)‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ ↦ ((hspec b).2).trans_eq (by simp [W₁, W₂])
    simp_rw [hconcat]; nlinarith
/-- Exact primal–convex equivalence for ReLU-activation B-FNO. -/
theorem theo_relu_bfno [DecidableEq ι] [DecidableEq S] {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : Fintype.card ι * Fintype.card S * Fintype.card c_blk ≤ m) :
    (⨅ P : (B → Fin m → S × d_blk → ℝ) × (B → Fin m → c_blk → ℝ),
      (bfnoPrimalObj (fun b i _ w ↦ reluVec (circShiftMat (X_blk i b) *ᵥ w)) Y L β P.1 P.2 :
        EReal)) = blockReluConvexVal (fun b ↦ fnoReluLinearMap fun i ↦ X_blk i b)
          (fun b ↦ fnoStackedCirc fun i ↦ X_blk i b) Y L β := by
  have heq := blockReluPrimalVal_eq_convexVal (vecColEquiv (S × d_blk)) (vecRowEquiv c_blk)
    (fun b ↦ fnoStackedCirc fun i ↦ X_blk i b) (fun b ↦ fnoRelu_hΨ fun i ↦ X_blk i b) Y L hβ hm
  rw [blockReluPrimalVal_def] at heq
  exact (iInf_equiv_congr ((Equiv.piCongrRight fun _ ↦ piColEquiv (Fin m) (S × d_blk)).prodCongr
    (Equiv.piCongrRight fun _ ↦ piRowEquiv (Fin m) c_blk)) fun P ↦
    EReal.coe_eq_coe_iff.mpr (by rw [bfnoPrimalObj_def, blockReluPrimalObj_def]; simp)).trans heq
/-- Unconditional convex lower bound for Gated-ReLU B-FNO across all `m`-gate families. -/
theorem bfnoGated_convex_le_primal [DecidableEq S] {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (gates : B → Fin m → S × d_blk → ℝ) :
    blockGatedConvexVal (fun b ↦ fnoGatedLinearMap (fun i ↦ X_blk i b) (gates b)) Y L β ≤
      ⨅ P : (B → Fin m → S × d_blk → ℝ) × (B → Fin m → c_blk → ℝ), (bfnoPrimalObj (fun b i j w ↦
        gatedMask (circShiftMat (X_blk i b)) (gates b j) *ᵥ (circShiftMat (X_blk i b) *ᵥ w))
          Y L β P.1 P.2 : EReal) :=
  (blockGatedConvexVal_le_primalVal (vecColEquiv (S × d_blk)) (vecRowEquiv c_blk)
    (fun b ↦ fnoGated_hΦ (fun i ↦ X_blk i b) (gates b)) Y L hβ).trans (le_of_eq (iInf_equiv_congr
      ((Equiv.piCongrRight fun _ ↦ piColEquiv (Fin m) (S × d_blk)).prodCongr
        (Equiv.piCongrRight fun _ ↦ piRowEquiv (Fin m) c_blk)) fun P ↦
      EReal.coe_eq_coe_iff.mpr (by rw [bfnoPrimalObj_def]; simp)).symm)
/-- Multiplicity strong duality for Gated-ReLU B-FNO when `min(|S|·|d_blk|, |c_blk|) ≤ r`. -/
theorem bfnoGated_multiplicity_eq_convex {G : Type*} [Fintype G] [DecidableEq S] {β : ℝ}
    (hβ : 0 ≤ β) {r : ℕ} (hr : min (Fintype.card S * Fintype.card d_blk) (Fintype.card c_blk) ≤ r)
    (gates : B → G → S × d_blk → ℝ) :
    (⨅ P : (B → G → Fin r → S × d_blk → ℝ) × (B → G → Fin r → c_blk → ℝ),
      ((∑ i : ι, L (blockColConcat fun b ↦ ∑ g : G, ∑ k : Fin r, Matrix.vecMulVec
          (gatedMask (circShiftMat (X_blk i b)) (gates b g) *ᵥ
            (circShiftMat (X_blk i b) *ᵥ P.1 b g k)) (P.2 b g k)) (Y i) + (β / 2) * ∑ b : B,
              ∑ g : G, ∑ k : Fin r, (‖WithLp.toLp 2 (P.1 b g k)‖ ^ 2 +
                ‖WithLp.toLp 2 (P.2 b g k)‖ ^ 2) : ℝ) : EReal)) =
      blockGatedConvexVal (fun b ↦ fnoGatedLinearMap (fun i ↦ X_blk i b) (gates b)) Y L β := by
  have heq := blockGatedMultiPrimalVal_eq_convexVal (vecColEquiv (S × d_blk)) (vecRowEquiv c_blk)
    (fun b ↦ fnoGated_hΦ (fun i ↦ X_blk i b) (gates b)) Y L hβ (r := r) (by rwa [Fintype.card_prod])
  rw [blockGatedMultiPrimalVal_def] at heq
  exact (iInf_equiv_congr ((Equiv.piCongrRight fun _ ↦ Equiv.piCongrRight fun _ ↦
      piColEquiv (Fin r) (S × d_blk)).prodCongr
    (Equiv.piCongrRight fun _ ↦ Equiv.piCongrRight fun _ ↦ piRowEquiv (Fin r) c_blk))
    fun P ↦ EReal.coe_eq_coe_iff.mpr (by rw [blockGatedMultiPrimalObj_def]; simp)).trans heq
end BfnoModels
end BfnoConvexDuality
end Papers.arxiv_2205_08078
