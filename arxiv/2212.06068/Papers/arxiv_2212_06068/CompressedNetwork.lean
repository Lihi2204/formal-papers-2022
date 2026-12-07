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

public import Papers.arxiv_2212_06068.ButterflyCompression
public import Papers.arxiv_2212_06068.UncompressedNetwork

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Tactic.Linarith

/-!
# End-to-End Compressed Wide-Band Networks, Table 1 Complexity, and Rotational Validation

End-to-end single-frequency (`CompressedInverseNet`) and multi-frequency (`WideBandCompressedNet`)
compressed equivariant neural networks (Algorithms 1, 2, 4 & Figure 4), Table 1 parameter and
inference FLOP `Asymptotics.IsBigO` bounds and sub-linear input-dimension `IsLittleO` scaling
(Abstract & Section 3.2), empirical MSE / guarded relative RMSE rotational invariance under discrete
$90^\circ$ rotations (Sections 4.1 & 4.4), and `Fin 64` (Figure 3) / `Fin 80` (Section 3.2, 4.5,
Table 4) benchmarks from Borong Zhang, Leonardo Zepeda-Núñez, and Qin Li (`arXiv:2212.06068v3`,
`revision_clean.tex`).

## Main declarations (`namespace Papers.arxiv_2212_06068`)

* End-to-end architectures: `CompressedInverseNet`, `WideBandCompressedNet` (`channelConcatEval`,
  `sharedFilterEval`, `eval`, `paramCount_eq`, `flops_def`, `backScatter_cyclicShift`,
  `sharedFilterEval_translate`, `singleFreqEquiv`, `eval_singleFreq`).
* Table 1 & Abstract complexity: `compressedBackScatter_paramCount_isBigO`,
  `compressedBackScatter_flops_isBigO`, `compressedModel_paramCount_isBigO`,
  `compressedModel_flops_isBigO`, `compressedModel_paramCount_isLittleO_inputDim`.
* Sections 4.1 & 4.4 training/test metrics & $90^\circ$ rotation invariance: `gridNormSq`,
  `gridNorm`, `empiricalMSELoss`, `relativeRMSE`, `rotateGrid90`, `rotateGrid90_iter_four`,
  `empiricalMSELoss_rotate90_iter`, `relativeRMSE_rotate90_iter`.
* Concrete witnesses: `figThreeButterflyNet`, `figThreeButterflyNet_properties`,
  `fin80CompressedNet`, `fin80WideBandCompressedNet`, `fin80WideBandCompressedNet_properties`.

## Source correspondence (`revision_clean.tex`)

* Abstract (line 136), Algorithms 1, 2 & 4, Figure 4, Section 3.2 & `\label{tab:complexity}`
  (lines 544–603, 764–826): `CompressedInverseNet`–`compressedModel_paramCount_isLittleO_inputDim`.
* Sections 4.1 & 4.4, `\label{fig:rotation}` (lines 843–860,
  1030–1059): `gridNormSq`–`relativeRMSE_rotate90_iter`.
* `\label{fig:BF}` (line 523), Section 3.2 (line 784), Section 4.5 (line 1065),
  `\label{tab:comparison_NNs}` (line 1120):
  `figThreeButterflyNet`–`fin80WideBandCompressedNet_properties`.

## Formalization Notes

* Algorithms 1, 2, and 4 (lines 548, 587, 768) annotate final/polar outputs with $n_\eta \times
  n_\rho$; `CompressedInverseNet.eval` and `WideBandCompressedNet.eval` output Cartesian fields in
  `Matrix (Fin n_eta) (Fin n_eta) ℝ` per Section 2.2 (line 327) and Figure 4.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2212_06068

/-! ### 1. End-to-End Single-Frequency & Wide-Band Compressed Networks (Algorithms 1, 2, 4) -/

section CompressedPipeline

/-- Single-frequency compressed equivariant inverse network combining `CompressedBackScatterNet`
(Algorithm 4), `PolarToCartesianInterp`, and a 2D periodic CNN filter (Algorithm 1). -/
@[ext] structure CompressedInverseNet (k s r nSR n_eta k_h k_w c_hidden : ℕ) where
  /-- Butterfly + `SwitchResNet` compressed back-scattering stage. -/
  backScatter : CompressedBackScatterNet k s r nSR
  /-- Polar-to-Cartesian interpolation stencil on $(2^{2k} s) \times (2^{2k} s) \to n_\eta^2$. -/
  interp : PolarToCartesianInterp (2 ^ (2 * k) * s) (2 ^ (2 * k) * s) n_eta
  /-- Lifting 2D CNN layer `1 → c_hidden`. -/
  liftFilter : ConvLayer2D 1 c_hidden k_h k_w
  /-- Hidden 2D CNN stack `c_hidden → c_hidden`. -/
  hiddenFilter : ConvNet2D k_h k_w c_hidden c_hidden
  /-- Projection 2D CNN layer `c_hidden → 1`. -/
  projFilter : ConvLayer2D c_hidden 1 k_h k_w

namespace CompressedInverseNet
variable {k s r nSR n_eta k_h k_w c_hidden : ℕ}
  (net : CompressedInverseNet k s r nSR n_eta k_h k_w c_hidden)

/-- Filtering 2D CNN sub-network on the interpolated Cartesian field. -/
noncomputable def filterEval [NeZero n_eta] (σ_f : ℝ → ℝ)
    (cart : Matrix (Fin n_eta) (Fin n_eta) ℝ) : Matrix (Fin n_eta) (Fin n_eta) ℝ :=
  (net.projFilter.eval id (net.hiddenFilter.eval σ_f (net.liftFilter.eval σ_f (fun _ ↦ cart)))) 0

theorem filterEval_def [NeZero n_eta] (σ_f : ℝ → ℝ)
    (cart : Matrix (Fin n_eta) (Fin n_eta) ℝ) : net.filterEval σ_f cart =
      (net.projFilter.eval id
        (net.hiddenFilter.eval σ_f (net.liftFilter.eval σ_f (fun _ ↦ cart)))) 0 := by rfl

/-- Full single-frequency compressed forward pass (Algorithms 1 & 4). -/
noncomputable def eval [NeZero n_eta] (σ_c : ℂ → ℂ) (σ_f : ℝ → ℝ)
    (Λ : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) :
    Matrix (Fin n_eta) (Fin n_eta) ℝ :=
  net.filterEval σ_f (net.interp.eval ((net.backScatter.eval σ_c Λ).map Complex.re))

theorem eval_def [NeZero n_eta] (σ_c : ℂ → ℂ) (σ_f : ℝ → ℝ)
    (Λ : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) :
    net.eval σ_c σ_f Λ =
      net.filterEval σ_f (net.interp.eval ((net.backScatter.eval σ_c Λ).map Complex.re)) := by rfl

/-- Rotational equivariance of the compressed back-scattering stage. -/
theorem backScatter_cyclicShift (σ_c : ℂ → ℂ) (m : Fin (2 ^ (2 * k) * s))
    (Λ : Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) :
    net.backScatter.eval σ_c (cyclicShiftMat (-m) Λ) =
      cyclicShiftRows (-m) (net.backScatter.eval σ_c Λ) :=
  net.backScatter.eval_cyclicShift σ_c m Λ

/-- Translational equivariance of the 2D CNN filtering stage. -/
theorem filterEval_translate [NeZero n_eta] (σ_f : ℝ → ℝ) (h : Fin n_eta × Fin n_eta)
    (cart : Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    net.filterEval σ_f (Matrix.of fun a b ↦ cart (a - h.1) (b - h.2)) =
      Matrix.of fun a b ↦ net.filterEval σ_f cart (a - h.1) (b - h.2) := by
  have h1 : (fun _ : Fin 1 ↦ Matrix.of fun a b ↦ cart (a - h.1) (b - h.2)) =
      gridTranslate2D h (fun _ : Fin 1 ↦ cart) := by ext c a b; simp [gridTranslate2D_apply]
  simp only [filterEval, h1, ConvLayer2D.eval_translate, ConvNet2D.eval_translate]
  ext a b; simp [gridTranslate2D_apply]

/-- Total number of real scalar trainable parameters in `CompressedInverseNet`. -/
def paramCount : ℕ :=
  CompressedBackScatterNet.paramCount k s r nSR +
    ConvLayer2D.paramCount 1 c_hidden k_h k_w + net.hiddenFilter.paramCount +
    ConvLayer2D.paramCount c_hidden 1 k_h k_w

/-- Exact parameter count formula for `CompressedInverseNet`. -/
theorem paramCount_eq : net.paramCount =
    (4 * s * r * 2 ^ (2 * k) + (8 * k + 2 + 2 * nSR) * r ^ 2 * 2 ^ (2 * k)) +
      (c_hidden * k_h * k_w + c_hidden) + net.hiddenFilter.paramCount +
      (c_hidden * k_h * k_w + 1) := by
  simp only [paramCount, CompressedBackScatterNet.paramCount_eq, ConvLayer2D.paramCount_eq]; ring
end CompressedInverseNet

/-- Multi-frequency wide-band compressed equivariant network (Algorithms 2 & 4, Figure 4). -/
@[ext] structure WideBandCompressedNet (n_freq k s r nSR n_eta k_h k_w c_hidden : ℕ) where
  /-- Per-frequency compressed butterfly + `SwitchResNet` back-scattering operators. -/
  backScatter : Fin n_freq → CompressedBackScatterNet k s r nSR
  /-- Polar-to-Cartesian stencil shared across frequencies. -/
  interp : PolarToCartesianInterp (2 ^ (2 * k) * s) (2 ^ (2 * k) * s) n_eta
  /-- Lifting 2D CNN layer `n_freq → c_hidden`. -/
  liftFilter : ConvLayer2D n_freq c_hidden k_h k_w
  /-- Shared hidden 2D CNN stack `c_hidden → c_hidden`. -/
  hiddenFilter : ConvNet2D k_h k_w c_hidden c_hidden
  /-- Projection 2D CNN layer `c_hidden → 1`. -/
  projFilter : ConvLayer2D c_hidden 1 k_h k_w

namespace WideBandCompressedNet
section Methods
variable {n_freq k s r nSR n_eta k_h k_w c_hidden : ℕ}
  (net : WideBandCompressedNet n_freq k s r nSR n_eta k_h k_w c_hidden)

/-- Per-frequency compressed back-projection and Cartesian interpolation concatenated along the
frequency channel dimension (Algorithm 2, lines 589–596). -/
noncomputable def channelConcatEval (σ_c : ℂ → ℂ)
    (Λ : Fin n_freq → Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) :
    Fin n_freq → Matrix (Fin n_eta) (Fin n_eta) ℝ :=
  fun ω ↦ net.interp.eval (((net.backScatter ω).eval σ_c (Λ ω)).map Complex.re)

theorem channelConcatEval_def (σ_c : ℂ → ℂ)
    (Λ : Fin n_freq → Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) :
    net.channelConcatEval σ_c Λ =
      fun ω ↦ net.interp.eval (((net.backScatter ω).eval σ_c (Λ ω)).map Complex.re) := by rfl

@[simp, grind =] theorem channelConcatEval_apply (σ_c : ℂ → ℂ)
    (Λ : Fin n_freq → Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) (ω : Fin n_freq) :
    net.channelConcatEval σ_c Λ ω =
      net.interp.eval (((net.backScatter ω).eval σ_c (Λ ω)).map Complex.re) := by rfl

/-- Shared multi-frequency 2D CNN filter producing $\eta \in \mathbb{R}^{n_\eta \times n_\eta}$. -/
noncomputable def sharedFilterEval [NeZero n_eta] (σ_f : ℝ → ℝ)
    (a : Fin n_freq → Matrix (Fin n_eta) (Fin n_eta) ℝ) : Matrix (Fin n_eta) (Fin n_eta) ℝ :=
  (net.projFilter.eval id (net.hiddenFilter.eval σ_f (net.liftFilter.eval σ_f a))) 0

theorem sharedFilterEval_def [NeZero n_eta] (σ_f : ℝ → ℝ)
    (a : Fin n_freq → Matrix (Fin n_eta) (Fin n_eta) ℝ) : net.sharedFilterEval σ_f a =
      (net.projFilter.eval id (net.hiddenFilter.eval σ_f (net.liftFilter.eval σ_f a))) 0 := by rfl

/-- Full wide-band multi-frequency compressed forward pass $\Phi_\Theta(\{\Lambda^\omega\})$. -/
noncomputable def eval [NeZero n_eta] (σ_c : ℂ → ℂ) (σ_f : ℝ → ℝ)
    (Λ : Fin n_freq → Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) :
    Matrix (Fin n_eta) (Fin n_eta) ℝ :=
  net.sharedFilterEval σ_f (net.channelConcatEval σ_c Λ)

theorem eval_def [NeZero n_eta] (σ_c : ℂ → ℂ) (σ_f : ℝ → ℝ)
    (Λ : Fin n_freq → Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) :
    net.eval σ_c σ_f Λ = net.sharedFilterEval σ_f (net.channelConcatEval σ_c Λ) := by rfl

/-- Total number of real scalar trainable parameters in `WideBandCompressedNet`. -/
def paramCount : ℕ :=
  n_freq * CompressedBackScatterNet.paramCount k s r nSR +
    ConvLayer2D.paramCount n_freq c_hidden k_h k_w + net.hiddenFilter.paramCount +
    ConvLayer2D.paramCount c_hidden 1 k_h k_w

/-- Exact multi-frequency parameter count formula for `WideBandCompressedNet`. -/
theorem paramCount_eq : net.paramCount =
    n_freq * (4 * s * r * 2 ^ (2 * k) + (8 * k + 2 + 2 * nSR) * r ^ 2 * 2 ^ (2 * k)) +
      (c_hidden * n_freq * k_h * k_w + c_hidden) + net.hiddenFilter.paramCount +
      (c_hidden * k_h * k_w + 1) := by
  simp only [paramCount, CompressedBackScatterNet.paramCount_eq, ConvLayer2D.paramCount_eq]; ring

/-- Total real scalar FLOPs across all `n_freq` compressed back-scattering stages and the shared
2D CNN filter. -/
def flops : ℕ :=
  n_freq * compressedBackScatterFlops k s r nSR +
    ConvLayer2D.flops n_freq c_hidden k_h k_w n_eta + net.hiddenFilter.flops n_eta +
    ConvLayer2D.flops c_hidden 1 k_h k_w n_eta

theorem flops_def : net.flops = n_freq * compressedBackScatterFlops k s r nSR +
    ConvLayer2D.flops n_freq c_hidden k_h k_w n_eta + net.hiddenFilter.flops n_eta +
      ConvLayer2D.flops c_hidden 1 k_h k_w n_eta := by rfl

/-- Per-frequency rotational equivariance across all frequency channels `ω`. -/
theorem backScatter_cyclicShift (σ_c : ℂ → ℂ) (m : Fin (2 ^ (2 * k) * s))
    (Λ : Fin n_freq → Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) (ω : Fin n_freq) :
    (net.backScatter ω).eval σ_c (cyclicShiftMat (-m) (Λ ω)) =
      cyclicShiftRows (-m) ((net.backScatter ω).eval σ_c (Λ ω)) :=
  (net.backScatter ω).eval_cyclicShift σ_c m (Λ ω)

/-- Exact 2D translational equivariance of `sharedFilterEval` across all frequency channels. -/
theorem sharedFilterEval_translate [NeZero n_eta] (σ_f : ℝ → ℝ) (h : Fin n_eta × Fin n_eta)
    (a : Fin n_freq → Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    net.sharedFilterEval σ_f (gridTranslate2D h a) =
      Matrix.of fun x y ↦ net.sharedFilterEval σ_f a (x - h.1) (y - h.2) := by
  simp only [sharedFilterEval, ConvLayer2D.eval_translate, ConvNet2D.eval_translate]
  ext x y; simp [gridTranslate2D_apply]
end Methods

/-- Canonical equivalence between `WideBandCompressedNet 1` and `CompressedInverseNet`. -/
def singleFreqEquiv (k s r nSR n_eta k_h k_w c_hidden : ℕ) :
    WideBandCompressedNet 1 k s r nSR n_eta k_h k_w c_hidden ≃
      CompressedInverseNet k s r nSR n_eta k_h k_w c_hidden where
  toFun wnet := { backScatter := wnet.backScatter 0, interp := wnet.interp
                  liftFilter := wnet.liftFilter, hiddenFilter := wnet.hiddenFilter
                  projFilter := wnet.projFilter }
  invFun net := { backScatter := fun _ ↦ net.backScatter, interp := net.interp
                  liftFilter := net.liftFilter, hiddenFilter := net.hiddenFilter
                  projFilter := net.projFilter }
  left_inv wnet := by
    cases wnet; simp only [mk.injEq, and_true]; funext ω; rw [Subsingleton.elim ω 0]
  right_inv net := by cases net; rfl

/-- Single-frequency specialization (`n_freq = 1`): forward pass and parameter count agree
identically with `CompressedInverseNet`. -/
theorem eval_singleFreq {k s r nSR n_eta k_h k_w c_hidden : ℕ} [NeZero n_eta]
    (wnet : WideBandCompressedNet 1 k s r nSR n_eta k_h k_w c_hidden) (σ_c : ℂ → ℂ) (σ_f : ℝ → ℝ)
    (Λ : Fin 1 → Matrix (Fin (2 ^ (2 * k) * s)) (Fin (2 ^ (2 * k) * s)) ℂ) :
    wnet.eval σ_c σ_f Λ =
        (singleFreqEquiv k s r nSR n_eta k_h k_w c_hidden wnet).eval σ_c σ_f (Λ 0) ∧
      wnet.paramCount =
        (singleFreqEquiv k s r nSR n_eta k_h k_w c_hidden wnet).paramCount := by
  refine ⟨?_, by simp [paramCount, CompressedInverseNet.paramCount, singleFreqEquiv]⟩
  have hch : wnet.channelConcatEval σ_c Λ =
      fun _ : Fin 1 ↦ wnet.interp.eval (((wnet.backScatter 0).eval σ_c (Λ 0)).map Complex.re) := by
    funext ω; rw [Subsingleton.elim ω 0]; rfl
  rw [eval_def, hch]; rfl
end WideBandCompressedNet

end CompressedPipeline

/-! ### 2. Table 1 Compressed Complexity & Sub-Linear Scaling -/

section CompressedComplexity

private lemma dyadicFreqCount_butterfly_bound {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (dyadicFreqCount (2 ^ (2 * k) * s) : ℝ) ≤
        (2 / Real.log 2) * Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ) ∧
      1 ≤ (2 / Real.log 2) * Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set m : ℕ := 2 ^ (2 * k) * s
  have hm2 : 2 ≤ m := by
    have h4 : 4 ≤ 2 ^ (2 * k) :=
      calc 4 = 2 ^ (2 * 1) := by norm_num
        _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 2 ≤ 4 * 1 := by decide
      _ ≤ 2 ^ (2 * k) * s := Nat.mul_le_mul h4 hs
  have hm_eq : ((s * 2 ^ (2 * k) : ℕ) : ℝ) = (m : ℝ) := by dsimp [m]; push_cast; ring
  have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hnatlog : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
    rw [← Real.log_pow 2 (Nat.log 2 m)]; exact Real.log_le_log (by positivity) hpow
  have hle2 : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
  rw [hm_eq]; refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hlog2, dyadicFreqCount_def]; push_cast; linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith

private lemma dyadicFreqCount_butterfly_isBigO {s : ℕ} (hs : 1 ≤ s) :
    (fun k ↦ (dyadicFreqCount (2 ^ (2 * k) * s) : ℝ)) =O[Filter.atTop]
      fun k ↦ Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Asymptotics.IsBigO.of_bound (2 / Real.log 2)
    (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  obtain ⟨hdyad, h1⟩ := dyadicFreqCount_butterfly_bound hs hk
  have hα : 0 < 2 / Real.log 2 := div_pos zero_lt_two hlog2
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by nlinarith)]
  exact hdyad

private lemma singleFreq_compressed_params_isBigO {s r nSR : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) :
    (fun k ↦ (CompressedBackScatterNet.paramCount k s r nSR : ℝ)) =O[Filter.atTop]
      fun k ↦ (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) *
        Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ) := by
  refine (Asymptotics.IsBigO.of_bound ((4 + 2 * nSR : ℕ) : ℝ)
    (Filter.Eventually.of_forall fun k ↦ ?_)).trans (Matrix.butterflyParamCount_isBigO hs hr)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    CompressedBackScatterNet.paramCount_eq, Matrix.butterflyParamCount_def]
  push_cast; nlinarith [show (0 : ℝ) ≤ (s : ℝ) * r * 2 ^ (2 * k) by positivity,
    show (0 : ℝ) ≤ (k : ℝ) * r ^ 2 * 2 ^ (2 * k) by positivity,
    show (0 : ℝ) ≤ (r : ℝ) ^ 2 * 2 ^ (2 * k) by positivity]

/-- **Multi-frequency compressed back-scattering parameter complexity** (`Section 3.2`, line 803):
$O(r^2 N_k (\log N_k)^2)$ across $\lfloor \log_2 N_k \rfloor + 1$ dyadic frequencies. -/
theorem compressedBackScatter_paramCount_isBigO {s r nSR : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) :
    (fun k ↦ ((dyadicFreqCount (2 ^ (2 * k) * s) *
        CompressedBackScatterNet.paramCount k s r nSR : ℕ) : ℝ)) =O[Filter.atTop]
      fun k ↦ (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) *
        (Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ)) ^ 2 :=
  ((dyadicFreqCount_butterfly_isBigO hs).mul
    (singleFreq_compressed_params_isBigO hs hr)).congr (fun _ ↦ by push_cast; rfl) (fun _ ↦ by ring)

/-- **Multi-frequency compressed back-scattering FLOP complexity** (`Section 3.2`, line 803):
$O(r^2 N_k^3 (\log N_k)^2)$ across $\lfloor \log_2 N_k \rfloor + 1$ dyadic frequencies. -/
theorem compressedBackScatter_flops_isBigO {s r nSR : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) :
    (fun k ↦ ((dyadicFreqCount (2 ^ (2 * k) * s) *
        compressedBackScatterFlops k s r nSR : ℕ) : ℝ)) =O[Filter.atTop]
      fun k ↦ (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) ^ 3 *
        (Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ)) ^ 2 := by
  have h8 : (fun k ↦ ((8 * Matrix.butterflyMatMatFlops k s r : ℕ) : ℝ)) =O[Filter.atTop]
      fun k ↦ (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) ^ 2 *
        Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (Matrix.butterflyMatMatFlops_isBigO hs hr).const_mul_left (8 : ℝ)
  have hres : (fun k ↦ ((8 * nSR * (2 ^ (2 * k) * r) * (r ^ 2 * 2 ^ (2 * k)) : ℕ) : ℝ))
      =O[Filter.atTop] fun k ↦ (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) ^ 2 *
        Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ) := by
    refine (Asymptotics.IsBigO.of_bound ((8 * nSR * r : ℕ) : ℝ)
      (Filter.Eventually.of_forall fun k ↦ ?_)).trans (Matrix.butterflyMatMatFlops_isBigO hs hr)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
      Matrix.butterflyMatMatFlops_def, Matrix.butterflyMatVecFlops_def]
    norm_cast
    calc 8 * nSR * (2 ^ (2 * k) * r) * (r ^ 2 * 2 ^ (2 * k))
        ≤ 8 * nSR * (2 ^ (2 * k) * (r * s)) * (2 * r ^ 2 * 2 ^ (2 * k)) := by
          gcongr
          · exact Nat.le_mul_of_pos_right r hs
          · omega
      _ = (8 * nSR * r) * (2 ^ (2 * k) * s * (2 * r ^ 2 * 2 ^ (2 * k))) := by ring
      _ ≤ (8 * nSR * r) * (2 ^ (2 * k) * s *
            (4 * s * r * 2 ^ (2 * k) + (8 * k + 2) * r ^ 2 * 2 ^ (2 * k))) := by
          gcongr
          calc 2 * r ^ 2 * 2 ^ (2 * k)
              ≤ (8 * k + 2) * r ^ 2 * 2 ^ (2 * k) := by gcongr; omega
            _ ≤ 4 * s * r * 2 ^ (2 * k) + (8 * k + 2) * r ^ 2 * 2 ^ (2 * k) :=
                Nat.le_add_left _ _
  have hN : (fun k ↦ ((2 ^ (2 * k) * s : ℕ) : ℝ)) =O[Filter.atTop]
      fun k ↦ ((s * 2 ^ (2 * k) : ℕ) : ℝ) :=
    (Asymptotics.isBigO_refl _ Filter.atTop).congr (fun _ ↦ by push_cast; ring) (fun _ ↦ rfl)
  exact (((dyadicFreqCount_butterfly_isBigO hs).mul hN).mul (h8.add hres)).congr
    (fun k ↦ by rw [compressedBackScatterFlops_def]; push_cast; ring) (fun _ ↦ by ring)

private lemma cnn_butterfly_stat_isBigO {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (p a k_h k_w c_D c_C : ℕ) (f : ℕ → ℕ)
    (hf : ∀ k, 1 ≤ k → f k ≤ c_D * (2 ^ (2 * k) * s) ^ p *
      (a * (c_C * dyadicFreqCount (2 ^ (2 * k) * s)) ^ 2 * k_h * k_w +
        c_C * dyadicFreqCount (2 ^ (2 * k) * s))) :
    (fun k ↦ (f k : ℝ)) =O[Filter.atTop] fun k ↦
      (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) ^ p *
        (Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ)) ^ 2 := by
  set α : ℝ := 2 / Real.log 2
  refine Asymptotics.IsBigO.of_bound
    ((c_D : ℝ) * ((a : ℝ) * (c_C : ℝ) ^ 2 * k_h * k_w + c_C) * α ^ 2)
    (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  obtain ⟨hdyad, h1⟩ := dyadicFreqCount_butterfly_bound hs hk
  have hα : 0 < α := div_pos zero_lt_two (Real.log_pos (by norm_num))
  set N : ℝ := ((s * 2 ^ (2 * k) : ℕ) : ℝ)
  have hN_eq : ((2 ^ (2 * k) * s : ℕ) : ℝ) = N := by dsimp [N]; push_cast; ring
  have hL : 0 ≤ Real.log N := by nlinarith
  have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  let W : ℝ := (c_C : ℝ) * (dyadicFreqCount (2 ^ (2 * k) * s) : ℝ)
  have hW0 : 0 ≤ W := by positivity
  have hWR : W ≤ (c_C : ℝ) * (α * Real.log N) :=
    mul_le_mul_of_nonneg_left hdyad (Nat.cast_nonneg c_C)
  have hW2 : W ^ 2 ≤ (c_C : ℝ) ^ 2 * α ^ 2 * Real.log N ^ 2 := by nlinarith
  have hsum : (a : ℝ) * W ^ 2 * k_h * k_w + W ≤
      ((a : ℝ) * (c_C : ℝ) ^ 2 * k_h * k_w + c_C) * α ^ 2 * Real.log N ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hW2 (by positivity : 0 ≤ (a : ℝ) * k_h * k_w)]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  refine (Nat.cast_le.mpr (hf k hk)).trans ?_
  have hbase : ((c_D * (2 ^ (2 * k) * s) ^ p *
        (a * (c_C * dyadicFreqCount (2 ^ (2 * k) * s)) ^ 2 * k_h * k_w +
          c_C * dyadicFreqCount (2 ^ (2 * k) * s)) : ℕ) : ℝ) ≤
      (c_D : ℝ) * N ^ p * (((a : ℝ) * (c_C : ℝ) ^ 2 * k_h * k_w + c_C) * α ^ 2 *
        Real.log N ^ 2) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hN_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa [W] using hsum
  refine hbase.trans ?_
  have hge : 0 ≤ ((c_D : ℝ) * ((a : ℝ) * (c_C : ℝ) ^ 2 * k_h * k_w + c_C) * α ^ 2) *
      (N ^ p * Real.log N ^ 2) := by positivity
  nlinarith

private lemma boundary_compressed_layers_isBigO {s r c_C k_h k_w : ℕ} {c_hidden : ℕ → ℕ}
    (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hC : ∀ k, c_hidden k ≤ c_C * dyadicFreqCount (2 ^ (2 * k) * s)) :
    ((fun k ↦ (ConvLayer2D.paramCount (dyadicFreqCount (2 ^ (2 * k) * s)) (c_hidden k)
          k_h k_w : ℝ)) =O[Filter.atTop]
        fun k ↦ (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) *
          (Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ)) ^ 2) ∧
      ((fun k ↦ (ConvLayer2D.paramCount (c_hidden k) 1 k_h k_w : ℝ)) =O[Filter.atTop]
        fun k ↦ (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) *
          (Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ)) ^ 2) ∧
      ((fun k ↦ (ConvLayer2D.flops (dyadicFreqCount (2 ^ (2 * k) * s)) (c_hidden k) k_h k_w
          (2 ^ (2 * k) * s) : ℝ)) =O[Filter.atTop]
        fun k ↦ (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) ^ 3 *
          (Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ)) ^ 2) ∧
      ((fun k ↦ (ConvLayer2D.flops (c_hidden k) 1 k_h k_w (2 ^ (2 * k) * s) : ℝ)) =O[Filter.atTop]
        fun k ↦ (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) ^ 3 *
          (Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ)) ^ 2) := by
  have hC1 : ∀ k, c_hidden k ≤ (c_C + 1) * dyadicFreqCount (2 ^ (2 * k) * s) := fun k ↦
    (hC k).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hm_pos : ∀ k, 0 < 2 ^ (2 * k) * s := fun k ↦ Nat.mul_pos (pow_pos (by decide) _) hs
  have hlayer : ∀ {c₁ c₂ : ℕ → ℕ},
      (∀ k, c₁ k ≤ (c_C + 1) * dyadicFreqCount (2 ^ (2 * k) * s)) →
      (∀ k, c₂ k ≤ (c_C + 1) * dyadicFreqCount (2 ^ (2 * k) * s)) →
      ((fun k ↦ (ConvLayer2D.paramCount (c₁ k) (c₂ k) k_h k_w : ℝ)) =O[Filter.atTop]
          fun k ↦ (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) *
            (Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ)) ^ 2) ∧
        ((fun k ↦ (ConvLayer2D.flops (c₁ k) (c₂ k) k_h k_w (2 ^ (2 * k) * s) : ℝ))
          =O[Filter.atTop] fun k ↦ (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) ^ 3 *
            (Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ)) ^ 2) := fun {c₁ c₂} h₁ h₂ ↦ by
    refine ⟨(cnn_butterfly_stat_isBigO hs hr 1 1 k_h k_w 1 (c_C + 1) _ fun k _ ↦ ?_).congr
        (fun _ ↦ rfl) (by simp),
      cnn_butterfly_stat_isBigO hs hr 3 2 k_h k_w 1 (c_C + 1) _ fun k _ ↦ ?_⟩
    · rw [ConvLayer2D.paramCount_eq, one_mul, pow_one, one_mul]
      exact (Nat.le_mul_of_pos_left _ (hm_pos k)).trans
        (Nat.mul_le_mul_left _ (by have := h₁ k; have := h₂ k; rw [sq]; gcongr))
    · rw [ConvLayer2D.flops_def, one_mul]
      set W := (c_C + 1) * dyadicFreqCount (2 ^ (2 * k) * s)
      have hle : (2 ^ (2 * k) * s) ^ 2 * c₂ k * (2 * c₁ k * k_h * k_w + 1) ≤
          (2 ^ (2 * k) * s) ^ 2 * W * (2 * W * k_h * k_w + 1) := by
        have := h₁ k; have := h₂ k; gcongr
      exact hle.trans (by
        rw [show (2 ^ (2 * k) * s) ^ 2 * W * (2 * W * k_h * k_w + 1) =
          (2 ^ (2 * k) * s) ^ 2 * (2 * W ^ 2 * k_h * k_w + W) by ring]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (hm_pos k) (by decide)))
  have hl := hlayer (c₁ := fun k ↦ dyadicFreqCount (2 ^ (2 * k) * s)) (c₂ := c_hidden)
    (fun k ↦ by nlinarith) hC1
  have hp := hlayer (c₁ := c_hidden) (c₂ := fun _ ↦ 1) hC1
    (fun k ↦ by rw [dyadicFreqCount_def]; nlinarith)
  exact ⟨hl.1, hp.1, hl.2, hp.2⟩

/-- **Table 1 compressed model parameter complexity** (`Section 3.2`, line 805;
`\label{tab:complexity}`): $O(r^2 n_{\mathrm{sc}} (\log n_{\mathrm{sc}})^2)$ parameters for
$n_{\mathrm{sc}} = s \cdot 2^{2k}$. -/
theorem compressedModel_paramCount_isBigO {s r nSR k_h k_w c_D c_C : ℕ} {c_hidden : ℕ → ℕ}
    (hs : 1 ≤ s) (hr : 1 ≤ r)
    (net : ∀ k : ℕ, WideBandCompressedNet (dyadicFreqCount (2 ^ (2 * k) * s))
      k s r nSR (2 ^ (2 * k) * s) k_h k_w (c_hidden k))
    (hD : ∀ k, (net k).hiddenFilter.depth ≤ c_D * (2 ^ (2 * k) * s))
    (hC : ∀ k, c_hidden k ≤ c_C * dyadicFreqCount (2 ^ (2 * k) * s))
    (hW : ∀ k, (net k).hiddenFilter.ChannelBounded (c_C * dyadicFreqCount (2 ^ (2 * k) * s))) :
    (fun k ↦ ((net k).paramCount : ℝ)) =O[Filter.atTop] fun k ↦
      (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) *
        (Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ)) ^ 2 := by
  have hbs := compressedBackScatter_paramCount_isBigO (nSR := nSR) hs hr
  obtain ⟨hl, hp, _, _⟩ := boundary_compressed_layers_isBigO (k_h := k_h) (k_w := k_w) hs hr hC
  have hh := (cnn_butterfly_stat_isBigO hs hr 1 1 k_h k_w c_D c_C
    (fun k ↦ (net k).hiddenFilter.paramCount) fun k _ ↦
      (ConvNet2D.paramCount_le_of_width (net k).hiddenFilter (hW k)).trans
        ((Nat.mul_le_mul_right _ (hD k)).trans_eq (by ring))).congr
    (fun _ ↦ rfl) (fun _ ↦ by rw [pow_one])
  exact (((hbs.add hl).add hh).add hp).congr
    (fun k ↦ by simp [WideBandCompressedNet.paramCount]) (fun _ ↦ rfl)

/-- **Table 1 compressed model inference FLOP complexity** (`Section 3.2`, line 805;
`\label{tab:complexity}`): $O(r^2 n_{\mathrm{sc}}^3 (\log n_{\mathrm{sc}})^2)$ FLOPs for
$n_{\mathrm{sc}} = s \cdot 2^{2k}$. -/
theorem compressedModel_flops_isBigO {s r nSR k_h k_w c_D c_C : ℕ} {c_hidden : ℕ → ℕ}
    (hs : 1 ≤ s) (hr : 1 ≤ r)
    (net : ∀ k : ℕ, WideBandCompressedNet (dyadicFreqCount (2 ^ (2 * k) * s))
      k s r nSR (2 ^ (2 * k) * s) k_h k_w (c_hidden k))
    (hD : ∀ k, (net k).hiddenFilter.depth ≤ c_D * (2 ^ (2 * k) * s))
    (hC : ∀ k, c_hidden k ≤ c_C * dyadicFreqCount (2 ^ (2 * k) * s))
    (hW : ∀ k, (net k).hiddenFilter.ChannelBounded (c_C * dyadicFreqCount (2 ^ (2 * k) * s))) :
    (fun k ↦ ((net k).flops : ℝ)) =O[Filter.atTop] fun k ↦
      (r : ℝ) ^ 2 * ((s * 2 ^ (2 * k) : ℕ) : ℝ) ^ 3 *
        (Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ)) ^ 2 := by
  have hbs := compressedBackScatter_flops_isBigO (nSR := nSR) hs hr
  obtain ⟨_, _, hl, hp⟩ := boundary_compressed_layers_isBigO (k_h := k_h) (k_w := k_w) hs hr hC
  have hh := cnn_butterfly_stat_isBigO hs hr 3 2 k_h k_w c_D c_C
    (fun k ↦ (net k).hiddenFilter.flops (2 ^ (2 * k) * s)) fun k _ ↦
      (ConvNet2D.flops_le_of_width (net k).hiddenFilter (hW k) _).trans
        ((Nat.mul_le_mul_right _ (hD k)).trans_eq (by ring))
  exact (((hbs.add hl).add hh).add hp).congr
    (fun k ↦ by simp [WideBandCompressedNet.flops_def]) (fun _ ↦ rfl)

/-- **Sub-linear parameter scaling with respect to input dimension** (Abstract, line 136):
for fixed $s, r \ge 1$, the parameter count of `WideBandCompressedNet` is $o(N_k^2)$ where $N_k^2$
is the per-frequency input matrix dimension. -/
theorem compressedModel_paramCount_isLittleO_inputDim {s r nSR k_h k_w c_D c_C : ℕ}
    {c_hidden : ℕ → ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (net : ∀ k : ℕ, WideBandCompressedNet (dyadicFreqCount (2 ^ (2 * k) * s))
      k s r nSR (2 ^ (2 * k) * s) k_h k_w (c_hidden k))
    (hD : ∀ k, (net k).hiddenFilter.depth ≤ c_D * (2 ^ (2 * k) * s))
    (hC : ∀ k, c_hidden k ≤ c_C * dyadicFreqCount (2 ^ (2 * k) * s))
    (hW : ∀ k, (net k).hiddenFilter.ChannelBounded (c_C * dyadicFreqCount (2 ^ (2 * k) * s))) :
    (fun k ↦ ((net k).paramCount : ℝ)) =o[Filter.atTop]
      fun k ↦ ((s * 2 ^ (2 * k) : ℕ) : ℝ) ^ 2 := by
  refine (compressedModel_paramCount_isBigO hs hr net hD hC hW).trans_isLittleO ?_
  have hN_top : Filter.Tendsto (fun k : ℕ ↦ ((s * 2 ^ (2 * k) : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
    refine tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_mono (fun k ↦ ?_)
      ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).comp
        (Filter.tendsto_id.const_mul_atTop' (by decide : 0 < 2))))
    exact Nat.le_mul_of_pos_left _ hs
  have hbase : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hlog_zero : Filter.Tendsto
      (fun k : ℕ ↦ (r : ℝ) ^ 2 * ((Real.log ((s * 2 ^ (2 * k) : ℕ) : ℝ)) ^ 2 /
        ((s * 2 ^ (2 * k) : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul (hbase.comp hN_top)
  rw [Asymptotics.isLittleO_iff_tendsto' (Filter.Eventually.of_forall fun k hk ↦ by
    exfalso; have : (0 : ℝ) < ((s * 2 ^ (2 * k) : ℕ) : ℝ) :=
      by exact_mod_cast Nat.mul_pos hs (pow_pos (by decide) _)
    nlinarith)]
  refine hlog_zero.congr fun k ↦ ?_
  have hN_ne : (((s * 2 ^ (2 * k) : ℕ) : ℝ)) ≠ 0 :=
    by exact_mod_cast (Nat.mul_pos hs (pow_pos (by decide) _)).ne'
  field_simp [hN_ne]

end CompressedComplexity

/-! ### 3. Empirical MSE, Relative RMSE & $90^\circ$ Rotational Invariance (Sections 4.1 & 4.4) -/

section RotationalValidation

/-- Squared Frobenius norm $\sum_{a, b} M_{a, b}^2$ on `Matrix (Fin n_eta) (Fin n_eta) ℝ`. -/
def gridNormSq {n_eta : ℕ} (M : Matrix (Fin n_eta) (Fin n_eta) ℝ) : ℝ :=
  ∑ a : Fin n_eta, ∑ b : Fin n_eta, (M a b) ^ 2

theorem gridNormSq_def {n_eta : ℕ} (M : Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    gridNormSq M = ∑ a : Fin n_eta, ∑ b : Fin n_eta, (M a b) ^ 2 := by rfl

/-- Euclidean/Frobenius norm $\sqrt{\sum_{a, b} M_{a, b}^2}$ on Cartesian media grids. -/
noncomputable def gridNorm {n_eta : ℕ} (M : Matrix (Fin n_eta) (Fin n_eta) ℝ) : ℝ :=
  Real.sqrt (gridNormSq M)

theorem gridNorm_def {n_eta : ℕ} (M : Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    gridNorm M = Real.sqrt (gridNormSq M) := by rfl

/-- `gridNorm M` is strictly positive if and only if the Cartesian medium `M` is nonzero. -/
theorem gridNorm_pos_iff {n_eta : ℕ} (M : Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    0 < gridNorm M ↔ M ≠ 0 := by
  rw [gridNorm_def, Real.sqrt_pos, gridNormSq_def]
  constructor
  · intro h h0; subst h0; simp at h
  · intro hne
    have hex : ∃ a b : Fin n_eta, M a b ≠ 0 := by
      by_contra! hall; exact hne (Matrix.ext fun a b ↦ hall a b)
    rcases hex with ⟨a, b, hab⟩
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hab)
      (le_trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (M a j)) (Finset.mem_univ b))
        (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j))
          (Finset.mem_univ a)))

/-- Empirical mean-square training loss $\frac{1}{N_s} \sum_{s=1}^{N_s}
\|\Phi_\Theta(\{\Lambda^{\omega,[s]}\}) - \eta^{[s]}\|^2$ on multi-frequency scattering datasets
(Section 4.1, eq. 29, line 853). -/
noncomputable def empiricalMSELoss {N_s n_freq n_sc n_eta : ℕ}
    (Φ : (Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ) → Matrix (Fin n_eta) (Fin n_eta) ℝ)
    (d : Fin N_s → Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ)
    (η : Fin N_s → Matrix (Fin n_eta) (Fin n_eta) ℝ) : ℝ :=
  (1 / (N_s : ℝ)) * ∑ s : Fin N_s, gridNormSq (Φ (d s) - η s)

theorem empiricalMSELoss_def {N_s n_freq n_sc n_eta : ℕ}
    (Φ : (Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ) → Matrix (Fin n_eta) (Fin n_eta) ℝ)
    (d : Fin N_s → Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ)
    (η : Fin N_s → Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    empiricalMSELoss Φ d η = (1 / (N_s : ℝ)) * ∑ s : Fin N_s, gridNormSq (Φ (d s) - η s) := by rfl

/-- Relative root-mean-square test error $\frac{1}{N_t} \sum_{s=1}^{N_t}
\frac{\|\Phi_\Theta(\{\Lambda^{\omega,[s]}\}) - \eta^{[s]}\|}{\|\eta^{[s]}\|}$ on multi-frequency
scattering datasets (Section 4.1, eq. 30, line 858). -/
noncomputable def relativeRMSE {N_t n_freq n_sc n_eta : ℕ}
    (Φ : (Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ) → Matrix (Fin n_eta) (Fin n_eta) ℝ)
    (d : Fin N_t → Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ)
    (η : Fin N_t → Matrix (Fin n_eta) (Fin n_eta) ℝ) : ℝ :=
  (1 / (N_t : ℝ)) * ∑ s : Fin N_t, gridNorm (Φ (d s) - η s) / gridNorm (η s)

theorem relativeRMSE_def {N_t n_freq n_sc n_eta : ℕ}
    (Φ : (Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ) → Matrix (Fin n_eta) (Fin n_eta) ℝ)
    (d : Fin N_t → Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ)
    (η : Fin N_t → Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    relativeRMSE Φ d η =
      (1 / (N_t : ℝ)) * ∑ s : Fin N_t, gridNorm (Φ (d s) - η s) / gridNorm (η s) := by rfl

private lemma gridNormSq_nonneg {n_eta : ℕ} (M : Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    0 ≤ gridNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma gridNormSq_eq_zero_iff {n_eta : ℕ} (M : Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    gridNormSq M = 0 ↔ M = 0 := by
  constructor
  · intro h0
    by_contra hne
    have hpos : 0 < gridNorm M := (gridNorm_pos_iff M).mpr hne
    rw [gridNorm_def, h0, Real.sqrt_zero] at hpos
    exact lt_irrefl 0 hpos
  · rintro rfl; simp [gridNormSq]

/-- On a nonempty dataset (`0 < N_s`), `empiricalMSELoss` vanishes if and only if the network
reconstructs every ground-truth medium exactly. -/
theorem empiricalMSELoss_eq_zero_iff {N_s n_freq n_sc n_eta : ℕ} (hN : 0 < N_s)
    (Φ : (Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ) → Matrix (Fin n_eta) (Fin n_eta) ℝ)
    (d : Fin N_s → Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ)
    (η : Fin N_s → Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    empiricalMSELoss Φ d η = 0 ↔ ∀ s, Φ (d s) = η s := by
  have hN_ne : (1 / (N_s : ℝ)) ≠ 0 := one_div_ne_zero (by exact_mod_cast hN.ne')
  rw [empiricalMSELoss_def, mul_eq_zero, or_iff_right hN_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ gridNormSq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, gridNormSq_eq_zero_iff, sub_eq_zero]

/-- On a nonempty test set (`0 < N_t`) of nonzero media (`∀ s, η s ≠ 0`), `relativeRMSE` vanishes
if and only if the network reconstructs every test medium exactly. -/
theorem relativeRMSE_eq_zero_iff {N_t n_freq n_sc n_eta : ℕ} (hN : 0 < N_t)
    (Φ : (Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ) → Matrix (Fin n_eta) (Fin n_eta) ℝ)
    (d : Fin N_t → Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ)
    (η : Fin N_t → Matrix (Fin n_eta) (Fin n_eta) ℝ) (hη : ∀ s, η s ≠ 0) :
    relativeRMSE Φ d η = 0 ↔ ∀ s, Φ (d s) = η s := by
  have hN_ne : (1 / (N_t : ℝ)) ≠ 0 := one_div_ne_zero (by exact_mod_cast hN.ne')
  rw [relativeRMSE_def, mul_eq_zero, or_iff_right hN_ne, Finset.sum_eq_zero_iff_of_nonneg
    (fun s _ ↦ div_nonneg (by rw [gridNorm_def]; exact Real.sqrt_nonneg _)
      (by rw [gridNorm_def]; exact Real.sqrt_nonneg _))]
  refine ⟨fun h s ↦ ?_, fun h s _ ↦ by simp [h s, gridNorm, gridNormSq]⟩
  have hs := h s (Finset.mem_univ s)
  have hden : gridNorm (η s) ≠ 0 := ((gridNorm_pos_iff (η s)).mpr (hη s)).ne'
  rw [div_eq_zero_iff, or_iff_left hden, gridNorm_def,
    Real.sqrt_eq_zero (gridNormSq_nonneg _), gridNormSq_eq_zero_iff, sub_eq_zero] at hs
  exact hs

/-- Discrete $90^\circ$ Cartesian grid rotation `(rotateGrid90 M) a b = M b a.rev` (Section 4.4,
lines 1036–1059). -/
def rotateGrid90 {n_eta : ℕ} (M : Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    Matrix (Fin n_eta) (Fin n_eta) ℝ := Matrix.of fun a b ↦ M b a.rev

@[simp, grind =] theorem rotateGrid90_apply {n_eta : ℕ} (M : Matrix (Fin n_eta) (Fin n_eta) ℝ)
    (a b : Fin n_eta) : rotateGrid90 M a b = M b a.rev := by rfl

/-- Four quarter-turns ($360^\circ$) act as the identity on `Matrix (Fin n_eta) (Fin n_eta) ℝ`. -/
@[simp] theorem rotateGrid90_iter_four {n_eta : ℕ} (M : Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    (rotateGrid90^[4]) M = M := by
  ext a b; simp [Function.iterate_succ_apply', Fin.rev_rev]

private lemma rotateGrid90_iter_sub {n_eta : ℕ} (q : ℕ)
    (A B : Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    (rotateGrid90^[q]) (A - B) = (rotateGrid90^[q]) A - (rotateGrid90^[q]) B := by
  induction q generalizing A B with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih]
    ext a b; simp [rotateGrid90_apply]

/-- `rotateGrid90` preserves `gridNormSq` identically. -/
@[simp] theorem gridNormSq_rotateGrid90 {n_eta : ℕ} (M : Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    gridNormSq (rotateGrid90 M) = gridNormSq M := by
  simp only [gridNormSq, rotateGrid90_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact Equiv.sum_comp Fin.revPerm fun a ↦ (M b a) ^ 2

private lemma gridNormSq_rotateGrid90_iter {n_eta : ℕ} (q : ℕ)
    (M : Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    gridNormSq ((rotateGrid90^[q]) M) = gridNormSq M := by
  induction q generalizing M with
  | zero => rfl
  | succ q ih => rw [Function.iterate_succ_apply', gridNormSq_rotateGrid90, ih]

/-- **Exact $90^\circ$-rotation invariance of `empiricalMSELoss`** (Sections 4.1 & 4.4, lines
853, 1036–1053): rotating network reconstructions and
ground-truth Cartesian media by $q$ quarter-turns ($0^\circ, 90^\circ, 180^\circ, 270^\circ$)
preserves `empiricalMSELoss` identically. -/
theorem empiricalMSELoss_rotate90_iter {N_s n_freq n_sc n_eta : ℕ} (q : ℕ)
    (Φ : (Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ) → Matrix (Fin n_eta) (Fin n_eta) ℝ)
    (d : Fin N_s → Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ)
    (η : Fin N_s → Matrix (Fin n_eta) (Fin n_eta) ℝ) :
    empiricalMSELoss (fun x ↦ (rotateGrid90^[q]) (Φ x)) d (fun s ↦ (rotateGrid90^[q]) (η s)) =
      empiricalMSELoss Φ d η := by
  simp only [empiricalMSELoss, ← rotateGrid90_iter_sub, gridNormSq_rotateGrid90_iter]

/-- **Exact $90^\circ$-rotation invariance of `relativeRMSE`** (Sections 4.1 & 4.4, lines 858,
1036–1053): for nonzero ground-truth media `η s ≠ 0`
(guaranteeing strictly positive denominators `0 < gridNorm`), rotating reconstructions and
ground-truth media by $q$ quarter-turns leaves `relativeRMSE` unchanged. -/
theorem relativeRMSE_rotate90_iter {N_t n_freq n_sc n_eta : ℕ} (q : ℕ)
    (Φ : (Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ) → Matrix (Fin n_eta) (Fin n_eta) ℝ)
    (d : Fin N_t → Fin n_freq → Matrix (Fin n_sc) (Fin n_sc) ℂ)
    (η : Fin N_t → Matrix (Fin n_eta) (Fin n_eta) ℝ) (hη : ∀ s, η s ≠ 0) :
    (∀ s, 0 < gridNorm ((rotateGrid90^[q]) (η s))) ∧
      relativeRMSE (fun x ↦ (rotateGrid90^[q]) (Φ x)) d (fun s ↦ (rotateGrid90^[q]) (η s)) =
        relativeRMSE Φ d η := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [gridNorm_def, gridNormSq_rotateGrid90_iter, ← gridNorm_def]
    exact (gridNorm_pos_iff (η s)).mpr (hη s)
  · simp only [relativeRMSE, gridNorm, ← rotateGrid90_iter_sub, gridNormSq_rotateGrid90_iter]

end RotationalValidation

/-! ### 4. Concrete Non-Vacuity & Compression Benchmarks (`Fin 64` Figure 3 & `Fin 80`) -/

section ConcreteBenchmarks

private def canonicalButterflyFactors (k s r : ℕ) : Matrix.ButterflyFactors ℂ k s r where
  leafLeft := fun _ ↦ Matrix.of fun x α ↦ if x.1 = α.1 then 1 else 0
  leafRight := fun _ ↦ Matrix.of fun x α ↦ if x.1 = α.1 then 1 else 0
  transferLeft := fun _ _ _ ↦ Matrix.of fun α γ ↦ if α.1 = γ.1 then 1 else 0
  transferRight := fun _ _ _ ↦ Matrix.of fun α γ ↦ if α.1 = γ.1 then 1 else 0
  switchBlocks := fun _ _ ↦ Matrix.of fun α β ↦ if α.1 = β.1 then 1 else 0

private lemma row_zero_leaf_blockDiag {k s r : ℕ} (hs : 0 < s) (q : Fin (2 ^ (2 * k) * r)) :
    Matrix.blockDiagonalFin (canonicalButterflyFactors k s r).leafLeft
      ⟨0, mul_pos (pow_pos (by decide) _) hs⟩ q = if q.1 = 0 then 1 else 0 := by
  rw [Matrix.blockDiagonalFin_apply]
  let zs : Fin (2 ^ (2 * k) * s) := ⟨0, mul_pos (pow_pos (by decide) _) hs⟩
  by_cases hq : q.1 = 0
  · have hdiv : zs.divNat = q.divNat := Fin.ext (by simp [zs, Fin.divNat, hq])
    have hmod : q.1 % r = 0 := by simp [hq]
    rw [ite_eq_left hdiv, ite_eq_left hq]; simp [canonicalButterflyFactors, hmod]
  · by_cases hdiv : zs.divNat = q.divNat
    · have hq_div : q.1 / r = 0 := by simpa [zs, Fin.divNat] using congrArg Fin.val hdiv.symm
      have hq_mod : q.1 % r ≠ 0 := fun hm ↦ hq (by
        have hdm := Nat.div_add_mod q.1 r
        rw [hq_div, hm, mul_zero, add_zero] at hdm; exact hdm.symm)
      rw [ite_eq_left hdiv, ite_eq_right hq]
      simp [canonicalButterflyFactors, Fin.modNat, Ne.symm hq_mod]
    · rw [ite_eq_right hdiv, ite_eq_right hq]

private lemma row_zero_transferMat {k s r : ℕ} (hr : 0 < r) (t : Fin k)
    (q : Fin (2 ^ (2 * k) * r)) :
    (canonicalButterflyFactors k s r).transferLeftMat t
      ⟨0, mul_pos (pow_pos (by decide) _) hr⟩ q = if q.1 = 0 then 1 else 0 := by
  let z : Fin (2 ^ (2 * k) * r) := ⟨0, mul_pos (pow_pos (by decide) _) hr⟩
  let p' := Matrix.levelColEquiv (show t.1 + 1 ≤ k from t.2) r z
  let q' := Matrix.levelColEquiv (show t.1 ≤ k from t.2.le) r q
  let i_row := ((finProdFinEquiv (m := 2 ^ (k + t.1)) (n := 2)).symm
    (finCongr (Nat.pow_succ 2 (k + t.1)) p'.1)).1
  let j_col := (finProdFinEquiv (m := 2 ^ (k - (t.1 + 1))) (n := 2)).symm
    (finCongr (by rw [show k - t.1 = (k - (t.1 + 1)) + 1 by omega, Nat.pow_succ]) q'.2.1)
  rw [Matrix.ButterflyFactors.transferLeftMat_apply]
  dsimp only [canonicalButterflyFactors, Matrix.of_apply]
  obtain ⟨hp1, hp21, hp22⟩ := Matrix.levelColEquiv_vals (show t.1 + 1 ≤ k from t.2) r z
  obtain ⟨hq1, hq21, hq22⟩ := Matrix.levelColEquiv_vals (show t.1 ≤ k from t.2.le) r q
  have hi_val : i_row.1 = p'.1.1 / 2 := rfl
  have hj1_val : j_col.1.1 = q'.2.1.1 / 2 := rfl
  have hj2_val : j_col.2.1 = q'.2.1.1 % 2 := rfl
  have hp0 : p'.1.1 = 0 ∧ p'.2.1.1 = 0 ∧ p'.2.2.1 = 0 :=
    ⟨hp1.trans (Nat.zero_div _), hp21.trans (by simp [z]), hp22.trans (by simp [z])⟩
  by_cases hq : q.1 = 0
  · have hq0 : q'.1.1 = 0 ∧ q'.2.1.1 = 0 ∧ q'.2.2.1 = 0 :=
      ⟨hq1.trans (by rw [hq, Nat.zero_div]), hq21.trans (by rw [hq, Nat.zero_mod, Nat.zero_div]),
        hq22.trans (by rw [hq, Nat.zero_mod, Nat.zero_mod])⟩
    have hc1 : i_row = q'.1 ∧ p'.2.1 = j_col.1 :=
      ⟨Fin.ext (by simp [hi_val, hp0.1, hq0.1]), Fin.ext (by simp [hj1_val, hp0.2.1, hq0.2.1])⟩
    have hc2 : p'.2.2.1 = (finProdFinEquiv (j_col.2, q'.2.2)).1 := by
      simp [hp0.2.2, finProdFinEquiv, hj2_val, hq0.2.1, hq0.2.2]
    rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left hq]
  · rw [ite_eq_right hq]; split_ifs with hc1 hc2
    · exfalso
      have hfp : (finProdFinEquiv (j_col.2, q'.2.2)).1 = q'.2.2.1 + r * j_col.2.1 := rfl
      have hsum0 : q'.2.2.1 + r * j_col.2.1 = 0 := hfp.symm.trans (hc2.symm.trans hp0.2.2)
      obtain ⟨hm1, hm2⟩ := Nat.eq_zero_of_add_eq_zero hsum0
      have hm3 : q'.2.1.1 % 2 = 0 := hj2_val ▸ (mul_eq_zero.mp hm2).resolve_left hr.ne'
      have hj10 : q'.2.1.1 / 2 = 0 :=
        hj1_val.symm.trans ((congrArg Fin.val hc1.2.symm).trans hp0.2.1)
      have hq21_0 : q'.2.1.1 = 0 := by
        rw [← Nat.div_add_mod q'.2.1.1 2, hj10, hm3, mul_zero, add_zero]
      have hrem : q.1 % (2 ^ (k - t.1) * r) = 0 := by
        rw [← Nat.div_add_mod (q.1 % (2 ^ (k - t.1) * r)) r, ← hq21, hq21_0, ← hq22, hm1,
          mul_zero, add_zero]
      have hdiv0 : q.1 / (2 ^ (k - t.1) * r) = 0 := hq1.symm.trans
        ((congrArg Fin.val hc1.1.symm).trans (hi_val.trans (by rw [hp0.1, Nat.zero_div])))
      exact hq (by rw [← Nat.div_add_mod q.1 (2 ^ (k - t.1) * r), hdiv0, hrem, mul_zero, add_zero])
    · rfl
    · rfl

private lemma row_zero_leftFactorAt {k s r : ℕ} (hs : 0 < s) (hr : 0 < r) (t : ℕ) (ht : t ≤ k) :
    ∀ q : Fin (2 ^ (2 * k) * r), (canonicalButterflyFactors k s r).leftFactorAt
      ⟨t, Nat.lt_succ_of_le ht⟩ ⟨0, mul_pos (pow_pos (by decide) _) hs⟩ q =
      if q.1 = 0 then 1 else 0 := by
  generalize hm : k - t = m; induction m generalizing t with
  | zero =>
    intro q; have htk : t = k := by omega
    subst t; rw [show (⟨k, Nat.lt_succ_of_le ht⟩ : Fin (k + 1)) = Fin.last k from Fin.ext rfl,
      Matrix.ButterflyFactors.leftFactorAt_last]
    exact row_zero_leaf_blockDiag hs q
  | succ m ih =>
    intro q; have hlt : t < k := by omega
    let tf : Fin k := ⟨t, hlt⟩
    let zr : Fin (2 ^ (2 * k) * r) := ⟨0, mul_pos (pow_pos (by decide) _) hr⟩
    rw [show (⟨t, Nat.lt_succ_of_le ht⟩ : Fin (k + 1)) = tf.castSucc from Fin.ext rfl,
      Matrix.ButterflyFactors.leftFactorAt_eq_succ_mul _ tf,
      show tf.succ = ⟨t + 1, Nat.lt_succ_of_le hlt⟩ from Fin.ext rfl, Matrix.mul_apply,
      Fintype.sum_eq_single zr (fun p hp ↦ by
        rw [ih (t + 1) hlt (by omega) p, ite_eq_right (fun hp0 ↦ hp (Fin.ext hp0)), zero_mul]),
      ih (t + 1) hlt (by omega) zr, ite_eq_left rfl, one_mul]
    exact row_zero_transferMat hr tf q

private lemma canonical_rightFactorAt_eq_leftFactorAt {k s r : ℕ} (t : ℕ) (ht : t ≤ k) :
    (canonicalButterflyFactors k s r).rightFactorAt ⟨t, Nat.lt_succ_of_le ht⟩ =
      (canonicalButterflyFactors k s r).leftFactorAt ⟨t, Nat.lt_succ_of_le ht⟩ := by
  generalize hm : k - t = m; induction m generalizing t with
  | zero =>
    have htk : t = k := by omega
    subst t; rw [show (⟨k, Nat.lt_succ_of_le ht⟩ : Fin (k + 1)) = Fin.last k from Fin.ext rfl,
      Matrix.ButterflyFactors.rightFactorAt_last, Matrix.ButterflyFactors.leftFactorAt_last]
    rfl
  | succ m ih =>
    have hlt : t < k := by omega
    let tf : Fin k := ⟨t, hlt⟩
    have htr : (canonicalButterflyFactors k s r).transferRightMat tf =
        (canonicalButterflyFactors k s r).transferLeftMat tf := by
      ext p q; simp only [Matrix.ButterflyFactors.transferRightMat_apply,
        Matrix.ButterflyFactors.transferLeftMat_apply]; rfl
    rw [show (⟨t, Nat.lt_succ_of_le ht⟩ : Fin (k + 1)) = tf.castSucc from Fin.ext rfl,
      Matrix.ButterflyFactors.rightFactorAt_eq_succ_mul _ tf,
      Matrix.ButterflyFactors.leftFactorAt_eq_succ_mul _ tf,
      show tf.succ = ⟨t + 1, Nat.lt_succ_of_le hlt⟩ from Fin.ext rfl,
      ih (t + 1) hlt (by omega), htr]

private lemma canonicalButterflyFactors_toMatrix_ne_zero {k s r : ℕ} (hs : 0 < s) (hr : 0 < r) :
    (canonicalButterflyFactors k s r).toMatrix ≠ 0 := by
  intro h0
  let zs : Fin (2 ^ (2 * k) * s) := ⟨0, mul_pos (pow_pos (by decide) _) hs⟩
  let zr : Fin (2 ^ (2 * k) * r) := ⟨0, mul_pos (pow_pos (by decide) _) hr⟩
  have hL : ∀ q, (canonicalButterflyFactors k s r).leftFactorAt 0 zs q =
      if q.1 = 0 then 1 else 0 := row_zero_leftFactorAt hs hr 0 (Nat.zero_le k)
  have hR : ∀ q, (canonicalButterflyFactors k s r).rightFactorAt 0 zs q =
      if q.1 = 0 then 1 else 0 := fun q ↦ by
    rw [show (0 : Fin (k + 1)) = ⟨0, Nat.lt_succ_of_le (Nat.zero_le k)⟩ from Fin.ext rfl,
      canonical_rightFactorAt_eq_leftFactorAt 0 (Nat.zero_le k)]; exact hL q
  have hentry := congrArg (fun M ↦ M zs zs) h0
  rw [(canonicalButterflyFactors k s r).toMatrix_eq_mid, Matrix.mul_apply,
    Fintype.sum_eq_single zr (fun p hp ↦ by
      rw [Matrix.conjTranspose_apply, hR p, ite_eq_right (fun hp0 ↦ hp (Fin.ext hp0)),
        star_zero, mul_zero]),
    Matrix.conjTranspose_apply, hR zr, ite_eq_left rfl, star_one, mul_one, Matrix.mul_apply,
    Fintype.sum_eq_single zr (fun p hp ↦ by
      rw [hL p, ite_eq_right (fun hp0 ↦ hp (Fin.ext hp0)), zero_mul]),
    hL zr, ite_eq_left rfl, one_mul] at hentry
  have hzr_symm : (Matrix.levelColEquiv (Nat.zero_le k) r).symm (0, 0, ⟨0, hr⟩) = zr := by
    apply (Matrix.levelColEquiv (Nat.zero_le k) r).injective
    obtain ⟨h1, h2, h3⟩ := Matrix.levelColEquiv_vals (Nat.zero_le k) r zr
    rw [Equiv.apply_symm_apply]; ext
    · exact (Nat.zero_div _).symm.trans h1.symm
    · exact (by simp [zr] : 0 = (zr.1 % (2 ^ (k - 0) * r)) / r).trans h2.symm
    · exact (by simp [zr] : 0 = (zr.1 % (2 ^ (k - 0) * r)) % r).trans h3.symm
  rw [← hzr_symm, Matrix.ButterflyFactors.switchMat_apply_mid, ite_eq_left ⟨rfl, rfl⟩] at hentry
  simp [canonicalButterflyFactors] at hentry

/-- Concrete `Fin 64` compressed butterfly network at `(k, s, r, nSR) = (3, 1, 1, 2)`
(`\label{fig:BF}`, $L = 6, r = 1, N = 64$). -/
def figThreeButterflyNet : CompressedBackScatterNet 3 1 1 2 where
  factors := canonicalButterflyFactors 3 1 1
  switchResNet := { layers := fun _ ↦ { weights := fun _ ↦ 1 } }

/-- Non-vacuity check on `Fin 64`: ambient dimension $64$, nonzero operator,
middle-block rank $\le 1$, exact parameter count $2176$, and discrete rotational equivariance. -/
theorem figThreeButterflyNet_properties (σ : ℂ → ℂ) (m : Fin 64)
    (Λ : Matrix (Fin 64) (Fin 64) ℂ) :
    Matrix.butterflyDim 3 1 = 64 ∧
      figThreeButterflyNet.factors.toMatrix ≠ 0 ∧
      (∀ i j : Fin 8, (Matrix.midBlock figThreeButterflyNet.factors.toMatrix i j).rank ≤ 1) ∧
      CompressedBackScatterNet.paramCount 3 1 1 2 = 2176 ∧
      figThreeButterflyNet.eval σ (cyclicShiftMat (-m) Λ) =
        cyclicShiftRows (-m) (figThreeButterflyNet.eval σ Λ) := by
  refine ⟨by rw [Matrix.butterflyDim_def]; norm_num,
    canonicalButterflyFactors_toMatrix_ne_zero (by decide) (by decide),
    fun i j ↦ figThreeButterflyNet.factors.rank_midBlock_toMatrix_le i j,
    by rw [CompressedBackScatterNet.paramCount_eq]; norm_num,
    figThreeButterflyNet.eval_cyclicShift σ m Λ⟩

/-- Concrete `Fin 80` compressed back-scattering operator at `(k, s, r, nSR) = (2, 5, 3, 2)`
($L = 4, s = 5, r = 3, N = 80$; Section 3.2 line 784, Section 4.5 line 1065, Appendix A). -/
def fin80CompressedNet : CompressedBackScatterNet 2 5 3 2 where
  factors := canonicalButterflyFactors 2 5 3
  switchResNet :=
    { layers := fun _ ↦ { weights := fun _ ↦ Matrix.of fun α β ↦ if α.1 = β.1 then 1 else 0 } }

/-- End-to-end 3-frequency `Fin 80` wide-band compressed network with frequency-distinct
`SwitchResNet` branches sharing the same interpolation and 2D CNN filter as
`fin80WideBandUncompressedNet`. -/
noncomputable def fin80WideBandCompressedNet : WideBandCompressedNet 3 2 5 3 2 80 3 3 4 where
  backScatter ω :=
    { factors := canonicalButterflyFactors 2 5 3
      switchResNet := { layers := fun _ ↦
        { weights := fun _ ↦ Matrix.of fun α β ↦
            if α.1 = β.1 then ((ω.1 + 1 : ℕ) : ℂ) else 0 } } }
  interp := fin80WideBandUncompressedNet.interp
  liftFilter := fin80WideBandUncompressedNet.liftFilter
  hiddenFilter := fin80WideBandUncompressedNet.hiddenFilter
  projFilter := fin80WideBandUncompressedNet.projFilter

/-- Joint intended-domain benchmark on `Fin 80` (`L = 4, s = 5, r = 3`, $3$ frequencies):
nonzero butterfly operator, middle-block rank $\le 3$, exact linear butterfly sandwich identity,
per-frequency rotational equivariance, shared-filter 2D translational equivariance, and strict
total parameter reduction (`12681 < 39657`) relative to `fin80WideBandUncompressedNet`. -/
theorem fin80WideBandCompressedNet_properties (σ_c : ℂ → ℂ) (σ_f : ℝ → ℝ) (m : Fin 80)
    (ω : Fin 3) (h : Fin 80 × Fin 80) (Λ : Fin 3 → Matrix (Fin 80) (Fin 80) ℂ)
    (a : Fin 3 → Matrix (Fin 80) (Fin 80) ℝ) :
    Matrix.butterflyDim 2 5 = 80 ∧
      fin80CompressedNet.factors.toMatrix ≠ 0 ∧
      (∀ i j : Fin 4, (Matrix.midBlock fin80CompressedNet.factors.toMatrix i j).rank ≤ 3) ∧
      hLayerChain fin80CompressedNet.factors 0 (Nat.zero_le 2)
        (mLayerLinear fin80CompressedNet.factors
          (gLayerChain fin80CompressedNet.factors 0 (Nat.zero_le 2)
            (uLayer fin80CompressedNet.factors (Λ ω)))) =
        fin80CompressedNet.factors.toMatrixᴴ * (Λ ω) * fin80CompressedNet.factors.toMatrix ∧
      (fin80WideBandCompressedNet.backScatter ω).eval σ_c (cyclicShiftMat (-m) (Λ ω)) =
        cyclicShiftRows (-m) ((fin80WideBandCompressedNet.backScatter ω).eval σ_c (Λ ω)) ∧
      fin80WideBandCompressedNet.sharedFilterEval σ_f (gridTranslate2D h a) =
        Matrix.of (fun x y ↦ fin80WideBandCompressedNet.sharedFilterEval σ_f a (x - h.1)
          (y - h.2)) ∧
      fin80WideBandCompressedNet.paramCount = 12681 ∧
      fin80WideBandCompressedNet.paramCount < fin80WideBandUncompressedNet.paramCount := by
  have hhid : fin80WideBandCompressedNet.hiddenFilter.paramCount = 148 := by
    have hp := (fin80WideBandUncompressedNet_nondegenerate 0 0 id (0, 0) Λ a).1
    rw [WideBandUncompressedNet.paramCount_eq] at hp
    have heq : fin80WideBandCompressedNet.hiddenFilter =
        fin80WideBandUncompressedNet.hiddenFilter := rfl
    rw [← heq] at hp
    omega
  have hc : fin80WideBandCompressedNet.paramCount = 12681 := by
    rw [WideBandCompressedNet.paramCount_eq, hhid]; norm_num
  refine ⟨by rw [Matrix.butterflyDim_def]; norm_num,
    canonicalButterflyFactors_toMatrix_ne_zero (by decide) (by decide),
    fun i j ↦ fin80CompressedNet.factors.rank_midBlock_toMatrix_le i j,
    butterflySandwich_eq_conjTranspose_mul_self fin80CompressedNet.factors (Λ ω),
    fin80WideBandCompressedNet.backScatter_cyclicShift σ_c m Λ ω,
    fin80WideBandCompressedNet.sharedFilterEval_translate σ_f h a, hc, ?_⟩
  rw [hc, (fin80WideBandUncompressedNet_nondegenerate 0 0 id (0, 0) Λ a).1]; norm_num

end ConcreteBenchmarks

end Papers.arxiv_2212_06068
