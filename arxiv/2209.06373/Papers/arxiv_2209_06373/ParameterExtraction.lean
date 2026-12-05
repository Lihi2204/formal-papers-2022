module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Chen, Junfeng Fan, "SEEK: model
   extraction attack against hybrid secure inference protocols", arXiv:2209.06373,
   https://arxiv.org/abs/2209.06373. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Logic.Relation
public import Papers.arxiv_2209_06373.Bisection
public import Papers.arxiv_2209_06373.FeatureExtraction
public import TauCeti.Geometry.Neuromanifold.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear, Convolutional & Last-Layer Parameter Extraction (`arXiv:2209.06373`)

Formalization of Section 4.3 (linear layer extraction and Algorithm 3 `\label{full_extraction}`,
`main.tex:407-424, 445-481`), Section 4.4 (last linear layer extraction and exact label-only
identifiability, `main.tex:425-437`), and unconditional non-degenerate end-to-end witnesses for
Si Chen and Junfeng Fan, *SEEK: model extraction attack against hybrid secure inference protocols*
(`arXiv:2209.06373`), proved under standard Lean axioms.

## Main definitions

- `conv2D`, `convDelta`, `periodicImpulse`, `singleChannelInput`, `convBatchCond`: genuine
  stride-1 same-padded 2D convolution and periodic impulse extraction of Algorithm 3
  (`main.tex:445-481`).
- `lastLayerLogits`, `lastLayerClassifier`, `lastLayerSetoid`, `lastLayerKernel`: last FC layer
  under label-only shifted inference and its additive-shift equivalence relation
  (`main.tex:425-437`).

## Main results

- `HybridNet.relu_zeroing_control`, `HybridNet.linear_layer_bias_eq`,
  `HybridNet.linear_layer_weight_eq`, `HybridNet.extract_linear_bias_exact`,
  `HybridNet.extract_linear_weight_exact`: ReLU zeroing and exact linear-layer parameter recovery
  (`main.tex:411-419`).
- `conv2D_zero_input`, `conv2D_eq_linear`, `conv2D_periodic_output_eq`,
  `conv2D_extract_weight_eq`, `convBatch_all_interior_iff`, `convBatch_interior_nonempty`,
  `convBatch_boundary_counterexample`: Algorithm 3 periodic extraction correctness, sharp
  necessary-and-sufficient zero-padding boundary condition, and boundary counterexample
  (`main.tex:445-481`).
- `lastLayer_bias_diff`, `lastLayer_bias_unique_of_connected`, `lastLayer_weight_diff`,
  `lastLayer_weight_unique_up_to_const`, `lastLayer_parameterSetoid_iff`,
  `lastLayer_identifiableAt`, `finrank_lastLayerKernel`, `finrank_lastLayerQuotient`:
  exact last-layer identifiability up to `1 + n₀` additive constants via
  `TauCeti.Neuromanifold.IdentifiableAt` and `Module.finrank` (`main.tex:425-437`).
- `witness_relu_end_to_end`, `witness_maxpool_end_to_end`, `witness_bisection_valid_bracket`:
  unconditional non-degenerate joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2209_06373

open TauCeti.Neuromanifold
open scoped Matrix

/-! ### Section 4.3: ReLU zeroing and linear-layer parameter extraction (`main.tex:407-420`) -/

namespace HybridNet

/-- **ReLU Zeroing & Exact Feature Control** (`main.tex:411`):
adding a large negative shift `-d` to `y_{ℓ₀}` at a standalone ReLU layer `ℓ₀` (so every
pre-activation is nonpositive) zeros the ReLU output, and adding `α - v.δz ℓ₀` to `δz_{ℓ₀}`
sets `evalPost v' ℓ₀ = α` identically. -/
theorem relu_zeroing_control (N : HybridNet) (v : ShiftInput N)
    (ℓ₀ : Fin (N.numHidden + 1)) {hDim : N.preDim ℓ₀ = N.postDim ℓ₀}
    (hact : N.activation ℓ₀ = .relu hDim) {d : ℝ}
    (hd : ∀ r, N.evalPre v ℓ₀ r + v.δy ℓ₀ r - d ≤ 0)
    (α : Fin (N.postDim ℓ₀) → ℝ) :
    N.evalPost (v + ShiftInput.ofDeltaY ℓ₀ (fun _ => -d) +
      ShiftInput.ofDeltaZ ℓ₀ (α - v.δz ℓ₀)) ℓ₀ = α := by
  rw [evalPost_eq, N.evalPre_add_layer_shifts, hact]
  ext j
  simp only [Pi.add_apply, ShiftInput.add_δy, ShiftInput.add_δz,
    ShiftInput.ofDeltaY_δy_self, ShiftInput.ofDeltaY_δz,
    ShiftInput.ofDeltaZ_δy, ShiftInput.ofDeltaZ_δz_self,
    ActivationKind.apply_relu, Pi.sub_apply, add_zero]
  have hle : N.evalPre v ℓ₀ (Fin.cast hDim.symm j) + (v.δy ℓ₀ (Fin.cast hDim.symm j) + -d) ≤ 0 := by
    linarith [hd (Fin.cast hDim.symm j)]
  rw [max_eq_left hle]
  ring

/-- **Maxpool-ReLU Zeroing & Exact Feature Control** (`main.tex:411`):
same zeroing control when the preceding non-linear layer `ℓ₀` is a maxpool-ReLU layer. -/
theorem maxPool_zeroing_control (N : HybridNet) (v : ShiftInput N)
    (ℓ₀ : Fin (N.numHidden + 1))
    {window : Fin (N.postDim ℓ₀) → Finset (Fin (N.preDim ℓ₀))}
    {hNonempty : ∀ k, (window k).Nonempty}
    (hact : N.activation ℓ₀ = .maxPool window hNonempty) {d : ℝ}
    (hd : ∀ r, N.evalPre v ℓ₀ r + v.δy ℓ₀ r - d ≤ 0)
    (α : Fin (N.postDim ℓ₀) → ℝ) :
    N.evalPost (v + ShiftInput.ofDeltaY ℓ₀ (fun _ => -d) +
      ShiftInput.ofDeltaZ ℓ₀ (α - v.δz ℓ₀)) ℓ₀ = α := by
  rw [evalPost_eq, N.evalPre_add_layer_shifts, hact]
  ext j
  simp only [Pi.add_apply, ShiftInput.add_δy, ShiftInput.add_δz,
    ShiftInput.ofDeltaY_δy_self, ShiftInput.ofDeltaY_δz,
    ShiftInput.ofDeltaZ_δy, ShiftInput.ofDeltaZ_δz_self,
    ActivationKind.apply_maxPool, Pi.sub_apply, add_zero]
  have hzero : maxPoolReLU window hNonempty
      (N.evalPre v ℓ₀ + (v.δy ℓ₀ + fun _ => -d)) j = 0 :=
    maxPoolReLU_eq_zero_of_nonpos window hNonempty fun r _ => by
      simp only [Pi.add_apply]
      linarith [hd r]
  rw [hzero]
  ring

/-- When linear layer `ℓ` takes its input solely from layer `ℓ₀ < ℓ` (`z_{ℓ₀} = x_ℓ`,
`main.tex:453`), `evalPre v ℓ = W_{ℓ, ℓ₀} *ᵥ evalPost v ℓ₀ + b_ℓ`. -/
theorem evalPre_of_sole_predecessor (N : HybridNet) (v : ShiftInput N)
    {ℓ₀ ℓ : Fin (N.numHidden + 1)} (hlt : ℓ₀ < ℓ)
    (hwIn : N.wIn ℓ = 0)
    (hwOther : ∀ k (hk : k < ℓ), k ≠ ℓ₀ → N.wPrev ℓ k hk = 0) :
    N.evalPre v ℓ = (N.wPrev ℓ ℓ₀ hlt).mulVec (N.evalPost v ℓ₀) + N.bias ℓ := by
  rw [evalPre_eq, hwIn, Matrix.zero_mulVec, zero_add]
  congr 1
  let k₀ : { k : Fin (N.numHidden + 1) // k < ℓ } := ⟨ℓ₀, hlt⟩
  rw [Finset.sum_eq_single k₀]
  · intro k _ hne
    have hk : k.1 ≠ ℓ₀ := fun h => hne (Subtype.ext h)
    rw [hwOther k.1 k.2 hk, Matrix.zero_mulVec]
  · intro hmem; exact absurd (Finset.mem_univ k₀) hmem

/-- **Linear Layer Bias Extraction Formula** (`main.tex:413`):
when `z_{ℓ₀} = 0`, the pre-activation feature at layer `ℓ` reads off `b_{ℓ, j}` directly. -/
theorem linear_layer_bias_eq (N : HybridNet) (v : ShiftInput N)
    {ℓ₀ ℓ : Fin (N.numHidden + 1)} (hlt : ℓ₀ < ℓ)
    (hwIn : N.wIn ℓ = 0)
    (hwOther : ∀ k (hk : k < ℓ), k ≠ ℓ₀ → N.wPrev ℓ k hk = 0)
    (hz : N.evalPost v ℓ₀ = 0) (j : Fin (N.preDim ℓ)) :
    N.evalPre v ℓ j = N.bias ℓ j := by
  rw [N.evalPre_of_sole_predecessor v hlt hwIn hwOther, hz, Matrix.mulVec_zero, zero_add]

/-- **Linear Layer Weight Extraction Formula** (`main.tex:417`):
when `z_{ℓ₀}` is nonzero only at index `i₀` with value `Δ ≠ 0`,
`w_{ℓ, j, i₀} = (y_{ℓ, j} - b_{ℓ, j}) / Δ`. -/
theorem linear_layer_weight_eq (N : HybridNet) (v : ShiftInput N)
    {ℓ₀ ℓ : Fin (N.numHidden + 1)} (hlt : ℓ₀ < ℓ)
    (hwIn : N.wIn ℓ = 0)
    (hwOther : ∀ k (hk : k < ℓ), k ≠ ℓ₀ → N.wPrev ℓ k hk = 0)
    {i₀ : Fin (N.postDim ℓ₀)} {Δ : ℝ} (hΔ : Δ ≠ 0)
    (hz : N.evalPost v ℓ₀ = fun r => if r = i₀ then Δ else 0) (j : Fin (N.preDim ℓ)) :
    (N.evalPre v ℓ j - N.bias ℓ j) / Δ = N.wPrev ℓ ℓ₀ hlt j i₀ := by
  rw [N.evalPre_of_sole_predecessor v hlt hwIn hwOther, hz]
  simp only [Pi.add_apply, add_sub_cancel_right, Matrix.mulVec, dotProduct, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact mul_div_cancel_right₀ _ hΔ

/-- **End-to-End Linear Layer Bias Extraction** (`main.tex:411-414`):
combining zeroing of `ℓ₀` (`evalPost v ℓ₀ = 0`, `v.δy ℓ = 0`) with Algorithm 2
(`extractFeature`) recovers `N.bias ℓ j` exactly. -/
theorem extract_linear_bias_exact (N : HybridNet) {v : ShiftInput N}
    {ℓ₀ ℓ : Fin (N.numHidden + 1)} (hlt : ℓ₀ < ℓ) (hℓ : ℓ ≠ N.lastLayer)
    {hDim : N.preDim ℓ = N.postDim ℓ} (hact : N.activation ℓ = .relu hDim)
    (hwIn : N.wIn ℓ = 0)
    (hwOther : ∀ k (hk : k < ℓ), k ≠ ℓ₀ → N.wPrev ℓ k hk = 0)
    (hz : N.evalPost v ℓ₀ = 0) (hdy : v.δy ℓ = 0)
    (j : Fin (N.preDim ℓ)) {c₁ c₂ : Fin N.numClasses}
    (hcrit : N.IsCritical v c₁ c₂)
    (hsens : N.IsBatchSensitive v ℓ {Fin.cast hDim j} c₁ c₂) :
    N.extractFeature v ℓ hDim {j} c₁ c₂ = N.bias ℓ j := by
  rw [N.extractFeature_single_eq hℓ hact j hcrit hsens, hdy, Pi.zero_apply, add_zero,
    N.linear_layer_bias_eq v hlt hwIn hwOther hz j]

/-- **End-to-End Linear Layer Weight Extraction** (`main.tex:415-419`):
combining single-coordinate control of `ℓ₀` (`evalPost v ℓ₀ = Δ e_{i₀}`, `v.δy ℓ = 0`) with
Algorithm 2 (`extractFeature`) recovers `N.wPrev ℓ ℓ₀ hlt j i₀` exactly. -/
theorem extract_linear_weight_exact (N : HybridNet) {v : ShiftInput N}
    {ℓ₀ ℓ : Fin (N.numHidden + 1)} (hlt : ℓ₀ < ℓ) (hℓ : ℓ ≠ N.lastLayer)
    {hDim : N.preDim ℓ = N.postDim ℓ} (hact : N.activation ℓ = .relu hDim)
    (hwIn : N.wIn ℓ = 0)
    (hwOther : ∀ k (hk : k < ℓ), k ≠ ℓ₀ → N.wPrev ℓ k hk = 0)
    {i₀ : Fin (N.postDim ℓ₀)} {Δ : ℝ} (hΔ : Δ ≠ 0)
    (hz : N.evalPost v ℓ₀ = fun r => if r = i₀ then Δ else 0) (hdy : v.δy ℓ = 0)
    (j : Fin (N.preDim ℓ)) {c₁ c₂ : Fin N.numClasses}
    (hcrit : N.IsCritical v c₁ c₂)
    (hsens : N.IsBatchSensitive v ℓ {Fin.cast hDim j} c₁ c₂) :
    (N.extractFeature v ℓ hDim {j} c₁ c₂ - N.bias ℓ j) / Δ = N.wPrev ℓ ℓ₀ hlt j i₀ := by
  rw [N.extractFeature_single_eq hℓ hact j hcrit hsens, hdy, Pi.zero_apply, add_zero,
    N.linear_layer_weight_eq v hlt hwIn hwOther hΔ hz j]

end HybridNet

/-! ### Section 4.3 & Algorithm 3 (`full_extraction`): 2D Convolution Extraction
(`main.tex:421-424, 445-481`) -/

/-- Zero-padded lookup of a 2D feature map `x : Fin f_h → Fin f_w → ℝ` at integer coordinates
`(r, s) : ℤ × ℤ`. -/
def paddedLookup {f_h f_w : ℕ} (x : Fin f_h → Fin f_w → ℝ) (r s : ℤ) : ℝ :=
  if hr : 0 ≤ r ∧ r < f_h then
    if hs : 0 ≤ s ∧ s < f_w then
      x ⟨r.toNat, by omega⟩ ⟨s.toNat, by omega⟩
    else 0
  else 0

/-- Stride-1 same-padded 2D convolution layer with odd kernel size `(2 * kh' + 1, 2 * kw' + 1)`
(`main.tex:122, 133, 423, 451, 463`). -/
def conv2D {n_out n_in f_h f_w kh' kw' : ℕ}
    (w : Fin n_out → Fin n_in → Fin (2 * kh' + 1) → Fin (2 * kw' + 1) → ℝ)
    (b : Fin n_out → ℝ) (x : Fin n_in → Fin f_h → Fin f_w → ℝ)
    (c_out : Fin n_out) (i' : Fin f_h) (j' : Fin f_w) : ℝ :=
  b c_out +
    ∑ c_in : Fin n_in, ∑ u : Fin (2 * kh' + 1), ∑ v : Fin (2 * kw' + 1),
      w c_out c_in u v *
        paddedLookup (x c_in) ((i'.val : ℤ) + u.val - kh') ((j'.val : ℤ) + v.val - kw')

/-- Zero input yields constant output `b c_out` across every spatial location `(i', j')`
(`main.tex:421, 459-462`). -/
theorem conv2D_zero_input {n_out n_in f_h f_w kh' kw' : ℕ}
    (w : Fin n_out → Fin n_in → Fin (2 * kh' + 1) → Fin (2 * kw' + 1) → ℝ)
    (b : Fin n_out → ℝ) (c_out : Fin n_out) (i' : Fin f_h) (j' : Fin f_w) :
    conv2D w b (fun _ _ _ => 0) c_out i' j' = b c_out := by
  have hpad : ∀ r s : ℤ, paddedLookup (f_h := f_h) (f_w := f_w) (fun _ _ => 0) r s = 0 := by
    intro r s; simp [paddedLookup]
  simp [conv2D, hpad]

/-- Sparse Toeplitz/localized weight matrix representing `conv2D` as a linear layer
`y = W *ᵥ x + b` (`main.tex:122, 133`). -/
def conv2DMatrix {n_out n_in f_h f_w kh' kw' : ℕ}
    (w : Fin n_out → Fin n_in → Fin (2 * kh' + 1) → Fin (2 * kw' + 1) → ℝ) :
    Matrix (Fin n_out × Fin f_h × Fin f_w) (Fin n_in × Fin f_h × Fin f_w) ℝ :=
  Matrix.of fun ⟨c_out, i', j'⟩ ⟨c_in, r, s⟩ =>
    ∑ u : Fin (2 * kh' + 1), ∑ v : Fin (2 * kw' + 1),
      if (i'.val : ℤ) + u.val - kh' = r.val ∧ (j'.val : ℤ) + v.val - kw' = s.val then
        w c_out c_in u v
      else 0

/-- 2D convolution is an exact affine linear layer `W_conv *ᵥ x + b_conv` (`main.tex:122, 133`). -/
theorem conv2D_eq_linear {n_out n_in f_h f_w kh' kw' : ℕ}
    (w : Fin n_out → Fin n_in → Fin (2 * kh' + 1) → Fin (2 * kw' + 1) → ℝ)
    (b : Fin n_out → ℝ) (x : Fin n_in → Fin f_h → Fin f_w → ℝ)
    (c_out : Fin n_out) (i' : Fin f_h) (j' : Fin f_w) :
    conv2D w b x c_out i' j' =
      (conv2DMatrix w).mulVec (fun p => x p.1 p.2.1 p.2.2) (c_out, i', j') + b c_out := by
  rw [conv2D, add_comm]
  congr 1
  simp only [Matrix.mulVec, dotProduct, conv2DMatrix, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c_in _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  let f : Fin (2 * kh' + 1) → Fin (2 * kw' + 1) → Fin f_h → Fin f_w → ℝ :=
    fun u v r s =>
      if (i'.val : ℤ) + u.val - kh' = r.val ∧ (j'.val : ℤ) + v.val - kw' = s.val then
        w c_out c_in u v * x c_in r s
      else 0
  have h1 : (∑ u : Fin (2 * kh' + 1), ∑ v : Fin (2 * kw' + 1),
      w c_out c_in u v *
        paddedLookup (x c_in) ((i'.val : ℤ) + u.val - kh') ((j'.val : ℤ) + v.val - kw')) =
      ∑ u : Fin (2 * kh' + 1), ∑ v : Fin (2 * kw' + 1),
        ∑ r : Fin f_h, ∑ s : Fin f_w, f u v r s := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [paddedLookup, f]
    split_ifs with hr hs
    · let r₀ : Fin f_h := ⟨((i'.val : ℤ) + u.val - kh').toNat, by omega⟩
      let s₀ : Fin f_w := ⟨((j'.val : ℤ) + v.val - kw').toNat, by omega⟩
      rw [Finset.sum_eq_single r₀]
      · rw [Finset.sum_eq_single s₀]
        · have h1 : (i'.val : ℤ) + u.val - kh' = r₀.val := by dsimp only [r₀]; omega
          have h2 : (j'.val : ℤ) + v.val - kw' = s₀.val := by dsimp only [s₀]; omega
          simp [h1, h2]
        · intro s _ hne
          have hne' : (j'.val : ℤ) + v.val - kw' ≠ s.val := by
            intro heq; apply hne; ext; dsimp only [s₀]; omega
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ s₀) h
      · intro r _ hne
        refine Finset.sum_eq_zero fun s _ => ?_
        have hne' : (i'.val : ℤ) + u.val - kh' ≠ r.val := by
          intro heq; apply hne; ext; dsimp only [r₀]; omega
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ r₀) h
    · rw [mul_zero]
      symm
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      have hne' : (j'.val : ℤ) + v.val - kw' ≠ s.val := by omega
      simp [hne']
    · rw [mul_zero]
      symm
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      have hne' : (i'.val : ℤ) + u.val - kh' ≠ r.val := by omega
      simp [hne']
  rw [h1]
  calc
    (∑ u : Fin (2 * kh' + 1), ∑ v : Fin (2 * kw' + 1),
        ∑ r : Fin f_h, ∑ s : Fin f_w, f u v r s)
      = ∑ u : Fin (2 * kh' + 1), ∑ r : Fin f_h,
          ∑ v : Fin (2 * kw' + 1), ∑ s : Fin f_w, f u v r s :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ r : Fin f_h, ∑ u : Fin (2 * kh' + 1),
          ∑ v : Fin (2 * kw' + 1), ∑ s : Fin f_w, f u v r s :=
        Finset.sum_comm
    _ = ∑ r : Fin f_h, ∑ u : Fin (2 * kh' + 1),
          ∑ s : Fin f_w, ∑ v : Fin (2 * kw' + 1), f u v r s :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ r : Fin f_h, ∑ s : Fin f_w,
          ∑ u : Fin (2 * kh' + 1), ∑ v : Fin (2 * kw' + 1), f u v r s :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm

/-- Scaling amplitude `Δ = (n_in * k_h * k_w / 4)^{1/2}` from Algorithm 3 (`main.tex:464`). -/
noncomputable def convDelta (n_in kh' kw' : ℕ) : ℝ :=
  Real.sqrt ((n_in * (2 * kh' + 1) * (2 * kw' + 1) : ℝ) / 4)

/-- `convDelta > 0` whenever `n_in > 0` (guarding division by `Δ` in Algorithm 3 line 475). -/
theorem convDelta_pos {n_in : ℕ} (hn : 0 < n_in) (kh' kw' : ℕ) :
    0 < convDelta n_in kh' kw' := by
  rw [convDelta]
  apply Real.sqrt_pos.mpr
  have h1 : (0 : ℝ) < n_in := Nat.cast_pos.mpr hn
  have h2 : (0 : ℝ) < 2 * (kh' : ℝ) + 1 := by positivity
  have h3 : (0 : ℝ) < 2 * (kw' : ℝ) + 1 := by positivity
  positivity

/-- Periodic impulse feature map `α` of Algorithm 3 (`main.tex:467`):
`α_{r, s} = Δ` when `r % k_h = kh'` and `s % k_w = kw'`, and `0` otherwise. -/
def periodicImpulse (kh' kw' f_h f_w : ℕ) (Δ : ℝ) (r : Fin f_h) (s : Fin f_w) : ℝ :=
  if r.val % (2 * kh' + 1) = kh' ∧ s.val % (2 * kw' + 1) = kw' then Δ else 0

/-- Exact equivalence between `r % (2 * k' + 1) = k'` and Algorithm 3's signed-remainder test
`(r - k') % (2 * k' + 1) = 0` (`main.tex:467`). -/
theorem periodicImpulse_cond_iff_zmod (k' r : ℕ) :
    ((r : ℤ) - k') % (2 * k' + 1 : ℤ) = 0 ↔ r % (2 * k' + 1) = k' := by
  have hdm : (r : ℤ) = (2 * (k' : ℤ) + 1) * (r / (2 * k' + 1) : ℕ) + (r % (2 * k' + 1) : ℕ) := by
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.div_add_mod r (2 * k' + 1))
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
    linarith
  have hlt : r % (2 * k' + 1) < 2 * k' + 1 := Nat.mod_lt r (by omega)
  have hred : ((r : ℤ) - k') % (2 * k' + 1 : ℤ) =
      ((r % (2 * k' + 1) : ℕ) - (k' : ℤ)) % (2 * k' + 1 : ℤ) := by
    have hsplit : (r : ℤ) - k' =
        (2 * (k' : ℤ) + 1) * (r / (2 * k' + 1) : ℕ) + ((r % (2 * k' + 1) : ℕ) - (k' : ℤ)) := by
      linarith
    rw [hsplit, Int.mul_add_emod_self_left]
  rw [hred]
  constructor
  · intro h0
    obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero h0
    have hlow : -(2 * (k' : ℤ) + 1) < (2 * (k' : ℤ) + 1) * t := by omega
    have hhigh : (2 * (k' : ℤ) + 1) * t < 2 * (k' : ℤ) + 1 := by omega
    have ht0 : t = 0 := by nlinarith
    rw [ht0, mul_zero] at ht
    omega
  · intro h
    rw [h, sub_self, Int.zero_emod]

/-- Single-channel input tensor equal to `α` on channel `c_in` and `0` elsewhere
(`main.tex:468`). -/
def singleChannelInput {n_in f_h f_w : ℕ} (c_in : Fin n_in) (α : Fin f_h → Fin f_w → ℝ) :
    Fin n_in → Fin f_h → Fin f_w → ℝ :=
  fun c r s => if c = c_in then α r s else 0

/-- Periodic output batch condition of Algorithm 3 (`main.tex:473`):
`(i' - k + 1 + u) % k = 0` written over `ℕ` as `(i' + u + 1) % (2 * k' + 1) = 0`. -/
def convBatchCond (k' i' u : ℕ) : Prop :=
  (i' + u + 1) % (2 * k' + 1) = 0

/-- Exact equivalence between `convBatchCond` and Algorithm 3 line 473's signed modulo condition
`(i' - k + 1 + u) % k = 0` for `k = 2 * k' + 1`. -/
theorem convBatchCond_iff_zmod (k' i' u : ℕ) :
    ((i' : ℤ) - (2 * k' + 1) + 1 + u) % (2 * k' + 1 : ℤ) = 0 ↔ convBatchCond k' i' u := by
  rw [convBatchCond]
  have hrewrite : (i' : ℤ) - (2 * k' + 1) + 1 + u =
      ((i' + u + 1 : ℕ) : ℤ) + (2 * (k' : ℤ) + 1) * (-1) := by push_cast; ring
  rw [hrewrite, Int.add_mul_emod_self_left]
  have hdm : ((i' + u + 1 : ℕ) : ℤ) =
      (2 * (k' : ℤ) + 1) * ((i' + u + 1) / (2 * k' + 1) : ℕ) +
        ((i' + u + 1) % (2 * k' + 1) : ℕ) := by
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.div_add_mod (i' + u + 1) (2 * k' + 1))
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
    linarith
  have hlt : (i' + u + 1) % (2 * k' + 1) < 2 * k' + 1 := Nat.mod_lt _ (by omega)
  rw [hdm, Int.mul_add_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega)]
  exact Int.natCast_eq_zero

private lemma unique_periodic_hit {k' f i' u : ℕ} (hu : u < 2 * k' + 1)
    (hcond : convBatchCond k' i' u) (hint : i' + u < f + k') :
    0 ≤ (i' : ℤ) + u - k' ∧
    (i' : ℤ) + u - k' < f ∧
    (((i' : ℤ) + u - k').toNat) % (2 * k' + 1) = k' ∧
    ∀ u' : Fin (2 * k' + 1),
      (0 ≤ (i' : ℤ) + u'.val - k' ∧
        (((i' : ℤ) + u'.val - k').toNat) % (2 * k' + 1) = k') → u'.val = u := by
  rw [convBatchCond] at hcond
  obtain ⟨q, hq⟩ := Nat.dvd_iff_mod_eq_zero.mpr hcond
  have hqpos : 1 ≤ q := by
    rcases q with _ | q
    · simp at hq
    · omega
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have hiu : i' + u = (2 * k' + 1) * q' + 2 * k' := by
    have : (2 * k' + 1) * (q' + 1) = (2 * k' + 1) * q' + 2 * k' + 1 := by ring
    omega
  have hge : 0 ≤ (i' : ℤ) + u - k' := by omega
  have hlt : (i' : ℤ) + u - k' < f := by omega
  have htoNat : ((i' : ℤ) + u - k').toNat = (2 * k' + 1) * q' + k' := by omega
  have hmod : (((i' : ℤ) + u - k').toNat) % (2 * k' + 1) = k' := by
    rw [htoNat, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hge, hlt, hmod, fun u' ⟨hge', hmod'⟩ => ?_⟩
  let m := ((i' : ℤ) + u'.val - k').toNat
  have hm_eq : m + k' = i' + u'.val := by omega
  have hm_dm : (2 * k' + 1) * (m / (2 * k' + 1)) + k' = m := by
    have := Nat.div_add_mod m (2 * k' + 1)
    rw [hmod'] at this
    exact this
  have hlin : (2 * k' + 1) * (m / (2 * k' + 1)) + u = (2 * k' + 1) * q' + u'.val := by omega
  have hu' : u'.val < 2 * k' + 1 := u'.isLt
  have hpq : m / (2 * k' + 1) = q' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have : m / (2 * k' + 1) + 1 ≤ q' := hlt'
      nlinarith
    · have : q' + 1 ≤ m / (2 * k' + 1) := hgt'
      nlinarith
  rw [hpq] at hlin
  omega

/-- **Algorithm 3 Periodic Convolution Output Theorem** (`main.tex:467-475`):
on the periodic impulse input `singleChannelInput c_in (periodicImpulse kh' kw' f_h f_w Δ)`,
every interior output index `(i', j')` in the Algorithm 3 batch `β(c_out, i, j)` (i.e. satisfying
`convBatchCond` and the zero-padding interior bounds `i' + i < f_h + kh'` and
`j' + j < f_w + kw'`) has the exact uniform value `b c_out + w c_out c_in i j * Δ`. -/
theorem conv2D_periodic_output_eq {n_out n_in f_h f_w kh' kw' : ℕ}
    (w : Fin n_out → Fin n_in → Fin (2 * kh' + 1) → Fin (2 * kw' + 1) → ℝ)
    (b : Fin n_out → ℝ) (Δ : ℝ)
    (c_out : Fin n_out) (c_in : Fin n_in)
    (i : Fin (2 * kh' + 1)) (j : Fin (2 * kw' + 1))
    (i' : Fin f_h) (j' : Fin f_w)
    (hcond_h : convBatchCond kh' i'.val i.val)
    (hcond_w : convBatchCond kw' j'.val j.val)
    (hint_h : i'.val + i.val < f_h + kh')
    (hint_w : j'.val + j.val < f_w + kw') :
    conv2D w b (singleChannelInput c_in (periodicImpulse kh' kw' f_h f_w Δ)) c_out i' j' =
      b c_out + w c_out c_in i j * Δ := by
  obtain ⟨hge_h, hlt_h, hmod_h, huniq_h⟩ := unique_periodic_hit i.isLt hcond_h hint_h
  obtain ⟨hge_w, hlt_w, hmod_w, huniq_w⟩ := unique_periodic_hit j.isLt hcond_w hint_w
  rw [conv2D]
  congr 1
  rw [Finset.sum_eq_single c_in]
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp only [paddedLookup, hge_h, hlt_h, hge_w, hlt_w, and_self, ↓reduceDIte,
          singleChannelInput, ↓reduceIte, periodicImpulse, hmod_h, hmod_w]
      · intro v _ hv
        simp only [paddedLookup, singleChannelInput, ↓reduceIte, periodicImpulse]
        split_ifs with hr hs hmod
        · exact absurd (Fin.ext (huniq_w v ⟨hs.1, hmod.2⟩)) hv
        · ring
        · ring
        · ring
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      simp only [paddedLookup, singleChannelInput, ↓reduceIte, periodicImpulse]
      split_ifs with hr hs hmod
      · exact absurd (Fin.ext (huniq_h u ⟨hr.1, hmod.1⟩)) hu
      · ring
      · ring
      · ring
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro c _ hc
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    have hpad0 : paddedLookup (singleChannelInput c_in (periodicImpulse kh' kw' f_h f_w Δ) c)
        ((i'.val : ℤ) + u.val - kh') ((j'.val : ℤ) + v.val - kw') = 0 := by
      simp [paddedLookup, singleChannelInput, hc]
    rw [hpad0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ c_in) h

/-- **Algorithm 3 Exact Weight Recovery Formula** (`main.tex:475`):
dividing `(y - b c_out)` by `Δ ≠ 0` recovers the exact kernel entry `w c_out c_in i j`. -/
theorem conv2D_extract_weight_eq {n_out n_in f_h f_w kh' kw' : ℕ}
    (w : Fin n_out → Fin n_in → Fin (2 * kh' + 1) → Fin (2 * kw' + 1) → ℝ)
    (b : Fin n_out → ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0)
    (c_out : Fin n_out) (c_in : Fin n_in)
    (i : Fin (2 * kh' + 1)) (j : Fin (2 * kw' + 1))
    (i' : Fin f_h) (j' : Fin f_w)
    (hcond_h : convBatchCond kh' i'.val i.val)
    (hcond_w : convBatchCond kw' j'.val j.val)
    (hint_h : i'.val + i.val < f_h + kh')
    (hint_w : j'.val + j.val < f_w + kw') :
    (conv2D w b (singleChannelInput c_in (periodicImpulse kh' kw' f_h f_w Δ)) c_out i' j' -
      b c_out) / Δ = w c_out c_in i j := by
  rw [conv2D_periodic_output_eq w b Δ c_out c_in i j i' j' hcond_h hcond_w hint_h hint_w,
    add_sub_cancel_left]
  exact mul_div_cancel_right₀ _ hΔ

/-- **Sharp Necessary-and-Sufficient Dimension Condition for Algorithm 3 Line 473**:
every index `i' ∈ Fin f` satisfying `convBatchCond k' i' u` automatically lies in the interior
(`i' + u < f + k'`, zero boundary zero-padding mismatch) for every kernel coordinate `u` if and
only if `f % (2 * k' + 1) = 0 ∨ k' < f % (2 * k' + 1)`. -/
theorem convBatch_all_interior_iff (k' f : ℕ) :
    (∀ (i' : Fin f) (u : Fin (2 * k' + 1)), convBatchCond k' i'.val u.val → i'.val + u.val < f + k')
      ↔ (f % (2 * k' + 1) = 0 ∨ k' < f % (2 * k' + 1)) := by
  have hdm : (2 * k' + 1) * (f / (2 * k' + 1)) + f % (2 * k' + 1) = f :=
    Nat.div_add_mod f (2 * k' + 1)
  have hmod_lt : f % (2 * k' + 1) < 2 * k' + 1 := Nat.mod_lt f (by omega)
  constructor
  · intro hall
    by_contra h
    push Not at h
    rcases h with ⟨hrem_ne, hrem_le⟩
    have hlt_i' : (2 * k' + 1) * (f / (2 * k' + 1)) < f := by omega
    let i' : Fin f := ⟨(2 * k' + 1) * (f / (2 * k' + 1)), hlt_i'⟩
    let u : Fin (2 * k' + 1) := ⟨2 * k', by omega⟩
    have hcond : convBatchCond k' i'.val u.val := by
      rw [convBatchCond]
      change ((2 * k' + 1) * (f / (2 * k' + 1)) + 2 * k' + 1) % (2 * k' + 1) = 0
      have : (2 * k' + 1) * (f / (2 * k' + 1)) + 2 * k' + 1 =
          (2 * k' + 1) * (f / (2 * k' + 1) + 1) := by ring
      rw [this, Nat.mul_mod_right]
    have hint := hall i' u hcond
    change (2 * k' + 1) * (f / (2 * k' + 1)) + 2 * k' < f + k' at hint
    omega
  · rintro hrem i' u hcond
    rw [convBatchCond] at hcond
    obtain ⟨q, hq⟩ := Nat.dvd_iff_mod_eq_zero.mpr hcond
    have hqpos : 1 ≤ q := by
      rcases q with _ | q
      · simp at hq
      · omega
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have hiu : i'.val + u.val = (2 * k' + 1) * q' + 2 * k' := by
      have : (2 * k' + 1) * (q' + 1) = (2 * k' + 1) * q' + 2 * k' + 1 := by ring
      omega
    have hq'_bound : (2 * k' + 1) * q' ≤ i'.val := by
      have := u.isLt; omega
    have hq'_lt_f : (2 * k' + 1) * q' < f := lt_of_le_of_lt hq'_bound i'.isLt
    rcases hrem with hzero | hgt
    · have hq'_lt : q' < f / (2 * k' + 1) := by nlinarith
      have hq'_le : q' + 1 ≤ f / (2 * k' + 1) := hq'_lt
      have : (2 * k' + 1) * (q' + 1) ≤ (2 * k' + 1) * (f / (2 * k' + 1)) :=
        Nat.mul_le_mul_left _ hq'_le
      omega
    · have hq'_le : q' ≤ f / (2 * k' + 1) := by nlinarith
      have : (2 * k' + 1) * q' ≤ (2 * k' + 1) * (f / (2 * k' + 1)) :=
        Nat.mul_le_mul_left _ hq'_le
      omega

/-- Whenever the feature map is at least as large as the kernel (`2 * kh' + 1 ≤ f_h`,
`2 * kw' + 1 ≤ f_w`), the interior batch for every kernel offset `(i, j)` is nonempty. -/
theorem convBatch_interior_nonempty {f_h f_w kh' kw' : ℕ}
    (hh : 2 * kh' + 1 ≤ f_h) (hw : 2 * kw' + 1 ≤ f_w)
    (i : Fin (2 * kh' + 1)) (j : Fin (2 * kw' + 1)) :
    ∃ (i' : Fin f_h) (j' : Fin f_w),
      convBatchCond kh' i'.val i.val ∧ convBatchCond kw' j'.val j.val ∧
      i'.val + i.val < f_h + kh' ∧ j'.val + j.val < f_w + kw' := by
  refine ⟨⟨2 * kh' - i.val, by omega⟩, ⟨2 * kw' - j.val, by omega⟩, ?_, ?_, ?_, ?_⟩
  · rw [convBatchCond]
    have hsum : 2 * kh' - i.val + i.val + 1 = 2 * kh' + 1 := by omega
    change (2 * kh' - i.val + i.val + 1) % (2 * kh' + 1) = 0
    rw [hsum, Nat.mod_self]
  · rw [convBatchCond]
    have hsum : 2 * kw' - j.val + j.val + 1 = 2 * kw' + 1 := by omega
    change (2 * kw' - j.val + j.val + 1) % (2 * kw' + 1) = 0
    rw [hsum, Nat.mod_self]
  · dsimp only; omega
  · dsimp only; omega

/-- **Boundary-Padding Counterexample to Unfiltered Algorithm 3 Line 473**:
for a `3 × 1` kernel (`kh' = 1`, `kw' = 0`) on a `4 × 1` feature map (`f_h = 4`, where
`4 % 3 = 1 ∈ {1, ..., kh'}`), both `i' = 0` and `i' = 3` satisfy Algorithm 3 line 473's condition
for kernel row `i = 2`, yet zero-padding produces output `1` at `i' = 0` and output `0` at
`i' = 3` (so the unfiltered batch `β` is not uniform). -/
theorem convBatch_boundary_counterexample :
    let w : Fin 1 → Fin 1 → Fin (2 * 1 + 1) → Fin (2 * 0 + 1) → ℝ :=
      fun _ _ u _ => if u = ⟨2, by norm_num⟩ then 1 else 0
    let b : Fin 1 → ℝ := fun _ => 0
    let x := singleChannelInput (n_in := 1) (f_h := 4) (f_w := 1) 0 (periodicImpulse 1 0 4 1 1)
    convBatchCond 1 (0 : Fin 4).val (2 : Fin 3).val ∧
    convBatchCond 1 (3 : Fin 4).val (2 : Fin 3).val ∧
    conv2D (kh' := 1) (kw' := 0) w b x 0 ⟨0, by norm_num⟩ 0 = 1 ∧
    conv2D (kh' := 1) (kw' := 0) w b x 0 ⟨3, by norm_num⟩ 0 = 0 := by
  intro w b x
  refine ⟨by rw [convBatchCond]; decide, by rw [convBatchCond]; decide, ?_, ?_⟩
  · have h := conv2D_periodic_output_eq (n_out := 1) (n_in := 1) (f_h := 4) (f_w := 1)
      (kh' := 1) (kw' := 0) w b 1 0 0 ⟨2, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩
      ⟨0, by norm_num⟩ (by rw [convBatchCond]; decide) (by rw [convBatchCond]; decide)
      (by decide) (by decide)
    simpa [w, b, x] using h
  · rw [conv2D]
    change b 0 + ∑ c_in : Fin 1, ∑ u : Fin 3, ∑ v : Fin 1,
      w 0 c_in u v * paddedLookup (x c_in) ((3 : ℤ) + u.val - 1) ((0 : ℤ) + v.val - 0) = 0
    simp only [Fin.sum_univ_one, Fin.sum_univ_three]
    have h0 : w 0 0 (0 : Fin 3) (0 : Fin 1) = 0 := by simp [w]
    have h1 : w 0 0 (1 : Fin 3) (0 : Fin 1) = 0 := by simp [w]
    have h2 : w 0 0 (2 : Fin 3) (0 : Fin 1) = 1 := by simp [w]
    have hb : b 0 = 0 := rfl
    have hpad : paddedLookup (x 0) ((3 : ℤ) + (2 : Fin 3).val - 1)
        ((0 : ℤ) + (0 : Fin 1).val - 0) = 0 := by
      simp [paddedLookup]
    rw [hb, h0, h1, h2, hpad]
    ring

/-! ### Section 4.4: Last Linear Layer Extraction & Exact Identifiability
(`main.tex:425-437`) -/

/-- Shifted logit map `y_last(x, δy) = w *ᵥ x + b + δy` of the last FC layer
(`main.tex:427-436`). -/
def lastLayerLogits {n₀ n₁ : ℕ}
    (p : Matrix (Fin n₁) (Fin n₀) ℝ × (Fin n₁ → ℝ))
    (q : (Fin n₀ → ℝ) × (Fin n₁ → ℝ)) : Fin n₁ → ℝ :=
  p.1.mulVec q.1 + p.2 + q.2

/-- Label-only shifted classifier `C(x, δy) = argmax(w *ᵥ x + b + δy)` of the last FC layer
(`main.tex:427-436`). -/
noncomputable def lastLayerClassifier {n₀ n₁ : ℕ} [NeZero n₁]
    (p : Matrix (Fin n₁) (Fin n₀) ℝ × (Fin n₁ → ℝ))
    (q : (Fin n₀ → ℝ) × (Fin n₁ → ℝ)) : Fin n₁ :=
  argmax (lastLayerLogits p q)

/-- **Last-Layer Bias Difference Equation** (`main.tex:429`):
at `x_last = 0`, any critical shift `δy*` between classes `c₁` and `c₂` satisfies
`b_{c₁} + δy*_{c₁} = b_{c₂} + δy*_{c₂}`. -/
theorem lastLayer_bias_diff {n₀ n₁ : ℕ}
    (w : Matrix (Fin n₁) (Fin n₀) ℝ) (b δy : Fin n₁ → ℝ) {c₁ c₂ : Fin n₁}
    (hcrit : IsWeakCriticalLogits (lastLayerLogits (w, b) (0, δy)) c₁ c₂) :
    b c₁ + δy c₁ = b c₂ + δy c₂ := by
  have heq := ((isWeakCriticalLogits_iff _ c₁ c₂).mp hcrit).2.1
  simpa [lastLayerLogits] using heq

/-- **Last-Layer Bias Uniqueness up to One Additive Constant** (`main.tex:431`):
for any connected relation `R` on `Fin n₁` (in particular, a spanning tree of `n₁ - 1` class
pairs), pairwise bias differences along `R` determine `b` up to a single additive constant `γ`. -/
theorem lastLayer_bias_unique_of_connected {n₁ : ℕ} [NeZero n₁]
    {R : Fin n₁ → Fin n₁ → Prop} (hconn : ∀ c₁ c₂, Relation.EqvGen R c₁ c₂)
    {b b' : Fin n₁ → ℝ} (hdiff : ∀ c₁ c₂, R c₁ c₂ → b' c₁ - b' c₂ = b c₁ - b c₂) :
    ∃ γ : ℝ, ∀ c, b' c = b c + γ := by
  have hrel : ∀ c₁ c₂, Relation.EqvGen R c₁ c₂ → b' c₁ - b c₁ = b' c₂ - b c₂ := by
    intro c₁ c₂ h
    induction h with
    | rel x y hxy => linarith [hdiff x y hxy]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  refine ⟨b' 0 - b 0, fun c => ?_⟩
  linarith [hrel c 0 (hconn c 0)]

/-- **Explicit Last-Layer Bias Reconstruction from `n₁ - 1` Critical Shifts** (`main.tex:429-431`):
fixing a reference class `c₀` and critical shifts `δy(c)` between `c` and `c₀` at `x = 0`,
`b̂(c) := δy(c) c₀ - δy(c) c` recovers `b` up to the additive constant `-b c₀`. -/
theorem extractLastBias_eq {n₀ n₁ : ℕ}
    (w : Matrix (Fin n₁) (Fin n₀) ℝ) (b : Fin n₁ → ℝ) (c₀ : Fin n₁)
    (δy : Fin n₁ → Fin n₁ → ℝ)
    (hcrit : ∀ c, c ≠ c₀ → IsWeakCriticalLogits (lastLayerLogits (w, b) (0, δy c)) c c₀) :
    ∀ c, (if c = c₀ then (0 : ℝ) else δy c c₀ - δy c c) = b c + (-b c₀) := by
  intro c
  by_cases hc : c = c₀
  · subst hc; simp
  · simp only [hc, ↓reduceIte]
    linarith [lastLayer_bias_diff w b (δy c) (hcrit c hc)]

/-- **Last-Layer Weight Difference Equation** (`main.tex:433-434`):
at `x_last = Δ • e_{i₀}` (`Δ ≠ 0`), any critical shift `δy*` between classes `c₁` and `c₂`
satisfies `w_{c₁, i₀} - w_{c₂, i₀} = ((b_{c₂} - b_{c₁}) + δy*_{c₂} - δy*_{c₁}) / Δ`. -/
theorem lastLayer_weight_diff {n₀ n₁ : ℕ}
    (w : Matrix (Fin n₁) (Fin n₀) ℝ) (b δy : Fin n₁ → ℝ)
    (i₀ : Fin n₀) {Δ : ℝ} (hΔ : Δ ≠ 0) {c₁ c₂ : Fin n₁}
    (hcrit : IsWeakCriticalLogits
      (lastLayerLogits (w, b) (fun i => if i = i₀ then Δ else 0, δy)) c₁ c₂) :
    w c₁ i₀ - w c₂ i₀ = ((b c₂ - b c₁) + δy c₂ - δy c₁) / Δ := by
  have heq := ((isWeakCriticalLogits_iff _ c₁ c₂).mp hcrit).2.1
  simp only [lastLayerLogits, Pi.add_apply, Matrix.mulVec, dotProduct, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heq
  rw [eq_div_iff hΔ]
  linarith

/-- **Last-Layer Weight Uniqueness up to `n₀` Column-Wise Additive Constants** (`main.tex:436`):
across all `n₀` input features `i₀`, pairwise weight differences along any connected relation on
`Fin n₁` determine `w` up to `n₀` additive constants `γ : Fin n₀ → ℝ`. -/
theorem lastLayer_weight_unique_up_to_const {n₀ n₁ : ℕ} [NeZero n₁]
    {R : Fin n₁ → Fin n₁ → Prop} (hconn : ∀ c₁ c₂, Relation.EqvGen R c₁ c₂)
    {w w' : Matrix (Fin n₁) (Fin n₀) ℝ}
    (hdiff : ∀ i₀ c₁ c₂, R c₁ c₂ → w' c₁ i₀ - w' c₂ i₀ = w c₁ i₀ - w c₂ i₀) :
    ∃ γ : Fin n₀ → ℝ, ∀ c i₀, w' c i₀ = w c i₀ + γ i₀ := by
  have hcol : ∀ i₀ : Fin n₀, ∃ γ : ℝ, ∀ c, w' c i₀ = w c i₀ + γ := fun i₀ =>
    lastLayer_bias_unique_of_connected hconn (hdiff i₀)
  choose γ hγ using hcol
  exact ⟨γ, fun c i₀ => hγ i₀ c⟩

/-- Additive-shift equivalence relation on last-layer parameters `(w, b)` (`main.tex:431, 436`):
`(w, b) ≈ (w', b')` iff `b' = b + β·1` and `w'_{c, i} = w_{c, i} + γ_i` for some `β : ℝ` and
`γ : Fin n₀ → ℝ`. -/
def lastLayerSetoid (n₀ n₁ : ℕ) :
    Setoid (Matrix (Fin n₁) (Fin n₀) ℝ × (Fin n₁ → ℝ)) where
  r p₁ p₂ :=
    (∃ β : ℝ, ∀ c, p₂.2 c = p₁.2 c + β) ∧
    (∃ γ : Fin n₀ → ℝ, ∀ c i, p₂.1 c i = p₁.1 c i + γ i)
  iseqv :=
    { refl := fun _ => ⟨⟨0, fun _ => by ring⟩, ⟨0, fun _ _ => by simp⟩⟩
      symm := fun ⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩ =>
        ⟨⟨-β, fun c => by linarith [hβ c]⟩, ⟨-γ, fun c i => by simp [hγ c i]⟩⟩
      trans := fun ⟨⟨β₁, hβ₁⟩, ⟨γ₁, hγ₁⟩⟩ ⟨⟨β₂, hβ₂⟩, ⟨γ₂, hγ₂⟩⟩ =>
        ⟨⟨β₁ + β₂, fun c => by linarith [hβ₁ c, hβ₂ c]⟩,
         ⟨γ₁ + γ₂, fun c i => by simp [hγ₁ c i, hγ₂ c i, add_assoc]⟩⟩ }

/-- Characterization of `lastLayerSetoid`. -/
theorem lastLayerSetoid_iff {n₀ n₁ : ℕ}
    (p₁ p₂ : Matrix (Fin n₁) (Fin n₀) ℝ × (Fin n₁ → ℝ)) :
    (lastLayerSetoid n₀ n₁).r p₁ p₂ ↔
      (∃ β : ℝ, ∀ c, p₂.2 c = p₁.2 c + β) ∧
      (∃ γ : Fin n₀ → ℝ, ∀ c i, p₂.1 c i = p₁.1 c i + γ i) := by
  rfl

/-- **Exact Label-Only Identifiability Theorem for the Last Layer** (`main.tex:436`):
two last-layer parameter pairs `(w₁, b₁)` and `(w₂, b₂)` induce the exact same shifted-inference
class-label function `C(x, δy)` if and only if they differ by a single additive bias constant
`β : ℝ` and `n₀` column-wise additive weight constants `γ : Fin n₀ → ℝ`. -/
theorem lastLayer_parameterSetoid_iff {n₀ n₁ : ℕ} [NeZero n₁]
    (p₁ p₂ : Matrix (Fin n₁) (Fin n₀) ℝ × (Fin n₁ → ℝ)) :
    parameterSetoid (lastLayerClassifier (n₀ := n₀) (n₁ := n₁)) p₁ p₂ ↔
      (lastLayerSetoid n₀ n₁).r p₁ p₂ := by
  rw [parameterSetoid_iff, lastLayerSetoid_iff]
  constructor
  · intro heq
    -- Step 1: For every `x` and `c₁, c₂`, pairwise logit differences must coincide.
    have hdiff_all : ∀ (x : Fin n₀ → ℝ) (c₁ c₂ : Fin n₁),
        (p₁.1.mulVec x + p₁.2) c₁ - (p₁.1.mulVec x + p₁.2) c₂ =
          (p₂.1.mulVec x + p₂.2) c₁ - (p₂.1.mulVec x + p₂.2) c₂ := by
      intro x c₁ c₂
      by_cases h12 : c₁ = c₂
      · subst h12; ring
      · have hle : ∀ (q₁ q₂ : Matrix (Fin n₁) (Fin n₀) ℝ × (Fin n₁ → ℝ)),
            lastLayerClassifier q₁ = lastLayerClassifier q₂ →
            (q₁.1.mulVec x + q₁.2) c₁ - (q₁.1.mulVec x + q₁.2) c₂ ≤
              (q₂.1.mulVec x + q₂.2) c₁ - (q₂.1.mulVec x + q₂.2) c₂ := by
          intro q₁ q₂ hq
          let a₁ := q₁.1.mulVec x + q₁.2
          let a₂ := q₂.1.mulVec x + q₂.2
          refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
          let δy : Fin n₁ → ℝ := fun c =>
            if c = c₁ then 0
            else if c = c₂ then t
            else min (-a₁ c) (-a₂ c) + min (a₁ c₁) (a₂ c₁) - 1
          have hmax₁ : lastLayerClassifier q₁ (x, δy) = c₁ := by
            rw [lastLayerClassifier]
            apply argmax_eq_of_strict_max
            intro c hc
            simp only [lastLayerLogits, Pi.add_apply]
            change a₁ c + δy c < a₁ c₁ + δy c₁
            have hδ1 : δy c₁ = 0 := by simp [δy]
            rw [hδ1, add_zero]
            by_cases hc2 : c = c₂
            · subst hc2
              have hδ2 : δy c = t := by simp [δy, hc]
              rw [hδ2]; linarith
            · have hδc : δy c = min (-a₁ c) (-a₂ c) + min (a₁ c₁) (a₂ c₁) - 1 := by
                simp [δy, hc, hc2]
              rw [hδc]
              have h1 : min (-a₁ c) (-a₂ c) ≤ -a₁ c := min_le_left _ _
              have h2 : min (a₁ c₁) (a₂ c₁) ≤ a₁ c₁ := min_le_left _ _
              linarith
          have hmax₂ : lastLayerClassifier q₂ (x, δy) = c₁ := by
            rw [← hq]; exact hmax₁
          have hspec := argmax_spec (lastLayerLogits q₂ (x, δy)) c₂
          change lastLayerLogits q₂ (x, δy) c₂ ≤
            lastLayerLogits q₂ (x, δy) (lastLayerClassifier q₂ (x, δy)) at hspec
          rw [hmax₂] at hspec
          have hδ1 : δy c₁ = 0 := by simp [δy]
          have hδ2 : δy c₂ = t := by simp [δy, Ne.symm h12]
          simp only [lastLayerLogits, Pi.add_apply] at hspec
          change a₂ c₂ + δy c₂ ≤ a₂ c₁ + δy c₁ at hspec
          rw [hδ1, hδ2, add_zero] at hspec
          linarith
        exact le_antisymm (hle p₁ p₂ heq) (hle p₂ p₁ heq.symm)
    -- Step 2: Set `x = 0` to extract `β`.
    have hβ : ∀ c, p₂.2 c = p₁.2 c + (p₂.2 0 - p₁.2 0) := by
      intro c
      have h0 := hdiff_all 0 c 0
      simp only [Matrix.mulVec_zero, zero_add] at h0
      linarith
    -- Step 3: Set `x = e_i` to extract `γ i`.
    have hγ : ∀ c i, p₂.1 c i = p₁.1 c i + (p₂.1 0 i - p₁.1 0 i) := by
      intro c i
      have hi := hdiff_all (fun r => if r = i then 1 else 0) c 0
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
      linarith [hβ c]
    exact ⟨⟨p₂.2 0 - p₁.2 0, hβ⟩, ⟨fun i => p₂.1 0 i - p₁.1 0 i, hγ⟩⟩
  · rintro ⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩
    ext ⟨x, δy⟩
    simp only [lastLayerClassifier]
    have hshift : lastLayerLogits p₂ (x, δy) =
        fun c => lastLayerLogits p₁ (x, δy) c + ((∑ i : Fin n₀, γ i * x i) + β) := by
      ext c
      simp only [lastLayerLogits, Pi.add_apply, Matrix.mulVec, dotProduct, hβ c, hγ c,
        add_mul, Finset.sum_add_distrib]
      ring
    rw [hshift, argmax_add_const]

/-- **Canonical `TauCeti.Neuromanifold.IdentifiableAt` Formulation for the Last Layer**
(`main.tex:436`):
every last-layer parameter pair `(w, b)` is identifiable up to `lastLayerSetoid n₀ n₁` from
label-only shifted queries. -/
theorem lastLayer_identifiableAt {n₀ n₁ : ℕ} [NeZero n₁]
    (p : Matrix (Fin n₁) (Fin n₀) ℝ × (Fin n₁ → ℝ)) :
    IdentifiableAt (lastLayerClassifier (n₀ := n₀) (n₁ := n₁)) (lastLayerSetoid n₀ n₁) p := by
  rw [identifiableAt_iff]
  intro v
  rw [← parameterSetoid_iff, lastLayer_parameterSetoid_iff]

/-- Linear subspace of unidentifiable last-layer perturbations `(w, b)` (constant along every
column of `w` and constant across all entries of `b`, `main.tex:431, 436`). -/
def lastLayerKernel (n₀ n₁ : ℕ) :
    Submodule ℝ (Matrix (Fin n₁) (Fin n₀) ℝ × (Fin n₁ → ℝ)) where
  carrier := { p | (∃ β : ℝ, ∀ c, p.2 c = β) ∧ (∃ γ : Fin n₀ → ℝ, ∀ c i, p.1 c i = γ i) }
  add_mem' := fun ⟨⟨β₁, hβ₁⟩, ⟨γ₁, hγ₁⟩⟩ ⟨⟨β₂, hβ₂⟩, ⟨γ₂, hγ₂⟩⟩ =>
    ⟨⟨β₁ + β₂, fun c => by simp [hβ₁ c, hβ₂ c]⟩,
     ⟨γ₁ + γ₂, fun c i => by simp [hγ₁ c i, hγ₂ c i]⟩⟩
  zero_mem' := ⟨⟨0, fun _ => rfl⟩, ⟨0, fun _ _ => rfl⟩⟩
  smul_mem' := fun a _ ⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩ =>
    ⟨⟨a * β, fun c => by simp [hβ c]⟩,
     ⟨a • γ, fun c i => by simp [hγ c i]⟩⟩

/-- **Exact Unidentifiable Degrees of Freedom** (`main.tex:431, 436`):
for `n₁ > 0` classes and `n₀` input features, the unidentifiable last-layer kernel has exact
dimension `n₀ + 1` (`1` additive bias constant plus `n₀` column-wise weight constants). -/
theorem finrank_lastLayerKernel (n₀ n₁ : ℕ) [NeZero n₁] :
    Module.finrank ℝ (lastLayerKernel n₀ n₁) = n₀ + 1 := by
  let e : ((Fin n₀ → ℝ) × ℝ) ≃ₗ[ℝ] lastLayerKernel n₀ n₁ :=
    { toFun := fun q =>
        ⟨(Matrix.of fun _ i => q.1 i, fun _ => q.2),
          ⟨⟨q.2, fun _ => rfl⟩, ⟨q.1, fun _ _ => rfl⟩⟩⟩
      map_add' := fun _ _ => by ext <;> rfl
      map_smul' := fun _ _ => by ext <;> rfl
      invFun := fun p => (fun i => p.1.1 0 i, p.1.2 0)
      left_inv := fun ⟨γ, β⟩ => by ext <;> rfl
      right_inv := fun ⟨⟨w, b⟩, ⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩⟩ => by
        apply Subtype.ext
        apply Prod.ext
        · ext c i
          exact (hγ 0 i).trans (hγ c i).symm
        · ext c
          exact (hβ 0).trans (hβ c).symm }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    Fintype.card_fin]

/-- **Exact Identifiable Degrees of Freedom** (`main.tex:431, 436`):
for `n₁ > 0` classes and `n₀` input features, the identifiable quotient space of last-layer
parameters has exact dimension `(n₁ - 1) * (n₀ + 1) = (n₁ - 1) + (n₁ - 1) * n₀`. -/
theorem finrank_lastLayerQuotient (n₀ n₁ : ℕ) [NeZero n₁] :
    Module.finrank ℝ ((Matrix (Fin n₁) (Fin n₀) ℝ × (Fin n₁ → ℝ)) ⧸ lastLayerKernel n₀ n₁) =
      (n₁ - 1) * (n₀ + 1) := by
  have hsum := Submodule.finrank_quotient_add_finrank (lastLayerKernel n₀ n₁)
  have htot : Module.finrank ℝ (Matrix (Fin n₁) (Fin n₀) ℝ × (Fin n₁ → ℝ)) =
      n₁ * (n₀ + 1) := by
    rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_pi, Module.finrank_self,
      Fintype.card_fin, Fintype.card_fin]
    ring
  rw [finrank_lastLayerKernel, htot] at hsum
  have hpos : 1 ≤ n₁ := Nat.pos_of_ne_zero (NeZero.ne n₁)
  zify [hpos] at hsum ⊢
  linarith

/-! ### Unconditional Non-Degenerate End-to-End Witnesses -/

/-- Concrete non-degenerate 2-layer ReLU network (`inDim = 2`, `hiddenDim = 2`, `numClasses = 3`,
nonzero weights and biases) for end-to-end verification of Algorithm 2 and linear-layer
extraction. Marked `abbrev` so layer dimensions reduce definitionally in witness signatures. -/
abbrev witnessReLUNet : HybridNet where
  inDim := 2
  numHidden := 1
  preDim := fun ℓ => match ℓ with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3
  postDim := fun ℓ => match ℓ with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3
  numClasses_pos := by decide
  wIn := fun ℓ =>
    match ℓ with
    | ⟨0, _⟩ => Matrix.of ![![2, -1], ![-1, 3]]
    | ⟨1, _⟩ => 0
  wPrev := fun ℓ k h =>
    match ℓ, k, h with
    | ⟨1, _⟩, ⟨0, _⟩, _ => Matrix.of ![![1, 0], ![0, 1], ![-1, -1]]
    | ⟨0, _⟩, ⟨_, _⟩, h => (Fin.not_lt_zero _ h).elim
    | ⟨1, _⟩, ⟨1, _⟩, h => (lt_irrefl _ h).elim
  bias := fun ℓ =>
    match ℓ with
    | ⟨0, _⟩ => ![1, -2]
    | ⟨1, _⟩ => ![0, 0, -5]
  activation := fun ℓ =>
    match ℓ with
    | ⟨0, _⟩ => .relu rfl
    | ⟨1, _⟩ => .identity rfl

private lemma witnessReLUNet_wIn0 :
    witnessReLUNet.wIn (0 : Fin 2) = Matrix.of ![![2, -1], ![-1, 3]] := rfl

private lemma witnessReLUNet_wIn1 :
    witnessReLUNet.wIn (1 : Fin 2) = 0 := rfl

private lemma witnessReLUNet_bias0 :
    witnessReLUNet.bias (0 : Fin 2) = ![1, -2] := rfl

private lemma witnessReLUNet_bias1 :
    witnessReLUNet.bias (1 : Fin 2) = ![0, 0, -5] := rfl

private lemma witnessReLUNet_wPrev1 :
    witnessReLUNet.wPrev (1 : Fin 2) (0 : Fin 2) (by decide) =
      Matrix.of ![![1, 0], ![0, 1], ![-1, -1]] := rfl

private lemma witnessReLUNet_act0 :
    witnessReLUNet.activation (0 : Fin 2) = .relu rfl := rfl

private lemma witnessReLUNet_evalPre0 (u : ShiftInput witnessReLUNet) :
    witnessReLUNet.evalPre u (0 : Fin 2) =
      (Matrix.of ![![2, -1], ![-1, 3]]).mulVec u.x₀ + ![1, -2] := by
  rw [witnessReLUNet.evalPre_eq]
  have hsum : (∑ k : { k : Fin 2 // k < (0 : Fin 2) },
      (witnessReLUNet.wPrev (0 : Fin 2) k.1 k.2).mulVec (witnessReLUNet.evalPost u k.1)) = 0 :=
    Finset.sum_eq_zero fun k _ => (Fin.not_lt_zero k.1 k.2).elim
  rw [hsum, add_zero, witnessReLUNet_wIn0, witnessReLUNet_bias0]

private lemma witnessReLUNet_evalLogits_eq (u : ShiftInput witnessReLUNet) :
    witnessReLUNet.evalLogits u =
      (Matrix.of ![![1, 0], ![0, 1], ![-1, -1]]).mulVec (witnessReLUNet.evalPost u (0 : Fin 2)) +
        ![0, 0, -5] + u.δy (1 : Fin 2) := by
  rw [witnessReLUNet.evalLogits_eq]
  change witnessReLUNet.evalPre u (1 : Fin 2) + u.δy (1 : Fin 2) = _
  rw [witnessReLUNet.evalPre_eq, witnessReLUNet_wIn1, Matrix.zero_mulVec, zero_add,
    witnessReLUNet_bias1]
  let k₀ : { k : Fin 2 // k < (1 : Fin 2) } := ⟨(0 : Fin 2), by decide⟩
  have hsum : (∑ k : { k : Fin 2 // k < (1 : Fin 2) },
      (witnessReLUNet.wPrev (1 : Fin 2) k.1 k.2).mulVec (witnessReLUNet.evalPost u k.1)) =
      (Matrix.of ![![1, 0], ![0, 1], ![-1, -1]]).mulVec
        (witnessReLUNet.evalPost u (0 : Fin 2)) := by
    rw [Finset.sum_eq_single k₀]
    · intro k _ hne
      exfalso; apply hne
      rcases k with ⟨⟨val, hlt⟩, hk⟩
      have hval : val = 0 := by have : val < 1 := hk; omega
      subst hval; rfl
    · intro h; exact absurd (Finset.mem_univ k₀) h
  rw [hsum]

/-- **Unconditional Non-Degenerate End-to-End ReLU Extraction Witness**:
on `witnessReLUNet` (`inDim = 2`, `hiddenDim = 2`, `numClasses = 3`), there exist concrete
critical points `v, v₀` jointly satisfying `IsCritical` and `IsBatchSensitive` on both hidden
neurons, such that `extractFeature` recovers both a positive hidden feature (`+3`) and a negative
hidden feature (`-3`) at `v`, the hidden biases `b₀ 0 = 1` and `b₀ 1 = -2` at `v₀`, and the
hidden weight `W₀ 0 0 = 2` from their difference. -/
theorem witness_relu_end_to_end :
    ∃ v v₀ : ShiftInput witnessReLUNet,
      witnessReLUNet.IsCritical v (0 : Fin 3) (1 : Fin 3) ∧
      witnessReLUNet.IsBatchSensitive v (0 : Fin 2) {(0 : Fin 2)} (0 : Fin 3) (1 : Fin 3) ∧
      witnessReLUNet.IsBatchSensitive v (0 : Fin 2) {(1 : Fin 2)} (0 : Fin 3) (1 : Fin 3) ∧
      witnessReLUNet.extractFeature v (0 : Fin 2) rfl {(0 : Fin 2)} (0 : Fin 3) (1 : Fin 3) = 3 ∧
      witnessReLUNet.extractFeature v (0 : Fin 2) rfl {(1 : Fin 2)} (0 : Fin 3) (1 : Fin 3) = -3 ∧
      witnessReLUNet.IsCritical v₀ (0 : Fin 3) (1 : Fin 3) ∧
      witnessReLUNet.extractFeature v₀ (0 : Fin 2) rfl {(0 : Fin 2)} (0 : Fin 3) (1 : Fin 3) =
        witnessReLUNet.bias (0 : Fin 2) (0 : Fin 2) ∧
      witnessReLUNet.extractFeature v₀ (0 : Fin 2) rfl {(1 : Fin 2)} (0 : Fin 3) (1 : Fin 3) =
        witnessReLUNet.bias (0 : Fin 2) (1 : Fin 2) ∧
      witnessReLUNet.extractFeature v (0 : Fin 2) rfl {(0 : Fin 2)} (0 : Fin 3) (1 : Fin 3) -
        witnessReLUNet.extractFeature v₀ (0 : Fin 2) rfl {(0 : Fin 2)} (0 : Fin 3) (1 : Fin 3) =
        witnessReLUNet.wIn (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) := by
  let v : ShiftInput witnessReLUNet :=
    ShiftInput.ofX₀ (![1, 0]) + ShiftInput.ofDeltaY (1 : Fin 2) (![0, 3, 0])
  let v₀ : ShiftInput witnessReLUNet :=
    ShiftInput.ofDeltaY (1 : Fin 2) (![0, 1, 0])
  have hpre0 : ∀ u : ShiftInput witnessReLUNet, u.x₀ = ![1, 0] →
      witnessReLUNet.evalPre u (0 : Fin 2) = ![3, -3] := by
    intro u hu
    rw [witnessReLUNet_evalPre0, hu]
    ext j
    fin_cases j <;>
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] <;>
      simp <;> norm_num
  have hpre0_zero : ∀ u : ShiftInput witnessReLUNet, u.x₀ = 0 →
      witnessReLUNet.evalPre u (0 : Fin 2) = ![1, -2] := by
    intro u hu
    rw [witnessReLUNet_evalPre0, hu, Matrix.mulVec_zero, zero_add]
  have hlog_shift : ∀ (δz : Fin 2 → ℝ),
      witnessReLUNet.evalLogits (v + ShiftInput.ofDeltaZ (0 : Fin 2) δz) =
        ![3 + δz 0, 3 + δz 1, -8 - δz 0 - δz 1] := by
    intro δz
    have hpost0 : witnessReLUNet.evalPost (v + ShiftInput.ofDeltaZ (0 : Fin 2) δz) (0 : Fin 2) =
        ![3 + δz 0, δz 1] := by
      rw [witnessReLUNet.evalPost_eq, hpre0 _ (by simp [v]), witnessReLUNet_act0]
      have hdy0 : (v + ShiftInput.ofDeltaZ (0 : Fin 2) δz).δy (0 : Fin 2) = 0 := by simp [v]
      have hdz0 : (v + ShiftInput.ofDeltaZ (0 : Fin 2) δz).δz (0 : Fin 2) = δz := by simp [v]
      rw [hdy0, add_zero, hdz0]
      ext j
      fin_cases j
      · simp only [Pi.add_apply, ActivationKind.apply_relu, Fin.cast_refl]
        simp
      · simp only [Pi.add_apply, ActivationKind.apply_relu, Fin.cast_refl]
        simp
    rw [witnessReLUNet_evalLogits_eq, hpost0]
    have hdy1 : (v + ShiftInput.ofDeltaZ (0 : Fin 2) δz).δy (1 : Fin 2) = ![0, 3, 0] := by simp [v]
    rw [hdy1]
    ext c
    fin_cases c <;>
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] <;>
      simp <;> ring
  have hlog_shift₀ : ∀ (δz : Fin 2 → ℝ),
      witnessReLUNet.evalLogits (v₀ + ShiftInput.ofDeltaZ (0 : Fin 2) δz) =
        ![1 + δz 0, 1 + δz 1, -6 - δz 0 - δz 1] := by
    intro δz
    have hpost0 : witnessReLUNet.evalPost (v₀ + ShiftInput.ofDeltaZ (0 : Fin 2) δz) (0 : Fin 2) =
        ![1 + δz 0, δz 1] := by
      rw [witnessReLUNet.evalPost_eq, hpre0_zero _ (by simp [v₀]), witnessReLUNet_act0]
      have hdy0 : (v₀ + ShiftInput.ofDeltaZ (0 : Fin 2) δz).δy (0 : Fin 2) = 0 := by simp [v₀]
      have hdz0 : (v₀ + ShiftInput.ofDeltaZ (0 : Fin 2) δz).δz (0 : Fin 2) = δz := by simp [v₀]
      rw [hdy0, add_zero, hdz0]
      ext j
      fin_cases j
      · simp only [Pi.add_apply, ActivationKind.apply_relu, Fin.cast_refl]
        simp
      · simp only [Pi.add_apply, ActivationKind.apply_relu, Fin.cast_refl]
        simp
    rw [witnessReLUNet_evalLogits_eq, hpost0]
    have hdy1 : (v₀ + ShiftInput.ofDeltaZ (0 : Fin 2) δz).δy (1 : Fin 2) = ![0, 1, 0] := by
      simp [v₀]
    rw [hdy1]
    ext c
    fin_cases c <;>
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] <;>
      simp <;> ring
  have hlogv : witnessReLUNet.evalLogits v = ![3, 3, -8] := by
    have h := hlog_shift 0
    rw [ShiftInput.ofDeltaZ_zero, add_zero] at h
    simpa using h
  have hlogv₀ : witnessReLUNet.evalLogits v₀ = ![1, 1, -6] := by
    have h := hlog_shift₀ 0
    rw [ShiftInput.ofDeltaZ_zero, add_zero] at h
    simpa using h
  have hcrit : witnessReLUNet.IsCritical v (0 : Fin 3) (1 : Fin 3) := by
    rw [witnessReLUNet.isCritical_iff, hlogv]
    refine ⟨by decide, by norm_num, fun c h1 h2 => ?_⟩
    fin_cases c
    · exact absurd rfl h1
    · exact absurd rfl h2
    · norm_num
  have hcrit₀ : witnessReLUNet.IsCritical v₀ (0 : Fin 3) (1 : Fin 3) := by
    rw [witnessReLUNet.isCritical_iff, hlogv₀]
    refine ⟨by decide, by norm_num, fun c h1 h2 => ?_⟩
    fin_cases c
    · exact absurd rfl h1
    · exact absurd rfl h2
    · norm_num
  have hsens0 :
      witnessReLUNet.IsBatchSensitive v (0 : Fin 2) {(0 : Fin 2)} (0 : Fin 3) (1 : Fin 3) := by
    rw [witnessReLUNet.isBatchSensitive_iff]
    intro t ht hc
    have heq := ((witnessReLUNet.isCritical_iff _ (0 : Fin 3) (1 : Fin 3)).mp hc).2.1
    rw [ShiftInput.ofDeltaZBatch_eq_ofDeltaZ, hlog_shift] at heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_singleton, ↓reduceIte,
      show (1 : Fin 2) ≠ (0 : Fin 2) by decide] at heq
    exact ht (by linarith)
  have hsens1 :
      witnessReLUNet.IsBatchSensitive v (0 : Fin 2) {(1 : Fin 2)} (0 : Fin 3) (1 : Fin 3) := by
    rw [witnessReLUNet.isBatchSensitive_iff]
    intro t ht hc
    have heq := ((witnessReLUNet.isCritical_iff _ (0 : Fin 3) (1 : Fin 3)).mp hc).2.1
    rw [ShiftInput.ofDeltaZBatch_eq_ofDeltaZ, hlog_shift] at heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_singleton, ↓reduceIte,
      show (0 : Fin 2) ≠ (1 : Fin 2) by decide] at heq
    exact ht (by linarith)
  have hsens0₀ :
      witnessReLUNet.IsBatchSensitive v₀ (0 : Fin 2) {(0 : Fin 2)} (0 : Fin 3) (1 : Fin 3) := by
    rw [witnessReLUNet.isBatchSensitive_iff]
    intro t ht hc
    have heq := ((witnessReLUNet.isCritical_iff _ (0 : Fin 3) (1 : Fin 3)).mp hc).2.1
    rw [ShiftInput.ofDeltaZBatch_eq_ofDeltaZ, hlog_shift₀] at heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_singleton, ↓reduceIte,
      show (1 : Fin 2) ≠ (0 : Fin 2) by decide] at heq
    exact ht (by linarith)
  have hsens1₀ :
      witnessReLUNet.IsBatchSensitive v₀ (0 : Fin 2) {(1 : Fin 2)} (0 : Fin 3) (1 : Fin 3) := by
    rw [witnessReLUNet.isBatchSensitive_iff]
    intro t ht hc
    have heq := ((witnessReLUNet.isCritical_iff _ (0 : Fin 3) (1 : Fin 3)).mp hc).2.1
    rw [ShiftInput.ofDeltaZBatch_eq_ofDeltaZ, hlog_shift₀] at heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_singleton, ↓reduceIte,
      show (0 : Fin 2) ≠ (1 : Fin 2) by decide] at heq
    exact ht (by linarith)
  have hdy0 : v.δy (0 : Fin 2) = 0 := by simp [v]
  have hdy0₀ : v₀.δy (0 : Fin 2) = 0 := by simp [v₀]
  have hext0 :
      witnessReLUNet.extractFeature v (0 : Fin 2) rfl {(0 : Fin 2)} (0 : Fin 3) (1 : Fin 3) =
        3 := by
    rw [witnessReLUNet.extractFeature_single_eq (ℓ := (0 : Fin 2)) (by decide) witnessReLUNet_act0
      (0 : Fin 2) hcrit hsens0, hpre0 v (by simp [v]), hdy0]
    norm_num
  have hext1 :
      witnessReLUNet.extractFeature v (0 : Fin 2) rfl {(1 : Fin 2)} (0 : Fin 3) (1 : Fin 3) =
        -3 := by
    rw [witnessReLUNet.extractFeature_single_eq (ℓ := (0 : Fin 2)) (by decide) witnessReLUNet_act0
      (1 : Fin 2) hcrit hsens1, hpre0 v (by simp [v]), hdy0]
    norm_num
  have hext0₀ :
      witnessReLUNet.extractFeature v₀ (0 : Fin 2) rfl {(0 : Fin 2)} (0 : Fin 3) (1 : Fin 3) =
        witnessReLUNet.bias (0 : Fin 2) (0 : Fin 2) := by
    rw [witnessReLUNet.extractFeature_single_eq (ℓ := (0 : Fin 2)) (by decide) witnessReLUNet_act0
      (0 : Fin 2) hcrit₀ hsens0₀, hpre0_zero v₀ (by simp [v₀]), hdy0₀, witnessReLUNet_bias0]
    norm_num
  have hext1₀ :
      witnessReLUNet.extractFeature v₀ (0 : Fin 2) rfl {(1 : Fin 2)} (0 : Fin 3) (1 : Fin 3) =
        witnessReLUNet.bias (0 : Fin 2) (1 : Fin 2) := by
    rw [witnessReLUNet.extractFeature_single_eq (ℓ := (0 : Fin 2)) (by decide) witnessReLUNet_act0
      (1 : Fin 2) hcrit₀ hsens1₀, hpre0_zero v₀ (by simp [v₀]), hdy0₀, witnessReLUNet_bias0]
    norm_num
  have hwt :
      witnessReLUNet.extractFeature v (0 : Fin 2) rfl {(0 : Fin 2)} (0 : Fin 3) (1 : Fin 3) -
        witnessReLUNet.extractFeature v₀ (0 : Fin 2) rfl {(0 : Fin 2)} (0 : Fin 3) (1 : Fin 3) =
        witnessReLUNet.wIn (0 : Fin 2) (0 : Fin 2) (0 : Fin 2) := by
    rw [hext0, hext0₀, witnessReLUNet_bias0, witnessReLUNet_wIn0]
    norm_num
  exact ⟨v, v₀, hcrit, hsens0, hsens1, hext0, hext1, hcrit₀, hext0₀, hext1₀, hwt⟩

/-- Pooling windows `{0, 1}` and `{2, 3}` for `witnessMaxPoolNet`. -/
abbrev witnessMaxPoolWin : Fin 2 → Finset (Fin 4) :=
  fun k => match k with | ⟨0, _⟩ => {0, 1} | ⟨1, _⟩ => {2, 3}

/-- Concrete non-degenerate 2-layer maxpool-ReLU network (`inDim = 2`, `preDim = 4`, `postDim = 2`,
pooling windows `{0, 1}` and `{2, 3}`, `numClasses = 3`). Marked `abbrev` so layer dimensions
reduce definitionally in witness signatures. -/
abbrev witnessMaxPoolNet : HybridNet where
  inDim := 2
  numHidden := 1
  preDim := fun ℓ => match ℓ with | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 3
  postDim := fun ℓ => match ℓ with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3
  numClasses_pos := by decide
  wIn := fun ℓ =>
    match ℓ with
    | ⟨0, _⟩ => Matrix.of ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]
    | ⟨1, _⟩ => 0
  wPrev := fun ℓ k h =>
    match ℓ, k, h with
    | ⟨1, _⟩, ⟨0, _⟩, _ => Matrix.of ![![1, 0], ![0, 1], ![-1, -1]]
    | ⟨0, _⟩, ⟨_, _⟩, h => (Fin.not_lt_zero _ h).elim
    | ⟨1, _⟩, ⟨1, _⟩, h => (lt_irrefl _ h).elim
  bias := fun ℓ =>
    match ℓ with
    | ⟨0, _⟩ => ![2, 5, -1, 3]
    | ⟨1, _⟩ => ![0, 0, -10]
  activation := fun ℓ =>
    match ℓ with
    | ⟨0, _⟩ => .maxPool witnessMaxPoolWin (fun k => by fin_cases k <;> simp [witnessMaxPoolWin])
    | ⟨1, _⟩ => .identity rfl

private lemma witnessMaxPoolNet_wIn0 :
    witnessMaxPoolNet.wIn (0 : Fin 2) = Matrix.of ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]] := rfl

private lemma witnessMaxPoolNet_wIn1 :
    witnessMaxPoolNet.wIn (1 : Fin 2) = 0 := rfl

private lemma witnessMaxPoolNet_bias0 :
    witnessMaxPoolNet.bias (0 : Fin 2) = ![2, 5, -1, 3] := rfl

private lemma witnessMaxPoolNet_bias1 :
    witnessMaxPoolNet.bias (1 : Fin 2) = ![0, 0, -10] := rfl

private lemma witnessMaxPoolNet_act0 :
    witnessMaxPoolNet.activation (0 : Fin 2) =
      .maxPool witnessMaxPoolWin (fun k => by fin_cases k <;> simp [witnessMaxPoolWin]) := rfl

private lemma witnessMaxPoolNet_evalPre0 (u : ShiftInput witnessMaxPoolNet) :
    witnessMaxPoolNet.evalPre u (0 : Fin 2) =
      (Matrix.of ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]).mulVec u.x₀ + ![2, 5, -1, 3] := by
  rw [witnessMaxPoolNet.evalPre_eq]
  have hsum : (∑ k : { k : Fin 2 // k < (0 : Fin 2) },
      (witnessMaxPoolNet.wPrev (0 : Fin 2) k.1 k.2).mulVec
        (witnessMaxPoolNet.evalPost u k.1)) = 0 :=
    Finset.sum_eq_zero fun k _ => (Fin.not_lt_zero k.1 k.2).elim
  rw [hsum, add_zero, witnessMaxPoolNet_wIn0, witnessMaxPoolNet_bias0]

private lemma witnessMaxPoolNet_evalLogits_eq (u : ShiftInput witnessMaxPoolNet) :
    witnessMaxPoolNet.evalLogits u =
      (Matrix.of ![![1, 0], ![0, 1], ![-1, -1]]).mulVec
          (witnessMaxPoolNet.evalPost u (0 : Fin 2)) +
        ![0, 0, -10] + u.δy (1 : Fin 2) := by
  rw [witnessMaxPoolNet.evalLogits_eq]
  change witnessMaxPoolNet.evalPre u (1 : Fin 2) + u.δy (1 : Fin 2) = _
  rw [witnessMaxPoolNet.evalPre_eq, witnessMaxPoolNet_wIn1, Matrix.zero_mulVec, zero_add,
    witnessMaxPoolNet_bias1]
  let k₀ : { k : Fin 2 // k < (1 : Fin 2) } := ⟨(0 : Fin 2), by decide⟩
  have hsum : (∑ k : { k : Fin 2 // k < (1 : Fin 2) },
      (witnessMaxPoolNet.wPrev (1 : Fin 2) k.1 k.2).mulVec
        (witnessMaxPoolNet.evalPost u k.1)) =
      (Matrix.of ![![1, 0], ![0, 1], ![-1, -1]]).mulVec
        (witnessMaxPoolNet.evalPost u (0 : Fin 2)) := by
    rw [Finset.sum_eq_single k₀]
    · intro k _ hne
      exfalso; apply hne
      rcases k with ⟨⟨val, hlt⟩, hk⟩
      have hval : val = 0 := by have : val < 1 := hk; omega
      subst hval; rfl
    · intro h; exact absurd (Finset.mem_univ k₀) h
  rw [hsum]

/-- **Unconditional Non-Degenerate Maxpool-ReLU Extraction Witness**:
on `witnessMaxPoolNet` (`preDim = 4`, `postDim = 2`, `numClasses = 3`), after suppressing all
features other than `i = 0` (via `suppressOther 0 10`), the shifted critical point satisfies
`IsCritical`, nonpositive suppression, `IsBatchSensitive` on `affectedOutputs`, and exact recovery
`extractMaxPoolFeature = 2`. -/
theorem witness_maxpool_end_to_end :
    ∃ v : ShiftInput witnessMaxPoolNet,
      witnessMaxPoolNet.IsCritical v (0 : Fin 3) (1 : Fin 3) ∧
      (∀ r : Fin 4, r ≠ (0 : Fin 4) →
        witnessMaxPoolNet.evalPre v (0 : Fin 2) r + v.δy (0 : Fin 2) r ≤ 0) ∧
      witnessMaxPoolNet.IsBatchSensitive v (0 : Fin 2)
        (affectedOutputs witnessMaxPoolWin (0 : Fin 4)) (0 : Fin 3) (1 : Fin 3) ∧
      witnessMaxPoolNet.extractMaxPoolFeature v (0 : Fin 2) witnessMaxPoolWin (0 : Fin 4)
        (0 : Fin 3) (1 : Fin 3) = 2 := by
  let v : ShiftInput witnessMaxPoolNet :=
    ShiftInput.ofDeltaY (0 : Fin 2) (suppressOther (0 : Fin 4) 10) +
      ShiftInput.ofDeltaY (1 : Fin 2) (![0, 2, 0])
  have hpre0 : ∀ u : ShiftInput witnessMaxPoolNet, u.x₀ = 0 →
      witnessMaxPoolNet.evalPre u (0 : Fin 2) = ![2, 5, -1, 3] := by
    intro u hu
    rw [witnessMaxPoolNet_evalPre0, hu, Matrix.mulVec_zero, zero_add]
  have hZ : affectedOutputs witnessMaxPoolWin (0 : Fin 4) = {(0 : Fin 2)} := by
    ext k
    fin_cases k <;> simp [witnessMaxPoolWin]
  have hsupp : ∀ r : Fin 4, r ≠ (0 : Fin 4) →
      witnessMaxPoolNet.evalPre v (0 : Fin 2) r + v.δy (0 : Fin 2) r ≤ 0 := by
    intro r hr
    rw [hpre0 v (by simp [v])]
    have hdy0 : v.δy (0 : Fin 2) = suppressOther (0 : Fin 4) 10 := by simp [v]
    rw [hdy0]
    fin_cases r
    · exact absurd rfl hr
    · simp; norm_num
    · simp; norm_num
    · simp; norm_num
  have hlog_shift : ∀ (δz : Fin 2 → ℝ),
      witnessMaxPoolNet.evalLogits (v + ShiftInput.ofDeltaZ (0 : Fin 2) δz) =
        ![2 + δz 0, 2 + δz 1, -12 - δz 0 - δz 1] := by
    intro δz
    have hpost0 :
        witnessMaxPoolNet.evalPost (v + ShiftInput.ofDeltaZ (0 : Fin 2) δz) (0 : Fin 2) =
          ![2 + δz 0, δz 1] := by
      rw [witnessMaxPoolNet.evalPost_eq, hpre0 _ (by simp [v]), witnessMaxPoolNet_act0]
      have hdy0 : (v + ShiftInput.ofDeltaZ (0 : Fin 2) δz).δy (0 : Fin 2) =
          suppressOther (0 : Fin 4) 10 := by simp [v]
      have hdz0 : (v + ShiftInput.ofDeltaZ (0 : Fin 2) δz).δz (0 : Fin 2) = δz := by simp [v]
      rw [hdy0, hdz0]
      ext k
      fin_cases k
      · simp only [Pi.add_apply, ActivationKind.apply_maxPool]
        change maxPoolReLU witnessMaxPoolWin _ (![2, 5, -1, 3] + suppressOther 0 10) 0 + δz 0 =
          ![2 + δz 0, δz 1] 0
        have hm := maxPoolReLU_eq_relu_of_other_nonpos witnessMaxPoolWin
          (fun k => by fin_cases k <;> simp [witnessMaxPoolWin]) (k := 0) (i := 0)
          (by simp [witnessMaxPoolWin]) (y := ![2, 5, -1, 3] + suppressOther (0 : Fin 4) 10)
          (fun r hr hne => by
            fin_cases r
            · exact absurd rfl hne
            · simp; norm_num
            · simp [witnessMaxPoolWin] at hr
            · simp [witnessMaxPoolWin] at hr)
        rw [hm]
        simp
      · simp only [Pi.add_apply, ActivationKind.apply_maxPool]
        change maxPoolReLU witnessMaxPoolWin _ (![2, 5, -1, 3] + suppressOther 0 10) 1 + δz 1 =
          ![2 + δz 0, δz 1] 1
        have hm := maxPoolReLU_eq_zero_of_nonpos witnessMaxPoolWin
          (fun k => by fin_cases k <;> simp [witnessMaxPoolWin]) (k := 1)
          (y := ![2, 5, -1, 3] + suppressOther (0 : Fin 4) 10)
          (fun r hr => by
            fin_cases r
            · simp [witnessMaxPoolWin] at hr
            · simp [witnessMaxPoolWin] at hr
            · simp; norm_num
            · simp; norm_num)
        rw [hm, zero_add]
        rfl
    rw [witnessMaxPoolNet_evalLogits_eq, hpost0]
    have hdy1 : (v + ShiftInput.ofDeltaZ (0 : Fin 2) δz).δy (1 : Fin 2) = ![0, 2, 0] := by simp [v]
    rw [hdy1]
    ext c
    fin_cases c <;>
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] <;>
      simp <;> ring
  have hlogv : witnessMaxPoolNet.evalLogits v = ![2, 2, -12] := by
    have h := hlog_shift 0
    rw [ShiftInput.ofDeltaZ_zero, add_zero] at h
    simpa using h
  have hcrit : witnessMaxPoolNet.IsCritical v (0 : Fin 3) (1 : Fin 3) := by
    rw [witnessMaxPoolNet.isCritical_iff, hlogv]
    refine ⟨by decide, by norm_num, fun c h1 h2 => ?_⟩
    fin_cases c
    · exact absurd rfl h1
    · exact absurd rfl h2
    · norm_num
  have hsens : witnessMaxPoolNet.IsBatchSensitive v (0 : Fin 2)
      (affectedOutputs witnessMaxPoolWin (0 : Fin 4)) (0 : Fin 3) (1 : Fin 3) := by
    rw [hZ, witnessMaxPoolNet.isBatchSensitive_iff]
    intro t ht hc
    have heq := ((witnessMaxPoolNet.isCritical_iff _ (0 : Fin 3) (1 : Fin 3)).mp hc).2.1
    rw [ShiftInput.ofDeltaZBatch_eq_ofDeltaZ, hlog_shift] at heq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_singleton, ↓reduceIte,
      show (1 : Fin 2) ≠ (0 : Fin 2) by decide] at heq
    exact ht (by linarith)
  have hext : witnessMaxPoolNet.extractMaxPoolFeature v (0 : Fin 2) witnessMaxPoolWin (0 : Fin 4)
      (0 : Fin 3) (1 : Fin 3) = 2 := by
    rw [witnessMaxPoolNet.extractMaxPoolFeature_eq (ℓ := (0 : Fin 2)) (by decide)
      witnessMaxPoolNet_act0 (0 : Fin 4) hsupp hcrit hsens, hpre0 v (by simp [v])]
    have hdy0 : v.δy (0 : Fin 2) = suppressOther (0 : Fin 4) 10 := by simp [v]
    rw [hdy0]
    simp only [suppressOther_self, add_zero, Matrix.cons_val_zero]
  exact ⟨v, hcrit, hsupp, hsens, hext⟩

/-- **Unconditional Non-Degenerate Spherical Bisection Witness**:
on `witnessReLUNet`, shifting `δz_{ℓ₀}` along the unit circle in `EuclideanSpace ℝ (Fin 2)` from
the non-antipodal orthogonal endpoints `(1, 0)` and `(0, 1)` produces a valid `BisectState` whose
iterates converge to a weak critical point on the unit circle. -/
theorem witness_bisection_valid_bracket :
    let v₀ : ShiftInput witnessReLUNet := ShiftInput.ofDeltaY (0 : Fin 2) (![-10, -10])
    ∃ st₀ : BisectState (EuclideanSpace ℝ (Fin 2)),
      st₀.IsValid
        (fun δ => witnessReLUNet.classify
          (v₀ + ShiftInput.ofDeltaZ (0 : Fin 2) (EuclideanSpace.equiv (Fin 2) ℝ δ))) 1 ∧
      ∃ (δstar : EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : Fin 3),
        ‖δstar‖ = 1 ∧
        witnessReLUNet.IsWeakCritical
          (v₀ + ShiftInput.ofDeltaZ (0 : Fin 2) (EuclideanSpace.equiv (Fin 2) ℝ δstar)) c₁ c₂ := by
  intro v₀
  let u₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let w₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  let st₀ : BisectState (EuclideanSpace ℝ (Fin 2)) := ⟨u₀, w₀⟩
  have hlog : ∀ δ : Fin 2 → ℝ,
      witnessReLUNet.evalLogits (v₀ + ShiftInput.ofDeltaZ (0 : Fin 2) δ) =
        ![δ 0, δ 1, -5 - δ 0 - δ 1] := by
    intro δ
    have hpre0 : witnessReLUNet.evalPre (v₀ + ShiftInput.ofDeltaZ (0 : Fin 2) δ) (0 : Fin 2) =
        ![1, -2] := by
      rw [witnessReLUNet_evalPre0]
      have hx0 : (v₀ + ShiftInput.ofDeltaZ (0 : Fin 2) δ).x₀ = 0 := by simp [v₀]
      rw [hx0, Matrix.mulVec_zero, zero_add]
    have hpost0 : witnessReLUNet.evalPost (v₀ + ShiftInput.ofDeltaZ (0 : Fin 2) δ) (0 : Fin 2) =
        δ := by
      rw [witnessReLUNet.evalPost_eq, hpre0, witnessReLUNet_act0]
      have hdy0 : (v₀ + ShiftInput.ofDeltaZ (0 : Fin 2) δ).δy (0 : Fin 2) = ![-10, -10] := by
        simp [v₀]
      have hdz0 : (v₀ + ShiftInput.ofDeltaZ (0 : Fin 2) δ).δz (0 : Fin 2) = δ := by simp [v₀]
      rw [hdy0, hdz0]
      ext j
      fin_cases j
      · simp only [Pi.add_apply, ActivationKind.apply_relu, Fin.cast_refl]
        simp
      · simp only [Pi.add_apply, ActivationKind.apply_relu, Fin.cast_refl]
        simp; norm_num
    rw [witnessReLUNet_evalLogits_eq, hpost0]
    have hdy1 : (v₀ + ShiftInput.ofDeltaZ (0 : Fin 2) δ).δy (1 : Fin 2) = 0 := by simp [v₀]
    rw [hdy1]
    ext c
    fin_cases c <;>
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Pi.zero_apply] <;>
      simp; ring
  have hu_norm : ‖u₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [u₀, Fin.sum_univ_two]
  have hw_norm : ‖w₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [w₀, Fin.sum_univ_two]
  have hne_sum : u₀ + w₀ ≠ 0 := by
    intro h0
    have h0' := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h0
    simp [u₀, w₀] at h0'
  have hclf_u : witnessReLUNet.classify
      (v₀ + ShiftInput.ofDeltaZ (0 : Fin 2) (EuclideanSpace.equiv (Fin 2) ℝ u₀)) = (0 : Fin 3) := by
    have : NeZero witnessReLUNet.numClasses := witnessReLUNet.numClasses_neZero
    rw [witnessReLUNet.classify_eq]
    simp only [u₀, ContinuousLinearEquiv.apply_symm_apply, hlog]
    apply argmax_eq_of_strict_max
    intro c hc
    fin_cases c
    · exact absurd rfl hc
    · norm_num
    · norm_num
  have hclf_w : witnessReLUNet.classify
      (v₀ + ShiftInput.ofDeltaZ (0 : Fin 2) (EuclideanSpace.equiv (Fin 2) ℝ w₀)) = (1 : Fin 3) := by
    have : NeZero witnessReLUNet.numClasses := witnessReLUNet.numClasses_neZero
    rw [witnessReLUNet.classify_eq]
    simp only [w₀, ContinuousLinearEquiv.apply_symm_apply, hlog]
    apply argmax_eq_of_strict_max
    intro c hc
    fin_cases c
    · norm_num
    · exact absurd rfl hc
    · norm_num
  have hval : st₀.IsValid
      (fun δ => witnessReLUNet.classify
        (v₀ + ShiftInput.ofDeltaZ (0 : Fin 2) (EuclideanSpace.equiv (Fin 2) ℝ δ))) 1 := by
    rw [BisectState.isValid_iff]
    refine ⟨hu_norm, hw_norm, hne_sum, ?_⟩
    rw [hclf_u, hclf_w]
    decide
  obtain ⟨δstar, c₁, c₂, hnorm, _, _, hweak⟩ :=
    witnessReLUNet.search_critical_converges_deltaZ v₀ (0 : Fin 2) (by norm_num : (0 : ℝ) < 1) hval
  exact ⟨st₀, hval, δstar, c₁, c₂, hnorm, hweak⟩

end Papers.arxiv_2209_06373
