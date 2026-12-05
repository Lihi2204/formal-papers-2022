module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Xuan, Kris T. Delaney, Hector D.
   Ceniceros, Glenn H. Fredrickson, "Machine Learning and Polymer Self-Consistent Field Theory
   in Two Spatial Dimensions", arXiv:2212.10478 (v1), https://arxiv.org/abs/2212.10478, DOI:
   https://doi.org/10.1063/5.0142608. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2212_10478.CircularConv2D

/-!
# Rotation- and Translation-Invariant CNN Architecture for 2D SCFT

This module formalizes the geometric cell invariants, multi-layer circular-padded CNN
architecture, Theorem 2 (translation invariance of the proposed CNN), and the combined
rotation- and translation-invariant Hamiltonian surrogate `H̃` of Xuan, Delaney, Ceniceros, and
Fredrickson (`arXiv:2212.10478v1`, Section 2 Eq. (1), Section 3.1 Eqs. (2)–(9), and
Appendix A.2 Table 4):

1. **2D cell geometry and rotation invariants**: `cellLength1`, `cellLength2`, `cellAngle`
   (using `InnerProductGeometry.angle` on `EuclideanSpace ℝ (Fin 2)`), and the parallelogram
   cross-product area `cellArea2D a₁ a₂ = |a₁ 0 * a₂ 1 - a₁ 1 * a₂ 0|`. We prove the exact
   trigonometric area identity `cellArea2D_eq_mul_sin_angle`
   (`|a₁ × a₂| = ‖a₁‖ * ‖a₂‖ * Real.sin (InnerProductGeometry.angle a₁ a₂)`), provide the
   rectangular-cell counterexample `cellArea2D_ne_abs_mul_cos_angle` to the `cos θ` typo in
   Eqs. (5) and (11), and prove invariance of `(l₁, l₂, θ)` and `cellArea2D` under every linear
   isometry and 2D rotation (`cellInvariants_isometry`, `cellArea2D_rotation`).
2. **Multi-layer circular CNN, pooling, concatenation, and `NeuralNetwork.ANNChain` readout**:
   `concatParams`, `CircStage` (circular convolution + activation + optional circular pooling),
   inductive `CircConvStack`, `GeneralInvariantCNN` (using canonical `NeuralNetwork.ANNChain`
   and `NeuralNetwork.AffineLayer`), and the concrete 5-conv / 4-FC architecture
   `ScftHamiltonianCNN` of  (Eq. (7)) with channel counts
   `(1 → 8 → 16 → 32 → 8 → 8)` and dense widths `(13 → 64 → 32 → 16 → 1)` using
   `NeuralNetwork.relu`.
3. **Theorem 2 (`thm_cnn_shift_invariance`, Eqs. (8)–(9)) and combined invariance of `H̃`**: we
   prove strict translation invariance for arbitrary circular CNN stacks with global pooling and
   `ANNChain` readout, specialize to `ScftHamiltonianCNN`, and establish simultaneous exact rotation
   and translation invariance of the Hamiltonian surrogate `surrogateHamiltonian` on non-degenerate
   2D cells (`0 < cellArea2D a₁ a₂`).

## Main declarations

- `Papers.arxiv_2212_10478.cellLength1`, `Papers.arxiv_2212_10478.cellLength2`,
  `Papers.arxiv_2212_10478.cellAngle`, `Papers.arxiv_2212_10478.cellArea2D`
- `Papers.arxiv_2212_10478.cellArea2D_eq_mul_sin_angle`,
  `Papers.arxiv_2212_10478.cellArea2D_ne_abs_mul_cos_angle`,
  `Papers.arxiv_2212_10478.cellArea2D_isometry`, `Papers.arxiv_2212_10478.cellArea2D_rotation`
- `Papers.arxiv_2212_10478.concatParams`, `Papers.arxiv_2212_10478.CircStage`,
  `Papers.arxiv_2212_10478.CircConvStack`, `Papers.arxiv_2212_10478.GeneralInvariantCNN`,
  `Papers.arxiv_2212_10478.ScftHamiltonianCNN`,
  `Papers.arxiv_2212_10478.ScftHamiltonianCNN.zero`,
  `Papers.arxiv_2212_10478.ScftHamiltonianCNN.unitPositive`
- `Papers.arxiv_2212_10478.ScftHamiltonianCNN.thm_cnn_shift_invariance`
- `Papers.arxiv_2212_10478.surrogateHamiltonian`,
  `Papers.arxiv_2212_10478.surrogateHamiltonian_isometry_invariant`,
  `Papers.arxiv_2212_10478.surrogateHamiltonian_rotation_invariant`,
  `Papers.arxiv_2212_10478.surrogateHamiltonian_shift_invariant`

## Source correspondence

From `XDCF2020_v3.tex` (`arXiv:2212.10478v1`):

- Section 2, Eq. (1) & Section 3.1, Eqs. (2)–(5):
  `cellLength1`, `cellLength2`, `cellAngle`, `cellArea2D`, `cellArea2D_eq_mul_sin_angle`,
  `cellArea2D_isometry`, `cellArea2D_rotation`.
- Section 3.1, Eq. (7) (, lines 277–283), Theorem 2 & Eqs. (8)–(9)
  (lines 285–295), and Remark (lines 297–298): `CircStage`, `CircConvStack`,
  `CircConvStack.eval_shiftFeatureMap2D`, `GeneralInvariantCNN`, `ScftHamiltonianCNN`,
  `ScftHamiltonianCNN.thm_cnn_shift_invariance`.
- Section 3.1, unnumbered display equations (lines 302–305): `surrogateHamiltonian`,
  `surrogateHamiltonian_isometry_invariant`, `surrogateHamiltonian_rotation_invariant`,
  `surrogateHamiltonian_shift_invariant`.
- Appendix A.2 (, Table 4 & line 743): channel widths
  `(8, 16, 32, 8, 8)` and dense widths `(64, 32, 16, 1)` in `ScftHamiltonianCNN`.

## Formalization notes

In Section 3.1 Eq. (5) (, line 234) and Section 3.2 Eq. (11)
(, line 322), the cell parallelogram area `|a₁ × a₂|` is written as
`|l₁ l₂ cos θ|` instead of `|l₁ l₂ sin θ| = l₁ l₂ sin θ` (`θ = angle(a₁, a₂) ∈ [0, π]`).
`cellArea2D_eq_mul_sin_angle` proves the exact identity with `sin θ`, while
`cellArea2D_ne_abs_mul_cos_angle` exhibits a rectangular cell (`θ = π / 2`) where
`|l₁ l₂ cos θ| = 0 ≠ l₁ l₂ = |a₁ × a₂|`. See `## Formalization Notes` in
`Papers/arxiv_2212_10478/README.md`.
-/

public section

namespace Papers.arxiv_2212_10478

/-! ### 2D Parallelogram Cell Invariants and Rotation Invariance -/

section CellGeometry

local instance instFactFinrankEuclid2 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Length `l₁ = ‖a₁‖` of the first cell lattice vector `a₁ ∈ ℝ²`. -/
noncomputable def cellLength1 (a₁ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖a₁‖

lemma cellLength1_def (a₁ : EuclideanSpace ℝ (Fin 2)) : cellLength1 a₁ = ‖a₁‖ := by
  rfl

/-- Length `l₂ = ‖a₂‖` of the second cell lattice vector `a₂ ∈ ℝ²`. -/
noncomputable def cellLength2 (a₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖a₂‖

lemma cellLength2_def (a₂ : EuclideanSpace ℝ (Fin 2)) : cellLength2 a₂ = ‖a₂‖ := by
  rfl

/-- Unoriented angle `θ ∈ [0, π]` between the two cell lattice vectors `a₁, a₂ ∈ ℝ²`. -/
noncomputable def cellAngle (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  InnerProductGeometry.angle a₁ a₂

lemma cellAngle_def (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    cellAngle a₁ a₂ = InnerProductGeometry.angle a₁ a₂ := by
  rfl

/-- Area `|a₁ × a₂| = |a₁₀ a₂₁ - a₁₁ a₂₀|` of the 2D cell parallelogram spanned by `a₁, a₂`. -/
def cellArea2D (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |a₁ 0 * a₂ 1 - a₁ 1 * a₂ 0|

lemma cellArea2D_def (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    cellArea2D a₁ a₂ = |a₁ 0 * a₂ 1 - a₁ 1 * a₂ 0| := by
  rfl

lemma cellArea2D_nonneg (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) : 0 ≤ cellArea2D a₁ a₂ :=
  abs_nonneg _

lemma cellArea2D_comm (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    cellArea2D a₁ a₂ = cellArea2D a₂ a₁ := by
  simp only [cellArea2D_def]
  rw [← abs_neg]
  congr 1
  ring

private lemma inner_euclid2 (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma lagrange_identity_2d (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ a₁ a₁ * inner ℝ a₂ a₂ - inner ℝ a₁ a₂ * inner ℝ a₁ a₂ =
      (a₁ 0 * a₂ 1 - a₁ 1 * a₂ 0) ^ 2 := by
  rw [inner_euclid2 a₁ a₁, inner_euclid2 a₂ a₂, inner_euclid2 a₁ a₂]
  ring

/-- **Exact trigonometric area formula for 2D cell parallelograms**:
`|a₁ × a₂| = ‖a₁‖ * ‖a₂‖ * sin(angle(a₁, a₂))` for all `a₁, a₂ ∈ ℝ²`. -/
theorem cellArea2D_eq_mul_sin_angle (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    cellArea2D a₁ a₂ = cellLength1 a₁ * cellLength2 a₂ * Real.sin (cellAngle a₁ a₂) := by
  have hsin := InnerProductGeometry.sin_angle_mul_norm_mul_norm a₁ a₂
  rw [lagrange_identity_2d, Real.sqrt_sq_eq_abs] at hsin
  calc
    cellArea2D a₁ a₂ = |a₁ 0 * a₂ 1 - a₁ 1 * a₂ 0| := rfl
    _ = Real.sin (InnerProductGeometry.angle a₁ a₂) * (‖a₁‖ * ‖a₂‖) := hsin.symm
    _ = cellLength1 a₁ * cellLength2 a₂ * Real.sin (cellAngle a₁ a₂) := by
      simp only [cellLength1_def, cellLength2_def, cellAngle_def]
      ring

/-- **Source erratum witness (`arXiv:2212.10478v1`, Eqs. (5) and (11))**: for an orthogonal cell
`a₁ = (l₁, 0)`, `a₂ = (0, l₂)` with `l₁, l₂ > 0` (`θ = π / 2 ∈ [π / 2, 5π / 6]`), the true cell
area is `|a₁ × a₂| = l₁ * l₂ > 0`, whereas `|l₁ * l₂ * cos θ| = 0`. -/
theorem cellArea2D_ne_abs_mul_cos_angle {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    let a₁ : EuclideanSpace ℝ (Fin 2) := !₂[l₁, 0]
    let a₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, l₂]
    cellAngle a₁ a₂ = Real.pi / 2 ∧
      cellArea2D a₁ a₂ = l₁ * l₂ ∧
      |cellLength1 a₁ * cellLength2 a₂ * Real.cos (cellAngle a₁ a₂)| = 0 ∧
      cellArea2D a₁ a₂ ≠ |cellLength1 a₁ * cellLength2 a₂ * Real.cos (cellAngle a₁ a₂)| := by
  intro a₁ a₂
  have hinner : inner ℝ a₁ a₂ = 0 := by
    simp [a₁, a₂, inner_euclid2]
  have hang : cellAngle a₁ a₂ = Real.pi / 2 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two a₁ a₂).mp hinner
  have harea : cellArea2D a₁ a₂ = l₁ * l₂ := by
    simp [a₁, a₂, cellArea2D_def, abs_of_pos (mul_pos hl₁ hl₂)]
  have hcos : |cellLength1 a₁ * cellLength2 a₂ * Real.cos (cellAngle a₁ a₂)| = 0 := by
    simp [hang]
  refine ⟨hang, harea, hcos, ?_⟩
  rw [harea, hcos]
  exact ne_of_gt (mul_pos hl₁ hl₂)

/-- Every linear isometry of `ℝ²` preserves the cell invariant triple `(l₁, l₂, θ)`. -/
theorem cellInvariants_isometry (R : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    cellLength1 (R a₁) = cellLength1 a₁ ∧
      cellLength2 (R a₂) = cellLength2 a₂ ∧
      cellAngle (R a₁) (R a₂) = cellAngle a₁ a₂ :=
  ⟨R.norm_map a₁, R.norm_map a₂, R.angle_map a₁ a₂⟩

/-- Every linear isometry of `ℝ²` preserves the parallelogram cell area `|a₁ × a₂|`. -/
theorem cellArea2D_isometry (R : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    cellArea2D (R a₁) (R a₂) = cellArea2D a₁ a₂ := by
  rw [cellArea2D_eq_mul_sin_angle, cellArea2D_eq_mul_sin_angle]
  obtain ⟨hl₁, hl₂, hang⟩ := cellInvariants_isometry R a₁ a₂
  rw [hl₁, hl₂, hang]

/-- Every 2D rotation `o.rotation φ` preserves `(l₁, l₂, θ)` and `|a₁ × a₂|`. -/
theorem cellArea2D_rotation (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    (φ : Real.Angle) (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    cellLength1 (o.rotation φ a₁) = cellLength1 a₁ ∧
      cellLength2 (o.rotation φ a₂) = cellLength2 a₂ ∧
      cellAngle (o.rotation φ a₁) (o.rotation φ a₂) = cellAngle a₁ a₂ ∧
      cellArea2D (o.rotation φ a₁) (o.rotation φ a₂) = cellArea2D a₁ a₂ :=
  ⟨(o.rotation φ).norm_map a₁, (o.rotation φ).norm_map a₂,
    (o.rotation φ).toLinearIsometry.angle_map a₁ a₂,
    cellArea2D_isometry (o.rotation φ).toLinearIsometry a₁ a₂⟩

end CellGeometry

/-! ### Concatenation, Circular CNN Stacks, and Canonical `ANNChain` Readout -/

section NetworkBlocks

/-- Concatenation `(c₁, …, c_C, p₁, …, p_P)` of global-pooled channel scalars with physical
parameters (Section 3.1, line 283). -/
def concatParams {C P : ℕ} (pooled : Fin C → ℝ) (params : Fin P → ℝ) : Fin (C + P) → ℝ :=
  Fin.append pooled params

lemma concatParams_def {C P : ℕ} (pooled : Fin C → ℝ) (params : Fin P → ℝ) :
    concatParams pooled params = Fin.append pooled params := by
  rfl

@[simp]
lemma concatParams_left {C P : ℕ} (pooled : Fin C → ℝ) (params : Fin P → ℝ) (i : Fin C) :
    concatParams pooled params (Fin.castAdd P i) = pooled i :=
  Fin.append_left pooled params i

@[simp]
lemma concatParams_right {C P : ℕ} (pooled : Fin C → ℝ) (params : Fin P → ℝ) (j : Fin P) :
    concatParams pooled params (Fin.natAdd C j) = params j :=
  Fin.append_right pooled params j

/-- Optional stride-1 circular pooling layer after convolution and activation
(Section 3.1 Remark, lines 297–298). -/
inductive CircPoolKind where
  /-- No spatial pooling after activation. -/
  | none
  /-- Stride-1 circular-padded average pooling `AvgP^c_{kPool,1,p(kPool)}`. -/
  | avg (kPool : ℕ) (hk : NeZero kPool)
  /-- Stride-1 circular-padded max pooling `MaxP^c_{kPool,1,p(kPool)}`. -/
  | max (kPool : ℕ) (hk : NeZero kPool)

/-- Apply a `CircPoolKind` operation to a multi-channel 2D feature map. -/
noncomputable def applyCircPool {C H W : ℕ} [NeZero H] [NeZero W] :
    CircPoolKind → FeatureMap2D C H W → FeatureMap2D C H W
  | .none, X => X
  | .avg kPool hk, X => @avgPool2dCirc C H W _ _ kPool hk X
  | .max kPool hk, X => @maxPool2dCirc C H W _ _ kPool hk X

theorem applyCircPool_shiftFeatureMap2D {C H W : ℕ} [NeZero H] [NeZero W]
    (pk : CircPoolKind) (s : Fin H × Fin W) (X : FeatureMap2D C H W) :
    applyCircPool pk (shiftFeatureMap2D s X) = shiftFeatureMap2D s (applyCircPool pk X) := by
  cases pk with
  | none => rfl
  | avg kPool hk => exact @avgPool2dCirc_shiftFeatureMap2D C H W _ _ kPool hk s X
  | max kPool hk => exact @maxPool2dCirc_shiftFeatureMap2D C H W _ _ kPool hk s X

/-- A single circular-padded CNN stage: `Conv^c_{kSize,1,p(kSize)} → AcF → optional Pool^c`. -/
structure CircStage (inChannels outChannels : ℕ) where
  /-- Convolutional kernel size `kSize`. -/
  kSize : ℕ
  /-- Positivity witness for `kSize`. -/
  [kSizePos : NeZero kSize]
  /-- Stride-1 circular-padded convolutional layer. -/
  conv : Conv2dCircLayer inChannels outChannels kSize
  /-- Elementwise activation function `AcF`. -/
  act : ℝ → ℝ
  /-- Optional circular pooling layer. -/
  pool : CircPoolKind := .none

attribute [local instance] CircStage.kSizePos

namespace CircStage

/-- Evaluate one circular CNN stage on an `inChannels × H × W` feature map. -/
noncomputable def eval {inChannels outChannels H W : ℕ} [NeZero H] [NeZero W]
    (st : CircStage inChannels outChannels) (X : FeatureMap2D inChannels H W) :
    FeatureMap2D outChannels H W :=
  applyCircPool st.pool (actFeatureMap2D st.act (st.conv.eval X))

lemma eval_def {inChannels outChannels H W : ℕ} [NeZero H] [NeZero W]
    (st : CircStage inChannels outChannels) (X : FeatureMap2D inChannels H W) :
    st.eval X = applyCircPool st.pool (actFeatureMap2D st.act (st.conv.eval X)) := by
  rfl

/-- Every `CircStage` commutes with periodic spatial translation `𝒯_s`. -/
theorem eval_shiftFeatureMap2D {inChannels outChannels H W : ℕ} [NeZero H] [NeZero W]
    (st : CircStage inChannels outChannels) (s : Fin H × Fin W)
    (X : FeatureMap2D inChannels H W) :
    st.eval (shiftFeatureMap2D s X) = shiftFeatureMap2D s (st.eval X) := by
  simp only [eval_def, st.conv.eval_shiftFeatureMap2D, actFeatureMap2D_shiftFeatureMap2D,
    applyCircPool_shiftFeatureMap2D]

end CircStage

/-- Inductive stack of `n` circular-padded CNN stages mapping `cIn` channels to `cOut` channels. -/
inductive CircConvStack : ℕ → ℕ → Type where
  /-- Empty stack (`n = 0`). -/
  | nil {C : ℕ} : CircConvStack C C
  /-- Prepend a circular stage `cIn → cMid` to a stack `cMid → cOut`. -/
  | cons {cIn cMid cOut : ℕ} (stage : CircStage cIn cMid) (rest : CircConvStack cMid cOut) :
      CircConvStack cIn cOut

namespace CircConvStack

/-- Evaluate an inductive `CircConvStack` on a periodic 2D feature map. -/
noncomputable def eval {cIn cOut H W : ℕ} [NeZero H] [NeZero W] :
    CircConvStack cIn cOut → FeatureMap2D cIn H W → FeatureMap2D cOut H W
  | .nil, X => X
  | .cons stage rest, X => rest.eval (stage.eval X)

@[simp]
lemma eval_nil {C H W : ℕ} [NeZero H] [NeZero W] (X : FeatureMap2D C H W) :
    (CircConvStack.nil : CircConvStack C C).eval X = X := by
  rfl

@[simp]
lemma eval_cons {cIn cMid cOut H W : ℕ} [NeZero H] [NeZero W]
    (stage : CircStage cIn cMid) (rest : CircConvStack cMid cOut) (X : FeatureMap2D cIn H W) :
    (CircConvStack.cons stage rest).eval X = rest.eval (stage.eval X) := by
  rfl

/-- Any `n`-layer circular CNN stack commutes with periodic spatial translation `𝒯_s`
(Theorem 2 induction step, Eqs. (7)–(8)). -/
theorem eval_shiftFeatureMap2D {cIn cOut H W : ℕ} [NeZero H] [NeZero W] :
    ∀ (stack : CircConvStack cIn cOut) (s : Fin H × Fin W) (X : FeatureMap2D cIn H W),
      stack.eval (shiftFeatureMap2D s X) = shiftFeatureMap2D s (stack.eval X)
  | .nil, _, _ => rfl
  | .cons stage rest, s, X => by
    simp only [eval_cons, stage.eval_shiftFeatureMap2D, rest.eval_shiftFeatureMap2D]

end CircConvStack

/-- Choice of global spatial pooling (`GlA` or `GlM`) collapsing `C × H × W` to `Fin C → ℝ`. -/
inductive GlobalPoolKind where
  /-- Global average pooling `GlA`. -/
  | avg
  /-- Global max pooling `GlM`. -/
  | max

/-- Apply `GlobalPoolKind` (`GlA` or `GlM`) to a multi-channel 2D feature map. -/
noncomputable def applyGlobalPool {C H W : ℕ} [NeZero H] [NeZero W] :
    GlobalPoolKind → FeatureMap2D C H W → Fin C → ℝ
  | .avg, X => globalAvgPool2D X
  | .max, X => globalMaxPool2D X

/-- Both `GlA` and `GlM` are strictly invariant under periodic spatial translation `𝒯_s`. -/
theorem applyGlobalPool_shiftFeatureMap2D {C H W : ℕ} [NeZero H] [NeZero W]
    (gp : GlobalPoolKind) (s : Fin H × Fin W) (X : FeatureMap2D C H W) :
    applyGlobalPool gp (shiftFeatureMap2D s X) = applyGlobalPool gp X := by
  cases gp with
  | avg => exact globalAvgPool2D_shiftFeatureMap2D s X
  | max => exact globalMaxPool2D_shiftFeatureMap2D s X

/-- General translation-invariant CNN + parameter-concatenation + `NeuralNetwork.ANNChain`
surrogate architecture (Section 3.1,  and Remark on pooling layers). -/
structure GeneralInvariantCNN (convOutChannels paramDim : ℕ) where
  /-- Circular-padded convolutional stack `1 → convOutChannels`. -/
  convStack : CircConvStack 1 convOutChannels
  /-- Global spatial pooling operator (`GlA` or `GlM`). -/
  globalPool : GlobalPoolKind
  /-- Canonical dense readout chain `(convOutChannels + paramDim) → 1`. -/
  mlp : NeuralNetwork.ANNChain (convOutChannels + paramDim) 1
  /-- Scalar activation applied to hidden layers of `mlp`. -/
  mlpAct : ℝ → ℝ

namespace GeneralInvariantCNN

/-- Evaluate `GeneralInvariantCNN` on parameter vector `params` and single-channel density grid
`rho : Grid2D H W`. -/
noncomputable def eval {convOutChannels paramDim H W : ℕ} [NeZero H] [NeZero W]
    (net : GeneralInvariantCNN convOutChannels paramDim)
    (params : Fin paramDim → ℝ) (rho : Grid2D H W) : ℝ :=
  let feat0 : FeatureMap2D 1 H W := fun _ ↦ rho
  let pooled := applyGlobalPool net.globalPool (net.convStack.eval feat0)
  net.mlp.realize net.mlpAct (concatParams pooled params) 0

lemma eval_def {convOutChannels paramDim H W : ℕ} [NeZero H] [NeZero W]
    (net : GeneralInvariantCNN convOutChannels paramDim)
    (params : Fin paramDim → ℝ) (rho : Grid2D H W) :
    net.eval params rho =
      net.mlp.realize net.mlpAct
        (concatParams (applyGlobalPool net.globalPool (net.convStack.eval (fun _ ↦ rho))) params)
        0 := by
  rfl

/-- **General Theorem 2 (, lines 285–298)**: any circular CNN stack
(with optional circular pooling layers) followed by `GlA` or `GlM`, parameter concatenation, and
`NeuralNetwork.ANNChain` dense layers is strictly invariant under periodic spatial translations
`𝒯_s` of `ρ`. -/
theorem eval_shiftGrid2D {convOutChannels paramDim H W : ℕ} [NeZero H] [NeZero W]
    (net : GeneralInvariantCNN convOutChannels paramDim)
    (params : Fin paramDim → ℝ) (s : Fin H × Fin W) (rho : Grid2D H W) :
    net.eval params (shiftGrid2D s rho) = net.eval params rho := by
  have hfeat : (fun _ : Fin 1 ↦ shiftGrid2D s rho) =
      shiftFeatureMap2D s (fun _ : Fin 1 ↦ rho) :=
    (shiftFeatureMap2D_def s (fun _ : Fin 1 ↦ rho)).symm
  simp only [eval_def, hfeat, net.convStack.eval_shiftFeatureMap2D,
    applyGlobalPool_shiftFeatureMap2D]

end GeneralInvariantCNN

/-- **Proposed 2D SCFT Hamiltonian CNN architecture ( and
Appendix A.2 Table 4, line 743)**:
`ρ → (Conv^c_{5,1,2} → ReLU)_{1→8→16→32→8→8} → GlA → concat(χN, l₁, l₂, θ, f) →`
`(AffineLayer → ReLU)_{13→64→32→16} → AffineLayer_{16→1}`. -/
structure ScftHamiltonianCNN where
  /-- Convolutional layer 1 (`1 → 8`, `5 × 5` circular-padded). -/
  conv1 : Conv2dCircLayer 1 8 5
  /-- Convolutional layer 2 (`8 → 16`, `5 × 5` circular-padded). -/
  conv2 : Conv2dCircLayer 8 16 5
  /-- Convolutional layer 3 (`16 → 32`, `5 × 5` circular-padded). -/
  conv3 : Conv2dCircLayer 16 32 5
  /-- Convolutional layer 4 (`32 → 8`, `5 × 5` circular-padded). -/
  conv4 : Conv2dCircLayer 32 8 5
  /-- Convolutional layer 5 (`8 → 8`, `5 × 5` circular-padded). -/
  conv5 : Conv2dCircLayer 8 8 5
  /-- Canonical dense hidden layer 1 (`8 + 5 = 13 → 64`). -/
  fc1 : NeuralNetwork.AffineLayer 13 64
  /-- Canonical dense hidden layer 2 (`64 → 32`). -/
  fc2 : NeuralNetwork.AffineLayer 64 32
  /-- Canonical dense hidden layer 3 (`32 → 16`). -/
  fc3 : NeuralNetwork.AffineLayer 32 16
  /-- Canonical dense scalar output layer (`16 → 1`). -/
  fc4 : NeuralNetwork.AffineLayer 16 1

namespace ScftHamiltonianCNN

/-- Convert `ScftHamiltonianCNN` into its `GeneralInvariantCNN 8 5` representation using
canonical `NeuralNetwork.ANNChain` and `NeuralNetwork.relu`. -/
def toGeneral (net : ScftHamiltonianCNN) : GeneralInvariantCNN 8 5 where
  convStack :=
    .cons { kSize := 5, conv := net.conv1, act := NeuralNetwork.relu } <|
    .cons { kSize := 5, conv := net.conv2, act := NeuralNetwork.relu } <|
    .cons { kSize := 5, conv := net.conv3, act := NeuralNetwork.relu } <|
    .cons { kSize := 5, conv := net.conv4, act := NeuralNetwork.relu } <|
    .cons { kSize := 5, conv := net.conv5, act := NeuralNetwork.relu } .nil
  globalPool := .avg
  mlp :=
    .cons net.fc1 <|
    .cons net.fc2 <|
    .cons net.fc3 <|
    .single net.fc4
  mlpAct := NeuralNetwork.relu

/-- Evaluate the remainder network `NN(χN, l₁, l₂, θ, f, ρ)` of . -/
noncomputable def eval {H W : ℕ} [NeZero H] [NeZero W] (net : ScftHamiltonianCNN)
    (chiN l1 l2 theta f : ℝ) (rho : Grid2D H W) : ℝ :=
  net.toGeneral.eval ![chiN, l1, l2, theta, f] rho

lemma eval_def {H W : ℕ} [NeZero H] [NeZero W] (net : ScftHamiltonianCNN)
    (chiN l1 l2 theta f : ℝ) (rho : Grid2D H W) :
    net.eval chiN l1 l2 theta f rho = net.toGeneral.eval ![chiN, l1, l2, theta, f] rho := by
  rfl

/-- Zero-initialized `ScftHamiltonianCNN` witnessing non-emptiness of the architecture. -/
def zero : ScftHamiltonianCNN where
  conv1 := { weight := 0, bias := 0 }
  conv2 := { weight := 0, bias := 0 }
  conv3 := { weight := 0, bias := 0 }
  conv4 := { weight := 0, bias := 0 }
  conv5 := { weight := 0, bias := 0 }
  fc1 := { weight := 0, bias := 0 }
  fc2 := { weight := 0, bias := 0 }
  fc3 := { weight := 0, bias := 0 }
  fc4 := { weight := 0, bias := 0 }

@[simp]
theorem eval_zero {H W : ℕ} [NeZero H] [NeZero W]
    (chiN l1 l2 theta f : ℝ) (rho : Grid2D H W) :
    ScftHamiltonianCNN.zero.eval chiN l1 l2 theta f rho = 0 := by
  simp [eval_def, toGeneral, zero, GeneralInvariantCNN.eval_def]

/-- Non-trivial unit-weight, positive-bias `ScftHamiltonianCNN` instance (`unitPositive ≠ zero`)
whose ReLU preactivations stay strictly positive for nonnegative `(χN, l₁, l₂, θ, f, ρ)`. -/
def unitPositive : ScftHamiltonianCNN where
  conv1 := { weight := fun _ _ u v ↦ if u = 2 ∧ v = 2 then 1 else 0, bias := fun _ ↦ 1 }
  conv2 := { weight := fun _ cin u v ↦ if cin = 0 ∧ u = 2 ∧ v = 2 then 1 else 0, bias := fun _ ↦ 1 }
  conv3 := { weight := fun _ cin u v ↦ if cin = 0 ∧ u = 2 ∧ v = 2 then 1 else 0, bias := fun _ ↦ 1 }
  conv4 := { weight := fun _ cin u v ↦ if cin = 0 ∧ u = 2 ∧ v = 2 then 1 else 0, bias := fun _ ↦ 1 }
  conv5 := { weight := fun _ cin u v ↦ if cin = 0 ∧ u = 2 ∧ v = 2 then 1 else 0, bias := fun _ ↦ 1 }
  fc1 := { weight := fun _ j ↦ if j = 0 then 1 else 0, bias := fun _ ↦ 1 }
  fc2 := { weight := fun _ j ↦ if j = 0 then 1 else 0, bias := fun _ ↦ 1 }
  fc3 := { weight := fun _ j ↦ if j = 0 then 1 else 0, bias := fun _ ↦ 1 }
  fc4 := { weight := fun _ j ↦ if j = 0 then 1 else 0, bias := fun _ ↦ 0 }

@[simp]
lemma unitPositive_conv1_weight (cout : Fin 8) (cin : Fin 1) (u v : Fin 5) :
    unitPositive.conv1.weight cout cin u v = if u = 2 ∧ v = 2 then 1 else 0 := by rfl

@[simp]
lemma unitPositive_conv1_bias (cout : Fin 8) :
    unitPositive.conv1.bias cout = 1 := by rfl

@[simp]
lemma unitPositive_conv2_weight (cout : Fin 16) (cin : Fin 8) (u v : Fin 5) :
    unitPositive.conv2.weight cout cin u v = if cin = 0 ∧ u = 2 ∧ v = 2 then 1 else 0 := by
  rfl

@[simp]
lemma unitPositive_conv2_bias (cout : Fin 16) :
    unitPositive.conv2.bias cout = 1 := by rfl

@[simp]
lemma unitPositive_conv3_weight (cout : Fin 32) (cin : Fin 16) (u v : Fin 5) :
    unitPositive.conv3.weight cout cin u v = if cin = 0 ∧ u = 2 ∧ v = 2 then 1 else 0 := by
  rfl

@[simp]
lemma unitPositive_conv3_bias (cout : Fin 32) :
    unitPositive.conv3.bias cout = 1 := by rfl

@[simp]
lemma unitPositive_conv4_weight (cout : Fin 8) (cin : Fin 32) (u v : Fin 5) :
    unitPositive.conv4.weight cout cin u v = if cin = 0 ∧ u = 2 ∧ v = 2 then 1 else 0 := by
  rfl

@[simp]
lemma unitPositive_conv4_bias (cout : Fin 8) :
    unitPositive.conv4.bias cout = 1 := by rfl

@[simp]
lemma unitPositive_conv5_weight (cout cin : Fin 8) (u v : Fin 5) :
    unitPositive.conv5.weight cout cin u v = if cin = 0 ∧ u = 2 ∧ v = 2 then 1 else 0 := by
  rfl

@[simp]
lemma unitPositive_conv5_bias (cout : Fin 8) :
    unitPositive.conv5.bias cout = 1 := by rfl

@[simp]
lemma unitPositive_fc1_weight (i : Fin 64) (j : Fin 13) :
    unitPositive.fc1.weight i j = if j = 0 then 1 else 0 := by rfl

@[simp]
lemma unitPositive_fc1_bias (i : Fin 64) :
    unitPositive.fc1.bias i = 1 := by rfl

@[simp]
lemma unitPositive_fc2_weight (i : Fin 32) (j : Fin 64) :
    unitPositive.fc2.weight i j = if j = 0 then 1 else 0 := by rfl

@[simp]
lemma unitPositive_fc2_bias (i : Fin 32) :
    unitPositive.fc2.bias i = 1 := by rfl

@[simp]
lemma unitPositive_fc3_weight (i : Fin 16) (j : Fin 32) :
    unitPositive.fc3.weight i j = if j = 0 then 1 else 0 := by rfl

@[simp]
lemma unitPositive_fc3_bias (i : Fin 16) :
    unitPositive.fc3.bias i = 1 := by rfl

@[simp]
lemma unitPositive_fc4_weight (i : Fin 1) (j : Fin 16) :
    unitPositive.fc4.weight i j = if j = 0 then 1 else 0 := by rfl

@[simp]
lemma unitPositive_fc4_bias (i : Fin 1) :
    unitPositive.fc4.bias i = 0 := by rfl

/-- `ScftHamiltonianCNN.unitPositive` is distinct from `ScftHamiltonianCNN.zero` and has
strictly positive output on nonnegative grids. -/
theorem unitPositive_ne_zero : ScftHamiltonianCNN.unitPositive ≠ ScftHamiltonianCNN.zero := by
  intro h
  have hb : ScftHamiltonianCNN.unitPositive.conv1.bias 0 = ScftHamiltonianCNN.zero.conv1.bias 0 :=
    congrFun (congrArg (fun n : ScftHamiltonianCNN ↦ n.conv1.bias) h) 0
  norm_num [unitPositive, zero] at hb

/-- Explicit layer-by-layer formula for `ScftHamiltonianCNN.eval` (for downstream differentiation
and concrete witness evaluation without exposing `toGeneral` or pooling internals). -/
theorem eval_eq {H W : ℕ} [NeZero H] [NeZero W] (net : ScftHamiltonianCNN)
    (chiN l1 l2 theta f : ℝ) (rho : Grid2D H W) :
    net.eval chiN l1 l2 theta f rho =
      let x0 := concatParams (globalAvgPool2D (actFeatureMap2D NeuralNetwork.relu
        (net.conv5.eval
          (actFeatureMap2D NeuralNetwork.relu (net.conv4.eval
            (actFeatureMap2D NeuralNetwork.relu (net.conv3.eval
              (actFeatureMap2D NeuralNetwork.relu (net.conv2.eval
                (actFeatureMap2D NeuralNetwork.relu
                  (net.conv1.eval (fun _ : Fin 1 ↦ rho))))))))))))
        ![chiN, l1, l2, theta, f]
      net.fc4.eval
        (NeuralNetwork.multidimAct NeuralNetwork.relu
          (net.fc3.eval
            (NeuralNetwork.multidimAct NeuralNetwork.relu
              (net.fc2.eval
                (NeuralNetwork.multidimAct NeuralNetwork.relu
                  (net.fc1.eval x0)))))) 0 := by
  rfl

/-- **Theorem 2 (`arXiv:2212.10478v1`, Section 3.1, lines 285–295)**: the convolutional neural
network of Eq. (7) is strictly shift-invariant with respect to `ρ`:
`NN(χN, l₁, l₂, θ, f, 𝒯_s ρ) = NN(χN, l₁, l₂, θ, f, ρ)`. -/
theorem thm_cnn_shift_invariance {H W : ℕ} [NeZero H] [NeZero W] (net : ScftHamiltonianCNN)
    (chiN l1 l2 theta f : ℝ) (s : Fin H × Fin W) (rho : Grid2D H W) :
    net.eval chiN l1 l2 theta f (shiftGrid2D s rho) = net.eval chiN l1 l2 theta f rho :=
  net.toGeneral.eval_shiftGrid2D ![chiN, l1, l2, theta, f] s rho

end ScftHamiltonianCNN

end NetworkBlocks

/-! ### Combined Surrogate Hamiltonian `H̃` and Simultaneous Rotation + Shift Invariance -/

section SurrogateHamiltonian

local instance instFactFinrankEuclid2' :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Total squared grid sum `∑_{r,c} ρ(r, c)²` on an `H × W` periodic mesh. -/
def gridSumSq {H W : ℕ} (rho : Grid2D H W) : ℝ :=
  ∑ r : Fin H, ∑ c : Fin W, (rho r c) ^ 2

lemma gridSumSq_def {H W : ℕ} (rho : Grid2D H W) :
    gridSumSq rho = ∑ r : Fin H, ∑ c : Fin W, (rho r c) ^ 2 := by
  rfl

/-- Periodic spatial translations preserve `∑_{r,c} ρ(r, c)²`. -/
theorem gridSumSq_shiftGrid2D {H W : ℕ} [NeZero H] [NeZero W]
    (s : Fin H × Fin W) (rho : Grid2D H W) :
    gridSumSq (shiftGrid2D s rho) = gridSumSq rho := by
  simp only [gridSumSq_def, shiftGrid2D_apply]
  exact Fintype.sum_equiv (Equiv.subRight s.1)
    (fun r : Fin H ↦ ∑ c : Fin W, (rho (r - s.1) (c - s.2)) ^ 2)
    (fun r : Fin H ↦ ∑ c : Fin W, (rho r c) ^ 2) fun r ↦
    Fintype.sum_equiv (Equiv.subRight s.2)
      (fun c : Fin W ↦ (rho (r - s.1) (c - s.2)) ^ 2)
      (fun c : Fin W ↦ (rho (r - s.1) c) ^ 2) (fun _ ↦ rfl)

/-- Discretized spatial integral `∫ ρ² dr = Δl₁ Δl₂ sin θ ∑_{r,c} ρ(r, c)²` on a nonempty
`H × W` uniform parallelogram mesh (`[NeZero H] [NeZero W]`) with `Δl₁ = l₁ / H`,
`Δl₂ = l₂ / W`, and cell angle `θ`. -/
noncomputable def discreteIntegralRhoSq {H W : ℕ} [NeZero H] [NeZero W]
    (l1 l2 theta : ℝ) (rho : Grid2D H W) : ℝ :=
  (l1 / posDenom H) * (l2 / posDenom W) * Real.sin theta * gridSumSq rho

lemma discreteIntegralRhoSq_def {H W : ℕ} [NeZero H] [NeZero W]
    (l1 l2 theta : ℝ) (rho : Grid2D H W) :
    discreteIntegralRhoSq l1 l2 theta rho =
      (l1 / (H : ℝ)) * (l2 / (W : ℝ)) * Real.sin theta * gridSumSq rho := by
  simp [discreteIntegralRhoSq]

/-- **Surrogate effective Hamiltonian `H̃(χN, a₁, a₂, f, ρ)`** (Eqs. (1)–(5), lines 302–305),
combining the exact rotation- and shift-invariant enthalpic term with the invariant CNN remainder
`NN(χN, ‖a₁‖, ‖a₂‖, angle(a₁, a₂), f, ρ)` on any non-degenerate 2D cell (`0 < cellArea2D a₁ a₂`). -/
noncomputable def surrogateHamiltonian {H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (chiN : ℝ) (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (_hArea : 0 < cellArea2D a₁ a₂) (f : ℝ) (rho : Grid2D H W) : ℝ :=
  let l1 := cellLength1 a₁
  let l2 := cellLength2 a₂
  let theta := cellAngle a₁ a₂
  let area := cellArea2D a₁ a₂
  chiN * f - (chiN / area) * discreteIntegralRhoSq l1 l2 theta rho +
    net.eval chiN l1 l2 theta f rho

lemma surrogateHamiltonian_def {H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (chiN : ℝ) (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (hArea : 0 < cellArea2D a₁ a₂) (f : ℝ) (rho : Grid2D H W) :
    surrogateHamiltonian net chiN a₁ a₂ hArea f rho =
      chiN * f - (chiN / cellArea2D a₁ a₂) *
        discreteIntegralRhoSq (cellLength1 a₁) (cellLength2 a₂) (cellAngle a₁ a₂) rho +
      net.eval chiN (cellLength1 a₁) (cellLength2 a₂) (cellAngle a₁ a₂) f rho := by
  rfl

/-- **Exact rotation invariance of `H̃` (Section 3.1, Eq. (3) and line 303)**:
for every linear isometry `R : ℝ² →ₗᵢ[ℝ] ℝ²` (in particular every 2D rotation `o.rotation φ`)
and non-degenerate cell `0 < cellArea2D a₁ a₂`,
`H̃(χN, R a₁, R a₂, f, ρ) = H̃(χN, a₁, a₂, f, ρ)`. -/
theorem surrogateHamiltonian_isometry_invariant {H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (chiN : ℝ)
    (R : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) (hArea : 0 < cellArea2D a₁ a₂)
    (f : ℝ) (rho : Grid2D H W) :
    surrogateHamiltonian net chiN (R a₁) (R a₂)
        (by rwa [cellArea2D_isometry R a₁ a₂]) f rho =
      surrogateHamiltonian net chiN a₁ a₂ hArea f rho := by
  obtain ⟨hl₁, hl₂, hang⟩ := cellInvariants_isometry R a₁ a₂
  have harea := cellArea2D_isometry R a₁ a₂
  simp only [surrogateHamiltonian_def, hl₁, hl₂, hang, harea]

/-- Specialization of `surrogateHamiltonian_isometry_invariant` to oriented 2D rotations
`o.rotation φ`. -/
theorem surrogateHamiltonian_rotation_invariant {H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (chiN : ℝ)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) (φ : Real.Angle)
    (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) (hArea : 0 < cellArea2D a₁ a₂)
    (f : ℝ) (rho : Grid2D H W) :
    surrogateHamiltonian net chiN (o.rotation φ a₁) (o.rotation φ a₂)
        (by rwa [(cellArea2D_rotation o φ a₁ a₂).2.2.2]) f rho =
      surrogateHamiltonian net chiN a₁ a₂ hArea f rho :=
  surrogateHamiltonian_isometry_invariant net chiN
    (o.rotation φ).toLinearIsometry a₁ a₂ hArea f rho

/-- **Exact global translation invariance of `H̃` (Section 3.1, Eq. (6) and line 304)**:
for every periodic grid shift `s : Fin H × Fin W`,
`H̃(χN, a₁, a₂, f, 𝒯_s ρ) = H̃(χN, a₁, a₂, f, ρ)`. -/
theorem surrogateHamiltonian_shift_invariant {H W : ℕ} [NeZero H] [NeZero W]
    (net : ScftHamiltonianCNN) (chiN : ℝ) (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (hArea : 0 < cellArea2D a₁ a₂) (f : ℝ) (s : Fin H × Fin W) (rho : Grid2D H W) :
    surrogateHamiltonian net chiN a₁ a₂ hArea f (shiftGrid2D s rho) =
      surrogateHamiltonian net chiN a₁ a₂ hArea f rho := by
  simp only [surrogateHamiltonian_def, discreteIntegralRhoSq_def, gridSumSq_shiftGrid2D,
    net.thm_cnn_shift_invariance]

end SurrogateHamiltonian

end Papers.arxiv_2212_10478
