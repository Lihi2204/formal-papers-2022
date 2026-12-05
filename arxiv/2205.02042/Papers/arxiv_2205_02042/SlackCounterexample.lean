module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, Bharat Kumar, Deepmala, A. K.
   Das, "Solution of Tensor Complementarity Problem Using Homotopy Function", arXiv:2205.02042,
   https://arxiv.org/abs/2205.02042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02042.Boundedness

/-!
# `R₀`-Tensor Counterexample for Sharpness of Slack Boundedness

Formalization under standard Lean axioms of the `R₀`-tensor counterexample demonstrating
sharpness of the slack-boundedness hypothesis `hslacks` in Theorem `\label{001}`
(`bounded_homotopyZeroSet_of_isR0Tensor` / `bounded_homotopyCurve_of_isR0Tensor` in
`GlobalBoundedness.lean`):

- **Tensor and data (`slackCounterexampleTensor`, `slackCounterexampleVec`,
  `isR0Tensor_slackCounterexampleTensor`)**: `m = 2`, `ι = Fin 1`, `A = -1`, `q = -1`.
  Here `A` is an `R₀`-tensor (`(-x 0) * x 0 = 0` with `0 ≤ x 0` forces `x 0 = 0`).
- **Open neighborhood of initial points (`slackCounterexampleBox`,
  `isOpen_slackCounterexampleBox`, `ones_mem_slackCounterexampleBox`,
  `slackCounterexampleBox_subset_interiorDomain`)**: all coordinates of `v₀` lie in
  `Set.Ioo (31 / 32 : ℝ) (33 / 32)`.
- **Uniformly bounded `x`-path with unbounded `z₂`
  (`exists_regular_isR0Tensor_bounded_x_not_isBounded_homotopyCurve`)**:
  for every `v₀ ∈ slackCounterexampleBox` (in particular, intersecting the dense regular-value
  set from `dense_isRegularValue_homotopyFun`), the connected homotopy curve
  `homotopyCurve slackCounterexampleTensor slackCounterexampleVec v₀` contains a continuous branch
  on `(1 / (v₀.2.1 0 + 1), 1]` along which `x` stays uniformly bounded (`≤ 2`) while
  `z₂ → +∞` as `μ → (1 / (v₀.2.1 0 + 1))⁺`.

## Source correspondence

Anchored to `output.tex`, Section 3, Theorem `\label{001}` (lines
301–358).
-/

public section

open Filter Matrix Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2205_02042

/-! ### Part 1: Tensor, Vector, `R₀` Property, and Open Initial Box -/

/-- Constant `(-1)` order-`2` tensor on `Fin 1`. -/
@[expose] def slackCounterexampleTensor : (Fin 2 → Fin 1) → ℝ := fun _ ↦ -1

/-- Definitional expansion of `slackCounterexampleTensor`. -/
theorem slackCounterexampleTensor_def :
    slackCounterexampleTensor = fun _ : Fin 2 → Fin 1 ↦ (-1 : ℝ) := by
  rfl

/-- Constant `(-1)` right-hand vector on `Fin 1`. -/
@[expose] def slackCounterexampleVec : Fin 1 → ℝ := fun _ ↦ -1

/-- Definitional expansion of `slackCounterexampleVec`. -/
theorem slackCounterexampleVec_def : slackCounterexampleVec = fun _ : Fin 1 ↦ (-1 : ℝ) := by
  rfl

/-- `slackCounterexampleTensor` is an `R₀`-tensor. -/
theorem isR0Tensor_slackCounterexampleTensor :
    Complementarity.IsR0Tensor slackCounterexampleTensor := by
  rw [Complementarity.isR0Tensor_iff]
  intro x hx
  rcases Complementarity.isTCPSolution_iff.mp hx with ⟨_, _, hcomp⟩
  have hmul : Complementarity.tensorMulVec slackCounterexampleTensor x 0 = -x 0 := by
    rw [Complementarity.tensorMulVec_apply (by omega : 1 ≤ 2), Fintype.sum_unique]
    simp [slackCounterexampleTensor]
  have h0 := hcomp 0
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, hmul] at h0
  have hsq : x 0 * x 0 = 0 := by linarith
  ext i
  fin_cases i
  exact mul_self_eq_zero.mp hsq

/-- Open box neighborhood of `(1, 1, 1, 1)` inside `interiorDomain (Fin 1)` with all
coordinates in `(31 / 32, 33 / 32)`. -/
def slackCounterexampleBox : Set (StateSpace (Fin 1)) :=
  {v | v.1 0 ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32) ∧
    v.2.1 0 ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32) ∧
    v.2.2.1 0 ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32) ∧
    v.2.2.2 0 ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32)}

/-- Definitional expansion of `slackCounterexampleBox`. -/
theorem slackCounterexampleBox_def :
    slackCounterexampleBox =
      {v : StateSpace (Fin 1) |
        v.1 0 ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32) ∧
        v.2.1 0 ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32) ∧
        v.2.2.1 0 ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32) ∧
        v.2.2.2 0 ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32)} := by
  rfl

/-- Membership characterization for `slackCounterexampleBox`. -/
@[simp]
theorem mem_slackCounterexampleBox {v : StateSpace (Fin 1)} :
    v ∈ slackCounterexampleBox ↔
      v.1 0 ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32) ∧
      v.2.1 0 ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32) ∧
      v.2.2.1 0 ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32) ∧
      v.2.2.2 0 ∈ Set.Ioo (31 / 32 : ℝ) (33 / 32) := by
  rfl

/-- `slackCounterexampleBox` is open in `StateSpace (Fin 1)`. -/
theorem isOpen_slackCounterexampleBox : IsOpen slackCounterexampleBox := by
  have heq : slackCounterexampleBox =
      ((fun v : StateSpace (Fin 1) ↦ v.1 0) ⁻¹' Set.Ioo (31 / 32 : ℝ) (33 / 32)) ∩
      ((fun v : StateSpace (Fin 1) ↦ v.2.1 0) ⁻¹' Set.Ioo (31 / 32 : ℝ) (33 / 32)) ∩
      ((fun v : StateSpace (Fin 1) ↦ v.2.2.1 0) ⁻¹' Set.Ioo (31 / 32 : ℝ) (33 / 32)) ∩
      ((fun v : StateSpace (Fin 1) ↦ v.2.2.2 0) ⁻¹' Set.Ioo (31 / 32 : ℝ) (33 / 32)) := by
    ext v
    simp [slackCounterexampleBox, and_assoc]
  rw [heq]
  exact (((isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_fst)).inter
    (isOpen_Ioo.preimage ((continuous_apply 0).comp (continuous_fst.comp continuous_snd)))).inter
    (isOpen_Ioo.preimage
      ((continuous_apply 0).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))).inter
    (isOpen_Ioo.preimage
      ((continuous_apply 0).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))

/-- `(1, 1, 1, 1)` belongs to `slackCounterexampleBox`. -/
theorem ones_mem_slackCounterexampleBox :
    (fun _ : Fin 1 ↦ (1 : ℝ), fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1) ∈ slackCounterexampleBox := by
  norm_num [slackCounterexampleBox]

/-- Every point of `slackCounterexampleBox` lies in `interiorDomain (Fin 1)`. -/
theorem slackCounterexampleBox_subset_interiorDomain :
    slackCounterexampleBox ⊆ interiorDomain (Fin 1) := by
  intro v hv
  rw [mem_interiorDomain]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    rw [Subsingleton.elim i 0]
  · linarith [hv.1.1]
  · linarith [hv.2.1.1]
  · linarith [hv.2.2.1.1]
  · linarith [hv.2.2.2.1]

/-! ### Part 2: Scalar Reduction and Monotonicity of `slackH1` -/

private lemma partialSymmetrize_slackCounterexampleTensor :
    Complementarity.partialSymmetrize slackCounterexampleTensor = slackCounterexampleTensor := by
  ext α
  simp [slackCounterexampleTensor]

private lemma tensorMulVec_slackCounterexampleTensor (u : Fin 1 → ℝ) (i : Fin 1) :
    Complementarity.tensorMulVec slackCounterexampleTensor u i = -u 0 := by
  rw [Complementarity.tensorMulVec_apply (by omega : 1 ≤ 2), Fintype.sum_unique]
  simp [slackCounterexampleTensor]

private lemma tensorMulMat_slackCounterexampleTensor (u : Fin 1 → ℝ) (i j : Fin 1) :
    Complementarity.tensorMulMat
      (Complementarity.partialSymmetrize slackCounterexampleTensor) u i j = -1 := by
  rw [partialSymmetrize_slackCounterexampleTensor,
    Complementarity.tensorMulMat_apply (by omega : 2 ≤ 2), Fintype.sum_unique]
  simp [slackCounterexampleTensor]

private noncomputable def slackA (v₀ : StateSpace (Fin 1)) (μ : ℝ) : ℝ :=
  μ * (v₀.2.1 0 + 1) - 1

private lemma slackA_pos {v₀ : StateSpace (Fin 1)} (hv₀ : v₀ ∈ slackCounterexampleBox)
    {μ : ℝ} (hμ : 1 / (v₀.2.1 0 + 1) < μ) :
    0 < slackA v₀ μ := by
  have hw0_pos : (0 : ℝ) < v₀.2.1 0 + 1 := by linarith [hv₀.2.1.1]
  have hmul := (div_lt_iff₀ hw0_pos).mp hμ
  dsimp [slackA]
  linarith

private lemma slackA_bounds {v₀ : StateSpace (Fin 1)} (hv₀ : v₀ ∈ slackCounterexampleBox)
    {μ : ℝ} (hμ_le : μ ≤ 13 / 20) :
    slackA v₀ μ ≤ 41 / 128 := by
  have hw0_hi : v₀.2.1 0 < 33 / 32 := hv₀.2.1.2
  have hw0_lo : 31 / 32 < v₀.2.1 0 := hv₀.2.1.1
  have h1 : μ * (v₀.2.1 0 + 1) ≤ (13 / 20) * (65 / 32) := by
    by_cases hμ_nn : 0 ≤ μ
    · exact mul_le_mul hμ_le (by linarith) (by linarith) (by norm_num)
    · have hlt : μ * (v₀.2.1 0 + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hμ_nn)) (by linarith)
      linarith
  dsimp [slackA]
  linarith

private noncomputable def slackW (v₀ : StateSpace (Fin 1)) (μ x : ℝ) : ℝ :=
  slackA v₀ μ - (1 - μ) * x

private noncomputable def slackZ1 (v₀ : StateSpace (Fin 1)) (μ x : ℝ) : ℝ :=
  μ * v₀.2.2.1 0 * v₀.1 0 / x

private noncomputable def slackZ2 (v₀ : StateSpace (Fin 1)) (μ x : ℝ) : ℝ :=
  μ * v₀.2.2.2 0 * v₀.2.1 0 / slackW v₀ μ x - (1 - μ) * x

private noncomputable def slackH1 (v₀ : StateSpace (Fin 1)) (μ x : ℝ) : ℝ :=
  (1 - μ) * (slackW v₀ μ x - slackZ1 v₀ μ x - x + slackZ2 v₀ μ x) + μ * (x - v₀.1 0)

private lemma slackH1_sub_eq {v₀ : StateSpace (Fin 1)} {μ x₁ x₂ : ℝ}
    (hx₁_ne : x₁ ≠ 0) (hx₂_ne : x₂ ≠ 0)
    (hw₁_ne : slackW v₀ μ x₁ ≠ 0) (hw₂_ne : slackW v₀ μ x₂ ≠ 0) :
    slackH1 v₀ μ x₂ - slackH1 v₀ μ x₁ =
      (x₂ - x₁) *
        ((1 - μ) * μ * v₀.1 0 * v₀.2.2.1 0 / (x₁ * x₂) +
          (1 - μ) ^ 2 * μ * v₀.2.1 0 * v₀.2.2.2 0 / (slackW v₀ μ x₁ * slackW v₀ μ x₂) +
          (-2 * μ ^ 2 + 6 * μ - 3)) := by
  have hterm_z1 : slackZ1 v₀ μ x₁ - slackZ1 v₀ μ x₂ =
      (x₂ - x₁) * (μ * v₀.1 0 * v₀.2.2.1 0 / (x₁ * x₂)) := by
    dsimp [slackZ1]
    field_simp [hx₁_ne, hx₂_ne]
  have hterm_z2 : slackZ2 v₀ μ x₂ - slackZ2 v₀ μ x₁ =
      (x₂ - x₁) *
        ((1 - μ) * μ * v₀.2.1 0 * v₀.2.2.2 0 / (slackW v₀ μ x₁ * slackW v₀ μ x₂) - (1 - μ)) := by
    have hw_diff : slackW v₀ μ x₁ - slackW v₀ μ x₂ = (1 - μ) * (x₂ - x₁) := by
      dsimp [slackW]; ring
    dsimp [slackZ2]
    have hfrac : μ * v₀.2.2.2 0 * v₀.2.1 0 / slackW v₀ μ x₂ -
        μ * v₀.2.2.2 0 * v₀.2.1 0 / slackW v₀ μ x₁ =
        (x₂ - x₁) * ((1 - μ) * μ * v₀.2.1 0 * v₀.2.2.2 0 / (slackW v₀ μ x₁ * slackW v₀ μ x₂)) := by
      field_simp [hw₁_ne, hw₂_ne]
      linear_combination (μ * v₀.2.2.2 0 * v₀.2.1 0) * hw_diff
    linear_combination hfrac
  have hw_sub : slackW v₀ μ x₂ - slackW v₀ μ x₁ = -(1 - μ) * (x₂ - x₁) := by
    dsimp [slackW]; ring
  dsimp [slackH1]
  linear_combination (1 - μ) * hw_sub + (1 - μ) * hterm_z1 + (1 - μ) * hterm_z2

private lemma slackH1_cofactor_pos_case1 {v₀ : StateSpace (Fin 1)}
    (hv₀ : v₀ ∈ slackCounterexampleBox) {μ : ℝ}
    (hμ_lb : 32 / 65 ≤ μ) (h1μ_ge : 7 / 20 ≤ 1 - μ) (hA_le : slackA v₀ μ ≤ 41 / 128)
    {x₁ x₂ : ℝ} (hx₁_pos : 0 < x₁) (hx_lt : x₁ < x₂)
    (hsplit : (1 - μ) * x₂ ≤ 3 / 5 * slackA v₀ μ) :
    67 / 125 < (1 - μ) * μ * v₀.1 0 * v₀.2.2.1 0 / (x₁ * x₂) := by
  have h1μ_pos : 0 < 1 - μ := by linarith
  have hμ_pos : 0 < μ := by linarith
  have hx₀_pos : 0 < v₀.1 0 := by linarith [hv₀.1.1]
  have hz1₀_pos : 0 < v₀.2.2.1 0 := by linarith [hv₀.2.2.1.1]
  have hprod1_lb : 961 / 1024 < v₀.1 0 * v₀.2.2.1 0 := by
    nlinarith [hv₀.1.1, hv₀.2.2.1.1]
  have hx₂_pos : 0 < x₂ := lt_trans hx₁_pos hx_lt
  have h1μx1_le : (1 - μ) * x₁ ≤ 3 / 5 * slackA v₀ μ := by nlinarith
  have hx_prod_pos : 0 < (1 - μ) ^ 2 * (x₁ * x₂) := by positivity
  have hx_prod_le : (1 - μ) ^ 2 * (x₁ * x₂) ≤ (3 / 5 * (41 / 128)) ^ 2 := by
    have h1 : (1 - μ) * x₁ ≤ 3 / 5 * (41 / 128) := by linarith
    have h2 : (1 - μ) * x₂ ≤ 3 / 5 * (41 / 128) := by linarith
    have h1_nn : 0 ≤ (1 - μ) * x₁ := mul_nonneg h1μ_pos.le hx₁_pos.le
    have h2_nn : 0 ≤ (1 - μ) * x₂ := mul_nonneg h1μ_pos.le hx₂_pos.le
    have hmul := mul_le_mul h1 h2 h2_nn (by norm_num)
    nlinarith
  have hnum_gt : (1 - μ) ^ 3 * μ * (961 / 1024) <
      (1 - μ) ^ 3 * μ * (v₀.1 0 * v₀.2.2.1 0) := by
    have hfac : 0 < (1 - μ) ^ 3 * μ := by positivity
    exact mul_lt_mul_of_pos_left hprod1_lb hfac
  have hrew1 : (1 - μ) * μ * v₀.1 0 * v₀.2.2.1 0 / (x₁ * x₂) =
      ((1 - μ) ^ 3 * μ * (v₀.1 0 * v₀.2.2.1 0)) / ((1 - μ) ^ 2 * (x₁ * x₂)) := by
    field_simp [h1μ_pos.ne']
  have hdiv_ge : (1 - μ) ^ 3 * μ * (961 / 1024) / (3 / 5 * (41 / 128)) ^ 2 <
      (1 - μ) * μ * v₀.1 0 * v₀.2.2.1 0 / (x₁ * x₂) := by
    rw [hrew1]
    have hstep1 :
        (1 - μ) ^ 3 * μ * (961 / 1024) / (3 / 5 * (41 / 128)) ^ 2 ≤
          (1 - μ) ^ 3 * μ * (961 / 1024) / ((1 - μ) ^ 2 * (x₁ * x₂)) :=
      div_le_div_of_nonneg_left (by positivity) hx_prod_pos hx_prod_le
    have hstep2 :
        (1 - μ) ^ 3 * μ * (961 / 1024) / ((1 - μ) ^ 2 * (x₁ * x₂)) <
          (1 - μ) ^ 3 * μ * (v₀.1 0 * v₀.2.2.1 0) / ((1 - μ) ^ 2 * (x₁ * x₂)) :=
      div_lt_div_of_pos_right hnum_gt hx_prod_pos
    exact lt_of_le_of_lt hstep1 hstep2
  have hnum_lb : (7 / 20 : ℝ) ^ 3 * (32 / 65) * (961 / 1024) ≤
      (1 - μ) ^ 3 * μ * (961 / 1024) := by
    have hp : (7 / 20 : ℝ) ^ 3 ≤ (1 - μ) ^ 3 := by nlinarith
    nlinarith
  have hconst : (67 / 125 : ℝ) <
      ((7 / 20 : ℝ) ^ 3 * (32 / 65) * (961 / 1024)) / (3 / 5 * (41 / 128)) ^ 2 := by
    norm_num
  have h1 : ((7 / 20 : ℝ) ^ 3 * (32 / 65) * (961 / 1024)) / (3 / 5 * (41 / 128)) ^ 2 ≤
      (1 - μ) ^ 3 * μ * (961 / 1024) / (3 / 5 * (41 / 128)) ^ 2 :=
    div_le_div_of_nonneg_right hnum_lb (by positivity)
  linarith

private lemma slackH1_cofactor_pos_case2 {v₀ : StateSpace (Fin 1)}
    (hv₀ : v₀ ∈ slackCounterexampleBox) {μ : ℝ}
    (hμ_lb : 32 / 65 ≤ μ) (h1μ_ge : 7 / 20 ≤ 1 - μ) (hA_le : slackA v₀ μ ≤ 41 / 128)
    {x₁ x₂ : ℝ} (hx₁_pos : 0 < x₁) (hx_lt : x₁ < x₂) (hw₂_pos : 0 < slackW v₀ μ x₂)
    (hsplit : 3 / 5 * slackA v₀ μ < (1 - μ) * x₂) :
    67 / 125 <
      (1 - μ) ^ 2 * μ * v₀.2.1 0 * v₀.2.2.2 0 / (slackW v₀ μ x₁ * slackW v₀ μ x₂) := by
  have h1μ_pos : 0 < 1 - μ := by linarith
  have hμ_pos : 0 < μ := by linarith
  have hw₀_pos : 0 < v₀.2.1 0 := by linarith [hv₀.2.1.1]
  have hz2₀_pos : 0 < v₀.2.2.2 0 := by linarith [hv₀.2.2.2.1]
  have hprod2_lb : 961 / 1024 < v₀.2.1 0 * v₀.2.2.2 0 := by
    nlinarith [hv₀.2.1.1, hv₀.2.2.2.1]
  have hw₂_lt : slackW v₀ μ x₂ < 2 / 5 * (41 / 128) := by
    dsimp [slackW]; linarith
  have hw₁_lt : slackW v₀ μ x₁ < 41 / 128 := by
    have h1 : 0 < (1 - μ) * x₁ := mul_pos h1μ_pos hx₁_pos
    dsimp [slackW]; linarith
  have hw₁_pos : 0 < slackW v₀ μ x₁ := by
    have h1 : slackW v₀ μ x₂ < slackW v₀ μ x₁ := by
      dsimp [slackW]; nlinarith
    linarith
  have hw_prod_pos : 0 < slackW v₀ μ x₁ * slackW v₀ μ x₂ := mul_pos hw₁_pos hw₂_pos
  have hw_prod_lt : slackW v₀ μ x₁ * slackW v₀ μ x₂ < 2 / 5 * (41 / 128) ^ 2 := by
    have h1 := mul_lt_mul' (le_of_lt hw₁_lt) hw₂_lt (le_of_lt hw₂_pos)
      (by norm_num : (0 : ℝ) < 41 / 128)
    nlinarith
  have hnum_gt : (1 - μ) ^ 2 * μ * (961 / 1024) <
      (1 - μ) ^ 2 * μ * (v₀.2.1 0 * v₀.2.2.2 0) := by
    have hfac : 0 < (1 - μ) ^ 2 * μ := by positivity
    exact mul_lt_mul_of_pos_left hprod2_lb hfac
  have hdiv_ge : (1 - μ) ^ 2 * μ * (961 / 1024) / (2 / 5 * (41 / 128) ^ 2) <
      (1 - μ) ^ 2 * μ * v₀.2.1 0 * v₀.2.2.2 0 / (slackW v₀ μ x₁ * slackW v₀ μ x₂) := by
    have hstep1 :
        (1 - μ) ^ 2 * μ * (961 / 1024) / (2 / 5 * (41 / 128) ^ 2) <
          (1 - μ) ^ 2 * μ * (961 / 1024) / (slackW v₀ μ x₁ * slackW v₀ μ x₂) :=
      div_lt_div_of_pos_left (by positivity) hw_prod_pos hw_prod_lt
    have hstep2 :
        (1 - μ) ^ 2 * μ * (961 / 1024) / (slackW v₀ μ x₁ * slackW v₀ μ x₂) <
          (1 - μ) ^ 2 * μ * (v₀.2.1 0 * v₀.2.2.2 0) / (slackW v₀ μ x₁ * slackW v₀ μ x₂) :=
      div_lt_div_of_pos_right hnum_gt hw_prod_pos
    have hmul_rew :
        (1 - μ) ^ 2 * μ * (v₀.2.1 0 * v₀.2.2.2 0) =
          (1 - μ) ^ 2 * μ * v₀.2.1 0 * v₀.2.2.2 0 := by ring
    rw [← hmul_rew]
    exact lt_trans hstep1 hstep2
  have hnum_lb : (7 / 20 : ℝ) ^ 2 * (32 / 65) * (961 / 1024) ≤
      (1 - μ) ^ 2 * μ * (961 / 1024) := by
    have hp : (7 / 20 : ℝ) ^ 2 ≤ (1 - μ) ^ 2 := by nlinarith
    nlinarith
  have hconst : (67 / 125 : ℝ) <
      ((7 / 20 : ℝ) ^ 2 * (32 / 65) * (961 / 1024)) / (2 / 5 * (41 / 128) ^ 2) := by
    norm_num
  have h1 : ((7 / 20 : ℝ) ^ 2 * (32 / 65) * (961 / 1024)) / (2 / 5 * (41 / 128) ^ 2) ≤
      (1 - μ) ^ 2 * μ * (961 / 1024) / (2 / 5 * (41 / 128) ^ 2) :=
    div_le_div_of_nonneg_right hnum_lb (by positivity)
  linarith

private lemma slackH1_strictMonoOn {v₀ : StateSpace (Fin 1)} (hv₀ : v₀ ∈ slackCounterexampleBox)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (1 / (v₀.2.1 0 + 1)) 1) :
    StrictMonoOn (slackH1 v₀ μ) (Set.Ioo 0 (slackA v₀ μ / (1 - μ))) := by
  intro x₁ hx₁ x₂ hx₂ hx_lt
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hx₀_pos : 0 < v₀.1 0 := by linarith [hv₀.1.1]
  have hw₀_pos : 0 < v₀.2.1 0 := by linarith [hv₀.2.1.1]
  have hz1₀_pos : 0 < v₀.2.2.1 0 := by linarith [hv₀.2.2.1.1]
  have hz2₀_pos : 0 < v₀.2.2.2 0 := by linarith [hv₀.2.2.2.1]
  have hμ_pos : 0 < μ := lt_trans (by positivity) hμ.1
  have hw₁_pos : 0 < slackW v₀ μ x₁ := by
    have h1 := (lt_div_iff₀ h1μ_pos).mp hx₁.2
    dsimp [slackW]; linarith
  have hw₂_pos : 0 < slackW v₀ μ x₂ := by
    have h2 := (lt_div_iff₀ h1μ_pos).mp hx₂.2
    dsimp [slackW]; linarith
  rw [← sub_pos, slackH1_sub_eq hx₁.1.ne' hx₂.1.ne' hw₁_pos.ne' hw₂_pos.ne']
  refine mul_pos (sub_pos.mpr hx_lt) ?_
  set t1 := (1 - μ) * μ * v₀.1 0 * v₀.2.2.1 0 / (x₁ * x₂)
  set t2 := (1 - μ) ^ 2 * μ * v₀.2.1 0 * v₀.2.2.2 0 / (slackW v₀ μ x₁ * slackW v₀ μ x₂)
  have ht1_nn : 0 ≤ t1 := div_nonneg (by positivity) (mul_pos hx₁.1 hx₂.1).le
  have ht2_nn : 0 ≤ t2 := div_nonneg (by positivity) (mul_pos hw₁_pos hw₂_pos).le
  by_cases hμ_ge : 13 / 20 ≤ μ
  · have hpoly : 0 < -2 * μ ^ 2 + 6 * μ - 3 := by
      have hid : -2 * μ ^ 2 + 6 * μ - 3 = 3 / 2 - 2 * (μ - 3 / 2) ^ 2 := by ring
      have hsq : (μ - 3 / 2) ^ 2 ≤ (17 / 20) ^ 2 := by nlinarith [hμ.2]
      linarith
    linarith
  · push Not at hμ_ge
    have hμ_ge_lb : 32 / 65 ≤ μ := by
      have hden_lt : v₀.2.1 0 + 1 < 65 / 32 := by linarith [hv₀.2.1.2]
      have h1 : 32 / 65 < 1 / (v₀.2.1 0 + 1) := by
        rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
        linarith
      exact le_of_lt (lt_trans h1 hμ.1)
    have h1μ_ge : 7 / 20 ≤ 1 - μ := by linarith
    have hA_le : slackA v₀ μ ≤ 41 / 128 := slackA_bounds hv₀ (le_of_lt hμ_ge)
    have hpoly_lb : -2243 / 4225 ≤ -2 * μ ^ 2 + 6 * μ - 3 := by
      have hid : -2 * μ ^ 2 + 6 * μ - 3 - (-2243 / 4225) =
          2 * (μ - 32 / 65) * (163 / 65 - μ) := by ring
      have h1 : 0 ≤ μ - 32 / 65 := by linarith
      have h2 : 0 ≤ 163 / 65 - μ := by linarith
      nlinarith
    have hsum_lb : (0 : ℝ) < (67 / 125 : ℝ) + (-2243 / 4225 : ℝ) := by norm_num
    by_cases hsplit : (1 - μ) * x₂ ≤ 3 / 5 * slackA v₀ μ
    · have hterm1 : 67 / 125 < t1 :=
        slackH1_cofactor_pos_case1 hv₀ hμ_ge_lb h1μ_ge hA_le hx₁.1 hx_lt hsplit
      linarith
    · push Not at hsplit
      have hterm2 : 67 / 125 < t2 :=
        slackH1_cofactor_pos_case2 hv₀ hμ_ge_lb h1μ_ge hA_le hx₁.1 hx_lt hw₂_pos hsplit
      linarith

private lemma slackH1_continuousOn {v₀ : StateSpace (Fin 1)}
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (1 / (v₀.2.1 0 + 1)) 1) :
    ContinuousOn (slackH1 v₀ μ) (Set.Ioo 0 (slackA v₀ μ / (1 - μ))) := by
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hw_cont : Continuous (fun x : ℝ ↦ slackW v₀ μ x) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hz1_cont : ContinuousOn (fun x : ℝ ↦ slackZ1 v₀ μ x) (Set.Ioo 0 (slackA v₀ μ / (1 - μ))) :=
    continuousOn_const.div continuous_id.continuousOn fun x hx ↦ hx.1.ne'
  have hz2_cont : ContinuousOn (fun x : ℝ ↦ slackZ2 v₀ μ x)
      (Set.Ioo 0 (slackA v₀ μ / (1 - μ))) := by
    refine (continuousOn_const.div hw_cont.continuousOn fun x hx ↦ ?_).sub
      (continuous_const.mul continuous_id).continuousOn
    have hlt := (lt_div_iff₀ h1μ_pos).mp hx.2
    dsimp [slackW]
    linarith
  exact (continuousOn_const.mul (((hw_cont.continuousOn.sub hz1_cont).sub
    continuous_id.continuousOn).add hz2_cont)).add
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn

private lemma slackBox_pos {v₀ : StateSpace (Fin 1)} (hv₀ : v₀ ∈ slackCounterexampleBox) :
    0 < v₀.1 0 ∧ 0 < v₀.2.1 0 ∧ 0 < v₀.2.2.1 0 ∧ 0 < v₀.2.2.2 0 :=
  ⟨by linarith [hv₀.1.1], by linarith [hv₀.2.1.1],
    by linarith [hv₀.2.2.1.1], by linarith [hv₀.2.2.2.1]⟩

private lemma exists_neg_slackH1 {v₀ : StateSpace (Fin 1)} (hv₀ : v₀ ∈ slackCounterexampleBox)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (1 / (v₀.2.1 0 + 1)) 1) :
    ∃ x ∈ Set.Ioo 0 (min 2 (slackA v₀ μ / (1 - μ))), slackH1 v₀ μ x < 0 := by
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hA_pos : 0 < slackA v₀ μ := slackA_pos hv₀ hμ.1
  rcases slackBox_pos hv₀ with ⟨hx₀_pos, hw₀_pos, hz1₀_pos, hz2₀_pos⟩
  have hμ_pos : 0 < μ := lt_trans (by positivity) hμ.1
  let M : ℝ := (1 - μ) * (slackA v₀ μ + μ * v₀.2.2.2 0 * v₀.2.1 0 / (slackA v₀ μ / 2))
  let C : ℝ := (1 - μ) * μ * v₀.2.2.1 0 * v₀.1 0
  have hC_pos : 0 < C := by positivity
  have hM_nn : 0 ≤ M := by positivity
  let x : ℝ := min (min (1 : ℝ) (slackA v₀ μ / (2 * (1 - μ)))) (C / (2 * (M + 1)))
  have hx_pos : 0 < x := by
    have h1 : 0 < slackA v₀ μ / (2 * (1 - μ)) := by positivity
    have h2 : 0 < C / (2 * (M + 1)) := by positivity
    exact lt_min (lt_min zero_lt_one h1) h2
  have hx_le1 : x ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hx_le_halfA : x ≤ slackA v₀ μ / (2 * (1 - μ)) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hx_lt_end : x < slackA v₀ μ / (1 - μ) := by
    have : slackA v₀ μ / (2 * (1 - μ)) < slackA v₀ μ / (1 - μ) := by
      rw [div_lt_div_iff₀ (by positivity) h1μ_pos]
      nlinarith
    exact lt_of_le_of_lt hx_le_halfA this
  have hx_lt_min : x < min 2 (slackA v₀ μ / (1 - μ)) :=
    lt_min (by linarith) hx_lt_end
  have hw_ge : slackA v₀ μ / 2 ≤ slackW v₀ μ x := by
    have hmul : (1 - μ) * x ≤ slackA v₀ μ / 2 := by
      calc (1 - μ) * x ≤ (1 - μ) * (slackA v₀ μ / (2 * (1 - μ))) :=
            mul_le_mul_of_nonneg_left hx_le_halfA h1μ_pos.le
        _ = slackA v₀ μ / 2 := by field_simp [h1μ_pos.ne']
    dsimp [slackW]
    linarith
  have hw_le : slackW v₀ μ x ≤ slackA v₀ μ := by
    have hmul : 0 ≤ (1 - μ) * x := mul_nonneg h1μ_pos.le hx_pos.le
    dsimp [slackW]
    linarith
  have hz2_le : slackZ2 v₀ μ x ≤ μ * v₀.2.2.2 0 * v₀.2.1 0 / (slackA v₀ μ / 2) := by
    have h1 : μ * v₀.2.2.2 0 * v₀.2.1 0 / slackW v₀ μ x ≤
        μ * v₀.2.2.2 0 * v₀.2.1 0 / (slackA v₀ μ / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hw_ge
    have h2 : 0 ≤ (1 - μ) * x := mul_nonneg h1μ_pos.le hx_pos.le
    dsimp [slackZ2]
    linarith
  have hterm_pos : (1 - μ) * (slackW v₀ μ x + slackZ2 v₀ μ x) ≤ M := by
    have h1 : slackW v₀ μ x + slackZ2 v₀ μ x ≤
        slackA v₀ μ + μ * v₀.2.2.2 0 * v₀.2.1 0 / (slackA v₀ μ / 2) := by linarith
    exact mul_le_mul_of_nonneg_left h1 h1μ_pos.le
  have hz1_big : 2 * (M + 1) ≤ (1 - μ) * slackZ1 v₀ μ x := by
    have hx_le_c : x ≤ C / (2 * (M + 1)) := min_le_right _ _
    have hmul_le : 2 * (M + 1) * x ≤ C := by
      have h1 := mul_le_mul_of_nonneg_left hx_le_c (by positivity : 0 ≤ 2 * (M + 1))
      have h2 : 2 * (M + 1) * (C / (2 * (M + 1))) = C := by
        field_simp [(by positivity : 2 * (M + 1) ≠ 0)]
      linarith
    have hrew : (1 - μ) * slackZ1 v₀ μ x = C / x := by
      dsimp [slackZ1, C]
      ring
    rw [hrew, le_div_iff₀ hx_pos]
    linarith
  have hH1_neg : slackH1 v₀ μ x < 0 := by
    have h1 : (1 - μ) * (slackW v₀ μ x - slackZ1 v₀ μ x - x + slackZ2 v₀ μ x) =
        (1 - μ) * (slackW v₀ μ x + slackZ2 v₀ μ x) - (1 - μ) * slackZ1 v₀ μ x -
          (1 - μ) * x := by ring
    have h1μx_nn : 0 ≤ (1 - μ) * x := mul_nonneg h1μ_pos.le hx_pos.le
    have h2 : μ * (x - v₀.1 0) ≤ μ * (1 - 31 / 32) := by
      nlinarith [hv₀.1.1]
    have h3 : μ * (1 - 31 / 32) ≤ 1 := by nlinarith
    dsimp [slackH1]
    linarith
  exact ⟨x, ⟨hx_pos, hx_lt_min⟩, hH1_neg⟩

private lemma slackH1_pos_upper_small {v₀ : StateSpace (Fin 1)}
    (hv₀ : v₀ ∈ slackCounterexampleBox) {μ : ℝ}
    (hμ : μ ∈ Set.Ioo (1 / (v₀.2.1 0 + 1)) 1) (hcase : slackA v₀ μ / (1 - μ) ≤ 2) :
    ∃ x ∈ Set.Ioo 0 (slackA v₀ μ / (1 - μ)), x ≤ 2 ∧ 0 < slackH1 v₀ μ x := by
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hA_pos : 0 < slackA v₀ μ := slackA_pos hv₀ hμ.1
  rcases slackBox_pos hv₀ with ⟨hx₀_pos, hw₀_pos, hz1₀_pos, hz2₀_pos⟩
  have hμ_pos : 0 < μ := lt_trans (by positivity) hμ.1
  let N : ℝ := (1 - μ) * (slackA v₀ μ +
      μ * v₀.2.2.1 0 * v₀.1 0 / (slackA v₀ μ / (2 * (1 - μ))) +
      2 + 2) + μ * (v₀.1 0)
  have hN_nn : 0 ≤ N := by positivity
  let numZ2 : ℝ := (1 - μ) * μ * v₀.2.2.2 0 * v₀.2.1 0
  have hnumZ2_pos : 0 < numZ2 := by positivity
  let η : ℝ := min (slackA v₀ μ / 2) (numZ2 / (N + 1))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  let x : ℝ := (slackA v₀ μ - η) / (1 - μ)
  have hx_gt_half : slackA v₀ μ / (2 * (1 - μ)) ≤ x := by
    have h1 : slackA v₀ μ / 2 ≤ slackA v₀ μ - η := by
      have : η ≤ slackA v₀ μ / 2 := min_le_left _ _
      linarith
    dsimp [x]
    rw [div_le_div_iff₀ (by positivity) h1μ_pos]
    nlinarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_gt_half
  have hx_lt : x < slackA v₀ μ / (1 - μ) := by
    dsimp [x]
    rw [div_lt_div_iff₀ h1μ_pos h1μ_pos]
    nlinarith
  have hx_le2 : x ≤ 2 := (le_of_lt hx_lt).trans hcase
  have hw_eq : slackW v₀ μ x = η := by
    dsimp [slackW, x]
    field_simp [h1μ_pos.ne']
    ring
  have hz1_le : slackZ1 v₀ μ x ≤ μ * v₀.2.2.1 0 * v₀.1 0 / (slackA v₀ μ / (2 * (1 - μ))) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hx_gt_half
  have h2μ_big : N + 1 ≤ (1 - μ) * (μ * v₀.2.2.2 0 * v₀.2.1 0 / slackW v₀ μ x) := by
    have hrew : (1 - μ) * (μ * v₀.2.2.2 0 * v₀.2.1 0 / slackW v₀ μ x) = numZ2 / η := by
      rw [hw_eq]; dsimp [numZ2]; ring
    rw [hrew, le_div_iff₀ hη_pos]
    have hη_le : η ≤ numZ2 / (N + 1) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hη_le (by positivity : 0 ≤ N + 1)
    have hdiv : (N + 1) * (numZ2 / (N + 1)) = numZ2 := by
      field_simp [(by positivity : N + 1 ≠ 0)]
    linarith
  have hx_le2' : (1 - μ) * x ≤ 2 := by
    have h1 : (1 - μ) * x ≤ 1 * x := mul_le_mul_of_nonneg_right (by linarith) hx_pos.le
    linarith
  have hH1_pos : 0 < slackH1 v₀ μ x := by
    have hw_nn : 0 ≤ slackW v₀ μ x := by rw [hw_eq]; exact le_of_lt hη_pos
    have h_other :
        (1 - μ) * slackZ1 v₀ μ x + (1 - μ) * x + (1 - μ) * ((1 - μ) * x) + μ * v₀.1 0 ≤ N := by
      have h1 : (1 - μ) * ((1 - μ) * x) ≤ (1 - μ) * 2 :=
        mul_le_mul_of_nonneg_left hx_le2' h1μ_pos.le
      have h2 : (1 - μ) * x ≤ (1 - μ) * 2 :=
        mul_le_mul_of_nonneg_left hx_le2 h1μ_pos.le
      have h3 : (1 - μ) * slackZ1 v₀ μ x ≤
          (1 - μ) * (μ * v₀.2.2.1 0 * v₀.1 0 / (slackA v₀ μ / (2 * (1 - μ)))) :=
        mul_le_mul_of_nonneg_left hz1_le h1μ_pos.le
      have h4 : 0 ≤ (1 - μ) * slackA v₀ μ := by positivity
      dsimp [N]
      linarith
    have h1μw_nn : 0 ≤ (1 - μ) * slackW v₀ μ x := mul_nonneg h1μ_pos.le hw_nn
    have hmx_nn : 0 ≤ μ * x := mul_nonneg hμ_pos.le hx_pos.le
    have hrew : slackH1 v₀ μ x =
        (1 - μ) * slackW v₀ μ x +
          (1 - μ) * (μ * v₀.2.2.2 0 * v₀.2.1 0 / slackW v₀ μ x) + μ * x -
          ((1 - μ) * slackZ1 v₀ μ x + (1 - μ) * x + (1 - μ) * ((1 - μ) * x) +
            μ * v₀.1 0) := by
      dsimp [slackH1, slackZ2]
      ring
    linarith
  exact ⟨x, ⟨hx_pos, hx_lt⟩, hx_le2, hH1_pos⟩

private lemma slackH1_pos_upper_large {v₀ : StateSpace (Fin 1)}
    (hv₀ : v₀ ∈ slackCounterexampleBox) {μ : ℝ}
    (hμ : μ ∈ Set.Ioo (1 / (v₀.2.1 0 + 1)) 1) (hcase : 2 < slackA v₀ μ / (1 - μ)) :
    ∃ x ∈ Set.Ioo 0 (slackA v₀ μ / (1 - μ)), x ≤ 2 ∧ 0 < slackH1 v₀ μ x := by
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ.2
  rcases slackBox_pos hv₀ with ⟨hx₀_pos, hw₀_pos, hz1₀_pos, hz2₀_pos⟩
  have hμ_pos : 0 < μ := lt_trans (by positivity) hμ.1
  have hA_gt : 2 * (1 - μ) < slackA v₀ μ := (lt_div_iff₀ h1μ_pos).mp hcase
  have hw2_pos : 0 < slackW v₀ μ 2 := by
    dsimp [slackW]; linarith
  have hμ_ge : 32 / 43 < μ := by
    have h1 : 2 * (1 - μ) < μ * (65 / 32) - 1 := by
      have : slackA v₀ μ < μ * (65 / 32) - 1 := by
        dsimp [slackA]; nlinarith [hv₀.2.1.2]
      linarith
    linarith
  have hz1_le : slackZ1 v₀ μ 2 ≤ μ * (33 / 32) ^ 2 / 2 := by
    have hnum : μ * v₀.2.2.1 0 * v₀.1 0 ≤ μ * (33 / 32) ^ 2 := by
      have h1 : v₀.2.2.1 0 * v₀.1 0 ≤ (33 / 32) ^ 2 := by
        nlinarith [hv₀.1.2, hv₀.2.2.1.2]
      have h2 := mul_le_mul_of_nonneg_left h1 hμ_pos.le
      linarith
    dsimp [slackZ1]
    exact div_le_div_of_nonneg_right hnum (by norm_num)
  have h_amgm : (93 / 64 : ℝ) < slackW v₀ μ 2 + μ * v₀.2.2.2 0 * v₀.2.1 0 / slackW v₀ μ 2 := by
    have hprod_gt : (93 / 128 : ℝ) ^ 2 < μ * v₀.2.2.2 0 * v₀.2.1 0 := by
      have h1 : (961 / 1024 : ℝ) < v₀.2.2.2 0 * v₀.2.1 0 := by
        nlinarith [hv₀.2.1.1, hv₀.2.2.2.1]
      have h2 : (32 / 43 : ℝ) * (961 / 1024) < μ * (v₀.2.2.2 0 * v₀.2.1 0) :=
        mul_lt_mul hμ_ge h1.le (by norm_num) hμ_pos.le
      have h3 : (93 / 128 : ℝ) ^ 2 < (32 / 43) * (961 / 1024) := by norm_num
      linarith
    have hdiv_gt : (93 / 128 : ℝ) ^ 2 / slackW v₀ μ 2 <
        μ * v₀.2.2.2 0 * v₀.2.1 0 / slackW v₀ μ 2 :=
      div_lt_div_of_pos_right hprod_gt hw2_pos
    have hsq_nn : 0 ≤ (slackW v₀ μ 2 - 93 / 128) ^ 2 := sq_nonneg _
    have ham : (93 / 64 : ℝ) ≤ slackW v₀ μ 2 + (93 / 128 : ℝ) ^ 2 / slackW v₀ μ 2 := by
      have h1 : (93 / 64 : ℝ) * slackW v₀ μ 2 ≤ slackW v₀ μ 2 ^ 2 + (93 / 128 : ℝ) ^ 2 := by
        linarith
      have h2 : (93 / 64 : ℝ) ≤ (slackW v₀ μ 2 ^ 2 + (93 / 128 : ℝ) ^ 2) / slackW v₀ μ 2 :=
        (le_div_iff₀ hw2_pos).mpr h1
      have h3 : (slackW v₀ μ 2 ^ 2 + (93 / 128 : ℝ) ^ 2) / slackW v₀ μ 2 =
          slackW v₀ μ 2 + (93 / 128 : ℝ) ^ 2 / slackW v₀ μ 2 := by
        field_simp [hw2_pos.ne']
      linarith
    linarith
  have hbr_lb : -(140043 / 88064 : ℝ) <
      slackW v₀ μ 2 - slackZ1 v₀ μ 2 - 2 + slackZ2 v₀ μ 2 := by
    have h1 : slackZ1 v₀ μ 2 ≤ 1 * (33 / 32) ^ 2 / 2 := by nlinarith
    have h2 : 64 / 43 < 2 * μ := by linarith
    dsimp [slackZ2]
    linarith
  have hterm1 : -(11 / 43 : ℝ) * (140043 / 88064) <
      (1 - μ) * (slackW v₀ μ 2 - slackZ1 v₀ μ 2 - 2 + slackZ2 v₀ μ 2) := by
    have h1μ_lt : 1 - μ < 11 / 43 := by linarith
    have h1 : (1 - μ) * (-(140043 / 88064 : ℝ)) <
        (1 - μ) * (slackW v₀ μ 2 - slackZ1 v₀ μ 2 - 2 + slackZ2 v₀ μ 2) :=
      mul_lt_mul_of_pos_left hbr_lb h1μ_pos
    have h2 : -(11 / 43 : ℝ) * (140043 / 88064) < (1 - μ) * (-(140043 / 88064 : ℝ)) := by
      nlinarith
    linarith
  have hterm2 : (31 / 43 : ℝ) < μ * (2 - v₀.1 0) := by
    have h1 : (31 / 32 : ℝ) < 2 - v₀.1 0 := by linarith [hv₀.1.2]
    nlinarith
  have hH1_pos : 0 < slackH1 v₀ μ 2 := by
    have hconst : (0 : ℝ) < -(11 / 43 : ℝ) * (140043 / 88064) + 31 / 43 := by norm_num
    dsimp [slackH1]
    linarith
  exact ⟨2, ⟨by norm_num, hcase⟩, le_rfl, hH1_pos⟩

private lemma slackH1_pos_upper {v₀ : StateSpace (Fin 1)} (hv₀ : v₀ ∈ slackCounterexampleBox)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (1 / (v₀.2.1 0 + 1)) 1) :
    ∃ x ∈ Set.Ioo 0 (slackA v₀ μ / (1 - μ)), x ≤ 2 ∧ 0 < slackH1 v₀ μ x := by
  by_cases hcase : slackA v₀ μ / (1 - μ) ≤ 2
  · exact slackH1_pos_upper_small hv₀ hμ hcase
  · exact slackH1_pos_upper_large hv₀ hμ (not_le.mp hcase)

private lemma exists_root_slackH1 {v₀ : StateSpace (Fin 1)} (hv₀ : v₀ ∈ slackCounterexampleBox)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (1 / (v₀.2.1 0 + 1)) 1) :
    ∃ x ∈ Set.Ioo 0 (slackA v₀ μ / (1 - μ)), x ≤ 2 ∧ slackH1 v₀ μ x = 0 := by
  obtain ⟨x₁, hx₁_mem, hx₁_neg⟩ := exists_neg_slackH1 hv₀ hμ
  obtain ⟨x₂, hx₂_mem, hx₂_le2, hx₂_pos⟩ := slackH1_pos_upper hv₀ hμ
  have hx₁_lt : x₁ < x₂ := by
    by_contra hle
    push Not at hle
    have h1 := slackH1_strictMonoOn hv₀ hμ hx₂_mem
      ⟨hx₁_mem.1, hx₁_mem.2.trans_le (min_le_right _ _)⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · linarith [h1 hlt]
    · rw [heq] at hx₂_pos; linarith
  have hsub : Set.Icc x₁ x₂ ⊆ Set.Ioo 0 (slackA v₀ μ / (1 - μ)) := fun y hy ↦
    ⟨lt_of_lt_of_le hx₁_mem.1 hy.1, lt_of_le_of_lt hy.2 hx₂_mem.2⟩
  have hcont : ContinuousOn (slackH1 v₀ μ) (Set.Icc x₁ x₂) :=
    (slackH1_continuousOn hμ).mono hsub
  obtain ⟨x, hx_Icc, hx_zero⟩ := intermediate_value_Icc hx₁_lt.le hcont
    ⟨hx₁_neg.le, hx₂_pos.le⟩
  exact ⟨x, hsub hx_Icc, hx_Icc.2.trans hx₂_le2, hx_zero⟩

private noncomputable def slackRootX (v₀ : StateSpace (Fin 1)) (μ : ℝ) : ℝ := by
  classical
  exact if h : v₀ ∈ slackCounterexampleBox ∧ μ ∈ Set.Ioc (1 / (v₀.2.1 0 + 1)) 1 then
    if hlt : μ < 1 then Classical.choose (exists_root_slackH1 h.1 ⟨h.2.1, hlt⟩)
    else v₀.1 0
  else 0

private lemma slackRootX_spec {v₀ : StateSpace (Fin 1)} (hv₀ : v₀ ∈ slackCounterexampleBox)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (1 / (v₀.2.1 0 + 1)) 1) :
    slackRootX v₀ μ ∈ Set.Ioo 0 (slackA v₀ μ / (1 - μ)) ∧
      slackRootX v₀ μ ≤ 2 ∧
      slackH1 v₀ μ (slackRootX v₀ μ) = 0 := by
  have hmem : v₀ ∈ slackCounterexampleBox ∧ μ ∈ Set.Ioc (1 / (v₀.2.1 0 + 1)) 1 :=
    ⟨hv₀, hμ.1, le_of_lt hμ.2⟩
  dsimp only [slackRootX]
  rw [dite_eq_left_of_eq_true (eq_true hmem), dite_eq_left_of_eq_true (eq_true hμ.2)]
  exact Classical.choose_spec (exists_root_slackH1 hmem.1 ⟨hmem.2.1, hμ.2⟩)

private lemma slackRootX_one {v₀ : StateSpace (Fin 1)} (hv₀ : v₀ ∈ slackCounterexampleBox) :
    slackRootX v₀ 1 = v₀.1 0 := by
  have hw0_pos : (0 : ℝ) < v₀.2.1 0 := by linarith [hv₀.2.1.1]
  have hlt1 : 1 / (v₀.2.1 0 + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hmem : v₀ ∈ slackCounterexampleBox ∧ (1 : ℝ) ∈ Set.Ioc (1 / (v₀.2.1 0 + 1)) 1 :=
    ⟨hv₀, hlt1, le_rfl⟩
  have hnot : ¬ (1 : ℝ) < 1 := lt_irrefl 1
  dsimp only [slackRootX]
  rw [dite_eq_left_of_eq_true (eq_true hmem), dite_eq_right_of_eq_false (eq_false hnot)]

private lemma slackRootZ2_pos {v₀ : StateSpace (Fin 1)} (hv₀ : v₀ ∈ slackCounterexampleBox)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (1 / (v₀.2.1 0 + 1)) 1) :
    0 < slackZ2 v₀ μ (slackRootX v₀ μ) := by
  rcases slackRootX_spec hv₀ hμ with ⟨hx_mem, hx_le2, _⟩
  set x := slackRootX v₀ μ
  set w := slackW v₀ μ x
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hw0_pos' : 0 < v₀.2.1 0 := by linarith [hv₀.2.1.1]
  have hμ_pos : 0 < μ := lt_trans (by positivity) hμ.1
  have hA_pos : 0 < slackA v₀ μ := slackA_pos hv₀ hμ.1
  have hw_pos : 0 < w := by
    have h1 := (lt_div_iff₀ h1μ_pos).mp hx_mem.2
    dsimp [w, slackW]; linarith
  have hw_lt_A : w < slackA v₀ μ := by
    have h1 : 0 < (1 - μ) * x := mul_pos h1μ_pos hx_mem.1
    dsimp [w, slackW]; linarith
  have hw₀_pos : 0 < v₀.2.1 0 := by linarith [hv₀.2.1.1]
  have hz2₀_pos : 0 < v₀.2.2.2 0 := by linarith [hv₀.2.2.2.1]
  have hnum_lb : μ * (961 / 1024) < μ * v₀.2.2.2 0 * v₀.2.1 0 := by
    have h1 : (961 / 1024 : ℝ) < v₀.2.2.2 0 * v₀.2.1 0 := by
      nlinarith [hv₀.2.1.1, hv₀.2.2.2.1]
    have h2 : μ * (961 / 1024) < μ * (v₀.2.2.2 0 * v₀.2.1 0) :=
      mul_lt_mul_of_pos_left h1 hμ_pos
    linarith
  by_cases hμ_34 : μ ≤ 3 / 4
  · have hμ_lb : 32 / 65 < μ := by
      have hden : v₀.2.1 0 + 1 < 65 / 32 := by linarith [hv₀.2.1.2]
      have h1 : 32 / 65 < 1 / (v₀.2.1 0 + 1) := by
        rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
        linarith
      exact lt_trans h1 hμ.1
    have hA_le : slackA v₀ μ ≤ 35 / 64 := by
      have h1 : μ * (v₀.2.1 0 + 1) ≤ (3 / 4) * (65 / 32) := by
        nlinarith [hv₀.2.1.2]
      dsimp [slackA]
      linarith
    have h1μx_lt : (1 - μ) * x < 35 / 64 := by
      have h1 : x * (1 - μ) < slackA v₀ μ := (lt_div_iff₀ h1μ_pos).mp hx_mem.2
      linarith
    have hprod_lt : (1 - μ) * x * w < (35 / 64) ^ 2 := by
      have h1 : (1 - μ) * x * w < slackA v₀ μ * slackA v₀ μ := by
        have h1' : (1 - μ) * x < slackA v₀ μ := by
          have h1'' : x * (1 - μ) < slackA v₀ μ := (lt_div_iff₀ h1μ_pos).mp hx_mem.2
          linarith
        exact mul_lt_mul' (le_of_lt h1') hw_lt_A hw_pos.le hA_pos
      nlinarith
    have hnum_gt : (32 / 65 : ℝ) * (961 / 1024) < μ * v₀.2.2.2 0 * v₀.2.1 0 := by
      have h1 : (32 / 65 : ℝ) * (961 / 1024) < μ * (961 / 1024) := by nlinarith
      linarith
    have hdiff_pos : 0 < μ * v₀.2.2.2 0 * v₀.2.1 0 - (1 - μ) * x * w := by
      have hconst : (35 / 64 : ℝ) ^ 2 < (32 / 65) * (961 / 1024) := by norm_num
      linarith
    have heq : slackZ2 v₀ μ x = (μ * v₀.2.2.2 0 * v₀.2.1 0 - (1 - μ) * x * w) / w := by
      have hw_ne : slackW v₀ μ x ≠ 0 := hw_pos.ne'
      dsimp [slackZ2]
      dsimp only [w]
      field_simp [hw_ne]
    rw [heq]
    exact div_pos hdiff_pos hw_pos
  · push Not at hμ_34
    have hA_le : slackA v₀ μ ≤ 33 / 32 := by
      have h1 : μ * (v₀.2.1 0 + 1) ≤ 1 * (65 / 32) := by nlinarith [hv₀.2.1.2, hμ.2]
      dsimp [slackA]; linarith
    have hw_lt : w < 33 / 32 := lt_of_lt_of_le hw_lt_A hA_le
    have h1μx_le : (1 - μ) * x ≤ 1 / 2 := by nlinarith
    have hfrac_gt : (3 / 4 : ℝ) * (961 / 1024) / (33 / 32) <
        μ * v₀.2.2.2 0 * v₀.2.1 0 / w := by
      have h1 : (3 / 4 : ℝ) * (961 / 1024) / (33 / 32) < (3 / 4) * (961 / 1024) / w :=
        div_lt_div_of_pos_left (by positivity) hw_pos hw_lt
      have h2 : (3 / 4 : ℝ) * (961 / 1024) < μ * v₀.2.2.2 0 * v₀.2.1 0 := by nlinarith
      have h3 : (3 / 4 : ℝ) * (961 / 1024) / w < μ * v₀.2.2.2 0 * v₀.2.1 0 / w :=
        div_lt_div_of_pos_right h2 hw_pos
      exact lt_trans h1 h3
    have hconst : (1 / 2 : ℝ) < (3 / 4) * (961 / 1024) / (33 / 32) := by norm_num
    dsimp [slackZ2, w] at *
    linarith

private lemma slackH1_neg_left {v₀ : StateSpace (Fin 1)} (hv₀ : v₀ ∈ slackCounterexampleBox)
    {ε₁ M_hi μ : ℝ} (hε₁_pos : 0 < ε₁) (hx_lo_pos : 0 < v₀.1 0 - ε₁)
    (hx_hi_lt : v₀.1 0 + ε₁ < 2)
    (hM_hi : M_hi = (v₀.2.1 0 + 1) + (v₀.2.2.1 0 * v₀.1 0 / (v₀.1 0 - ε₁)) + 2 +
      (v₀.2.2.2 0 * v₀.2.1 0 / (v₀.2.1 0 / 2) + 2))
    (hμ_lt : μ < 1) (hμ_ge_half : 1 / 2 < μ)
    (hw_lo_mem : v₀.2.1 0 / 2 ≤ slackW v₀ μ (v₀.1 0 - ε₁))
    (h1μ_M : (1 - μ) * M_hi < 1 / 2 * ε₁) :
    slackH1 v₀ μ (v₀.1 0 - ε₁) < 0 := by
  rcases slackBox_pos hv₀ with ⟨hx₀_pos, hw₀_pos, hz1₀_pos, hz2₀_pos⟩
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt
  have hμ_le1 : μ ≤ 1 := le_of_lt hμ_lt
  have hw_le : slackW v₀ μ (v₀.1 0 - ε₁) ≤ v₀.2.1 0 + 1 := by
    have h1 : 0 ≤ (1 - μ) * (v₀.1 0 - ε₁) := mul_nonneg h1μ_pos.le hx_lo_pos.le
    have h2 : slackA v₀ μ ≤ v₀.2.1 0 := by dsimp [slackA]; nlinarith
    dsimp [slackW]
    linarith
  have hz1_le : slackZ1 v₀ μ (v₀.1 0 - ε₁) ≤ v₀.2.2.1 0 * v₀.1 0 / (v₀.1 0 - ε₁) := by
    have hnum : μ * v₀.2.2.1 0 * v₀.1 0 ≤ v₀.2.2.1 0 * v₀.1 0 := by
      have h1 : 0 ≤ v₀.2.2.1 0 * v₀.1 0 := mul_nonneg hz1₀_pos.le hx₀_pos.le
      nlinarith
    dsimp [slackZ1]
    exact div_le_div_of_nonneg_right hnum hx_lo_pos.le
  have hz2_le : slackZ2 v₀ μ (v₀.1 0 - ε₁) ≤ v₀.2.2.2 0 * v₀.2.1 0 / (v₀.2.1 0 / 2) := by
    have h1 : μ * v₀.2.2.2 0 * v₀.2.1 0 / slackW v₀ μ (v₀.1 0 - ε₁) ≤
        v₀.2.2.2 0 * v₀.2.1 0 / (v₀.2.1 0 / 2) := by
      have hnum : μ * v₀.2.2.2 0 * v₀.2.1 0 ≤ v₀.2.2.2 0 * v₀.2.1 0 := by
        have h1' : 0 ≤ v₀.2.2.2 0 * v₀.2.1 0 := mul_nonneg hz2₀_pos.le hw₀_pos.le
        nlinarith
      exact div_le_div₀ (by positivity) hnum (by positivity) hw_lo_mem
    have h2 : 0 ≤ (1 - μ) * (v₀.1 0 - ε₁) := mul_nonneg h1μ_pos.le hx_lo_pos.le
    dsimp [slackZ2]
    linarith
  have hbr_le :
      slackW v₀ μ (v₀.1 0 - ε₁) - slackZ1 v₀ μ (v₀.1 0 - ε₁) - (v₀.1 0 - ε₁) +
        slackZ2 v₀ μ (v₀.1 0 - ε₁) ≤ M_hi := by
    have hz1_nn : 0 ≤ slackZ1 v₀ μ (v₀.1 0 - ε₁) := by dsimp [slackZ1]; positivity
    have hxm_lt2 : v₀.1 0 - ε₁ < 2 := by linarith
    rw [hM_hi]
    linarith
  have hterm1 : (1 - μ) * (slackW v₀ μ (v₀.1 0 - ε₁) - slackZ1 v₀ μ (v₀.1 0 - ε₁) -
      (v₀.1 0 - ε₁) + slackZ2 v₀ μ (v₀.1 0 - ε₁)) ≤ (1 - μ) * M_hi :=
    mul_le_mul_of_nonneg_left hbr_le h1μ_pos.le
  have hterm2 : μ * ((v₀.1 0 - ε₁) - v₀.1 0) ≤ -(1 / 2 * ε₁) := by nlinarith
  dsimp [slackH1]
  linarith

private lemma slackH1_pos_right {v₀ : StateSpace (Fin 1)} (hv₀ : v₀ ∈ slackCounterexampleBox)
    {ε₁ M_hi μ : ℝ} (hε₁_pos : 0 < ε₁) (hx_lo_pos : 0 < v₀.1 0 - ε₁)
    (hx_hi_lt : v₀.1 0 + ε₁ < 2)
    (hM_hi : M_hi = (v₀.2.1 0 + 1) + (v₀.2.2.1 0 * v₀.1 0 / (v₀.1 0 - ε₁)) + 2 +
      (v₀.2.2.2 0 * v₀.2.1 0 / (v₀.2.1 0 / 2) + 2))
    (hμ_lt : μ < 1) (hμ_ge_half : 1 / 2 < μ)
    (hw_hi_mem : v₀.2.1 0 / 2 ≤ slackW v₀ μ (v₀.1 0 + ε₁))
    (h1μ_M : (1 - μ) * M_hi < 1 / 2 * ε₁) :
    0 < slackH1 v₀ μ (v₀.1 0 + ε₁) := by
  rcases slackBox_pos hv₀ with ⟨hx₀_pos, hw₀_pos, hz1₀_pos, hz2₀_pos⟩
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt
  have hμ_le1 : μ ≤ 1 := le_of_lt hμ_lt
  have hw_nn : 0 ≤ slackW v₀ μ (v₀.1 0 + ε₁) := by linarith
  have hz1_le : slackZ1 v₀ μ (v₀.1 0 + ε₁) ≤ v₀.2.2.1 0 * v₀.1 0 / (v₀.1 0 - ε₁) := by
    have hnum : μ * v₀.2.2.1 0 * v₀.1 0 ≤ v₀.2.2.1 0 * v₀.1 0 := by
      have h1 : 0 ≤ v₀.2.2.1 0 * v₀.1 0 := mul_nonneg hz1₀_pos.le hx₀_pos.le
      nlinarith
    dsimp [slackZ1]
    exact div_le_div₀ (by positivity) hnum hx_lo_pos (by linarith)
  have h_z2_lb : -2 ≤ slackZ2 v₀ μ (v₀.1 0 + ε₁) := by
    have h1 : 0 ≤ μ * v₀.2.2.2 0 * v₀.2.1 0 / slackW v₀ μ (v₀.1 0 + ε₁) :=
      div_nonneg (by positivity) hw_nn
    have h2 : (1 - μ) * (v₀.1 0 + ε₁) ≤ 2 := by nlinarith
    dsimp [slackZ2]
    linarith
  have hbr_ge : -M_hi ≤
      slackW v₀ μ (v₀.1 0 + ε₁) - slackZ1 v₀ μ (v₀.1 0 + ε₁) - (v₀.1 0 + ε₁) +
        slackZ2 v₀ μ (v₀.1 0 + ε₁) := by
    have h1 : 0 ≤ v₀.2.2.2 0 * v₀.2.1 0 / (v₀.2.1 0 / 2) := by positivity
    rw [hM_hi]
    linarith
  have hterm1 : -(1 - μ) * M_hi ≤ (1 - μ) * (slackW v₀ μ (v₀.1 0 + ε₁) -
      slackZ1 v₀ μ (v₀.1 0 + ε₁) - (v₀.1 0 + ε₁) + slackZ2 v₀ μ (v₀.1 0 + ε₁)) := by
    have hmul := mul_le_mul_of_nonneg_left hbr_ge h1μ_pos.le
    linarith
  have hterm2 : 1 / 2 * ε₁ ≤ μ * ((v₀.1 0 + ε₁) - v₀.1 0) := by nlinarith
  dsimp [slackH1]
  linarith

private lemma slackRootX_tendsto_at_one {v₀ : StateSpace (Fin 1)}
    (hv₀ : v₀ ∈ slackCounterexampleBox) :
    Tendsto (slackRootX v₀) (𝓝[Set.Ioc (1 / (v₀.2.1 0 + 1)) 1] 1) (𝓝 (v₀.1 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rcases slackBox_pos hv₀ with ⟨hx₀_pos, hw₀_pos, hz1₀_pos, hz2₀_pos⟩
  let ε₁ : ℝ := min (ε / 2) (min (v₀.1 0 / 2) (1 / 4))
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hx_lo_pos : 0 < v₀.1 0 - ε₁ := by
    have : ε₁ ≤ v₀.1 0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hx_hi_lt : v₀.1 0 + ε₁ < 2 := by
    have : ε₁ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hv₀.1.2]
  let M_hi : ℝ :=
    (v₀.2.1 0 + 1) +
      (v₀.2.2.1 0 * v₀.1 0 / (v₀.1 0 - ε₁)) +
      2 +
      (v₀.2.2.2 0 * v₀.2.1 0 / (v₀.2.1 0 / 2) + 2)
  have hM_hi_pos : 0 < M_hi := by positivity
  let δ₀ : ℝ :=
    min (min (1 / 4) ((1 - 1 / (v₀.2.1 0 + 1)) / 2))
      (min (v₀.2.1 0 / (2 * (v₀.2.1 0 + 3))) ((1 / 2 * ε₁) / (M_hi + 1)))
  have hδ₀_pos : 0 < δ₀ := by
    have h1 : 0 < (1 - 1 / (v₀.2.1 0 + 1)) / 2 := by
      have : 1 / (v₀.2.1 0 + 1) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      linarith
    have h2 : 0 < v₀.2.1 0 / (2 * (v₀.2.1 0 + 3)) := by positivity
    have h3 : 0 < (1 / 2 * ε₁) / (M_hi + 1) := by positivity
    exact lt_min (lt_min (by norm_num) h1) (lt_min h2 h3)
  refine ⟨δ₀, hδ₀_pos, fun μ hμ_mem hdist ↦ ?_⟩
  rcases eq_or_lt_of_le hμ_mem.2 with rfl | hμ_lt
  · rw [slackRootX_one hv₀, dist_self]
    exact hε
  · have hμ_Ioo : μ ∈ Set.Ioo (1 / (v₀.2.1 0 + 1)) 1 := ⟨hμ_mem.1, hμ_lt⟩
    have h1μ_lt : 1 - μ < δ₀ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hμ_lt)] at hdist
      linarith
    have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt
    have hμ_ge_half : 1 / 2 < μ := by
      have : δ₀ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have h1μ_le_w0 : (1 - μ) * (v₀.2.1 0 + 3) ≤ v₀.2.1 0 / 2 := by
      have h1 : 1 - μ ≤ v₀.2.1 0 / (2 * (v₀.2.1 0 + 3)) :=
        h1μ_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ v₀.2.1 0 + 3)
      have h3 : v₀.2.1 0 / (2 * (v₀.2.1 0 + 3)) * (v₀.2.1 0 + 3) = v₀.2.1 0 / 2 := by
        field_simp [(by linarith : v₀.2.1 0 + 3 ≠ 0)]
      linarith
    have hw_lo_mem : v₀.2.1 0 / 2 ≤ slackW v₀ μ (v₀.1 0 - ε₁) := by
      have hsub : v₀.2.1 0 - (1 - μ) * (v₀.2.1 0 + 1 + 2) ≤ slackW v₀ μ (v₀.1 0 - ε₁) := by
        dsimp [slackW, slackA]
        nlinarith [hx_lo_pos]
      linarith
    have hw_hi_mem : v₀.2.1 0 / 2 ≤ slackW v₀ μ (v₀.1 0 + ε₁) := by
      have hsub : v₀.2.1 0 - (1 - μ) * (v₀.2.1 0 + 1 + 2) ≤ slackW v₀ μ (v₀.1 0 + ε₁) := by
        dsimp [slackW, slackA]
        nlinarith [hx_hi_lt]
      linarith
    have hxm_lt_end : v₀.1 0 - ε₁ < slackA v₀ μ / (1 - μ) := by
      rw [lt_div_iff₀ h1μ_pos]
      dsimp [slackA]
      nlinarith
    have hxp_lt_end : v₀.1 0 + ε₁ < slackA v₀ μ / (1 - μ) := by
      rw [lt_div_iff₀ h1μ_pos]
      dsimp [slackA]
      nlinarith
    have h1μ_M : (1 - μ) * M_hi < 1 / 2 * ε₁ := by
      have h1 : 1 - μ < (1 / 2 * ε₁) / (M_hi + 1) :=
        h1μ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := mul_lt_mul_of_pos_right h1 (by positivity : 0 < M_hi + 1)
      have h3 : (1 / 2 * ε₁) / (M_hi + 1) * (M_hi + 1) = 1 / 2 * ε₁ := by
        field_simp [(by positivity : M_hi + 1 ≠ 0)]
      have h4 : (1 - μ) * M_hi ≤ (1 - μ) * (M_hi + 1) := by nlinarith
      linarith
    have hxm_neg : slackH1 v₀ μ (v₀.1 0 - ε₁) < 0 :=
      slackH1_neg_left hv₀ hε₁_pos hx_lo_pos hx_hi_lt rfl hμ_lt hμ_ge_half hw_lo_mem h1μ_M
    have hxp_pos : 0 < slackH1 v₀ μ (v₀.1 0 + ε₁) :=
      slackH1_pos_right hv₀ hε₁_pos hx_lo_pos hx_hi_lt rfl hμ_lt hμ_ge_half hw_hi_mem h1μ_M
    have hroot_spec := slackRootX_spec hv₀ hμ_Ioo
    have hmono := slackH1_strictMonoOn hv₀ hμ_Ioo
    have hlo_lt_root : v₀.1 0 - ε₁ < slackRootX v₀ μ := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hst := hmono hroot_spec.1 ⟨hx_lo_pos, hxm_lt_end⟩ hlt
        linarith [hroot_spec.2.2]
      · rw [heq] at hroot_spec; linarith
    have hroot_lt_hi : slackRootX v₀ μ < v₀.1 0 + ε₁ := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hst := hmono ⟨by linarith, hxp_lt_end⟩ hroot_spec.1 hlt
        linarith [hroot_spec.2.2]
      · rw [← heq] at hroot_spec; linarith
    rw [Real.dist_eq, abs_lt]
    have hε₁_lt_ε : ε₁ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    exact ⟨by linarith, by linarith⟩

private lemma continuousAt_slackH1_param {v₀ : StateSpace (Fin 1)}
    {μ x : ℝ} (hμ_lt : μ < 1) (hx : x ∈ Set.Ioo 0 (slackA v₀ μ / (1 - μ))) :
    ContinuousAt (fun t : ℝ ↦ slackH1 v₀ t x) μ := by
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt
  have hw_ne : slackW v₀ μ x ≠ 0 := by
    have h1 := (lt_div_iff₀ h1μ_pos).mp hx.2
    dsimp [slackW]; linarith
  have hw_cont : Continuous (fun t : ℝ ↦ slackW v₀ t x) :=
    (continuous_id.mul continuous_const).sub continuous_const |>.sub
      ((continuous_const.sub continuous_id).mul continuous_const)
  have hz1_cont : Continuous (fun t : ℝ ↦ slackZ1 v₀ t x) :=
    ((continuous_id.mul continuous_const).mul continuous_const).div_const x
  have hz2_cont : ContinuousAt (fun t : ℝ ↦ slackZ2 v₀ t x) μ :=
    (((continuous_id.mul continuous_const).mul continuous_const).continuousAt.div
      hw_cont.continuousAt hw_ne).sub
      ((continuous_const.sub continuous_id).mul continuous_const).continuousAt
  exact (((continuous_const.sub continuous_id).continuousAt.mul
    (((hw_cont.continuousAt.sub hz1_cont.continuousAt).sub continuousAt_const).add
      hz2_cont)).add (continuousAt_id.mul (continuousAt_const.sub continuousAt_const)))

private lemma continuousOn_slackRootX {v₀ : StateSpace (Fin 1)}
    (hv₀ : v₀ ∈ slackCounterexampleBox) :
    ContinuousOn (slackRootX v₀) (Set.Ioc (1 / (v₀.2.1 0 + 1)) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨μ, hμ⟩ ↦ ?_
  rcases eq_or_lt_of_le hμ.2 with rfl | hμ_lt
  · have hcw : ContinuousWithinAt (slackRootX v₀) (Set.Ioc (1 / (v₀.2.1 0 + 1)) 1) 1 := by
      simpa [ContinuousWithinAt, slackRootX_one hv₀] using slackRootX_tendsto_at_one hv₀
    exact (continuousWithinAt_iff_continuousAt_domRestrict _ _).mp hcw
  · have hμ_Ioo : μ ∈ Set.Ioo (1 / (v₀.2.1 0 + 1)) 1 := ⟨hμ.1, hμ_lt⟩
    rw [← continuousWithinAt_iff_continuousAt_domRestrict, Metric.continuousWithinAt_iff]
    intro ε hε
    let x_star : ℝ := slackRootX v₀ μ
    have hx_spec := slackRootX_spec hv₀ hμ_Ioo
    have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt
    have hx_pos : 0 < x_star := hx_spec.1.1
    let η : ℝ := min ε (min (x_star / 2) ((slackA v₀ μ / (1 - μ) - x_star) / 2))
    have hη_pos : 0 < η := lt_min hε (lt_min (by positivity) (by linarith [hx_spec.1.2]))
    let xl : ℝ := x_star - η
    let xr : ℝ := x_star + η
    have hxl_mem : xl ∈ Set.Ioo 0 (slackA v₀ μ / (1 - μ)) := by
      have : η ≤ x_star / 2 := (min_le_right _ _).trans (min_le_left _ _)
      dsimp [xl]; constructor <;> linarith [hx_spec.1.2]
    have hxr_mem : xr ∈ Set.Ioo 0 (slackA v₀ μ / (1 - μ)) := by
      have : η ≤ (slackA v₀ μ / (1 - μ) - x_star) / 2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      dsimp [xr]; constructor <;> linarith [hx_spec.1.2]
    have hmono := slackH1_strictMonoOn hv₀ hμ_Ioo
    have hxl_neg : slackH1 v₀ μ xl < 0 := by
      have hlt : xl < x_star := by dsimp [xl]; linarith
      have := hmono hxl_mem hx_spec.1 hlt
      linarith [hx_spec.2.2]
    have hxr_pos : 0 < slackH1 v₀ μ xr := by
      have hlt : x_star < xr := by dsimp [xr]; linarith
      have := hmono hx_spec.1 hxr_mem hlt
      linarith [hx_spec.2.2]
    have hev_t_cont : ContinuousAt (fun t : ℝ ↦ slackH1 v₀ t xl) μ :=
      continuousAt_slackH1_param hμ_lt hxl_mem
    have hev_r_cont : ContinuousAt (fun t : ℝ ↦ slackH1 v₀ t xr) μ :=
      continuousAt_slackH1_param hμ_lt hxr_mem
    have hend_cont : ContinuousAt (fun t : ℝ ↦ slackA v₀ t / (1 - t)) μ :=
      ((continuous_id.mul continuous_const).sub continuous_const).continuousAt.div
        (continuousAt_const.sub continuousAt_id) h1μ_pos.ne'
    have hIoo_ev : ∀ᶠ t in 𝓝 μ, t ∈ Set.Ioo (1 / (v₀.2.1 0 + 1)) 1 :=
      Ioo_mem_nhds hμ_Ioo.1 hμ_Ioo.2
    have hev : ∀ᶠ t in 𝓝 μ,
        t ∈ Set.Ioo (1 / (v₀.2.1 0 + 1)) 1 ∧
        xr < slackA v₀ t / (1 - t) ∧
        slackH1 v₀ t xl < 0 ∧
        0 < slackH1 v₀ t xr :=
      hIoo_ev.and
        ((hend_cont.eventually (lt_mem_nhds hxr_mem.2)).and
        ((hev_t_cont.eventually (gt_mem_nhds hxl_neg)).and
          (hev_r_cont.eventually (lt_mem_nhds hxr_pos))))
    rcases Metric.mem_nhds_iff.mp hev with ⟨δ, hδ_pos, hδ_sub⟩
    refine ⟨δ, hδ_pos, fun t _ ht_dist ↦ ?_⟩
    rcases hδ_sub ht_dist with ⟨ht_Ioo, hxr_end_t, hxl_neg_t, hxr_pos_t⟩
    have ht_spec := slackRootX_spec hv₀ ht_Ioo
    have hmono_t := slackH1_strictMonoOn hv₀ ht_Ioo
    have hxl_lt_root : xl < slackRootX v₀ t := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hxl_lt_end : xl < slackA v₀ t / (1 - t) := by
          have : xl < xr := by dsimp [xl, xr]; linarith
          linarith
        have hst := hmono_t ht_spec.1 ⟨hxl_mem.1, hxl_lt_end⟩ hlt
        linarith [ht_spec.2.2]
      · rw [heq] at ht_spec; linarith
    have hroot_lt_xr : slackRootX v₀ t < xr := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hst := hmono_t ⟨hxr_mem.1, hxr_end_t⟩ ht_spec.1 hlt
        linarith [ht_spec.2.2]
      · rw [← heq] at ht_spec; linarith
    rw [Real.dist_eq, abs_lt]
    have hη_le_ε : η ≤ ε := min_le_left _ _
    dsimp [xl, xr, x_star] at hxl_lt_root hroot_lt_xr
    exact ⟨by linarith, by linarith⟩

/-! ### Part 3: Full Counterexample Branch and Sharpness Theorem -/

private noncomputable def slackCurve (v₀ : StateSpace (Fin 1)) (μ : ℝ) : StateSpace (Fin 1) × ℝ :=
  let x := slackRootX v₀ μ
  let w := slackW v₀ μ x
  let z₁ := slackZ1 v₀ μ x
  let z₂ := slackZ2 v₀ μ x
  ((fun _ ↦ x, fun _ ↦ w, fun _ ↦ z₁, fun _ ↦ z₂), μ)

private lemma slackCurve_one {v₀ : StateSpace (Fin 1)} (hv₀ : v₀ ∈ slackCounterexampleBox) :
    slackCurve v₀ 1 = (v₀, (1 : ℝ)) := by
  have hx₀_ne : v₀.1 0 ≠ 0 := by linarith [hv₀.1.1]
  have hw₀_ne : v₀.2.1 0 ≠ 0 := by linarith [hv₀.2.1.1]
  dsimp [slackCurve, slackW, slackZ1, slackZ2, slackA]
  rw [slackRootX_one hv₀]
  ext i <;> dsimp only
  · rw [Subsingleton.elim i 0]
  · rw [Subsingleton.elim i 0]; ring
  · rw [Subsingleton.elim i 0, one_mul, mul_div_cancel_right₀ _ hx₀_ne]
  · rw [Subsingleton.elim i 0]
    have h1 : 1 * (v₀.2.1 0 + 1) - 1 - (1 - 1) * v₀.1 0 = v₀.2.1 0 := by ring
    rw [h1, one_mul, mul_div_cancel_right₀ _ hw₀_ne]
    ring

private lemma slackCurve_mem_homotopyZeroSet {v₀ : StateSpace (Fin 1)}
    (hv₀ : v₀ ∈ slackCounterexampleBox) {μ : ℝ} (hμ : μ ∈ Set.Ioc (1 / (v₀.2.1 0 + 1)) 1) :
    slackCurve v₀ μ ∈
      homotopyZeroSet slackCounterexampleTensor slackCounterexampleVec v₀ := by
  rcases eq_or_lt_of_le hμ.2 with rfl | hμ_lt
  · rw [slackCurve_one hv₀]
    exact self_one_mem_homotopyZeroSet slackCounterexampleTensor slackCounterexampleVec
      (slackCounterexampleBox_subset_interiorDomain hv₀)
  · have hμ_Ioo : μ ∈ Set.Ioo (1 / (v₀.2.1 0 + 1)) 1 := ⟨hμ.1, hμ_lt⟩
    have hx_spec := slackRootX_spec hv₀ hμ_Ioo
    have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt
    rcases slackBox_pos hv₀ with ⟨hx₀_pos, hw₀_pos, hz1₀_pos, _⟩
    have hμ_pos : 0 < μ := lt_trans (by positivity) hμ.1
    have hx_pos : 0 < slackRootX v₀ μ := hx_spec.1.1
    have hw_pos : 0 < slackW v₀ μ (slackRootX v₀ μ) := by
      have h1 := (lt_div_iff₀ h1μ_pos).mp hx_spec.1.2
      dsimp [slackW]; linarith
    have hz1_pos : 0 < slackZ1 v₀ μ (slackRootX v₀ μ) := by
      dsimp [slackZ1]; positivity
    have hz2_pos : 0 < slackZ2 v₀ μ (slackRootX v₀ μ) := slackRootZ2_pos hv₀ hμ_Ioo
    have hint : (slackCurve v₀ μ).1 ∈ interiorDomain (Fin 1) := by
      rw [mem_interiorDomain]
      exact ⟨fun _ ↦ hx_pos, fun _ ↦ hw_pos, fun _ ↦ hz1_pos, fun _ ↦ hz2_pos⟩
    have hfun : homotopyFun 2 slackCounterexampleTensor slackCounterexampleVec
        (slackCurve v₀ μ).1 v₀ μ = 0 := by
      rw [homotopyFun_eq_zero_iff]
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;>
        rw [Subsingleton.elim i 0]
      · simp only [homotopyFun₁_apply, mulVec, dotProduct, Matrix.transpose_apply,
          tensorMulMat_slackCounterexampleTensor, Fin.sum_univ_one, Pi.sub_apply,
          Nat.cast_ofNat, Pi.zero_apply, slackCurve]
        have hH1 := hx_spec.2.2
        dsimp [slackH1] at hH1
        linarith
      · simp only [homotopyFun₂_apply, Pi.zero_apply, slackCurve, slackZ1]
        field_simp [hx_pos.ne']
        ring
      · simp only [homotopyFun₃_apply, Pi.zero_apply, slackCurve, slackZ2]
        field_simp [hw_pos.ne']
        ring
      · simp only [homotopyFun₄_apply, tensorMulVec_slackCounterexampleTensor,
          slackCounterexampleVec_def, Pi.zero_apply, slackCurve, slackW, slackA]
        ring
    exact (mem_homotopyZeroSet slackCounterexampleTensor slackCounterexampleVec v₀
      (slackCurve v₀ μ)).mpr ⟨hint, ⟨hμ_pos, hμ.2⟩, hfun⟩

private lemma continuousOn_slackCurve {v₀ : StateSpace (Fin 1)} (hv₀ : v₀ ∈ slackCounterexampleBox)
    :
    ContinuousOn (slackCurve v₀) (Set.Ioc (1 / (v₀.2.1 0 + 1)) 1) := by
  have hx_cont : ContinuousOn (slackRootX v₀) (Set.Ioc (1 / (v₀.2.1 0 + 1)) 1) :=
    continuousOn_slackRootX hv₀
  have hA_cont : Continuous (fun μ ↦ slackA v₀ μ) := by dsimp [slackA]; continuity
  have hw_cont : ContinuousOn (fun μ ↦ slackW v₀ μ (slackRootX v₀ μ))
      (Set.Ioc (1 / (v₀.2.1 0 + 1)) 1) :=
    hA_cont.continuousOn.sub ((continuous_const.sub continuous_id).continuousOn.mul hx_cont)
  have hx_ne : ∀ μ ∈ Set.Ioc (1 / (v₀.2.1 0 + 1)) 1, slackRootX v₀ μ ≠ 0 := by
    intro μ hμ
    rcases eq_or_lt_of_le hμ.2 with rfl | hlt
    · rw [slackRootX_one hv₀]; linarith [hv₀.1.1]
    · exact (slackRootX_spec hv₀ ⟨hμ.1, hlt⟩).1.1.ne'
  have hw_ne : ∀ μ ∈ Set.Ioc (1 / (v₀.2.1 0 + 1)) 1, slackW v₀ μ (slackRootX v₀ μ) ≠ 0 := by
    intro μ hμ
    rcases eq_or_lt_of_le hμ.2 with rfl | hlt
    · rw [slackRootX_one hv₀]; dsimp [slackW, slackA]; linarith [hv₀.2.1.1]
    · have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hlt
      have h1 := (lt_div_iff₀ h1μ_pos).mp (slackRootX_spec hv₀ ⟨hμ.1, hlt⟩).1.2
      dsimp [slackW]; linarith
  have hz1_cont : ContinuousOn (fun μ ↦ slackZ1 v₀ μ (slackRootX v₀ μ))
      (Set.Ioc (1 / (v₀.2.1 0 + 1)) 1) := by
    dsimp [slackZ1]
    exact ((continuous_id.mul continuous_const).mul continuous_const).continuousOn.div hx_cont hx_ne
  have hz2_cont : ContinuousOn (fun μ ↦ slackZ2 v₀ μ (slackRootX v₀ μ))
      (Set.Ioc (1 / (v₀.2.1 0 + 1)) 1) := by
    dsimp [slackZ2]
    exact (((continuous_id.mul continuous_const).mul continuous_const).continuousOn.div
      hw_cont hw_ne).sub ((continuous_const.sub continuous_id).continuousOn.mul hx_cont)
  have hpi : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Ioc (1 / (v₀.2.1 0 + 1)) 1) →
      ContinuousOn (fun μ ↦ fun _ : Fin 1 ↦ f μ) (Set.Ioc (1 / (v₀.2.1 0 + 1)) 1) :=
    fun hf ↦ continuousOn_pi.mpr fun _ ↦ hf
  exact ((hpi hx_cont).prodMk ((hpi hw_cont).prodMk
    ((hpi hz1_cont).prodMk (hpi hz2_cont)))).prodMk continuous_id.continuousOn

private lemma slackCurve_mem_homotopyCurve {v₀ : StateSpace (Fin 1)}
    (hv₀ : v₀ ∈ slackCounterexampleBox) {μ : ℝ} (hμ : μ ∈ Set.Ioc (1 / (v₀.2.1 0 + 1)) 1) :
    slackCurve v₀ μ ∈
      homotopyCurve slackCounterexampleTensor slackCounterexampleVec v₀ := by
  have hlt1 : 1 / (v₀.2.1 0 + 1) < 1 := by
    rw [div_lt_one (by linarith [hv₀.2.1.1])]
    linarith [hv₀.2.1.1]
  have hconn_Ioc : IsConnected (Set.Ioc (1 / (v₀.2.1 0 + 1)) 1) :=
    (convex_Ioc (1 / (v₀.2.1 0 + 1)) 1).isConnected ⟨1, hlt1, le_rfl⟩
  have hconn : IsConnected (slackCurve v₀ '' Set.Ioc (1 / (v₀.2.1 0 + 1)) 1) :=
    hconn_Ioc.image (slackCurve v₀) (continuousOn_slackCurve hv₀)
  have hsub_zero : slackCurve v₀ '' Set.Ioc (1 / (v₀.2.1 0 + 1)) 1 ⊆
      homotopyZeroSet slackCounterexampleTensor slackCounterexampleVec v₀ := by
    rintro _ ⟨t, ht, rfl⟩
    exact slackCurve_mem_homotopyZeroSet hv₀ ht
  have hsub_curve : slackCurve v₀ '' Set.Ioc (1 / (v₀.2.1 0 + 1)) 1 ⊆
      homotopyCurve slackCounterexampleTensor slackCounterexampleVec v₀ :=
    hconn.isPreconnected.subset_connectedComponentIn
      ⟨1, ⟨hlt1, le_rfl⟩, slackCurve_one hv₀⟩ hsub_zero
  exact hsub_curve ⟨μ, hμ, rfl⟩

/-- For every `v₀ ∈ slackCounterexampleBox`, the connected homotopy curve
`homotopyCurve slackCounterexampleTensor slackCounterexampleVec v₀` contains a sequence with
bounded `x`-coordinates and unbounded `z₂`-coordinates, and is therefore unbounded despite `A`
being an `R₀`-tensor. -/
theorem exists_bounded_x_not_isBounded_z2_slackCounterexample {v₀ : StateSpace (Fin 1)}
    (hv₀ : v₀ ∈ slackCounterexampleBox) :
    (∃ s : ℕ → StateSpace (Fin 1) × ℝ,
      (∀ k, s k ∈ homotopyCurve slackCounterexampleTensor slackCounterexampleVec v₀) ∧
      Bornology.IsBounded (Set.range fun k ↦ (s k).1.1) ∧
      ¬ Bornology.IsBounded (Set.range fun k ↦ (s k).1.2.2.2)) ∧
      ¬ Bornology.IsBounded
        (homotopyCurve slackCounterexampleTensor slackCounterexampleVec v₀) := by
  let μ₀ : ℝ := 1 / (v₀.2.1 0 + 1)
  have hw₀_pos : (0 : ℝ) < v₀.2.1 0 := by linarith [hv₀.2.1.1]
  have hμ₀_pos : 0 < μ₀ := by dsimp [μ₀]; positivity
  have hμ₀_lt : μ₀ ≤ 32 / 63 := by
    have hden : 63 / 32 ≤ v₀.2.1 0 + 1 := by linarith [hv₀.2.1.1]
    dsimp [μ₀]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  let μSeq : ℕ → ℝ := fun k ↦ μ₀ + 1 / ((k : ℝ) + 4)
  have hμSeq_lt1 : ∀ k : ℕ, μSeq k < 1 := fun k ↦ by
    have h1 : 1 / ((k : ℝ) + 4) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    dsimp [μSeq]
    linarith
  have hμSeq_mem : ∀ k : ℕ, μSeq k ∈ Set.Ioc μ₀ 1 := fun k ↦
    ⟨by dsimp [μSeq]; linarith [div_pos one_pos (by positivity : (0 : ℝ) < (k : ℝ) + 4)],
      le_of_lt (hμSeq_lt1 k)⟩
  let s : ℕ → StateSpace (Fin 1) × ℝ := fun k ↦ slackCurve v₀ (μSeq k)
  have hs_mem : ∀ k, s k ∈ homotopyCurve slackCounterexampleTensor slackCounterexampleVec v₀ :=
    fun k ↦ slackCurve_mem_homotopyCurve hv₀ (hμSeq_mem k)
  have hx_bdd : Bornology.IsBounded (Set.range fun k ↦ (s k).1.1) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨2, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Subsingleton.elim i 0]
    have hx_spec := slackRootX_spec hv₀ ⟨(hμSeq_mem k).1, hμSeq_lt1 k⟩
    change ‖slackRootX v₀ (μSeq k)‖ ≤ 2
    rw [Real.norm_of_nonneg hx_spec.1.1.le]
    exact hx_spec.2.1
  have hz2_unb : ¬ Bornology.IsBounded (Set.range fun k ↦ (s k).1.2.2.2) := by
    intro hb
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hb
    have hz2_le : ∀ k : ℕ, (s k).1.2.2.2 0 ≤ R := fun k ↦ by
      have h1 : |(s k).1.2.2.2 0| ≤ ‖(s k).1.2.2.2‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (s k).1.2.2.2 0
      exact (le_abs_self _).trans (h1.trans (hR _ ⟨k, rfl⟩))
    have h_lower : ∀ k : ℕ,
        (μSeq k * (961 / 1024)) / (((k : ℝ) + 4)⁻¹ * (v₀.2.1 0 + 1)) - 2 ≤ (s k).1.2.2.2 0 := by
      intro k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 4 := by positivity
      have hx_spec := slackRootX_spec hv₀ ⟨(hμSeq_mem k).1, hμSeq_lt1 k⟩
      have hA_eq : slackA v₀ (μSeq k) = ((k : ℝ) + 4)⁻¹ * (v₀.2.1 0 + 1) := by
        dsimp [slackA, μSeq, μ₀]
        have hw1_ne : v₀.2.1 0 + 1 ≠ 0 := by linarith [hv₀.2.1.1]
        field_simp [hw1_ne]
        ring
      have hw_pos : 0 < slackW v₀ (μSeq k) (slackRootX v₀ (μSeq k)) := by
        have h1μ_pos : 0 < 1 - μSeq k := sub_pos.mpr (hμSeq_lt1 k)
        have h1 := (lt_div_iff₀ h1μ_pos).mp hx_spec.1.2
        dsimp [slackW]; linarith
      have hw_le_A : slackW v₀ (μSeq k) (slackRootX v₀ (μSeq k)) ≤ slackA v₀ (μSeq k) := by
        have h1 : 0 ≤ (1 - μSeq k) * slackRootX v₀ (μSeq k) :=
          mul_nonneg (sub_nonneg.mpr (hμSeq_mem k).2) hx_spec.1.1.le
        dsimp [slackW]; linarith
      have hnum_gt : μSeq k * (961 / 1024) < μSeq k * v₀.2.2.2 0 * v₀.2.1 0 := by
        have h1 : (961 / 1024 : ℝ) < v₀.2.2.2 0 * v₀.2.1 0 := by
          nlinarith [hv₀.2.1.1, hv₀.2.2.2.1]
        have h2 : μSeq k * (961 / 1024) < μSeq k * (v₀.2.2.2 0 * v₀.2.1 0) :=
          mul_lt_mul_of_pos_left h1 (lt_trans hμ₀_pos (hμSeq_mem k).1)
        linarith
      have hfrac_ge :
          (μSeq k * (961 / 1024)) / slackA v₀ (μSeq k) ≤
            (μSeq k * v₀.2.2.2 0 * v₀.2.1 0) / slackW v₀ (μSeq k) (slackRootX v₀ (μSeq k)) := by
        have h1 : (μSeq k * (961 / 1024)) / slackA v₀ (μSeq k) ≤
            (μSeq k * (961 / 1024)) / slackW v₀ (μSeq k) (slackRootX v₀ (μSeq k)) :=
          div_le_div_of_nonneg_left (by positivity) hw_pos hw_le_A
        have h2 : (μSeq k * (961 / 1024)) / slackW v₀ (μSeq k) (slackRootX v₀ (μSeq k)) ≤
            (μSeq k * v₀.2.2.2 0 * v₀.2.1 0) / slackW v₀ (μSeq k) (slackRootX v₀ (μSeq k)) :=
          div_le_div_of_nonneg_right hnum_gt.le hw_pos.le
        exact h1.trans h2
      have h1μx_le2 : (1 - μSeq k) * slackRootX v₀ (μSeq k) ≤ 2 := by
        have h1 : (1 - μSeq k) * slackRootX v₀ (μSeq k) ≤ 1 * slackRootX v₀ (μSeq k) :=
          mul_le_mul_of_nonneg_right (by linarith [hμ₀_pos, (hμSeq_mem k).1]) hx_spec.1.1.le
        linarith [hx_spec.2.1]
      rw [← hA_eq]
      dsimp [s, slackCurve, slackZ2]
      linarith
    have hμ_ge_half : ∀ k : ℕ, (31 / 65 : ℝ) ≤ μSeq k := fun k ↦ by
      have h1 : 31 / 65 ≤ μ₀ := by
        have hden : v₀.2.1 0 + 1 < 65 / 31 := by linarith [hv₀.2.1.2]
        dsimp [μ₀]
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      have hk_nn : 0 ≤ 1 / ((k : ℝ) + 4) := by positivity
      dsimp [μSeq]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((max R 0 + 2) * (65 / 31 * (1024 / 961) * (65 / 32)))
    have h1 := hz2_le N
    have h2 := h_lower N
    have h3 : (μSeq N * (961 / 1024)) / (((N : ℝ) + 4)⁻¹ * (v₀.2.1 0 + 1)) =
        μSeq N * (961 / 1024) * ((N : ℝ) + 4) / (v₀.2.1 0 + 1) := by
      have hw1_ne : v₀.2.1 0 + 1 ≠ 0 := by linarith
      have hN_ne : ((N : ℝ) + 4) ≠ 0 := by positivity
      field_simp [hw1_ne, hN_ne]
    have h4 : (31 / 65 : ℝ) * (961 / 1024) * ((N : ℝ) + 4) / (65 / 32) ≤
        μSeq N * (961 / 1024) * ((N : ℝ) + 4) / (v₀.2.1 0 + 1) := by
      have hnum : (31 / 65 : ℝ) * (961 / 1024) * ((N : ℝ) + 4) ≤
          μSeq N * (961 / 1024) * ((N : ℝ) + 4) := by
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) + 4 := by positivity
        nlinarith [hμ_ge_half N]
      have hden : v₀.2.1 0 + 1 ≤ 65 / 32 := by linarith [hv₀.2.1.2]
      exact div_le_div₀ (by positivity) hnum (by linarith) hden
    have h5 : R + 2 < (31 / 65 : ℝ) * (961 / 1024) * ((N : ℝ) + 4) / (65 / 32) := by
      have hN_gt : (max R 0 + 2) * (65 / 31 * (1024 / 961) * (65 / 32)) < (N : ℝ) + 4 := by
        linarith
      have hfac : 0 < (31 / 65 : ℝ) * (961 / 1024) / (65 / 32) := by norm_num
      have hmul := mul_lt_mul_of_pos_left hN_gt hfac
      have hid : (31 / 65 : ℝ) * (961 / 1024) / (65 / 32) *
          ((max R 0 + 2) * (65 / 31 * (1024 / 961) * (65 / 32))) = max R 0 + 2 := by
        ring
      have hrew : (31 / 65 : ℝ) * (961 / 1024) * ((N : ℝ) + 4) / (65 / 32) =
          (31 / 65 : ℝ) * (961 / 1024) / (65 / 32) * ((N : ℝ) + 4) := by ring
      rw [hrew]
      linarith [le_max_left R 0]
    linarith
  have hcurve_unb : ¬ Bornology.IsBounded
      (homotopyCurve slackCounterexampleTensor slackCounterexampleVec v₀) := by
    intro hb
    apply hz2_unb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hnorm := hC _ (hs_mem k)
    have h2 : ‖(s k).1.2.2.2‖ ≤ ‖(s k).1‖ := by simp [Prod.norm_def]
    have h3 : ‖(s k).1‖ ≤ ‖s k‖ := le_max_left _ _
    exact h2.trans (h3.trans hnorm)
  exact ⟨⟨s, hs_mem, hx_bdd, hz2_unb⟩, hcurve_unb⟩

/-- **Sharpness of slack boundedness in Theorem `\label{001}`**: there exist an `R₀`-tensor
`A` of order `m = 2`, vector `q`, and initial point `v₀ ∈ interiorDomain (Fin 1)` such that `0`
is a regular value of `H_{v₀}` on `interiorDomain (Fin 1) ×ˢ Set.Ioo (0 : ℝ) 2`, yet
`homotopyCurve A q v₀` contains a sequence with bounded `x`-coordinates and unbounded
`z₂`-coordinates, so `homotopyCurve A q v₀` is unbounded. -/
theorem exists_regular_isR0Tensor_bounded_x_not_isBounded_homotopyCurve :
    ∃ (A : (Fin 2 → Fin 1) → ℝ) (q : Fin 1 → ℝ) (v₀ : StateSpace (Fin 1)),
      Complementarity.IsR0Tensor A ∧
        v₀ ∈ interiorDomain (Fin 1) ∧
        TauCeti.IsRegularValue 𝓘(ℝ, StateSpace (Fin 1) × ℝ) 𝓘(ℝ, StateSpace (Fin 1))
          (fun p : (⟨interiorDomain (Fin 1) ×ˢ Set.Ioo (0 : ℝ) 2,
              isOpen_interiorDomain.prod isOpen_Ioo⟩ :
            TopologicalSpace.Opens (StateSpace (Fin 1) × ℝ)) ↦
            homotopyFun 2 A q p.1.1 v₀ p.1.2) 0 ∧
        (∃ s : ℕ → StateSpace (Fin 1) × ℝ,
          (∀ k, s k ∈ homotopyCurve A q v₀) ∧
          Bornology.IsBounded (Set.range fun k ↦ (s k).1.1) ∧
          ¬ Bornology.IsBounded (Set.range fun k ↦ (s k).1.2.2.2)) ∧
        ¬ Bornology.IsBounded (homotopyCurve A q v₀) := by
  let U : TopologicalSpace.Opens (StateSpace (Fin 1)) :=
    ⟨interiorDomain (Fin 1), isOpen_interiorDomain⟩
  let V : Set U := {v₀ : U | v₀.1 ∈ slackCounterexampleBox}
  have hV_open : IsOpen V := isOpen_slackCounterexampleBox.preimage continuous_subtype_val
  have hV_ne : V.Nonempty :=
    ⟨⟨(fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1),
        slackCounterexampleBox_subset_interiorDomain ones_mem_slackCounterexampleBox⟩,
      ones_mem_slackCounterexampleBox⟩
  have hdense := dense_isRegularValue_homotopyFun 2
    slackCounterexampleTensor slackCounterexampleVec
  obtain ⟨v₀_sub, hv₀_box, hv₀_reg⟩ := hdense.inter_open_nonempty V hV_open hV_ne
  obtain ⟨hseq, hcurve_unb⟩ := exists_bounded_x_not_isBounded_z2_slackCounterexample hv₀_box
  exact ⟨slackCounterexampleTensor, slackCounterexampleVec, v₀_sub.1,
    isR0Tensor_slackCounterexampleTensor, v₀_sub.2, hv₀_reg, hseq, hcurve_unb⟩

end Papers.arxiv_2205_02042
