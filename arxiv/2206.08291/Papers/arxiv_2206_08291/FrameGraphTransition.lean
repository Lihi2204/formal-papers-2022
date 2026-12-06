module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youchan Kim, Pilsoo Shin, "A geometric
   result for composite materials with $C^{1,\gamma}$-boundaries", arXiv:2206.08291 (v1),
   https://arxiv.org/abs/2206.08291. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08291.ImplicitGraph

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Frame-Graph Sign Transitions, Epigraph Flattening, and Opposite-Normal Subgraphs

Formalization of Lemmas 2.3–2.8 and Remarks 2.6, 2.9 (`\label{PPP1000}`, `\label{PPP7000}`,
`\label{CCC1000}`, `\label{CCC2000}`, `\label{DDD1000}`, `\label{EEE1000}`) of Kim and Shin
(`arXiv:2206.08291v1`):

1. **Same- and opposite-orientation transitions (`\label{PPP1000}`, `\label{PPP7000}`)**: relates
   `frameGraphUpper V 0 ψ R` and `frameGraphUpper`/`Lower (Wᵀ * V) 0 φ R` both under preconnected
   `U⁺, U⁻` (matching the paper's four-step proof) and under the zero-locus inclusion `U⁰ ⊆ V⁰`
   supplied by Lemmas 2.2 and 2.7, with smooth counterexamples without `U⁰ ⊆ V⁰`.
2. **Tangent-frame epigraph flattening (`\label{CCC1000}`, Remark `\label{CCC2000}`)**: upgrades
   `exists_tangentFrame_graph_of_small_holder` to `U ∩ ball 0 R = frameGraphUpper V 0 φ R`.
3. **Opposite-normal graph and subgraph representation (`\label{DDD1000}`, `\label{EEE1000}`,
   Remark 2.9)**: rewrites `frameGraphUpper V 0 ψ R` as `frameGraphLower 1 0 φ R` (or `W`) when
   `‖frameFirstVec V + e₁‖ ≤ τ ≤ 1 / (8 n)`.

## Formalization notes

In `arXiv:2206.08291v1`, Step 1 of Lemma 2.3 (`\label{PPP1000}`, `main.tex:1004`) treats the ball
epigraph slice `U⁺` as connected, and Lemma 2.4 (`\label{PPP7000}`, `main.tex:1118-1164`) omits the
parallel proof. When `U⁰` exits and re-enters `B_R` while `φ` covers only one branch, `U⁺` is
disconnected (`not_ppp1000_without_zeroLocus_inclusion`, `not_ppp7000_without_zeroLocus_inclusion`).
Downstream callers (Lemmas 2.5 and 2.8) already supply `U⁰ ⊆ V⁰`, under which the repaired
transitions hold unconditionally.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08291

open Metric Set Matrix Filter EuclideanGeometry
open scoped InnerProductSpace BigOperators Topology

/-! ### 1. Frame-Graph Partition, Openness, Sign-Flip, and Transversality Helpers -/

section FrameGraphHelpers

variable {n : ℕ}

private def consFirstCLM (n : ℕ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t ↦ consCoords t 0
      map_add' := fun _ _ ↦ by ext i; simp [consCoords_apply]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ by ext i; simp [consCoords_apply] }

private def consTailCLM (n : ℕ) : EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y' ↦ consCoords 0 y'
      map_add' := fun _ _ ↦ by ext i; simp [consCoords_apply]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by ext i; simp [consCoords_apply] }
private def headCLM (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := headCoord, map_add' := headCoord_add, map_smul' := headCoord_smul }
private def tailCLM (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := tailCoords, map_add' := tailCoords_add, map_smul' := tailCoords_smul }
private def rowMulCLM (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ rowMulMat y A
      map_add' := fun x y ↦ rowMulMat_add x y A, map_smul' := fun c x ↦ rowMulMat_smul c x A }
private lemma consCoords_eq_clm (t : ℝ) (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    consCoords t y' = consFirstCLM n t + consTailCLM n y' := by
  ext i; change consCoords t y' i = consCoords t 0 i + consCoords 0 y' i
  simp only [consCoords_apply]; split_ifs <;> simp
private lemma consCoords_sub (t₁ t₂ : ℝ) (y₁' y₂' : EuclideanSpace ℝ (Fin (n - 1))) :
    consCoords (t₁ - t₂) (y₁' - y₂') = consCoords t₁ y₁' - consCoords t₂ y₂' := by
  simp only [consCoords_eq_clm, map_sub]; abel
private lemma consCoords_smul (c t : ℝ) (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    consCoords (c * t) (c • y') = c • consCoords t y' := by
  ext i; simp only [consCoords_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> ring
private lemma consFirstCLM_apply_eq_smul (hn : 0 < n) (c : ℝ) :
    consFirstCLM n c = c • firstBasisVec n := by
  ext j; change consCoords c 0 j = c * (firstBasisVec n) j
  rw [firstBasisVec_of_pos hn, consCoords_apply, PiLp.single_apply]
  by_cases hj : j.1 = 0
  · obtain rfl : j = ⟨0, hn⟩ := Fin.ext hj; simp
  · simp [hj, show j ≠ ⟨0, hn⟩ from fun h ↦ hj (congrArg Fin.val h)]
private lemma norm_consCoords_zero (hn : 0 < n) (w' : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖consCoords 0 w'‖ = ‖w'‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq,
    headCoord_consCoords hn, tailCoords_consCoords, zero_pow two_ne_zero, zero_add]
private lemma rowMulMat_firstBasisVec (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    rowMulMat (firstBasisVec n) A = frameFirstVec A := by
  ext j; rw [firstBasisVec_of_pos hn, rowMulMat_apply, frameFirstVec_of_pos hn, frameVec_apply]
  simp [PiLp.single_apply]
private lemma headCoord_firstBasisVec (hn : 0 < n) : headCoord (firstBasisVec n) = 1 := by
  rw [headCoord_apply_of_pos hn, firstBasisVec_of_pos hn]; simp
private lemma tailCoords_firstBasisVec (hn : 0 < n) : tailCoords (firstBasisVec n) = 0 := by
  ext i; rw [tailCoords_apply, firstBasisVec_of_pos hn]
  simp [show (⟨i.1 + 1, by omega⟩ : Fin n) ≠ ⟨0, hn⟩ from fun h ↦ by
    have := congrArg Fin.val h; simp at this]
private lemma toFrameCoords_one_zero (z : EuclideanSpace ℝ (Fin n)) :
    toFrameCoords (1 : Matrix (Fin n) (Fin n) ℝ) 0 z = z := by
  rw [← rowMulMat_transpose_eq_toFrameCoords, Matrix.transpose_one, rowMulMat_one]
private lemma mem_frameGraphUpper_iff {V : Matrix (Fin n) (Fin n) ℝ}
    {y₀ : EuclideanSpace ℝ (Fin n)} {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} : z ∈ frameGraphUpper V y₀ ψ R ↔
      z ∈ ball y₀ R ∧ ψ (tailCoords (toFrameCoords V y₀ z)) < headCoord (toFrameCoords V y₀ z) := by
  rw [frameGraphUpper_def]; rfl
private lemma mem_frameGraphLower_iff {V : Matrix (Fin n) (Fin n) ℝ}
    {y₀ : EuclideanSpace ℝ (Fin n)} {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} : z ∈ frameGraphLower V y₀ ψ R ↔
      z ∈ ball y₀ R ∧ headCoord (toFrameCoords V y₀ z) < ψ (tailCoords (toFrameCoords V y₀ z)) := by
  rw [frameGraphLower_def]; rfl
private lemma mem_frameGraphEq_iff {V : Matrix (Fin n) (Fin n) ℝ}
    {y₀ : EuclideanSpace ℝ (Fin n)} {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} : z ∈ frameGraphEq V y₀ ψ R ↔
      z ∈ ball y₀ R ∧ headCoord (toFrameCoords V y₀ z) = ψ (tailCoords (toFrameCoords V y₀ z)) := by
  rw [frameGraphEq_def]; rfl
private lemma tailCoords_toFrameCoords_mem_ball {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) {z : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (hz : z ∈ ball 0 ρ) : tailCoords (toFrameCoords V 0 z) ∈ ball 0 ρ := by
  rw [mem_ball_zero_iff] at hz ⊢
  have hn : ‖toFrameCoords V 0 z‖ = ‖z‖ := by
    simpa [sub_zero] using norm_toFrameCoords_of_mem_orthogonalGroup hV 0 z
  exact (norm_tailCoords_le _).trans_lt (hn.trans_lt hz)
private lemma tailCoords_rowMulMat_mem_ball {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) {y : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (hy : y ∈ ball 0 ρ) : tailCoords (rowMulMat y Oᵀ) ∈ ball 0 ρ := by
  rw [mem_ball_zero_iff] at hy ⊢
  exact (norm_tailCoords_le _).trans_lt
    ((norm_rowMulMat_of_mem_orthogonalGroup (Matrix.transpose_mem_unitaryGroup_iff.mpr hO) y)
      |>.trans_lt hy)

private lemma isOpen_frameGraphLower {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ} (hψ : ContinuousOn ψ (ball 0 R)) :
    IsOpen (frameGraphLower V y₀ ψ R) := by
  rw [isOpen_iff_mem_nhds]; intro z hz; rw [mem_frameGraphLower_iff] at hz
  have htail : tailCoords (toFrameCoords V y₀ z) ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) R :=
    mem_ball_zero_iff.mpr <| (norm_tailCoords_le _).trans_lt
      ((norm_toFrameCoords_of_mem_orthogonalGroup hV y₀ z).trans_lt
        (by simpa [mem_ball, dist_eq_norm] using hz.1))
  have hdiff_at : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦
      ψ (tailCoords (toFrameCoords V y₀ x)) - headCoord (toFrameCoords V y₀ x)) z :=
    (ContinuousAt.comp (g := ψ) (f := fun x ↦ tailCoords (toFrameCoords V y₀ x))
      (hψ.continuousAt (isOpen_ball.mem_nhds htail))
      ((continuous_tailCoords n).comp (continuous_toFrameCoords V y₀)).continuousAt).sub
      ((continuous_headCoord n).comp (continuous_toFrameCoords V y₀)).continuousAt
  filter_upwards [isOpen_ball.mem_nhds hz.1,
    hdiff_at.eventually (lt_mem_nhds (sub_pos.mpr hz.2))] with x hxB hxp
  exact mem_frameGraphLower_iff.mpr ⟨hxB, sub_pos.mp hxp⟩

private lemma frameGraphEq_mem_closure_upper_and_lower (hn : 0 < n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ frameGraphEq V 0 ψ R) {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s)
    (hzs : z ∈ s) :
    (s ∩ frameGraphUpper V 0 ψ R).Nonempty ∧ (s ∩ frameGraphLower V 0 ψ R).Nonempty := by
  rw [mem_frameGraphEq_iff] at hz
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp (hs.inter isOpen_ball) z ⟨hzs, hz.1⟩
  have hcoord : ∀ t : ℝ, toFrameCoords V 0 (z + t • frameFirstVec V) =
      toFrameCoords V 0 z + t • firstBasisVec n := fun t ↦ by
    rw [← rowMulMat_transpose_eq_toFrameCoords, rowMulMat_add, rowMulMat_smul,
      rowMulMat_transpose_eq_toFrameCoords, ← rowMulMat_firstBasisVec hn V,
      rowMulMat_transpose_cancel_of_mem_orthogonalGroup hV]
  have hmem : ∀ t : ℝ, |t| < ρ → z + t • frameFirstVec V ∈ s ∩ ball 0 R := fun t ht ↦
    hρ_sub <| by
      rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        norm_frameFirstVec_of_mem_orthogonalGroup hV hn, mul_one]
  have hp : |ρ / 2| < ρ := by rw [abs_of_pos (half_pos hρ_pos)]; linarith
  have hm : |-(ρ / 2)| < ρ := by rw [abs_neg, abs_of_pos (half_pos hρ_pos)]; linarith
  refine ⟨⟨_, (hmem _ hp).1, mem_frameGraphUpper_iff.mpr ⟨(hmem _ hp).2, ?_⟩⟩,
    ⟨_, (hmem _ hm).1, mem_frameGraphLower_iff.mpr ⟨(hmem _ hm).2, ?_⟩⟩⟩ <;>
    (rw [hcoord, headCoord_add, headCoord_smul, headCoord_firstBasisVec hn, tailCoords_add,
      tailCoords_smul, tailCoords_firstBasisVec hn, smul_zero, add_zero, hz.2]; linarith)

private lemma frameGraphEq_subset_of_residual_eq_zero {V W : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {ψ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ}
    (hres : ∀ y' ∈ ball 0 R, rotatedGraphResidual W ψ (consCoords (φ y') y') = 0) :
    frameGraphEq (Wᵀ * V) 0 φ R ⊆ frameGraphEq V 0 ψ R := by
  intro z hz; rw [mem_frameGraphEq_iff] at hz ⊢; refine ⟨hz.1, ?_⟩
  let O := Wᵀ * V; let y := toFrameCoords O 0 z
  have hO_orth : O ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    Submonoid.mul_mem _ (Matrix.transpose_mem_unitaryGroup_iff.mpr hW) hV
  have hWWt : W * Wᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hW
  have hyW : rowMulMat y Wᵀ = toFrameCoords V 0 z := by
    dsimp [y, O]; rw [← rowMulMat_transpose_eq_toFrameCoords, rowMulMat_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc, hWWt, Matrix.mul_one,
      rowMulMat_transpose_eq_toFrameCoords]
  have hr := hres (tailCoords y) (tailCoords_toFrameCoords_mem_ball hO_orth hz.1)
  rw [rotatedGraphResidual_def, ← hz.2, consCoords_headCoord_tailCoords, hyW] at hr
  exact sub_eq_zero.mp hr

private def reflectTailFirst {m : ℕ} :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  { toLinearMap :=
      { toFun := fun x' ↦ WithLp.toLp 2 fun i : Fin m ↦ if i.1 = 0 then -x' i else x' i
        map_add' := fun x y ↦ by ext i; simp; split_ifs <;> ring
        map_smul' := fun c x ↦ by ext i; simp }
    invFun := fun x' ↦ WithLp.toLp 2 fun i : Fin m ↦ if i.1 = 0 then -x' i else x' i
    left_inv := fun x' ↦ by ext i; simp; split_ifs <;> ring
    right_inv := fun x' ↦ by ext i; simp; split_ifs <;> ring
    norm_map' := fun x' ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if i.1 = 0 then -x' i else x' i) ^ 2 = (x' i) ^ 2; split_ifs <;> ring }

private lemma reflectTailFirst_invol {m : ℕ} (x' : EuclideanSpace ℝ (Fin m)) :
    reflectTailFirst (reflectTailFirst x') = x' := reflectTailFirst.left_inv x'

private lemma flipFirstTwoMatrix_transpose (n : ℕ) :
    (flipFirstTwoMatrix n)ᵀ = flipFirstTwoMatrix n := by
  rw [flipFirstTwoMatrix_def, Matrix.diagonal_transpose]

private lemma rowMulMat_flipFirstTwoMatrix_consCoords (hn : 2 ≤ n) (t : ℝ)
    (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    rowMulMat (consCoords t y') (flipFirstTwoMatrix n) = consCoords (-t) (reflectTailFirst y') := by
  ext j; rw [rowMulMat_apply, flipFirstTwoMatrix_def]; simp only [Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [↓reduceIte, mul_comm (consCoords t y' j)]
  by_cases hj0 : j.1 = 0
  · simp [consCoords_apply, hj0]
  · simp only [consCoords_apply, hj0, ↓reduceDIte, false_or]
    change (if j.1 = 1 then -1 else 1) * y' ⟨j.1 - 1, by omega⟩ =
      if j.1 - 1 = 0 then -y' ⟨j.1 - 1, by omega⟩ else y' ⟨j.1 - 1, by omega⟩
    by_cases hj1 : j.1 = 1 <;> simp [hj1, show ¬(j.1 = 1) → j.1 - 1 ≠ 0 by omega]

private lemma toFrameCoords_flipFirstTwoMatrix_mul (hn : 2 ≤ n)
    (O : Matrix (Fin n) (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    headCoord (toFrameCoords (flipFirstTwoMatrix n * O) 0 z) = -headCoord (toFrameCoords O 0 z) ∧
    tailCoords (toFrameCoords (flipFirstTwoMatrix n * O) 0 z) =
      reflectTailFirst (tailCoords (toFrameCoords O 0 z)) := by
  have hcoord : toFrameCoords (flipFirstTwoMatrix n * O) 0 z =
      rowMulMat (toFrameCoords O 0 z) (flipFirstTwoMatrix n) := by
    rw [← rowMulMat_transpose_eq_toFrameCoords, ← rowMulMat_transpose_eq_toFrameCoords,
      rowMulMat_mul, Matrix.transpose_mul, flipFirstTwoMatrix_transpose]
  have hcons : rowMulMat (toFrameCoords O 0 z) (flipFirstTwoMatrix n) =
      consCoords (-headCoord (toFrameCoords O 0 z))
        (reflectTailFirst (tailCoords (toFrameCoords O 0 z))) := by
    conv_lhs => rw [← consCoords_headCoord_tailCoords (toFrameCoords O 0 z)]
    exact rowMulMat_flipFirstTwoMatrix_consCoords hn _ _
  rw [hcoord, hcons, headCoord_consCoords (by omega), tailCoords_consCoords]; exact ⟨rfl, rfl⟩

private lemma rotatedGraphResidual_hasFDerivAt (hn : 0 < n)
    {W : Matrix (Fin n) (Fin n) ℝ} {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)}
    (hψ_at : DifferentiableAt ℝ ψ (tailCoords (rowMulMat y Wᵀ))) :
    let dg : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (headCLM n).comp (rowMulCLM Wᵀ) -
        (fderiv ℝ ψ (tailCoords (rowMulMat y Wᵀ))).comp ((tailCLM n).comp (rowMulCLM Wᵀ))
    HasFDerivAt (rotatedGraphResidual W ψ) dg y ∧
    dg (firstBasisVec n) = rotatedGraphVerticalDeriv W ψ (tailCoords (rowMulMat y Wᵀ)) := by
  refine ⟨?_, ?_⟩
  · rw [show rotatedGraphResidual W ψ =
      fun z ↦ headCoord (rowMulMat z Wᵀ) - ψ (tailCoords (rowMulMat z Wᵀ)) from
      funext (rotatedGraphResidual_def W ψ)]
    exact ((headCLM n).comp (rowMulCLM Wᵀ)).hasFDerivAt.sub
      (hψ_at.hasFDerivAt.comp y ((tailCLM n).comp (rowMulCLM Wᵀ)).hasFDerivAt)
  · change headCoord (rowMulMat (firstBasisVec n) Wᵀ) -
      fderiv ℝ ψ _ (tailCoords (rowMulMat (firstBasisVec n) Wᵀ)) = _
    rw [rowMulMat_firstBasisVec hn, ← inner_tangentialGrad, real_inner_comm,
      rotatedGraphVerticalDeriv_def]

private lemma verticalDeriv_ne_zero_of_mem_frameGraphEq (hn : 0 < n)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {ψ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (ball 0 (8 * R))) (hφ : ContDiffOn ℝ 1 φ (ball 0 R))
    (hres : ∀ y' ∈ ball 0 R, rotatedGraphResidual W ψ (consCoords (φ y') y') = 0)
    (hball : ∀ y' ∈ ball 0 R, consCoords (φ y') y' ∈ ball 0 (8 * R))
    {y' : EuclideanSpace ℝ (Fin (n - 1))} (hy' : y' ∈ ball 0 R) :
    rotatedGraphVerticalDeriv W ψ (tailCoords (rowMulMat (consCoords (φ y') y') Wᵀ)) ≠ 0 := by
  let x' := tailCoords (rowMulMat (consCoords (φ y') y') Wᵀ)
  have hψ_at : DifferentiableAt ℝ ψ x' :=
    (hψ.contDiffAt (isOpen_ball.mem_nhds (tailCoords_rowMulMat_mem_ball hW (hball y' hy'))))
      |>.differentiableAt one_ne_zero
  have hφ_at : DifferentiableAt ℝ φ y' :=
    (hφ.contDiffAt (isOpen_ball.mem_nhds hy')).differentiableAt one_ne_zero
  obtain ⟨hdg, hdg_e1⟩ := rotatedGraphResidual_hasFDerivAt hn (W := W) hψ_at
  set dg := (headCLM n).comp (rowMulCLM Wᵀ) - (fderiv ℝ ψ x').comp ((tailCLM n).comp (rowMulCLM Wᵀ))
  intro hzero; have hdg_e1_zero : dg (firstBasisVec n) = 0 := hdg_e1.trans hzero
  have hlift : HasFDerivAt (fun w' ↦ consCoords (φ w') w')
      ((consFirstCLM n).comp (fderiv ℝ φ y') + consTailCLM n) y' := by
    rw [show (fun w' ↦ consCoords (φ w') w') = fun w' ↦ consFirstCLM n (φ w') + consTailCLM n w'
      from funext fun w' ↦ consCoords_eq_clm (φ w') w']
    exact ((consFirstCLM n).hasFDerivAt.comp y' hφ_at.hasFDerivAt).add (consTailCLM n).hasFDerivAt
  have hcomp_zero := (HasFDerivAt.comp y' (g := rotatedGraphResidual W ψ)
    (f := fun w' ↦ consCoords (φ w') w') hdg hlift).unique
      ((hasFDerivAt_const (0 : ℝ) y').congr_of_eventuallyEq
        (by filter_upwards [isOpen_ball.mem_nhds hy'] with w' hw'; exact hres w' hw'))
  have hdg_tail_zero : ∀ w', dg (consCoords 0 w') = 0 := fun w' ↦ by
    have happ := congrArg (fun L ↦ L w') hcomp_zero
    simp only [ContinuousLinearMap.comp_apply, add_apply, zero_apply] at happ
    rwa [consFirstCLM_apply_eq_smul hn, map_add, map_smul, hdg_e1_zero, smul_zero, zero_add] at happ
  have hdg_all_zero : ∀ v : EuclideanSpace ℝ (Fin n), dg v = 0 := fun v ↦ by
    have hsplit : v = headCoord v • firstBasisVec n + consCoords 0 (tailCoords v) := by
      rw [← consFirstCLM_apply_eq_smul hn]
      change v = consFirstCLM n (headCoord v) + consTailCLM n (tailCoords v)
      rw [← consCoords_eq_clm, consCoords_headCoord_tailCoords]
    rw [hsplit, map_add, map_smul, hdg_e1_zero, smul_zero, zero_add, hdg_tail_zero]
  have h1 : dg (rowMulMat (firstBasisVec n) W) = 1 := by
    change headCoord (rowMulMat (rowMulMat (firstBasisVec n) W) Wᵀ) -
      fderiv ℝ ψ x' (tailCoords (rowMulMat (rowMulMat (firstBasisVec n) W) Wᵀ)) = 1
    rw [rowMulMat_transpose_cancel_of_mem_orthogonalGroup hW, headCoord_firstBasisVec hn,
      tailCoords_firstBasisVec hn, map_zero, sub_zero]
  linarith [hdg_all_zero (rowMulMat (firstBasisVec n) W)]

private lemma local_sign_agreement_around_zeroLocus (hn : 0 < n)
    {V W : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {R : ℝ} {ψ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (ball 0 (8 * R))) (hφ : ContDiffOn ℝ 1 φ (ball 0 R))
    (hres : ∀ y' ∈ ball 0 R, rotatedGraphResidual W ψ (consCoords (φ y') y') = 0)
    (hR : 0 < R) {z : EuclideanSpace ℝ (Fin n)} (hzV0 : z ∈ frameGraphEq (Wᵀ * V) 0 φ R)
    {s : ℝ} (hs_pos : 0 < s * rotatedGraphVerticalDeriv W ψ (tailCoords (toFrameCoords V 0 z))) :
    ∃ ρ > 0, ball z ρ ⊆ ball 0 R ∧ ∀ w ∈ ball z ρ,
      0 < s * rotatedGraphVerticalDeriv W ψ (tailCoords (toFrameCoords V 0 w)) ∧
      0 ≤ s * (headCoord (toFrameCoords V 0 w) - ψ (tailCoords (toFrameCoords V 0 w))) *
        (headCoord (toFrameCoords (Wᵀ * V) 0 w) - φ (tailCoords (toFrameCoords (Wᵀ * V) 0 w))) := by
  let O := Wᵀ * V
  have hO_orth : O ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    Submonoid.mul_mem _ (Matrix.transpose_mem_unitaryGroup_iff.mpr hW) hV
  let dvert : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w ↦ rotatedGraphVerticalDeriv W ψ (tailCoords (toFrameCoords V 0 w))
  have hzB : z ∈ ball 0 R := (mem_frameGraphEq_iff.mp hzV0).1
  have hdvert_cont : ContinuousOn dvert (ball 0 R) := by
    have hgrad : ContinuousOn (tangentialGrad ψ) (ball 0 (8 * R)) := by
      rw [show tangentialGrad ψ =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n - 1)))).symm ∘ fderiv ℝ ψ from
        funext (tangentialGrad_def ψ)]
      exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
        (hψ.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
    rw [show dvert = fun w ↦ headCoord (frameFirstVec Wᵀ) -
      ⟪tailCoords (frameFirstVec Wᵀ), tangentialGrad ψ (tailCoords (toFrameCoords V 0 w))⟫_ℝ from
      funext fun _ ↦ rotatedGraphVerticalDeriv_def W ψ _]
    exact continuousOn_const.sub (continuousOn_const.inner <|
      hgrad.comp ((continuous_tailCoords n).comp (continuous_toFrameCoords V 0)).continuousOn
        (fun _ hw ↦ ball_subset_ball (by linarith) (tailCoords_toFrameCoords_mem_ball hV hw)))
  have hnhds_ball : ball 0 R ∈ 𝓝 z := isOpen_ball.mem_nhds hzB
  obtain ⟨r_pos, hr_pos, hball_pos⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem hnhds_ball
    ((continuousAt_const.mul (hdvert_cont.continuousAt hnhds_ball)).eventually (lt_mem_nhds hs_pos))
  have hφ_cont_z : ContinuousAt (fun w ↦ φ (tailCoords (toFrameCoords O 0 w))) z :=
    ContinuousAt.comp (g := φ) (f := fun w ↦ tailCoords (toFrameCoords O 0 w))
      (hφ.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (tailCoords_toFrameCoords_mem_ball hO_orth hzB)))
      ((continuous_tailCoords n).comp (continuous_toFrameCoords O 0)).continuousAt
  have hbase_cont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) ↦
      rowMulMat (consCoords (φ (tailCoords (toFrameCoords O 0 w)))
        (tailCoords (toFrameCoords O 0 w))) O) z := by
    refine (rowMulCLM O).continuous.continuousAt.comp ?_
    rw [show (fun w ↦ consCoords (φ (tailCoords (toFrameCoords O 0 w)))
      (tailCoords (toFrameCoords O 0 w))) =
      fun w ↦ consFirstCLM n (φ (tailCoords (toFrameCoords O 0 w))) +
        consTailCLM n (tailCoords (toFrameCoords O 0 w)) from funext fun _ ↦ consCoords_eq_clm _ _]
    exact ((consFirstCLM n).continuous.continuousAt.comp hφ_cont_z).add
      ((consTailCLM n).continuous.continuousAt.comp
        ((continuous_tailCoords n).comp (continuous_toFrameCoords O 0)).continuousAt)
  have hbase_z : rowMulMat (consCoords (φ (tailCoords (toFrameCoords O 0 z)))
      (tailCoords (toFrameCoords O 0 z))) O = z := by
    rw [← (mem_frameGraphEq_iff.mp hzV0).2, consCoords_headCoord_tailCoords,
      ← rowMulMat_transpose_eq_toFrameCoords,
      rowMulMat_cancel_transpose_of_mem_orthogonalGroup hO_orth]
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    (Metric.ball_mem_nhds z hr_pos) (hbase_cont.eventually (by
      dsimp only; rw [hbase_z]; exact isOpen_ball.mem_nhds (mem_ball_self hr_pos)))
  refine ⟨ρ, hρ_pos, fun w hw ↦ (hball_pos (hρ_sub hw).1).1, fun w hw ↦ ?_⟩
  have hw_rpos : w ∈ ball z r_pos := (hρ_sub hw).1
  refine ⟨(hball_pos hw_rpos).2, ?_⟩
  let yw := toFrameCoords O 0 w; let yw' := tailCoords yw
  have hw_eq_O : rowMulMat yw O = w := by
    dsimp [yw]; rw [← rowMulMat_transpose_eq_toFrameCoords,
      rowMulMat_cancel_transpose_of_mem_orthogonalGroup hO_orth]
  have hcoordV : ∀ t : ℝ,
      toFrameCoords V 0 (rowMulMat (consCoords t yw') O) = rowMulMat (consCoords t yw') Wᵀ :=
    fun t ↦ by
      rw [← rowMulMat_transpose_eq_toFrameCoords, rowMulMat_mul]
      have hVVt : V * Vᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hV
      dsimp [O]; rw [Matrix.mul_assoc, hVVt, Matrix.mul_one]
  let g : ℝ → ℝ := fun t ↦ rotatedGraphResidual W ψ (consCoords t yw')
  have hg_phi : g (φ yw') = 0 :=
    hres yw' (tailCoords_toFrameCoords_mem_ball hO_orth (hball_pos hw_rpos).1)
  have hg_w : g (headCoord yw) =
      headCoord (toFrameCoords V 0 w) - ψ (tailCoords (toFrameCoords V 0 w)) := by
    dsimp [g]; rw [rotatedGraphResidual_def, ← hcoordV, consCoords_headCoord_tailCoords, hw_eq_O]
  by_cases heq : headCoord yw = φ yw'
  · rw [heq, sub_self, mul_zero]
  · have hseg_rpos : ∀ t ∈ uIcc (φ yw') (headCoord yw),
        rowMulMat (consCoords t yw') O ∈ ball z r_pos := fun t ht ↦ by
      let a := φ yw'; let b := headCoord yw; let θ := (t - a) / (b - a)
      have hθ0 : 0 ≤ θ := by
        rcases lt_or_gt_of_ne heq with h | h
        · rw [uIcc_of_ge h.le] at ht
          exact div_nonneg_of_nonpos (sub_nonpos.mpr ht.2) (sub_neg.mpr h).le
        · rw [uIcc_of_le h.le] at ht; exact div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr h).le
      have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr <| by
        rcases lt_or_gt_of_ne heq with h | h
        · rw [uIcc_of_ge h.le] at ht; rw [div_le_iff_of_neg (sub_neg.mpr h)]; linarith [ht.1]
        · rw [uIcc_of_le h.le] at ht
          exact (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right ht.2 a)
      have hbase_mem : rowMulMat (consCoords (φ yw') yw') O ∈ ball z r_pos := (hρ_sub hw).2
      have htip_mem : rowMulMat (consCoords (headCoord yw) yw') O ∈ ball z r_pos := by
        rwa [consCoords_headCoord_tailCoords, hw_eq_O]
      refine (convex_ball z r_pos).segment_subset hbase_mem htip_mem
        ⟨1 - θ, θ, hθ1, hθ0, by ring, ?_⟩
      rw [← rowMulMat_smul, ← rowMulMat_smul, ← rowMulMat_add, ← consCoords_smul,
        ← consCoords_smul]
      congr 1
      have hcomb_t : (1 - θ) * φ yw' + θ * headCoord yw = t := by
        have hne : headCoord yw - φ yw' ≠ 0 := sub_ne_zero.mpr heq
        dsimp [θ, a, b]; field_simp [hne]; ring
      ext i; simp only [PiLp.add_apply, consCoords_apply, PiLp.smul_apply, smul_eq_mul]
      split_ifs
      · exact hcomb_t
      · ring
    have hg_hd : ∀ t ∈ uIcc (φ yw') (headCoord yw),
        HasDerivAt g (dvert (rowMulMat (consCoords t yw') O)) t := fun t ht ↦ by
      have hx'_8R : tailCoords (rowMulMat (consCoords t yw') Wᵀ) ∈ ball 0 (8 * R) := by
        rw [← hcoordV]; exact ball_subset_ball (by linarith)
          (tailCoords_toFrameCoords_mem_ball hV (hball_pos (hseg_rpos t ht)).1)
      have hψ_at : DifferentiableAt ℝ ψ (tailCoords (rowMulMat (consCoords t yw') Wᵀ)) :=
        (hψ.contDiffAt (isOpen_ball.mem_nhds hx'_8R)).differentiableAt one_ne_zero
      have hline : HasDerivAt (fun u : ℝ ↦ consCoords u yw') (firstBasisVec n) t := by
        rw [show (fun u : ℝ ↦ consCoords u yw') = fun u ↦ consFirstCLM n u + consTailCLM n yw'
          from funext fun u ↦ consCoords_eq_clm u yw']
        have h1 := ((consFirstCLM n).hasFDerivAt (x := t)).hasDerivAt.add_const (consTailCLM n yw')
        rwa [consFirstCLM_apply_eq_smul hn 1, one_smul] at h1
      obtain ⟨hres_fderiv, hres_e1⟩ := rotatedGraphResidual_hasFDerivAt hn (W := W) hψ_at
      refine (hres_fderiv.comp_hasDerivAt t hline).congr_deriv ?_
      dsimp [dvert]; rw [hcoordV]; exact hres_e1
    have hex_slope : ∃ c ∈ uIcc (φ yw') (headCoord yw),
        g (headCoord yw) - g (φ yw') =
          dvert (rowMulMat (consCoords c yw') O) * (headCoord yw - φ yw') := by
      rcases lt_or_gt_of_ne heq with h | h
      · obtain ⟨c, hcIoo, hc_eq⟩ := exists_hasDerivAt_eq_slope g _ h
          (fun t ht ↦ (hg_hd t (by rwa [uIcc_of_ge h.le])).continuousAt.continuousWithinAt)
          (fun t ht ↦ hg_hd t (by rw [uIcc_of_ge h.le]; exact Ioo_subset_Icc_self ht))
        rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at hc_eq
        exact ⟨c, by rw [uIcc_of_ge h.le]; exact Ioo_subset_Icc_self hcIoo, by linarith⟩
      · obtain ⟨c, hcIoo, hc_eq⟩ := exists_hasDerivAt_eq_slope g _ h
          (fun t ht ↦ (hg_hd t (by rwa [uIcc_of_le h.le])).continuousAt.continuousWithinAt)
          (fun t ht ↦ hg_hd t (by rw [uIcc_of_le h.le]; exact Ioo_subset_Icc_self ht))
        rw [eq_div_iff (sub_ne_zero.mpr h.ne')] at hc_eq
        exact ⟨c, by rw [uIcc_of_le h.le]; exact Ioo_subset_Icc_self hcIoo, by linarith⟩
    obtain ⟨c, hcIcc, hc_eq⟩ := hex_slope
    have hpos_c : 0 < s * dvert (rowMulMat (consCoords c yw') O) :=
      (hball_pos (hseg_rpos c hcIcc)).2
    rw [hg_phi, sub_zero, hg_w] at hc_eq
    change 0 ≤ s * (headCoord (toFrameCoords V 0 w) - ψ (tailCoords (toFrameCoords V 0 w))) *
      (headCoord yw - φ yw')
    rw [show s * (headCoord (toFrameCoords V 0 w) - ψ (tailCoords (toFrameCoords V 0 w))) *
      (headCoord yw - φ yw') =
      (s * dvert (rowMulMat (consCoords c yw') O)) * (headCoord yw - φ yw') ^ 2 by
      rw [hc_eq]; ring]
    exact mul_nonneg hpos_c.le (sq_nonneg _)

private lemma flip_frameGraph_data (hn : 2 ≤ n) (V W : Matrix (Fin n) (Fin n) ℝ)
    (hW : W ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {ψ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ}
    (hφ : ContDiffOn ℝ 1 φ (ball 0 R))
    (hres : ∀ y' ∈ ball 0 R, rotatedGraphResidual W ψ (consCoords (φ y') y') = 0) :
    let W' := W * flipFirstTwoMatrix n; let φ' := fun y' ↦ -φ (reflectTailFirst y')
    W' ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧ ContDiffOn ℝ 1 φ' (ball 0 R) ∧
    (∀ y' ∈ ball 0 R, rotatedGraphResidual W' ψ (consCoords (φ' y') y') = 0) ∧
    frameGraphUpper (W'ᵀ * V) 0 φ' R = frameGraphLower (Wᵀ * V) 0 φ R ∧
    frameGraphLower (W'ᵀ * V) 0 φ' R = frameGraphUpper (Wᵀ * V) 0 φ R ∧
    frameGraphEq (W'ᵀ * V) 0 φ' R = frameGraphEq (Wᵀ * V) 0 φ R := by
  intro W' φ'; let σ := reflectTailFirst (m := n - 1)
  have hσ_ball : ∀ y', σ y' ∈ ball 0 R ↔ y' ∈ ball 0 R := fun y' ↦ by simp [σ.norm_map]
  have hO'_eq : W'ᵀ * V = flipFirstTwoMatrix n * (Wᵀ * V) := by
    dsimp [W']; rw [Matrix.transpose_mul, flipFirstTwoMatrix_transpose, Matrix.mul_assoc]
  refine ⟨Submonoid.mul_mem _ hW (flipFirstTwoMatrix_mem_specialOrthogonalGroup hn),
    (hφ.comp (σ.contDiff (n := 1)).contDiffOn fun y' hy' ↦ (hσ_ball y').mpr hy').neg,
    fun y' hy' ↦ ?_, ?_, ?_, ?_⟩
  · have hmul : rowMulMat (consCoords (φ' y') y') W'ᵀ =
        rowMulMat (consCoords (φ (σ y')) (σ y')) Wᵀ := by
      dsimp [W', φ']; rw [Matrix.transpose_mul, flipFirstTwoMatrix_transpose, ← rowMulMat_mul,
        rowMulMat_flipFirstTwoMatrix_consCoords hn, neg_neg]
    rw [rotatedGraphResidual_def, hmul, ← rotatedGraphResidual_def]
    exact hres (σ y') ((hσ_ball y').mpr hy')
  all_goals
    ext z
    simp only [mem_frameGraphUpper_iff, mem_frameGraphLower_iff, mem_frameGraphEq_iff, hO'_eq]
    obtain ⟨hh, ht⟩ := toFrameCoords_flipFirstTwoMatrix_mul hn (Wᵀ * V) z
    rw [hh, ht]; dsimp [φ']; rw [reflectTailFirst_invol]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

private lemma norm_consCoords_reflect {m : ℕ} (hn : 0 < m) (φ : EuclideanSpace ℝ (Fin (m - 1)) → ℝ)
    (y' : EuclideanSpace ℝ (Fin (m - 1))) :
    ‖consCoords (n := m) (-φ (reflectTailFirst y')) y'‖ =
      ‖consCoords (n := m) (φ (reflectTailFirst y')) (reflectTailFirst y')‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq (consCoords _ _),
    norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq (consCoords _ _),
    headCoord_consCoords hn, headCoord_consCoords hn,
    tailCoords_consCoords, tailCoords_consCoords, neg_sq, reflectTailFirst.norm_map]

private lemma mem_image_rowMulMat_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : rowMulMat z Wᵀ ∈ (fun x ↦ rowMulMat x Wᵀ) '' U ↔ z ∈ U :=
  ⟨fun ⟨w, hwU, hw⟩ ↦ by
    have : w = z := by
      simpa [rowMulMat_cancel_transpose_of_mem_orthogonalGroup hW] using
        congrArg (fun u ↦ rowMulMat u W) hw
    rwa [← this], fun hzU ↦ ⟨z, hzU, rfl⟩⟩

private lemma image_rowMulMat_inter_ball_eq_frameGraphUpper
    {U : Set (EuclideanSpace ℝ (Fin n))} {V W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ} :
    ((fun z ↦ rowMulMat z Wᵀ) '' U) ∩ ball 0 R = frameGraphUpper (V * Wᵀ) 0 ψ R ↔
      U ∩ ball 0 R = frameGraphUpper V 0 ψ R := by
  have hWt : Wᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := Matrix.transpose_mem_unitaryGroup_iff.mpr hW
  have hcoord : ∀ x, toFrameCoords (V * Wᵀ) 0 x = toFrameCoords V 0 (rowMulMat x W) := fun x ↦ by
    rw [← rowMulMat_transpose_eq_toFrameCoords, ← rowMulMat_transpose_eq_toFrameCoords,
      rowMulMat_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hball_eq : ∀ z, rowMulMat z Wᵀ ∈ ball 0 R ↔ z ∈ ball 0 R := fun z ↦ by
    simp only [mem_ball_zero_iff, norm_rowMulMat_of_mem_orthogonalGroup hWt]
  constructor <;> intro h <;> ext z
  · have hz := Set.ext_iff.mp h (rowMulMat z Wᵀ)
    simp only [mem_inter_iff, mem_image_rowMulMat_iff hW, hball_eq, mem_frameGraphUpper_iff, hcoord,
      rowMulMat_cancel_transpose_of_mem_orthogonalGroup hW] at hz ⊢; exact hz
  · have hz := Set.ext_iff.mp h (rowMulMat z W)
    have hballW : rowMulMat z W ∈ ball 0 R ↔ z ∈ ball 0 R := by
      simp only [mem_ball_zero_iff, norm_rowMulMat_of_mem_orthogonalGroup hW]
    have hmem' : z ∈ (fun x ↦ rowMulMat x Wᵀ) '' U ↔ rowMulMat z W ∈ U := by
      rw [← mem_image_rowMulMat_iff hW (rowMulMat z W),
        rowMulMat_transpose_cancel_of_mem_orthogonalGroup hW]
    simp only [mem_inter_iff, hmem', hballW, mem_frameGraphUpper_iff, hcoord] at hz ⊢; exact hz

private lemma image_rowMulMat_inter_ball_eq_frameGraphLower
    {U : Set (EuclideanSpace ℝ (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) {φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ}
    (h : ((fun z ↦ rowMulMat z Wᵀ) '' U) ∩ ball 0 R = frameGraphLower 1 0 φ R) :
    U ∩ ball 0 R = frameGraphLower W 0 φ R := by
  have hWt : Wᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := Matrix.transpose_mem_unitaryGroup_iff.mpr hW
  have hball_eq : ∀ z, rowMulMat z Wᵀ ∈ ball 0 R ↔ z ∈ ball 0 R := fun z ↦ by
    simp only [mem_ball_zero_iff, norm_rowMulMat_of_mem_orthogonalGroup hWt]
  ext z; have hz := Set.ext_iff.mp h (rowMulMat z Wᵀ)
  simp only [mem_inter_iff, mem_image_rowMulMat_iff hW, hball_eq, mem_frameGraphLower_iff,
    toFrameCoords_one_zero] at hz ⊢
  rwa [rowMulMat_transpose_eq_toFrameCoords] at hz

end FrameGraphHelpers

/-! ### 2. Same- and Opposite-Orientation Transitions (`\label{PPP1000}`, `\label{PPP7000}`) -/

section SignTransitionLemmas

/-- **Lemma 2.3 (`\label{PPP1000}`, preconnected version)**: verbatim four-step proof from
`main.tex:920-1114` when `U⁺` and `U⁻` are preconnected in `B_R`. -/
theorem frameGraphUpper_eq_of_isPreconnected_same_orientation {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {V W : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hW : W ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {R : ℝ} {ψ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (ball 0 R)) (hU : U ∩ ball 0 R = frameGraphUpper V 0 ψ R)
    (hres : ∀ y' ∈ ball 0 R, rotatedGraphResidual W ψ (consCoords (φ y') y') = 0)
    (hconn_pos : IsPreconnected (frameGraphUpper V 0 ψ R))
    (hconn_neg : IsPreconnected (frameGraphLower V 0 ψ R))
    (hpos : (frameGraphUpper V 0 ψ R ∩ frameGraphUpper (Wᵀ * V) 0 φ R).Nonempty)
    (hneg : (frameGraphLower V 0 ψ R ∩ frameGraphLower (Wᵀ * V) 0 φ R).Nonempty) :
    frameGraphUpper V 0 ψ R = frameGraphUpper (Wᵀ * V) 0 φ R ∧
    frameGraphEq V 0 ψ R = frameGraphEq (Wᵀ * V) 0 φ R ∧
    frameGraphLower V 0 ψ R = frameGraphLower (Wᵀ * V) 0 φ R ∧
    U ∩ ball 0 R = frameGraphUpper (Wᵀ * V) 0 φ R := by
  let O := Wᵀ * V
  have hO_orth : O ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    Submonoid.mul_mem _ (Matrix.transpose_mem_unitaryGroup_iff.mpr hW.1) hV.1
  have hV0_sub_U0 : frameGraphEq O 0 φ R ⊆ frameGraphEq V 0 ψ R :=
    frameGraphEq_subset_of_residual_eq_zero hV.1 hW.1 hres
  have hVp_open := isOpen_frameGraphUpper hO_orth 0 hφ.continuousOn
  have hVn_open := isOpen_frameGraphLower hO_orth 0 hφ.continuousOn
  have hV_disj : Disjoint (frameGraphUpper O 0 φ R) (frameGraphLower O 0 φ R) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm (mem_frameGraphUpper_iff.mp h1).2 (mem_frameGraphLower_iff.mp h2).2
  have hUpos_sub : frameGraphUpper V 0 ψ R ⊆ frameGraphUpper O 0 φ R :=
    hconn_pos.subset_left_of_subset_union hVp_open hVn_open hV_disj (fun z hz ↦ by
      have hzB := (mem_frameGraphUpper_iff.mp hz).1
      rcases lt_trichotomy (headCoord (toFrameCoords O 0 z)) (φ (tailCoords (toFrameCoords O 0 z)))
        with h | h | h
      · exact Or.inr (mem_frameGraphLower_iff.mpr ⟨hzB, h⟩)
      · exact False.elim ((mem_frameGraphUpper_iff.mp hz).2.ne'
          (mem_frameGraphEq_iff.mp (hV0_sub_U0 (mem_frameGraphEq_iff.mpr ⟨hzB, h⟩))).2)
      · exact Or.inl (mem_frameGraphUpper_iff.mpr ⟨hzB, h⟩)) hpos
  have hUneg_sub : frameGraphLower V 0 ψ R ⊆ frameGraphLower O 0 φ R :=
    hconn_neg.subset_left_of_subset_union hVn_open hVp_open hV_disj.symm (fun z hz ↦ by
      have hzB := (mem_frameGraphLower_iff.mp hz).1
      rcases lt_trichotomy (headCoord (toFrameCoords O 0 z)) (φ (tailCoords (toFrameCoords O 0 z)))
        with h | h | h
      · exact Or.inl (mem_frameGraphLower_iff.mpr ⟨hzB, h⟩)
      · exact False.elim ((mem_frameGraphLower_iff.mp hz).2.ne
          (mem_frameGraphEq_iff.mp (hV0_sub_U0 (mem_frameGraphEq_iff.mpr ⟨hzB, h⟩))).2)
      · exact Or.inr (mem_frameGraphUpper_iff.mpr ⟨hzB, h⟩)) hneg
  have hU0_sub : frameGraphEq V 0 ψ R ⊆ frameGraphEq O 0 φ R := fun z hz ↦ by
    have hzB := (mem_frameGraphEq_iff.mp hz).1; by_contra hnot
    rcases lt_or_gt_of_ne (fun heq ↦ hnot (mem_frameGraphEq_iff.mpr ⟨hzB, heq⟩)) with hlt | hgt
    · obtain ⟨⟨_, hwV, hwU⟩, _⟩ := frameGraphEq_mem_closure_upper_and_lower hn hV.1 hz hVn_open
        (mem_frameGraphLower_iff.mpr ⟨hzB, hlt⟩)
      exact lt_asymm (mem_frameGraphLower_iff.mp hwV).2
        (mem_frameGraphUpper_iff.mp (hUpos_sub hwU)).2
    · obtain ⟨_, ⟨_, hwV, hwU⟩⟩ := frameGraphEq_mem_closure_upper_and_lower hn hV.1 hz hVp_open
        (mem_frameGraphUpper_iff.mpr ⟨hzB, hgt⟩)
      exact lt_asymm (mem_frameGraphUpper_iff.mp hwV).2
        (mem_frameGraphLower_iff.mp (hUneg_sub hwU)).2
  have heq_pos : frameGraphUpper V 0 ψ R = frameGraphUpper O 0 φ R :=
    Subset.antisymm hUpos_sub fun z hz ↦ by
      have hzB := (mem_frameGraphUpper_iff.mp hz).1
      rcases lt_trichotomy (headCoord (toFrameCoords V 0 z)) (ψ (tailCoords (toFrameCoords V 0 z)))
        with h | h | h
      · exact False.elim (lt_asymm (mem_frameGraphLower_iff.mp
          (hUneg_sub (mem_frameGraphLower_iff.mpr ⟨hzB, h⟩))).2 (mem_frameGraphUpper_iff.mp hz).2)
      · exact False.elim ((mem_frameGraphUpper_iff.mp hz).2.ne'
          (mem_frameGraphEq_iff.mp (hU0_sub (mem_frameGraphEq_iff.mpr ⟨hzB, h⟩))).2)
      · exact mem_frameGraphUpper_iff.mpr ⟨hzB, h⟩
  have heq_neg : frameGraphLower V 0 ψ R = frameGraphLower O 0 φ R :=
    Subset.antisymm hUneg_sub fun z hz ↦ by
      have hzB := (mem_frameGraphLower_iff.mp hz).1
      rcases lt_trichotomy (headCoord (toFrameCoords V 0 z)) (ψ (tailCoords (toFrameCoords V 0 z)))
        with h | h | h
      · exact mem_frameGraphLower_iff.mpr ⟨hzB, h⟩
      · exact False.elim ((mem_frameGraphLower_iff.mp hz).2.ne
          (mem_frameGraphEq_iff.mp (hU0_sub (mem_frameGraphEq_iff.mpr ⟨hzB, h⟩))).2)
      · exact False.elim (lt_asymm (mem_frameGraphUpper_iff.mp
          (hUpos_sub (mem_frameGraphUpper_iff.mpr ⟨hzB, h⟩))).2 (mem_frameGraphLower_iff.mp hz).2)
  exact ⟨heq_pos, Subset.antisymm hU0_sub hV0_sub_U0, heq_neg, hU.trans heq_pos⟩

/-- **Lemma 2.3 (`\label{PPP1000}`, repaired via `U⁰ ⊆ V⁰`)**: without assuming connectedness of
`U⁺` or `U⁻`, `frameGraphEq V 0 ψ R ⊆ frameGraphEq (Wᵀ * V) 0 φ R` gives `U⁺ = V⁺`, `U⁰ = V⁰`,
`U⁻ = V⁻`, and `U ∩ ball 0 R = frameGraphUpper (Wᵀ * V) 0 φ R`. -/
theorem frameGraphUpper_eq_of_graphSurface_eq_same_orientation {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {V W : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hW : W ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {R : ℝ} {ψ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (ball 0 (8 * R))) (hφ : ContDiffOn ℝ 1 φ (ball 0 R))
    (hU : U ∩ ball 0 R = frameGraphUpper V 0 ψ R)
    (hres : ∀ y' ∈ ball 0 R, rotatedGraphResidual W ψ (consCoords (φ y') y') = 0)
    (hball : ∀ y' ∈ ball 0 R, consCoords (φ y') y' ∈ ball 0 (8 * R))
    (hsurf : frameGraphEq V 0 ψ R ⊆ frameGraphEq (Wᵀ * V) 0 φ R)
    (hpos : (frameGraphUpper V 0 ψ R ∩ frameGraphUpper (Wᵀ * V) 0 φ R).Nonempty) :
    frameGraphUpper V 0 ψ R = frameGraphUpper (Wᵀ * V) 0 φ R ∧
    frameGraphEq V 0 ψ R = frameGraphEq (Wᵀ * V) 0 φ R ∧
    frameGraphLower V 0 ψ R = frameGraphLower (Wᵀ * V) 0 φ R ∧
    U ∩ ball 0 R = frameGraphUpper (Wᵀ * V) 0 φ R := by
  let O := Wᵀ * V
  have hO_orth : O ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    Submonoid.mul_mem _ (Matrix.transpose_mem_unitaryGroup_iff.mpr hW.1) hV.1
  have hR : 0 < R := by
    rcases hpos with ⟨z₀, hz₀U, _⟩
    exact (norm_nonneg z₀).trans_lt (mem_ball_zero_iff.mp (mem_frameGraphUpper_iff.mp hz₀U).1)
  have hV0_sub_U0 : frameGraphEq O 0 φ R ⊆ frameGraphEq V 0 ψ R :=
    frameGraphEq_subset_of_residual_eq_zero hV.1 hW.1 hres
  have hzero_eq : frameGraphEq V 0 ψ R = frameGraphEq O 0 φ R := Subset.antisymm hsurf hV0_sub_U0
  let dvert : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ rotatedGraphVerticalDeriv W ψ (tailCoords (toFrameCoords V 0 z))
  let diffU : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w ↦ headCoord (toFrameCoords V 0 w) - ψ (tailCoords (toFrameCoords V 0 w))
  let diffV : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w ↦ headCoord (toFrameCoords O 0 w) - φ (tailCoords (toFrameCoords O 0 w))
  let S (s : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
    {z ∈ ball 0 R | 0 < s * diffU z * diffV z ∨ (z ∈ frameGraphEq V 0 ψ R ∧ 0 < s * dvert z)}
  have hψR : ContinuousOn ψ (ball 0 R) := hψ.continuousOn.mono (ball_subset_ball (by linarith))
  have hS_open : ∀ s : ℝ, s = 1 ∨ s = -1 → IsOpen (S s) := fun s hs ↦ by
    rw [isOpen_iff_mem_nhds]; rintro z ⟨hzB, hprod | ⟨hz0, hsd_pos⟩⟩
    · have hcont : ContinuousAt (fun w ↦ s * diffU w * diffV w) z := by
        have hψ_at := ContinuousAt.comp (g := ψ) (f := fun w ↦ tailCoords (toFrameCoords V 0 w))
          (hψR.continuousAt (isOpen_ball.mem_nhds (tailCoords_toFrameCoords_mem_ball hV.1 hzB)))
          ((continuous_tailCoords n).comp (continuous_toFrameCoords V 0)).continuousAt
        have hφ_at := ContinuousAt.comp (g := φ) (f := fun w ↦ tailCoords (toFrameCoords O 0 w))
          (hφ.continuousOn.continuousAt
            (isOpen_ball.mem_nhds (tailCoords_toFrameCoords_mem_ball hO_orth hzB)))
          ((continuous_tailCoords n).comp (continuous_toFrameCoords O 0)).continuousAt
        exact (continuousAt_const.mul (((continuous_headCoord n).comp
          (continuous_toFrameCoords V 0)).continuousAt.sub hψ_at)).mul
          (((continuous_headCoord n).comp (continuous_toFrameCoords O 0)).continuousAt.sub hφ_at)
      filter_upwards [isOpen_ball.mem_nhds hzB, hcont.eventually (lt_mem_nhds hprod)] with w hwB hwp
      exact ⟨hwB, Or.inl hwp⟩
    · obtain ⟨ρ, hρ_pos, hsub_B, hloc⟩ :=
        local_sign_agreement_around_zeroLocus hn hV.1 hW.1 hψ hφ hres hR (hsurf hz0) hsd_pos
      refine Filter.mem_of_superset (Metric.ball_mem_nhds z hρ_pos) fun w hw ↦ ?_
      have hwB := hsub_B hw; obtain ⟨hdv, hpr⟩ := hloc w hw
      by_cases hU0 : diffU w = 0
      · exact ⟨hwB, Or.inr ⟨mem_frameGraphEq_iff.mpr ⟨hwB, sub_eq_zero.mp hU0⟩, hdv⟩⟩
      · have hV0 : diffV w ≠ 0 := fun h ↦ hU0 <| sub_eq_zero.mpr
          (mem_frameGraphEq_iff.mp (hV0_sub_U0 (mem_frameGraphEq_iff.mpr
            ⟨hwB, sub_eq_zero.mp h⟩))).2
        have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
        exact ⟨hwB, Or.inl (lt_of_le_of_ne hpr (mul_ne_zero (mul_ne_zero hs0 hU0) hV0).symm)⟩
  have hS_disj : Disjoint (S 1) (S (-1)) := Set.disjoint_left.mpr fun z h1 h2 ↦ by
    rcases h1.2 with hp1 | ⟨hz0, hd1⟩ <;> rcases h2.2 with hp2 | ⟨kz0, hd2⟩
    · linarith
    · have : diffU z = 0 := sub_eq_zero.mpr (mem_frameGraphEq_iff.mp kz0).2
      rw [this, mul_zero, zero_mul] at hp1; exact lt_irrefl 0 hp1
    · have : diffU z = 0 := sub_eq_zero.mpr (mem_frameGraphEq_iff.mp hz0).2
      rw [this, mul_zero, zero_mul] at hp2; exact lt_irrefl 0 hp2
    · linarith
  have hS_cov : ball 0 R ⊆ S 1 ∪ S (-1) := fun z hzB ↦ by
    by_cases hU0 : diffU z = 0
    · have hzU0 : z ∈ frameGraphEq V 0 ψ R := mem_frameGraphEq_iff.mpr ⟨hzB, sub_eq_zero.mp hU0⟩
      let yz := toFrameCoords O 0 z
      have hcoord_eq : rowMulMat (consCoords (φ (tailCoords yz)) (tailCoords yz)) Wᵀ =
          toFrameCoords V 0 z := by
        rw [← (mem_frameGraphEq_iff.mp (hsurf hzU0)).2, consCoords_headCoord_tailCoords,
          ← rowMulMat_transpose_eq_toFrameCoords, rowMulMat_mul]
        have hW_orth : W ∈ Matrix.orthogonalGroup (Fin n) ℝ := hW.1
        have hWWt : W * Wᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hW_orth
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hWWt,
          Matrix.mul_one, rowMulMat_transpose_eq_toFrameCoords]
      have hne : dvert z ≠ 0 := by
        dsimp [dvert]; rw [← hcoord_eq]
        exact verticalDeriv_ne_zero_of_mem_frameGraphEq hn hW.1 hψ hφ hres hball
          (tailCoords_toFrameCoords_mem_ball hO_orth hzB)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨hzB, Or.inr ⟨hzU0, by linarith⟩⟩
      · exact Or.inl ⟨hzB, Or.inr ⟨hzU0, by linarith⟩⟩
    · have hV0 : diffV z ≠ 0 := fun h ↦ hU0 <| sub_eq_zero.mpr
        (mem_frameGraphEq_iff.mp (hV0_sub_U0 (mem_frameGraphEq_iff.mpr
          ⟨hzB, sub_eq_zero.mp h⟩))).2
      rcases lt_or_gt_of_ne (mul_ne_zero hU0 hV0) with h | h
      · exact Or.inr ⟨hzB, Or.inl (by linarith)⟩
      · exact Or.inl ⟨hzB, Or.inl (by linarith)⟩
  have hball_sub : ball 0 R ⊆ S 1 := by
    rcases hpos with ⟨z₀, hz₀U, hz₀V⟩
    exact (convex_ball (0 : EuclideanSpace ℝ (Fin n)) R).isPreconnected.subset_left_of_subset_union
      (hS_open 1 (Or.inl rfl)) (hS_open (-1) (Or.inr rfl)) hS_disj hS_cov
      ⟨z₀, (mem_frameGraphUpper_iff.mp hz₀U).1, (mem_frameGraphUpper_iff.mp hz₀U).1, Or.inl <| by
        rw [one_mul]; exact mul_pos (sub_pos.mpr (mem_frameGraphUpper_iff.mp hz₀U).2)
          (sub_pos.mpr (mem_frameGraphUpper_iff.mp hz₀V).2)⟩
  have hprod_pos : ∀ z ∈ ball 0 R, diffU z ≠ 0 → 0 < diffU z * diffV z := fun z hzB hU0 ↦ by
    rcases (hball_sub hzB).2 with hp | ⟨hz0, _⟩
    · rwa [one_mul] at hp
    · exact False.elim (hU0 (sub_eq_zero.mpr (mem_frameGraphEq_iff.mp hz0).2))
  have heq_pos : frameGraphUpper V 0 ψ R = frameGraphUpper O 0 φ R := by
    ext z; simp only [mem_frameGraphUpper_iff]
    refine ⟨fun ⟨hzB, hgt⟩ ↦ ⟨hzB, sub_pos.mp <| pos_of_mul_pos_right
      (hprod_pos z hzB (sub_pos.mpr hgt).ne') (sub_pos.mpr hgt).le⟩, fun ⟨hzB, hgt⟩ ↦ ⟨hzB, ?_⟩⟩
    have hU0 : diffU z ≠ 0 := fun h ↦ (sub_pos.mpr hgt).ne' <| sub_eq_zero.mpr
      (mem_frameGraphEq_iff.mp (hsurf (mem_frameGraphEq_iff.mpr ⟨hzB, sub_eq_zero.mp h⟩))).2
    exact sub_pos.mp (pos_of_mul_pos_left (hprod_pos z hzB hU0) (sub_pos.mpr hgt).le)
  have heq_neg : frameGraphLower V 0 ψ R = frameGraphLower O 0 φ R := by
    ext z; simp only [mem_frameGraphLower_iff]
    refine ⟨fun ⟨hzB, hlt⟩ ↦ ⟨hzB, sub_neg.mp <| neg_of_mul_pos_right
      (hprod_pos z hzB (sub_neg.mpr hlt).ne) (sub_neg.mpr hlt).le⟩, fun ⟨hzB, hlt⟩ ↦ ⟨hzB, ?_⟩⟩
    have hU0 : diffU z ≠ 0 := fun h ↦ (sub_neg.mpr hlt).ne <| sub_eq_zero.mpr
      (mem_frameGraphEq_iff.mp (hsurf (mem_frameGraphEq_iff.mpr ⟨hzB, sub_eq_zero.mp h⟩))).2
    exact sub_neg.mp (neg_of_mul_pos_left (hprod_pos z hzB hU0) (sub_neg.mpr hlt).le)
  exact ⟨heq_pos, hzero_eq, heq_neg, hU.trans heq_pos⟩

/-- **Lemma 2.4 (`\label{PPP7000}`, preconnected version)**: opposite-orientation transition
deduced from Lemma 2.3 via `flipFirstTwoMatrix n ∈ SO(n)`. -/
theorem frameGraphUpper_eq_lower_of_isPreconnected_opposite_orientation {n : ℕ} (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {V W : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hW : W ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {R : ℝ} {ψ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (ball 0 R)) (hU : U ∩ ball 0 R = frameGraphUpper V 0 ψ R)
    (hres : ∀ y' ∈ ball 0 R, rotatedGraphResidual W ψ (consCoords (φ y') y') = 0)
    (hconn_pos : IsPreconnected (frameGraphUpper V 0 ψ R))
    (hconn_neg : IsPreconnected (frameGraphLower V 0 ψ R))
    (hpos_neg : (frameGraphUpper V 0 ψ R ∩ frameGraphLower (Wᵀ * V) 0 φ R).Nonempty)
    (hneg_pos : (frameGraphLower V 0 ψ R ∩ frameGraphUpper (Wᵀ * V) 0 φ R).Nonempty) :
    frameGraphUpper V 0 ψ R = frameGraphLower (Wᵀ * V) 0 φ R ∧
    frameGraphEq V 0 ψ R = frameGraphEq (Wᵀ * V) 0 φ R ∧
    frameGraphLower V 0 ψ R = frameGraphUpper (Wᵀ * V) 0 φ R ∧
    U ∩ ball 0 R = frameGraphLower (Wᵀ * V) 0 φ R := by
  obtain ⟨hW'_SO, hφ'_cd, hres', hup_eq, hlo_eq, heq_eq⟩ := flip_frameGraph_data hn V W hW hφ hres
  have hmain := frameGraphUpper_eq_of_isPreconnected_same_orientation (by omega) hV hW'_SO hφ'_cd
    hU hres' hconn_pos hconn_neg (by rwa [hup_eq]) (by rwa [hlo_eq])
  rwa [hup_eq, heq_eq, hlo_eq] at hmain

/-- **Lemma 2.4 (`\label{PPP7000}`, repaired via `U⁰ ⊆ V⁰`)**: opposite-sign transition under
`frameGraphEq V 0 ψ R ⊆ frameGraphEq (Wᵀ * V) 0 φ R`. -/
theorem frameGraphUpper_eq_lower_of_graphSurface_eq_opposite_orientation {n : ℕ} (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {V W : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hW : W ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {R : ℝ} {ψ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (ball 0 (8 * R))) (hφ : ContDiffOn ℝ 1 φ (ball 0 R))
    (hU : U ∩ ball 0 R = frameGraphUpper V 0 ψ R)
    (hres : ∀ y' ∈ ball 0 R, rotatedGraphResidual W ψ (consCoords (φ y') y') = 0)
    (hball : ∀ y' ∈ ball 0 R, consCoords (φ y') y' ∈ ball 0 (8 * R))
    (hsurf : frameGraphEq V 0 ψ R ⊆ frameGraphEq (Wᵀ * V) 0 φ R)
    (hpos_neg : (frameGraphUpper V 0 ψ R ∩ frameGraphLower (Wᵀ * V) 0 φ R).Nonempty) :
    frameGraphUpper V 0 ψ R = frameGraphLower (Wᵀ * V) 0 φ R ∧
    frameGraphEq V 0 ψ R = frameGraphEq (Wᵀ * V) 0 φ R ∧
    frameGraphLower V 0 ψ R = frameGraphUpper (Wᵀ * V) 0 φ R ∧
    U ∩ ball 0 R = frameGraphLower (Wᵀ * V) 0 φ R := by
  obtain ⟨hW'_SO, hφ'_cd, hres', hup_eq, hlo_eq, heq_eq⟩ := flip_frameGraph_data hn V W hW hφ hres
  have hball' : ∀ y' ∈ ball 0 R,
      consCoords (-φ (reflectTailFirst y')) y' ∈ ball 0 (8 * R) := fun y' hy' ↦ by
    rw [mem_ball_zero_iff, norm_consCoords_reflect (by omega) φ y']
    exact mem_ball_zero_iff.mp <| hball _ (by
      simpa [mem_ball_zero_iff, reflectTailFirst.norm_map] using hy')
  have hmain := frameGraphUpper_eq_of_graphSurface_eq_same_orientation (by omega) hV hW'_SO hψ
    hφ'_cd hU hres' hball' (by rwa [heq_eq]) (by rwa [hup_eq])
  rwa [hup_eq, heq_eq, hlo_eq] at hmain

end SignTransitionLemmas

/-! ### 3. Counterexamples to Unrepaired `\label{PPP1000}` and `\label{PPP7000}` -/

section CounterexamplesPPP

private def rot90Mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]

private lemma rot90Mat_mem_SO : rot90Mat ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, by simp [rot90Mat, Matrix.det_fin_two]⟩
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot90Mat, Matrix.mul_apply]

private lemma fin2_norm_sq (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl

private lemma abs_fin1_apply_lt_one {y' : EuclideanSpace ℝ (Fin 1)} (hy' : y' ∈ ball 0 (1 : ℝ)) :
    |y' 0| < 1 := by
  have h := PiLp.norm_apply_le y' (0 : Fin 1); rw [Real.norm_eq_abs] at h
  exact h.trans_lt (mem_ball_zero_iff.mp hy')

/-- Smooth counterexample demonstrating that Lemma 2.3 (`\label{PPP1000}`, `main.tex:920-966`)
requires either connectedness of `U⁺, U⁻` or `U⁰ ⊆ V⁰` (`n = 2, R = 1`, `V = I₂`,
`W = [[0, 1], [-1, 0]]`, `ψ(x') = 2 - 4 x'²`, `φ(y') = √((2 - y') / 4)`). -/
theorem not_ppp1000_without_zeroLocus_inclusion :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 2))) (V W : Matrix (Fin 2) (Fin 2) ℝ)
      (ψ φ : EuclideanSpace ℝ (Fin (2 - 1)) → ℝ),
      V ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧ W ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
      ContDiffOn ℝ 1 ψ (ball 0 (8 * (1 : ℝ))) ∧ ContDiffOn ℝ 1 φ (ball 0 (1 : ℝ)) ∧
      U ∩ ball 0 1 = frameGraphUpper V 0 ψ 1 ∧
      (∀ y' ∈ ball 0 1, rotatedGraphResidual W ψ (consCoords (n := 2) (φ y') y') = 0) ∧
      (∀ y' ∈ ball 0 1, consCoords (n := 2) (φ y') y' ∈ ball 0 (8 * (1 : ℝ))) ∧
      (frameGraphUpper V 0 ψ 1 ∩ frameGraphUpper (Wᵀ * V) 0 φ 1).Nonempty ∧
      (frameGraphLower V 0 ψ 1 ∩ frameGraphLower (Wᵀ * V) 0 φ 1).Nonempty ∧
      frameGraphUpper V 0 ψ 1 ≠ frameGraphUpper (Wᵀ * V) 0 φ 1 := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1; let W : Matrix (Fin 2) (Fin 2) ℝ := rot90Mat
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x' ↦ 2 - 4 * (x' 0) ^ 2
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y' ↦ Real.sqrt ((2 - y' 0) / 4)
  have hproj_cd : ContDiff ℝ 1 (fun x' : EuclideanSpace ℝ (Fin 1) ↦ x' 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have hψ_cd : ContDiffOn ℝ 1 ψ (ball 0 (8 * (1 : ℝ))) :=
    (contDiff_const.sub (contDiff_const.mul (hproj_cd.pow 2))).contDiffOn
  have hφ_cd : ContDiffOn ℝ 1 φ (ball 0 (1 : ℝ)) :=
    ((contDiff_const.sub hproj_cd).div_const 4).contDiffOn.sqrt fun y' hy' ↦ by
      linarith [(abs_lt.mp (abs_fin1_apply_lt_one hy')).2]
  have hres : ∀ y' ∈ ball 0 (1 : ℝ),
      rotatedGraphResidual W ψ (consCoords (n := 2) (φ y') y') = 0 := fun y' hy' ↦ by
    have hnn : 0 ≤ (2 - y' 0) / 4 := by linarith [(abs_lt.mp (abs_fin1_apply_lt_one hy')).2]
    have hh : headCoord (rowMulMat (consCoords (n := 2) (φ y') y') Wᵀ) = y' 0 := by
      rw [headCoord_apply_of_pos (by norm_num), rowMulMat_apply, Fin.sum_univ_two]
      simp [W, rot90Mat, consCoords_apply]
    have ht : tailCoords (rowMulMat (consCoords (n := 2) (φ y') y') Wᵀ) 0 = -φ y' := by
      rw [tailCoords_apply, rowMulMat_apply, Fin.sum_univ_two]
      simp [W, rot90Mat, consCoords_apply]
    rw [rotatedGraphResidual_def, hh]; dsimp [ψ]; rw [ht, neg_sq]; dsimp [φ]
    rw [Real.sq_sqrt hnn]; ring
  have hball : ∀ y' ∈ ball 0 (1 : ℝ), consCoords (n := 2) (φ y') y' ∈ ball 0 (8 * (1 : ℝ)) := by
    intro y' hy'; have habs := abs_fin1_apply_lt_one hy'
    have hnn : 0 ≤ (2 - y' 0) / 4 := by linarith [(abs_lt.mp habs).2]
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
      norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq, headCoord_consCoords (by norm_num),
      tailCoords_consCoords]; dsimp [φ]; rw [Real.sq_sqrt hnn]
    have hy_sq : ‖y'‖ ^ 2 < 1 := by nlinarith [norm_nonneg y', mem_ball_zero_iff.mp hy']
    linarith [(abs_lt.mp habs).1]
  have hO_coords : ∀ a b : ℝ,
      let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
      headCoord (toFrameCoords V 0 z) = a ∧ tailCoords (toFrameCoords V 0 z) 0 = b ∧
      headCoord (toFrameCoords (Wᵀ * V) 0 z) = -b ∧
      tailCoords (toFrameCoords (Wᵀ * V) 0 z) 0 = a := fun a b ↦ by
    refine ⟨by rw [toFrameCoords_one_zero, headCoord_apply_of_pos (by norm_num)]; rfl,
      by rw [toFrameCoords_one_zero, tailCoords_apply]; rfl, ?_, ?_⟩
    · rw [Matrix.mul_one, ← rowMulMat_transpose_eq_toFrameCoords, Matrix.transpose_transpose,
        headCoord_apply_of_pos (by norm_num), rowMulMat_apply, Fin.sum_univ_two]; simp [W, rot90Mat]
    · rw [Matrix.mul_one, ← rowMulMat_transpose_eq_toFrameCoords, Matrix.transpose_transpose,
        tailCoords_apply, rowMulMat_apply, Fin.sum_univ_two]; simp [W, rot90Mat]
  have hmemB : ∀ b : ℝ, b ^ 2 < 1 →
      (WithLp.toLp 2 ![0, b] : EuclideanSpace ℝ (Fin 2)) ∈ ball 0 (1 : ℝ) := fun b hb ↦ by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), fin2_norm_sq]; linarith
  refine ⟨frameGraphUpper V 0 ψ 1, V, W, ψ, φ, one_mem _, rot90Mat_mem_SO, hψ_cd, hφ_cd,
    inter_eq_left.mpr fun _ hz ↦ (mem_frameGraphUpper_iff.mp hz).1, hres, hball, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hO_coords 0 (-(4 : ℝ) / 5)
    refine ⟨WithLp.toLp 2 ![0, -(4 : ℝ) / 5], mem_frameGraphUpper_iff.mpr
      ⟨hmemB _ (by norm_num), by rw [h1]; dsimp [ψ]; rw [h2]; norm_num⟩,
      mem_frameGraphUpper_iff.mpr ⟨hmemB _ (by norm_num), by
        rw [h3]; dsimp [φ]; rw [h4, Real.sqrt_lt' (by norm_num)]; norm_num⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hO_coords 0 0
    refine ⟨WithLp.toLp 2 ![0, 0], mem_frameGraphLower_iff.mpr
      ⟨hmemB _ (by norm_num), by rw [h1]; dsimp [ψ]; rw [h2]; norm_num⟩,
      mem_frameGraphLower_iff.mpr ⟨hmemB _ (by norm_num), by
        rw [h3, neg_zero]; dsimp [φ]; rw [h4]; exact Real.sqrt_pos.mpr (by norm_num)⟩⟩
  · intro heq; obtain ⟨h1, h2, h3, _⟩ := hO_coords 0 ((4 : ℝ) / 5)
    have hU : (WithLp.toLp 2 ![0, (4 : ℝ) / 5] : EuclideanSpace ℝ (Fin 2)) ∈
        frameGraphUpper V 0 ψ 1 := mem_frameGraphUpper_iff.mpr
      ⟨hmemB _ (by norm_num), by rw [h1]; dsimp [ψ]; rw [h2]; norm_num⟩
    have hgt := (mem_frameGraphUpper_iff.mp (heq ▸ hU)).2; rw [h3] at hgt
    linarith [Real.sqrt_nonneg
      ((2 - (tailCoords (toFrameCoords (Wᵀ * V) 0 (WithLp.toLp 2 ![0, (4 : ℝ) / 5]))) 0) / 4)]

/-- Smooth counterexample demonstrating that Lemma 2.4 (`\label{PPP7000}`, `main.tex:1118-1164`)
likewise requires either connectedness of `U⁺, U⁻` or `U⁰ ⊆ V⁰`. -/
theorem not_ppp7000_without_zeroLocus_inclusion :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 2))) (V W : Matrix (Fin 2) (Fin 2) ℝ)
      (ψ φ : EuclideanSpace ℝ (Fin (2 - 1)) → ℝ),
      V ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧ W ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
      ContDiffOn ℝ 1 ψ (ball 0 (8 * (1 : ℝ))) ∧ ContDiffOn ℝ 1 φ (ball 0 (1 : ℝ)) ∧
      U ∩ ball 0 1 = frameGraphUpper V 0 ψ 1 ∧
      (∀ y' ∈ ball 0 1, rotatedGraphResidual W ψ (consCoords (n := 2) (φ y') y') = 0) ∧
      (∀ y' ∈ ball 0 1, consCoords (n := 2) (φ y') y' ∈ ball 0 (8 * (1 : ℝ))) ∧
      (frameGraphUpper V 0 ψ 1 ∩ frameGraphLower (Wᵀ * V) 0 φ 1).Nonempty ∧
      (frameGraphLower V 0 ψ 1 ∩ frameGraphUpper (Wᵀ * V) 0 φ 1).Nonempty ∧
      frameGraphUpper V 0 ψ 1 ≠ frameGraphLower (Wᵀ * V) 0 φ 1 := by
  obtain ⟨U, V, W, ψ, φ, hV, hW, hψ, hφ, hU, hres, hball, hpos, hneg, hne⟩ :=
    not_ppp1000_without_zeroLocus_inclusion
  obtain ⟨hW'_SO, hφ'_cd, hres', hup_eq, hlo_eq, _⟩ :=
    flip_frameGraph_data (le_refl 2) V W hW hφ hres
  refine ⟨U, V, W * flipFirstTwoMatrix 2, ψ, fun y' ↦ -φ (reflectTailFirst y'), hV, hW'_SO, hψ,
    hφ'_cd, hU, hres', fun y' hy' ↦ ?_, by rwa [hlo_eq], by rwa [hup_eq], by rwa [hlo_eq]⟩
  rw [mem_ball_zero_iff, norm_consCoords_reflect (by norm_num) φ y']
  exact mem_ball_zero_iff.mp <| hball _ (by
    simpa [mem_ball_zero_iff, reflectTailFirst.norm_map] using hy')

end CounterexamplesPPP

/-! ### 4. Tangent-Frame Epigraph Flattening (`\label{CCC1000}`, Remark `\label{CCC2000}`) -/

section TangentFrameEpigraph

private lemma exists_small_shift_above_flat_graph {n : ℕ} (hn : 0 < n)
    {V : Matrix (Fin n) (Fin n) ℝ} {f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ 1 f (ball 0 R)) (hf0_grad : tangentialGrad f 0 = 0)
    {z_bar : EuclideanSpace ℝ (Fin n)} (hz_bar_norm : ‖z_bar‖ < R)
    (hz_bar_V : toFrameCoords V 0 z_bar = consCoords (f 0) 0)
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hc_pos : 0 < s * headCoord (rowMulMat (firstBasisVec n) Vᵀ)) :
    ∃ ε > 0, z_bar + (s * ε) • firstBasisVec n ∈ frameGraphUpper V 0 f R := by
  let v_tail := tailCoords (rowMulMat (firstBasisVec n) Vᵀ)
  let c₁ := headCoord (rowMulMat (firstBasisVec n) Vᵀ)
  have hf_at0 : DifferentiableAt ℝ f 0 :=
    (hf.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))).differentiableAt one_ne_zero
  have hline_hd : HasDerivAt (fun ε : ℝ ↦ (s * ε) • v_tail) (s • v_tail) 0 := by
    simpa [mul_comm] using ((hasDerivAt_id (0 : ℝ)).const_mul s).smul_const v_tail
  have hcomp_hd : HasDerivAt (fun ε : ℝ ↦ f ((s * ε) • v_tail)) 0 0 := by
    refine ((by simpa using hf_at0.hasFDerivAt :
      HasFDerivAt f (fderiv ℝ f 0) ((s * (0 : ℝ)) • v_tail)).comp_hasDerivAt 0 hline_hd)
      |>.congr_deriv ?_
    rw [← inner_tangentialGrad, hf0_grad, inner_zero_left]
  have hev_lt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε⁻¹ * (f ((s * ε) • v_tail) - f 0) < s * c₁ := by
    simpa [smul_eq_mul, zero_add] using hcomp_hd.tendsto_slope_zero_right.eventually
      (gt_mem_nhds hc_pos)
  have hev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε := self_mem_nhdsWithin
  have hev_ball : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < R - ‖z_bar‖ :=
    nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.mpr hz_bar_norm))
  obtain ⟨ε, hε_pos, hε_lt_ball, hε_slope⟩ := (hev_pos.and (hev_ball.and hev_lt)).exists
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hzε_B : z_bar + (s * ε) • firstBasisVec n ∈ ball 0 R := by
    rw [mem_ball_zero_iff]
    calc ‖z_bar + (s * ε) • firstBasisVec n‖ ≤ ‖z_bar‖ + ‖(s * ε) • firstBasisVec n‖ :=
          norm_add_le _ _
      _ = ‖z_bar‖ + ε := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, hs_abs, one_mul, abs_of_pos hε_pos,
            firstBasisVec_of_pos hn]; simp
      _ < R := by linarith
  refine ⟨ε, hε_pos, mem_frameGraphUpper_iff.mpr ⟨hzε_B, ?_⟩⟩
  have hcoord : toFrameCoords V 0 (z_bar + (s * ε) • firstBasisVec n) =
      consCoords (f 0) 0 + (s * ε) • rowMulMat (firstBasisVec n) Vᵀ := by
    rw [← rowMulMat_transpose_eq_toFrameCoords, rowMulMat_add, rowMulMat_smul,
      rowMulMat_transpose_eq_toFrameCoords, hz_bar_V]
  rw [hcoord, headCoord_add, headCoord_smul, headCoord_consCoords hn,
    tailCoords_add, tailCoords_smul, tailCoords_consCoords, zero_add]
  have hmul : f ((s * ε) • v_tail) - f 0 < ε * (s * c₁) := by
    have h1 := mul_lt_mul_of_pos_left hε_slope hε_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hε_pos.ne', one_mul] at h1
  linarith

private lemma norm_rowMulMat_consCoords_zero_lt {n : ℕ} (hn : 0 < n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) {a R : ℝ}
    (ha : |a| < R) : ‖rowMulMat (consCoords (n := n) a 0) V‖ < R := by
  have hR : 0 < R := (abs_nonneg a).trans_lt ha
  rw [norm_rowMulMat_of_mem_orthogonalGroup hV, ← sq_lt_sq₀ (norm_nonneg _) hR.le,
    norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq, headCoord_consCoords hn,
    tailCoords_consCoords, norm_zero, zero_pow two_ne_zero, add_zero, ← sq_abs]
  exact sq_lt_sq₀ (abs_nonneg _) hR.le |>.mpr ha

/-- **Lemma 2.5 (`\label{CCC1000}`)**: upgrades `exists_tangentFrame_graph_of_small_holder` to the
epigraph identity `U ∩ ball 0 R = frameGraphUpper V 0 φ R` with `|φ 0| < R`, `Dφ(0') = 0'`,
`‖Dφ‖_{L^∞(B'_R)} ≤ 2 √n`, and `[Dφ]_{C^γ(B'_R)} ≤ 18 n [Dψ]_{C^γ(B'_{8R})} / ‖(-1, Dψ)‖_{L^∞}`. -/
theorem exists_tangentFrame_epigraph_of_small_holder {n : ℕ} (hn : 2 ≤ n) {γ R : ℝ}
    (hγ : γ ∈ Ioc 0 1) {U : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ : IsC1GammaOn γ ψ (ball 0 (8 * R)))
    (hS_ne : (graphSurfaceInBall ψ (8 * R) ∩ ball 0 R).Nonempty)
    (hsmall : (n : ℝ) * gradHolderSeminormOn γ ψ (ball 0 (8 * R)) * (16 * R) ^ γ ≤ 1 / 4)
    (hU : U ∩ ball 0 R = frameGraphUpper 1 0 ψ R) :
    ∃ V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∃ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      IsC1GammaOn γ φ (ball 0 R) ∧ U ∩ ball 0 R = frameGraphUpper V 0 φ R ∧
      (∀ z ∈ graphSurfaceInBall ψ (8 * R) ∩ ball 0 R,
        headCoord (toFrameCoords V 0 z) = φ (tailCoords (toFrameCoords V 0 z))) ∧
      |φ 0| < R ∧ tangentialGrad φ 0 = 0 ∧ gradSupNormOn φ (ball 0 R) ≤ 2 * Real.sqrt n ∧
      gradHolderSeminormOn γ φ (ball 0 R) ≤
        18 * (n : ℝ) * gradHolderSeminormOn γ ψ (ball 0 (8 * R)) /
          normalGraphFactorNormOn ψ (ball 0 (8 * R)) ∧ (ψ 0 = 0 → φ 0 = 0) ∧
      (∀ z ∈ graphSurfaceInBall ψ (8 * R) ∩ ball 0 R, |φ 0| ≤ ‖z‖) := by
  have hn0 : 0 < n := by omega
  rcases hS_ne with ⟨z_init, hz_init_S, hz_init_B⟩
  have hR : 0 < R := (norm_nonneg z_init).trans_lt (mem_ball_zero_iff.mp hz_init_B)
  obtain ⟨O, hO_SO, φ, hφ, hφ_res, hφ_pt, hO_e1_pos, hφ_ball, hφ0_lt, hφ0_grad, hφ_sup,
      hφ_hld, hφ0_zero, hφ0_le⟩ :=
    exists_tangentFrame_graph_of_small_holder hn hγ hψ ⟨z_init, hz_init_S, hz_init_B⟩ hsmall
  let V : Matrix (Fin n) (Fin n) ℝ := Oᵀ
  have hV_SO : V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨Matrix.transpose_mem_unitaryGroup_iff.mpr hO_SO.1,
        by rw [Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.mp hO_SO).2]⟩
  have htoV : ∀ z, toFrameCoords V 0 z = rowMulMat z O := fun z ↦ by
    rw [← rowMulMat_transpose_eq_toFrameCoords]; simp [V]
  have hV_e1_pos : 0 < headCoord (rowMulMat (firstBasisVec n) Vᵀ) := by
    rw [Matrix.transpose_transpose, rowMulMat_firstBasisVec hn0, headCoord_apply_of_pos hn0]
    have hinner : ⟪frameFirstVec O, firstBasisVec n⟫_ℝ = frameFirstVec O ⟨0, hn0⟩ := by
      rw [PiLp.inner_apply, firstBasisVec_of_pos hn0]; simp [PiLp.single_apply]
    rwa [← hinner]
  have hsurf : frameGraphEq 1 0 ψ R ⊆ frameGraphEq (Oᵀ * 1) 0 φ R := fun z hz ↦ by
    rcases mem_frameGraphEq_iff.mp hz with ⟨hzB, hhead_eq⟩
    rw [toFrameCoords_one_zero] at hhead_eq
    have hzS : z ∈ graphSurfaceInBall ψ (8 * R) ∩ ball 0 R := by
      rw [graphSurfaceInBall_def, graphSurface_def]
      exact ⟨⟨⟨mem_ball_zero_iff.mpr <| (norm_tailCoords_le z).trans_lt
        ((mem_ball_zero_iff.mp hzB).trans (by linarith)), hhead_eq⟩,
        ball_subset_ball (by linarith) hzB⟩, hzB⟩
    exact mem_frameGraphEq_iff.mpr ⟨hzB, by rw [Matrix.mul_one, htoV]; exact hφ_pt z hzS⟩
  let z_bar := rowMulMat (consCoords (φ 0) 0) V
  have hz_bar_norm : ‖z_bar‖ < R := norm_rowMulMat_consCoords_zero_lt hn0 hV_SO.1 hφ0_lt
  have hz_bar_eq : headCoord z_bar = ψ (tailCoords z_bar) := by
    have hr := hφ_res 0 (mem_ball_self hR); rw [rotatedGraphResidual_def] at hr
    exact sub_eq_zero.mp hr
  have hz_bar_O : toFrameCoords V 0 z_bar = consCoords (φ 0) 0 := by
    rw [htoV]; exact rowMulMat_cancel_transpose_of_mem_orthogonalGroup hO_SO.1 _
  obtain ⟨ε, hε_pos, hzε_V⟩ := exists_small_shift_above_flat_graph hn0 hR
    ((isC1GammaOn_def _ _ _).mp hφ).1 hφ0_grad hz_bar_norm hz_bar_O (s := 1) (Or.inl rfl)
    (by simpa using hV_e1_pos)
  have hpos_ne : (frameGraphUpper 1 0 ψ R ∩ frameGraphUpper (Oᵀ * 1) 0 φ R).Nonempty := by
    refine ⟨z_bar + (1 * ε) • firstBasisVec n, mem_frameGraphUpper_iff.mpr
      ⟨(mem_frameGraphUpper_iff.mp hzε_V).1, ?_⟩, by simpa [V, Matrix.mul_one] using hzε_V⟩
    rw [toFrameCoords_one_zero, headCoord_add, headCoord_smul, headCoord_firstBasisVec hn0,
      tailCoords_add, tailCoords_smul, tailCoords_firstBasisVec hn0, smul_zero, add_zero, hz_bar_eq]
    linarith
  have htrans := frameGraphUpper_eq_of_graphSurface_eq_same_orientation hn0 (one_mem _) hO_SO
    ((isC1GammaOn_def _ _ _).mp hψ).1 ((isC1GammaOn_def _ _ _).mp hφ).1 hU hφ_res hφ_ball hsurf
    hpos_ne
  exact ⟨V, hV_SO, φ, hφ, by simpa [V, Matrix.mul_one] using htrans.2.2.2,
    fun z hz ↦ by rw [htoV]; exact hφ_pt z hz, hφ0_lt, hφ0_grad, hφ_sup, hφ_hld, hφ0_zero, hφ0_le⟩

/-- **Remark 2.6 (`\label{CCC2000}`)**: arbitrary-frame `W₀ ∈ SO(n)` version of Lemma 2.5. -/
theorem exists_tangentFrame_epigraph_of_small_holder_in_frame {n : ℕ} (hn : 2 ≤ n) {γ R : ℝ}
    (hγ : γ ∈ Ioc 0 1) {U : Set (EuclideanSpace ℝ (Fin n))} {W₀ : Matrix (Fin n) (Fin n) ℝ}
    (hW₀ : W₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ : IsC1GammaOn γ ψ (ball 0 (8 * R)))
    (hS_ne : (graphSurfaceInBall ψ (8 * R) ∩ ball 0 R).Nonempty)
    (hsmall : (n : ℝ) * gradHolderSeminormOn γ ψ (ball 0 (8 * R)) * (16 * R) ^ γ ≤ 1 / 4)
    (hU : U ∩ ball 0 R = frameGraphUpper W₀ 0 ψ R) :
    ∃ V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∃ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      IsC1GammaOn γ φ (ball 0 R) ∧ U ∩ ball 0 R = frameGraphUpper V 0 φ R ∧
      |φ 0| < R ∧ tangentialGrad φ 0 = 0 ∧ gradSupNormOn φ (ball 0 R) ≤ 2 * Real.sqrt n ∧
      gradHolderSeminormOn γ φ (ball 0 R) ≤
        18 * (n : ℝ) * gradHolderSeminormOn γ ψ (ball 0 (8 * R)) /
          normalGraphFactorNormOn ψ (ball 0 (8 * R)) ∧ (ψ 0 = 0 → φ 0 = 0) ∧
      (∀ z ∈ graphSurfaceInBall ψ (8 * R) ∩ ball 0 R, |φ 0| ≤ ‖z‖) := by
  have hW₀O : W₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := hW₀.1
  have hW₀Wt : W₀ * W₀ᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hW₀O
  have hU' : ((fun z ↦ rowMulMat z W₀ᵀ) '' U) ∩ ball 0 R = frameGraphUpper 1 0 ψ R := by
    rw [← hW₀Wt]; exact (image_rowMulMat_inter_ball_eq_frameGraphUpper hW₀O).mpr hU
  obtain ⟨V₀, hV₀_SO, φ, hφ, hU'_eq, _, hφ0_lt, hφ0_grad, hφ_sup, hφ_hld, hφ0_zero, hφ0_le⟩ :=
    exists_tangentFrame_epigraph_of_small_holder hn hγ hψ hS_ne hsmall hU'
  have hmul : (V₀ * W₀) * W₀ᵀ = V₀ := by rw [Matrix.mul_assoc, hW₀Wt, Matrix.mul_one]
  exact ⟨V₀ * W₀, Submonoid.mul_mem _ hV₀_SO hW₀, φ, hφ,
    (image_rowMulMat_inter_ball_eq_frameGraphUpper hW₀O).mp (by rwa [hmul]),
    hφ0_lt, hφ0_grad, hφ_sup, hφ_hld, hφ0_zero, hφ0_le⟩

end TangentFrameEpigraph

/-! ### 5. Opposite-Normal Graph and Subgraphs (`\label{DDD1000}`, `\label{EEE1000}`) -/

section OppositeNormalTransition

private lemma norm_inv_smul_sub_le' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a c : E} {b d m K : ℝ} (hm : 0 < m) (hb : m ≤ |b|) (hd : m ≤ |d|) (hK : ‖b⁻¹ • a‖ ≤ K) :
    ‖b⁻¹ • a - d⁻¹ • c‖ ≤ (K * |d - b| + ‖a - c‖) / m := by
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb; linarith
  have hd0 : d ≠ 0 := fun h ↦ by simp [h] at hd; linarith
  have hid : b⁻¹ • a - d⁻¹ • c = ((d - b) / d) • (b⁻¹ • a) + d⁻¹ • (a - c) := by
    have hsc : (d - b) / d * b⁻¹ = b⁻¹ - d⁻¹ := by field_simp [hb0, hd0]
    rw [smul_smul, hsc, sub_smul, smul_sub]; abel
  have hd_inv : |d|⁻¹ ≤ m⁻¹ := inv_anti₀ hm hd
  rw [hid]
  calc ‖((d - b) / d) • (b⁻¹ • a) + d⁻¹ • (a - c)‖
        ≤ ‖((d - b) / d) • (b⁻¹ • a)‖ + ‖d⁻¹ • (a - c)‖ := norm_add_le _ _
    _ = |d - b| * |d|⁻¹ * ‖b⁻¹ • a‖ + |d|⁻¹ * ‖a - c‖ := by
        rw [norm_smul ((d - b) / d), norm_smul d⁻¹, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_div, abs_inv, div_eq_mul_inv]
    _ ≤ |d - b| * m⁻¹ * K + m⁻¹ * ‖a - c‖ := add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hd_inv (abs_nonneg _)) hK (norm_nonneg _)
          (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hm.le)))
        (mul_le_mul_of_nonneg_right hd_inv (norm_nonneg _))
    _ = (K * |d - b| + ‖a - c‖) / m := by ring

/-- **Lemma 2.7 (`\label{DDD1000}`)**: when `V ∈ SO(n)` satisfies `‖frameFirstVec V + e₁‖ ≤ τ`
(`τ ∈ (0, 1 / (8 n)]`), `|ψ 0| < R`, and `‖Dψ‖_{L^∞(B'_{8R})} ≤ τ`, constructs `φ ∈ C¹(B'_R)` with
`rotatedGraphResidual V ψ (consCoords (φ x') x') = 0`, `‖Dφ‖_{L^∞(B'_R)} ≤ 8 τ √n`, and (when
`ψ ∈ C^{1,γ}`) `[Dφ]_{C^γ(B'_R)} ≤ 16 [Dψ]_{C^γ(B'_{8R})}`. -/
theorem exists_graph_in_standardFrame_of_close_normal {n : ℕ} (hn : 2 ≤ n) {τ R : ℝ}
    (hτ : τ ∈ Ioc 0 (1 / (8 * (n : ℝ)))) (hR : 0 < R)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ : IsC1BoundedOn ψ (ball 0 (8 * R)))
    (hV_close : ‖frameFirstVec V + firstBasisVec n‖ ≤ τ)
    (hψ0 : |ψ 0| < R) (hψ_grad : gradSupNormOn ψ (ball 0 (8 * R)) ≤ τ) :
    ∃ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      IsC1BoundedOn φ (ball 0 R) ∧
      (∀ x' ∈ ball 0 R, rotatedGraphResidual V ψ (consCoords (φ x') x') = 0) ∧
      gradSupNormOn φ (ball 0 R) ≤ 8 * τ * Real.sqrt n ∧
      (∀ z ∈ graphSurfaceInBall ψ (8 * R) ∩ ball 0 R,
        headCoord (rowMulMat z V) = φ (tailCoords (rowMulMat z V))) ∧
      (∀ x' ∈ ball 0 R, consCoords (φ x') x' ∈ ball 0 (8 * R)) ∧
      (∀ γ ∈ Ioc (0 : ℝ) 1, IsC1GammaOn γ ψ (ball 0 (8 * R)) →
        IsC1GammaOn γ φ (ball 0 R) ∧
        gradHolderSeminormOn γ φ (ball 0 R) ≤ 16 * gradHolderSeminormOn γ ψ (ball 0 (8 * R))) := by
  have hn0 : 0 < n := by omega
  have hVO : V ∈ Matrix.orthogonalGroup (Fin n) ℝ := hV.1
  have hVtO : Vᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := Matrix.transpose_mem_unitaryGroup_iff.mpr hVO
  rcases (isC1BoundedOn_def _ _).mp hψ with ⟨hψ_cd, hψ_b1⟩
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hτ_pos : 0 < τ := hτ.1
  have hτ_le_16 : τ ≤ 1 / 16 := hτ.2.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have h8τ_sqrtn_le_1 : 8 * τ * Real.sqrt n ≤ 1 := by
    have hsq_le : Real.sqrt n ≤ (n : ℝ) :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
    have h1 : 8 * τ * (n : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hτ.2 (by positivity : (0 : ℝ) ≤ 8 * (n : ℝ))
      have hcancel : 1 / (8 * (n : ℝ)) * (8 * (n : ℝ)) = 1 := by field_simp
      linarith
    nlinarith [hτ_pos]
  have hV00_le : V ⟨0, hn0⟩ ⟨0, hn0⟩ ≤ -1 + τ := by
    have hle := (PiLp.norm_apply_le (frameFirstVec V + firstBasisVec n) ⟨0, hn0⟩).trans hV_close
    rw [PiLp.add_apply, frameFirstVec_of_pos hn0, frameVec_apply, firstBasisVec_of_pos hn0,
      PiLp.single_eq_same, Real.norm_eq_abs] at hle
    linarith [(abs_le.mp hle).2]
  have hV1k_le : ∀ k : Fin (n - 1), |V ⟨0, hn0⟩ ⟨k.1 + 1, by omega⟩| ≤ τ := fun k ↦ by
    have hle :=
      (PiLp.norm_apply_le (frameFirstVec V + firstBasisVec n) ⟨k.1 + 1, by omega⟩).trans hV_close
    have hne : (⟨k.1 + 1, by omega⟩ : Fin n) ≠ ⟨0, hn0⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    rwa [PiLp.add_apply, frameFirstVec_of_pos hn0, frameVec_apply, firstBasisVec_of_pos hn0,
      PiLp.single_apply, ite_eq_right hne, add_zero, Real.norm_eq_abs] at hle
  have hcol1_norm : ‖tailCoords (frameFirstVec Vᵀ)‖ ≤ 1 := by
    have h := norm_tailCoords_le (frameFirstVec Vᵀ)
    rwa [norm_frameFirstVec_of_mem_orthogonalGroup hVtO hn0] at h
  have hcol_tail_norm : ∀ k : Fin (n - 1), ‖tailCoords (frameVec Vᵀ ⟨k.1 + 1, by omega⟩)‖ ≤ 1 :=
    fun k ↦ by
      have h := norm_tailCoords_le (frameVec Vᵀ ⟨k.1 + 1, by omega⟩)
      rwa [norm_frameVec_of_mem_orthogonalGroup hVtO] at h
  have hψ_grad_le : ∀ x' ∈ ball 0 (8 * R), ‖tangentialGrad ψ x'‖ ≤ τ := fun x' hx' ↦
    (norm_tangentialGrad_le_gradSupNormOn hψ_b1 hx').trans hψ_grad
  have hvert_le : ∀ x' ∈ ball 0 (8 * R),
      rotatedGraphVerticalDeriv V ψ x' ≤ -1 / 2 := fun x' hx' ↦ by
    rw [rotatedGraphVerticalDeriv_def]
    have hhead : headCoord (frameFirstVec Vᵀ) = V ⟨0, hn0⟩ ⟨0, hn0⟩ := by
      rw [headCoord_apply_of_pos hn0, frameFirstVec_of_pos hn0, frameVec_apply,
        Matrix.transpose_apply]
    have hinner : |⟪tailCoords (frameFirstVec Vᵀ), tangentialGrad ψ x'⟫_ℝ| ≤ τ :=
      (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul hcol1_norm (hψ_grad_le x' hx') (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [hhead]; linarith [hV00_le, (abs_le.mp hinner).1, hτ_le_16]
  have hvert_ne : ∀ x' ∈ ball 0 (8 * R), rotatedGraphVerticalDeriv V ψ x' ≠ 0 := fun x' hx' ↦
    (by linarith [hvert_le x' hx'] : rotatedGraphVerticalDeriv V ψ x' < 0).ne
  let numVec : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) :=
    fun x' ↦ WithLp.toLp 2 fun k : Fin (n - 1) ↦
      -(V ⟨0, hn0⟩ ⟨k.1 + 1, by omega⟩ -
        ∑ i : Fin (n - 1), V ⟨i.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ * tangentialGrad ψ x' i)
  have hsum_inner : ∀ (k : Fin (n - 1)) (x' : EuclideanSpace ℝ (Fin (n - 1))),
      ∑ i : Fin (n - 1), V ⟨i.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ * tangentialGrad ψ x' i =
        ⟪tailCoords (frameVec Vᵀ ⟨k.1 + 1, by omega⟩), tangentialGrad ψ x'⟫_ℝ := fun k x' ↦ by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tailCoords_apply, frameVec_apply, Matrix.transpose_apply]
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  have hnum_norm_le : ∀ x' ∈ ball 0 (8 * R), ‖numVec x'‖ ≤ 2 * τ * Real.sqrt n := fun x' hx' ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
      mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hcoord : ∀ k : Fin (n - 1), |numVec x' k| ≤ 2 * τ := fun k ↦ by
      change |-(V ⟨0, hn0⟩ ⟨k.1 + 1, by omega⟩ -
        ∑ i : Fin (n - 1), V ⟨i.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ * tangentialGrad ψ x' i)| ≤ _
      rw [abs_neg, hsum_inner]
      have hcs : |⟪tailCoords (frameVec Vᵀ ⟨k.1 + 1, by omega⟩), tangentialGrad ψ x'⟫_ℝ| ≤ τ :=
        (abs_real_inner_le_norm _ _).trans <|
          (mul_le_mul (hcol_tail_norm k) (hψ_grad_le x' hx') (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _)
      exact (abs_sub _ _).trans (by linarith [hV1k_le k, hcs])
    calc ∑ k : Fin (n - 1), (numVec x' k) ^ 2
          ≤ ∑ _k : Fin (n - 1), (2 * τ) ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            rw [← sq_abs (numVec x' k)]
            exact sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr (hcoord k)
      _ = ((n - 1 : ℕ) : ℝ) * (2 * τ) ^ 2 := by simp
      _ ≤ (n : ℝ) * (2 * τ) ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (sq_nonneg _)
      _ = 2 ^ 2 * τ ^ 2 * (n : ℝ) := by ring
  have hS_ne : (graphSurfaceInBall ψ (8 * R) ∩ ball 0 R).Nonempty := by
    have hnorm : ‖consCoords (n := n) (ψ 0) 0‖ < R := by
      simpa [rowMulMat_one] using norm_rowMulMat_consCoords_zero_lt hn0 (one_mem _) hψ0
    refine ⟨consCoords (ψ 0) 0, ?_, mem_ball_zero_iff.mpr hnorm⟩
    rw [graphSurfaceInBall_def, graphSurface_def]
    exact ⟨⟨by simp [hR], by simp [headCoord_consCoords hn0]⟩,
      mem_ball_zero_iff.mpr (hnorm.trans (by linarith))⟩
  have hlocal_charts : ∀ z ∈ graphSurfaceInBall ψ (8 * R),
      ∃ U_z : Set (EuclideanSpace ℝ (Fin (n - 1))), ∃ φ_z : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
        IsOpen U_z ∧ tailCoords (rowMulMat z V) ∈ U_z ∧
        headCoord (rowMulMat z V) = φ_z (tailCoords (rowMulMat z V)) ∧
        IsC1BoundedOn φ_z U_z ∧ gradSupNormOn φ_z U_z ≤ 8 * τ * Real.sqrt n ∧
        (∀ y' ∈ U_z, rotatedGraphResidual V ψ (consCoords (φ_z y') y') = 0) ∧
        (∀ y' ∈ U_z, consCoords (φ_z y') y' ∈ ball 0 (8 * R)) := fun z hz ↦ by
    obtain ⟨ρ_z, hρ_z, φ_z, hφz_cd, hφz_pt, hφz_res, hφz_ball⟩ :=
      local_implicit_rotatedGraph hn0 hVO hψ_cd hz hvert_ne
    let U_z := ball (tailCoords (rowMulMat z V)) ρ_z
    have hgrad_le : ∀ w' ∈ U_z, ‖tangentialGrad φ_z w'‖ ≤ 8 * τ * Real.sqrt n := fun w' hw' ↦ by
      let x' := tailCoords (rowMulMat (consCoords (φ_z w') w') Vᵀ)
      have hx'_mem := tailCoords_rowMulMat_mem_ball hVO (hφz_ball w' hw')
      have hgrad_eq : tangentialGrad φ_z w' =
          (rotatedGraphVerticalDeriv V ψ x')⁻¹ • numVec x' := by
        ext k
        rw [tangentialGrad_of_rotatedGraphResidual_eq_zero hn0 hψ_cd isOpen_ball
          (hφz_cd.differentiableOn one_ne_zero) hφz_res hw' hx'_mem (hvert_ne x' hx'_mem) k]
        simp [numVec, x', div_eq_inv_mul]
      have habs_d : 1 / 2 ≤ |rotatedGraphVerticalDeriv V ψ x'| := by
        rw [abs_of_neg (by linarith [hvert_le x' hx'_mem])]; linarith [hvert_le x' hx'_mem]
      rw [hgrad_eq, norm_smul, Real.norm_eq_abs, abs_inv]
      exact (mul_le_mul (inv_anti₀ (by norm_num) habs_d) (hnum_norm_le x' hx'_mem)
        (norm_nonneg _) (by norm_num)).trans (by nlinarith [Real.sqrt_nonneg n, hτ_pos])
    exact ⟨U_z, φ_z, isOpen_ball, mem_ball_self hρ_z, hφz_pt,
      (isC1BoundedOn_def _ _).mpr ⟨hφz_cd, ⟨8 * τ * Real.sqrt n, by positivity, hgrad_le⟩⟩,
      gradSupNormOn_le_of_forall (by positivity) hgrad_le, hφz_res, hφz_ball⟩
  obtain ⟨φ, hφ_c1b, hφ_res, hφ_pt, hφ_sup, hφ_ball⟩ :=
    exists_rotated_graph_of_implicit hn ⟨by positivity, h8τ_sqrtn_le_1⟩ hV hψ_cd hS_ne hvert_ne
      hlocal_charts
  refine ⟨φ, hφ_c1b, hφ_res, hφ_sup, hφ_pt, hφ_ball, fun γ hγ hψ_c1g ↦ ?_⟩
  rcases (isC1GammaOn_def _ _ _).mp hψ_c1g with ⟨_, _, _, hψ_bh⟩
  rcases (isC1BoundedOn_def _ _).mp hφ_c1b with ⟨hφ_cd, hφ_b1⟩
  let H := gradHolderSeminormOn γ ψ (ball 0 (8 * R))
  have hH0 : 0 ≤ H := gradHolderSeminormOn_nonneg γ ψ (ball 0 (8 * R))
  have hbessel_Vt : ∀ u : EuclideanSpace ℝ (Fin (n - 1)),
      ‖WithLp.toLp 2 (fun k : Fin (n - 1) ↦
        ⟪tailCoords (frameVec Vᵀ ⟨k.1 + 1, by omega⟩), u⟫_ℝ)‖ ≤ ‖u‖ := fun u ↦ by
    let u0 := consCoords 0 u
    have hnorm_fc : ‖toFrameCoords Vᵀ 0 u0‖ = ‖u‖ := by
      have h1 : ‖toFrameCoords Vᵀ 0 u0‖ = ‖u0‖ := by
        simpa [sub_zero] using norm_toFrameCoords_of_mem_orthogonalGroup hVtO 0 u0
      exact h1.trans (norm_consCoords_zero hn0 u)
    rw [← hnorm_fc, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq, EuclideanSpace.real_norm_sq_eq]
    have hsum_eq : ∑ k : Fin (n - 1), ⟪tailCoords (frameVec Vᵀ ⟨k.1 + 1, by omega⟩), u⟫_ℝ ^ 2 =
        ∑ k : Fin (n - 1), (tailCoords (toFrameCoords Vᵀ 0 u0) k) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [tailCoords_toFrameCoords_apply, sub_zero, real_inner_comm (frameVec Vᵀ _) u0]
      have hin : ⟪frameVec Vᵀ ⟨k.1 + 1, by omega⟩, u0⟫_ℝ =
          ⟪tailCoords (frameVec Vᵀ ⟨k.1 + 1, by omega⟩), u⟫_ℝ := by
        dsimp [u0]; rcases Nat.exists_eq_succ_of_ne_zero hn0.ne' with ⟨m, hm⟩; subst hm
        rw [PiLp.inner_apply, Fin.sum_univ_succ, PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]
        rw [show consCoords 0 u 0 = 0 by simp, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [tailCoords_apply, show consCoords 0 u i.succ = u i by simp [consCoords_apply]]; rfl
      rw [hin]
    change ∑ k : Fin (n - 1), ⟪tailCoords (frameVec Vᵀ ⟨k.1 + 1, by omega⟩), u⟫_ℝ ^ 2 ≤ _
    rw [hsum_eq]; linarith [sq_nonneg (headCoord (toFrameCoords Vᵀ 0 u0))]
  have hgrad_φ_formula : ∀ w' ∈ ball 0 R,
      let x' := tailCoords (rowMulMat (consCoords (φ w') w') Vᵀ)
      tangentialGrad φ w' = (rotatedGraphVerticalDeriv V ψ x')⁻¹ • numVec x' := fun w' hw' ↦ by
    have hx'_mem := tailCoords_rowMulMat_mem_ball hVO (hφ_ball w' hw')
    ext k
    rw [tangentialGrad_of_rotatedGraphResidual_eq_zero hn0 hψ_cd isOpen_ball
      (hφ_cd.differentiableOn one_ne_zero) hφ_res hw' hx'_mem (hvert_ne _ hx'_mem) k]
    simp [numVec, div_eq_inv_mul]
  have hhld_bound : ∀ w' ∈ ball 0 R, ∀ z' ∈ ball 0 R,
      ‖tangentialGrad φ w' - tangentialGrad φ z'‖ ≤ (16 * H) * dist w' z' ^ γ := by
    intro w' hw' z' hz'
    let xw := tailCoords (rowMulMat (consCoords (φ w') w') Vᵀ)
    let xz := tailCoords (rowMulMat (consCoords (φ z') z') Vᵀ)
    have hxw_8R := tailCoords_rowMulMat_mem_ball hVO (hφ_ball w' hw')
    have hxz_8R := tailCoords_rowMulMat_mem_ball hVO (hφ_ball z' hz')
    have hφ_lip : |φ w' - φ z'| ≤ ‖w' - z'‖ := by
      have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun u' hu' ↦ (hφ_cd.contDiffAt (isOpen_ball.mem_nhds hu')).differentiableAt one_ne_zero)
        (fun u' hu' ↦ by
          rw [← norm_tangentialGrad]
          exact ((norm_tangentialGrad_le_gradSupNormOn hφ_b1 hu').trans hφ_sup).trans
            h8τ_sqrtn_le_1) (convex_ball 0 R) hz' hw'
      rwa [Real.norm_eq_abs, one_mul] at hlip
    have hdist_xz : dist xw xz ≤ 2 * dist w' z' := by
      rw [dist_eq_norm, dist_eq_norm, show xw - xz =
        tailCoords (rowMulMat (consCoords (φ w' - φ z') (w' - z')) Vᵀ) by
        dsimp [xw, xz]; rw [← tailCoords_sub, ← rowMulMat_sub, ← consCoords_sub]]
      refine ((norm_tailCoords_le _).trans_eq
        (norm_rowMulMat_of_mem_orthogonalGroup hVtO _)).trans ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),
        norm_sq_eq_headCoord_sq_add_norm_tailCoords_sq, headCoord_consCoords hn0,
        tailCoords_consCoords]
      have hsq_φ : (φ w' - φ z') ^ 2 ≤ ‖w' - z'‖ ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.mpr hφ_lip
      nlinarith [hsq_φ, sq_nonneg ‖w' - z'‖]
    have hrpow_xz : dist xw xz ^ γ ≤ 2 * dist w' z' ^ γ :=
      (Real.rpow_le_rpow dist_nonneg hdist_xz hγ.1.le).trans <| by
        rw [Real.mul_rpow (by norm_num) dist_nonneg]
        exact mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ.2).trans_eq (Real.rpow_one 2))
          (Real.rpow_nonneg dist_nonneg _)
    have hgrad_diff_ψ : ‖tangentialGrad ψ xw - tangentialGrad ψ xz‖ ≤ 2 * H * dist w' z' ^ γ :=
      (norm_tangentialGrad_sub_le_gradHolderSeminormOn hψ_bh hxw_8R hxz_8R).trans
        ((mul_le_mul_of_nonneg_left hrpow_xz hH0).trans_eq (by ring))
    let bw := rotatedGraphVerticalDeriv V ψ xw; let bz := rotatedGraphVerticalDeriv V ψ xz
    have hbw_ge : 1 / 2 ≤ |bw| := by
      rw [abs_of_neg (by linarith [hvert_le xw hxw_8R])]; linarith [hvert_le xw hxw_8R]
    have hbz_ge : 1 / 2 ≤ |bz| := by
      rw [abs_of_neg (by linarith [hvert_le xz hxz_8R])]; linarith [hvert_le xz hxz_8R]
    have hK_bd : ‖bw⁻¹ • numVec xw‖ ≤ 1 := by
      rw [← hgrad_φ_formula w' hw']
      exact ((norm_tangentialGrad_le_gradSupNormOn hφ_b1 hw').trans hφ_sup).trans h8τ_sqrtn_le_1
    have hdb_le : |bz - bw| ≤ 2 * H * dist w' z' ^ γ := by
      rw [show bz - bw =
        ⟪tailCoords (frameFirstVec Vᵀ), tangentialGrad ψ xw - tangentialGrad ψ xz⟫_ℝ by
        dsimp [bw, bz]
        rw [rotatedGraphVerticalDeriv_def, rotatedGraphVerticalDeriv_def, inner_sub_right]; ring]
      exact (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul hcol1_norm hgrad_diff_ψ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hda_le : ‖numVec xw - numVec xz‖ ≤ 2 * H * dist w' z' ^ γ := by
      rw [show numVec xw - numVec xz = WithLp.toLp 2 fun k : Fin (n - 1) ↦
          ⟪tailCoords (frameVec Vᵀ ⟨k.1 + 1, by omega⟩),
            tangentialGrad ψ xw - tangentialGrad ψ xz⟫_ℝ by
        ext k; change numVec xw k - numVec xz k = _
        dsimp [numVec]; rw [hsum_inner, hsum_inner, inner_sub_right]; ring]
      exact (hbessel_Vt _).trans hgrad_diff_ψ
    rw [hgrad_φ_formula w' hw', hgrad_φ_formula z' hz']
    have h1 := norm_inv_smul_sub_le' (c := numVec xz) (by norm_num : (0 : ℝ) < 1 / 2)
      hbw_ge hbz_ge hK_bd
    have h2 : (1 * |bz - bw| + ‖numVec xw - numVec xz‖) / (1 / 2) ≤ (16 * H) * dist w' z' ^ γ := by
      have hnn := mul_nonneg hH0 (Real.rpow_nonneg (dist_nonneg (x := w') (y := z')) γ)
      linarith [hdb_le, hda_le]
    exact h1.trans h2
  have hφ_b0 : ∃ M₀ ≥ 0, ∀ y' ∈ ball 0 R, |φ y'| ≤ M₀ :=
    ⟨8 * R, by positivity, fun y' hy' ↦ by
      have h1 := abs_headCoord_le_norm (consCoords (φ y') y')
      rw [headCoord_consCoords hn0] at h1
      exact h1.trans (mem_ball_zero_iff.mp (hφ_ball y' hy')).le⟩
  exact ⟨(isC1GammaOn_def _ _ _).mpr ⟨hφ_cd, hφ_b0, hφ_b1, ⟨16 * H, by positivity, hhld_bound⟩⟩,
    gradHolderSeminormOn_le_of_forall (by positivity) hhld_bound⟩

/-- **Lemma 2.8 (`\label{EEE1000}`)**: upgrades Lemma 2.7 to
`U ∩ ball 0 R = frameGraphLower 1 0 φ R` with `‖Dφ‖_{L^∞(B'_R)} ≤ 8 τ √n` and
`[Dφ]_{C^γ(B'_R)} ≤ 16 [Dψ]_{C^γ(B'_{8R})}`. -/
theorem exists_subgraph_in_standardFrame_of_opposite_normal {n : ℕ} (hn : 2 ≤ n) {τ R : ℝ}
    (hτ : τ ∈ Ioc 0 (1 / (8 * (n : ℝ)))) (hR : 0 < R)
    {U : Set (EuclideanSpace ℝ (Fin n))} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ : IsC1BoundedOn ψ (ball 0 (8 * R)))
    (hV_close : ‖frameFirstVec V + firstBasisVec n‖ ≤ τ)
    (hU : U ∩ ball 0 R = frameGraphUpper V 0 ψ R)
    (hψ0 : |ψ 0| < R) (hψ_grad0 : tangentialGrad ψ 0 = 0)
    (hψ_grad : gradSupNormOn ψ (ball 0 (8 * R)) ≤ τ) :
    ∃ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      IsC1BoundedOn φ (ball 0 R) ∧ U ∩ ball 0 R = frameGraphLower 1 0 φ R ∧
      gradSupNormOn φ (ball 0 R) ≤ 8 * τ * Real.sqrt n ∧
      (∀ γ ∈ Ioc (0 : ℝ) 1, IsC1GammaOn γ ψ (ball 0 (8 * R)) →
        IsC1GammaOn γ φ (ball 0 R) ∧
        gradHolderSeminormOn γ φ (ball 0 R) ≤ 16 * gradHolderSeminormOn γ ψ (ball 0 (8 * R))) := by
  have hn0 : 0 < n := by omega
  have hVO : V ∈ Matrix.orthogonalGroup (Fin n) ℝ := hV.1
  obtain ⟨φ, hφ_c1b, hφ_res, hφ_sup, hφ_pt, hφ_ball, hφ_c1g⟩ :=
    exists_graph_in_standardFrame_of_close_normal hn hτ hR hV hψ hV_close hψ0 hψ_grad
  have hVtV : Vᵀ * V = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hVO
  have hsurf : frameGraphEq V 0 ψ R ⊆ frameGraphEq (Vᵀ * V) 0 φ R := fun z hz ↦ by
    rcases mem_frameGraphEq_iff.mp hz with ⟨hzB, hhead_eq⟩
    let y := toFrameCoords V 0 z
    have hy_norm : ‖y‖ < R := by
      have h1 : ‖y‖ = ‖z‖ := by
        simpa [y, sub_zero] using norm_toFrameCoords_of_mem_orthogonalGroup hVO 0 z
      rw [h1]; exact mem_ball_zero_iff.mp hzB
    have hy_S : y ∈ graphSurfaceInBall ψ (8 * R) ∩ ball 0 R := by
      rw [graphSurfaceInBall_def, graphSurface_def]
      exact ⟨⟨⟨mem_ball_zero_iff.mpr <| (norm_tailCoords_le y).trans_lt
        (hy_norm.trans (by linarith)), hhead_eq⟩,
        mem_ball_zero_iff.mpr (hy_norm.trans (by linarith))⟩, mem_ball_zero_iff.mpr hy_norm⟩
    have hyV : rowMulMat y V = z := by
      dsimp [y]; rw [← rowMulMat_transpose_eq_toFrameCoords,
        rowMulMat_cancel_transpose_of_mem_orthogonalGroup hVO]
    refine mem_frameGraphEq_iff.mpr ⟨hzB, ?_⟩
    rw [hVtV, toFrameCoords_one_zero]; simpa [hyV] using hφ_pt y hy_S
  have hc₁_neg : headCoord (rowMulMat (firstBasisVec n) Vᵀ) < 0 := by
    rw [rowMulMat_firstBasisVec hn0, headCoord_apply_of_pos hn0, frameFirstVec_of_pos hn0,
      frameVec_apply, Matrix.transpose_apply]
    have hle := (PiLp.norm_apply_le (frameFirstVec V + firstBasisVec n) ⟨0, hn0⟩).trans hV_close
    rw [PiLp.add_apply, frameFirstVec_of_pos hn0, frameVec_apply, firstBasisVec_of_pos hn0,
      PiLp.single_eq_same, Real.norm_eq_abs] at hle
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hτ1 : τ ≤ 1 / 16 := hτ.2.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    linarith [(abs_le.mp hle).2]
  let z_bar := rowMulMat (consCoords (ψ 0) 0) V
  have hz_bar_norm : ‖z_bar‖ < R := norm_rowMulMat_consCoords_zero_lt hn0 hVO hψ0
  have hz_bar_V : toFrameCoords V 0 z_bar = consCoords (ψ 0) 0 := by
    rw [← rowMulMat_transpose_eq_toFrameCoords,
      rowMulMat_transpose_cancel_of_mem_orthogonalGroup hVO]
  have hz_bar_V0 : headCoord z_bar = φ (tailCoords z_bar) := by
    have h1 := mem_frameGraphEq_iff.mp <| hsurf <| mem_frameGraphEq_iff.mpr
      ⟨mem_ball_zero_iff.mpr hz_bar_norm, by
        rw [hz_bar_V, headCoord_consCoords hn0, tailCoords_consCoords]⟩
    rw [hVtV, toFrameCoords_one_zero] at h1; exact h1.2
  obtain ⟨ε, hε_pos, hzε_U⟩ := exists_small_shift_above_flat_graph hn0 hR
    (((isC1BoundedOn_def _ _).mp hψ).1.mono (ball_subset_ball (by linarith))) hψ_grad0 hz_bar_norm
    hz_bar_V (s := -1) (Or.inr rfl) (by linarith)
  have hpos_neg_ne : (frameGraphUpper V 0 ψ R ∩ frameGraphLower (Vᵀ * V) 0 φ R).Nonempty := by
    refine ⟨z_bar + (-1 * ε) • firstBasisVec n, hzε_U, mem_frameGraphLower_iff.mpr
      ⟨(mem_frameGraphUpper_iff.mp hzε_U).1, ?_⟩⟩
    rw [hVtV, toFrameCoords_one_zero, headCoord_add, headCoord_smul, headCoord_firstBasisVec hn0,
      tailCoords_add, tailCoords_smul, tailCoords_firstBasisVec hn0, smul_zero, add_zero, hz_bar_V0]
    linarith
  have htrans := frameGraphUpper_eq_lower_of_graphSurface_eq_opposite_orientation hn hV hV
    ((isC1BoundedOn_def _ _).mp hψ).1 ((isC1BoundedOn_def _ _).mp hφ_c1b).1 hU hφ_res hφ_ball
    hsurf hpos_neg_ne
  exact ⟨φ, hφ_c1b, by simpa [hVtV] using htrans.2.2.2, hφ_sup, hφ_c1g⟩

/-- **Remark 2.9 (`main.tex:1590-1592`)**: target-frame `W ∈ SO(n)` version of Lemma 2.8. -/
theorem exists_subgraph_in_frame_of_opposite_normal {n : ℕ} (hn : 2 ≤ n) {τ R : ℝ}
    (hτ : τ ∈ Ioc 0 (1 / (8 * (n : ℝ)))) (hR : 0 < R)
    {U : Set (EuclideanSpace ℝ (Fin n))} {V W : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hW : W ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ : IsC1BoundedOn ψ (ball 0 (8 * R)))
    (hVW_close : ‖frameFirstVec V + frameFirstVec W‖ ≤ τ)
    (hU : U ∩ ball 0 R = frameGraphUpper V 0 ψ R)
    (hψ0 : |ψ 0| < R) (hψ_grad0 : tangentialGrad ψ 0 = 0)
    (hψ_grad : gradSupNormOn ψ (ball 0 (8 * R)) ≤ τ) :
    ∃ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ,
      IsC1BoundedOn φ (ball 0 R) ∧ U ∩ ball 0 R = frameGraphLower W 0 φ R ∧
      gradSupNormOn φ (ball 0 R) ≤ 8 * τ * Real.sqrt n ∧
      (∀ γ ∈ Ioc (0 : ℝ) 1, IsC1GammaOn γ ψ (ball 0 (8 * R)) →
        IsC1GammaOn γ φ (ball 0 R) ∧
        gradHolderSeminormOn γ φ (ball 0 R) ≤ 16 * gradHolderSeminormOn γ ψ (ball 0 (8 * R))) := by
  have hn0 : 0 < n := by omega
  have hWO : W ∈ Matrix.orthogonalGroup (Fin n) ℝ := hW.1
  have hWtO : Wᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := Matrix.transpose_mem_unitaryGroup_iff.mpr hWO
  have hWt_SO : Wᵀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨hWtO, by rw [Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.mp hW).2]⟩
  have hV'_close : ‖frameFirstVec (V * Wᵀ) + firstBasisVec n‖ ≤ τ := by
    have hfirst_eq : frameFirstVec (V * Wᵀ) + firstBasisVec n =
        rowMulMat (frameFirstVec V + frameFirstVec W) Wᵀ := by
      rw [rowMulMat_add, ← rowMulMat_firstBasisVec hn0 V, ← rowMulMat_firstBasisVec hn0 W,
        rowMulMat_mul, rowMulMat_transpose_cancel_of_mem_orthogonalGroup hWO,
        rowMulMat_firstBasisVec hn0]
    rw [hfirst_eq, norm_rowMulMat_of_mem_orthogonalGroup hWtO]; exact hVW_close
  obtain ⟨φ, hφ_c1b, hU'_eq, hφ_sup, hφ_c1g⟩ :=
    exists_subgraph_in_standardFrame_of_opposite_normal hn hτ hR (Submonoid.mul_mem _ hV hWt_SO)
      hψ hV'_close ((image_rowMulMat_inter_ball_eq_frameGraphUpper hWO).mpr hU) hψ0 hψ_grad0 hψ_grad
  exact ⟨φ, hφ_c1b, image_rowMulMat_inter_ball_eq_frameGraphLower hWO hU'_eq, hφ_sup, hφ_c1g⟩

end OppositeNormalTransition

end Papers.arxiv_2206_08291
