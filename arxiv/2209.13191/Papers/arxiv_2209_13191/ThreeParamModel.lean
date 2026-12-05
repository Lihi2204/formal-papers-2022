module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis Han Cui, "D-optimal Approximate
   Design for Binary Regression and Quantal Response in Toxicology Studies", arXiv:2209.13191
   (v1), https://arxiv.org/abs/2209.13191. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13191.BinaryRegression
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.Analysis.Matrix.SchurLoewner

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Three-Parameter Binary Regression, Tilted-Covariance Formula, and $D_s$-Optimality

Formalizes Section 3 (`L481–551`) of Elvis Han Cui, *D-optimal Approximate Design for Binary
Regression and Quantal Response in Toxicology Studies* (`arXiv:2209.13191v1`), under standard Lean
axioms: Fisher info (`threeParamProb`, `threeParamRegVec`, `threeParamTrueInfo`,
`threeParamPaperInfo`, `c = 0`), tilted covariance (`tiltedWeights`, `tiltedCov`,
`det_tiltedBlockInfoMatrix`, `three_para_binary_{paper,true}`), and $D_s$-optimality
(`dsOptimalityObjective`, `threeParamSensitivity`, `threeParam_equivalence_theorem`,
`threeParamLogitWitness_posDef`).

## Formalization Notes (`OptimalDesign.tex`, `arXiv:2209.13191v1`, Section 3)
- `L488–509`, `L514–531`, `L530`, `L533`: substitutes `F(η)` for `π = c + (1 - c)F(η)` (exact at
  `c = 0`), omits `(1 - c)` from `xtilde_i` (`L530`), and omits `p_i` in $D_s$ (`L533`).
- `L536–537`: subtracts `d` instead of `d + 1` in `ψ` (`fig:three_para_logit_link`, `d = 2`,
  approaches `-3`) and omits `√w` on `S(η)`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2209_13191

open Matrix (fromBlocks schurComplement schurComplement_def schurComplement_eq_sub_transpose
  det_fromBlocks₁₁ det_fromBlocks₂₂ det_smul det_unique)
open ProbabilityTheory (DiscreteDesign dotProduct_elemInfoMatrix_mulVec elemInfoMatrix
  elemInfoMatrix_apply elemInfoMatrix_isHermitian elemInfoMatrix_smul infoMatrix)
open PaperLib.ProbabilityTheory (IsLocallyDOptimal)

/-! ### 1. Three-Parameter Binary Model and Fisher Information -/

/-- Response probability `π = c + (1 - c) * F η` for the three-parameter binary model. -/
def threeParamProb (c : ℝ) (F : ℝ → ℝ) (η : ℝ) : ℝ := c + (1 - c) * F η
theorem threeParamProb_def : threeParamProb = fun c F η ↦ c + (1 - c) * F η := by rfl
@[simp] theorem threeParamProb_apply (c : ℝ) (F : ℝ → ℝ) (η : ℝ) :
    threeParamProb c F η = c + (1 - c) * F η := by rfl

theorem one_sub_threeParamProb (c : ℝ) (F : ℝ → ℝ) (η : ℝ) :
    1 - threeParamProb c F η = (1 - c) * (1 - F η) := by rw [threeParamProb_apply]; ring
theorem threeParamProb_mem_Ioo {c : ℝ} {F : ℝ → ℝ} {η : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hF0 : 0 < F η) (hF1 : F η < 1) : threeParamProb c F η ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by rw [threeParamProb_apply]; linarith [mul_pos (sub_pos.mpr hc1) hF0],
   by rw [← sub_pos, one_sub_threeParamProb]; exact mul_pos (sub_pos.mpr hc1) (sub_pos.mpr hF1)⟩

/-- Regression vector `∂π / ∂θ = (1 - F η, (1 - c) * f η • x)` for `θ = (c, β)`. -/
def threeParamRegVec {d : ℕ} (c : ℝ) (f F : ℝ → ℝ) (η : ℝ) (x : Fin d → ℝ) : Unit ⊕ Fin d → ℝ :=
  Sum.elim (fun _ ↦ 1 - F η) (fun j ↦ (1 - c) * f η * x j)
theorem threeParamRegVec_def {d : ℕ} : @threeParamRegVec d =
    fun c f F η x ↦ Sum.elim (fun _ ↦ 1 - F η) (fun j ↦ (1 - c) * f η * x j) := by rfl
@[simp] theorem threeParamRegVec_apply {d : ℕ} (c : ℝ) (f F : ℝ → ℝ) (η : ℝ) (x : Fin d → ℝ) :
    threeParamRegVec c f F η x =
      Sum.elim (fun _ ↦ 1 - F η) (fun j ↦ (1 - c) * f η * x j) := by rfl

theorem hasDerivAt_log_threeParamProb_c {F : ℝ → ℝ} {c₀ η : ℝ} (y : ℝ)
    (hπ : threeParamProb c₀ F η ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun c ↦ y * Real.log (threeParamProb c F η / (1 - threeParamProb c F η)) +
        Real.log (1 - threeParamProb c F η)) ((y - threeParamProb c₀ F η) * (1 - F η) /
        (threeParamProb c₀ F η * (1 - threeParamProb c₀ F η))) c₀ :=
  hasDerivAt_log_binaryBernoulliDensity (f := fun _ ↦ 1 - F η) y (((hasDerivAt_id c₀).add
    (((hasDerivAt_const c₀ 1).sub (hasDerivAt_id c₀)).mul_const (F η))).congr_deriv (by ring)) hπ
theorem hasDerivAt_log_threeParamProb_eta {F f : ℝ → ℝ} {c η : ℝ} (y : ℝ)
    (hF : HasDerivAt F (f η) η) (hπ : threeParamProb c F η ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ y * Real.log (threeParamProb c F s / (1 - threeParamProb c F s)) +
        Real.log (1 - threeParamProb c F s)) ((y - threeParamProb c F η) * ((1 - c) * f η) /
        (threeParamProb c F η * (1 - threeParamProb c F η))) η :=
  hasDerivAt_log_binaryBernoulliDensity (f := fun s ↦ (1 - c) * f s) y
    ((hF.const_mul (1 - c)).const_add c) hπ

theorem threeParamScore_expectation_eq_zero {c : ℝ} {F : ℝ → ℝ} {η : ℝ}
    (hπ0 : threeParamProb c F η ≠ 0) (hπ1 : 1 - threeParamProb c F η ≠ 0) (d : ℝ) :
    let π := threeParamProb c F η
    π * ((1 - π) * d / (π * (1 - π))) + (1 - π) * ((0 - π) * d / (π * (1 - π))) = 0 :=
  score_expectation_eq_zero hπ0 hπ1
theorem threeParamScore_variance_eq {c : ℝ} {F : ℝ → ℝ} {η : ℝ} (hπ0 : threeParamProb c F η ≠ 0)
    (hc1 : 1 - c ≠ 0) (hF1 : 1 - F η ≠ 0) : let π := threeParamProb c F η
    π * ((1 - π) / (π * (1 - π))) ^ 2 + (1 - π) * ((0 - π) / (π * (1 - π))) ^ 2 =
      ((c + (1 - c) * F η) * (1 - c) * (1 - F η))⁻¹ := by
  have h := score_sq_expectation_eq (d := 1) hπ0 (one_sub_threeParamProb c F η ▸ mul_ne_zero hc1
    hF1); simp only [mul_one, one_pow, one_div] at h
  dsimp only; rw [h, one_sub_threeParamProb, threeParamProb_apply, mul_assoc]

/-- True single-point Fisher information matrix `(π(1 - π))⁻¹ • reg regᵀ`. -/
noncomputable def threeParamTrueInfoPt {d : ℕ} (c : ℝ) (f F : ℝ → ℝ) (η : ℝ) (x : Fin d → ℝ) :
    Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ :=
  (threeParamProb c F η * (1 - threeParamProb c F η))⁻¹ •
    elemInfoMatrix (threeParamRegVec c f F η x)
theorem threeParamTrueInfoPt_def {d : ℕ} : @threeParamTrueInfoPt d = fun c f F η x ↦
    (threeParamProb c F η * (1 - threeParamProb c F η))⁻¹ •
      elemInfoMatrix (threeParamRegVec c f F η x) := by rfl
@[simp] theorem threeParamTrueInfoPt_apply {d : ℕ} (c : ℝ) (f F : ℝ → ℝ) (η : ℝ)
    (x : Fin d → ℝ) : threeParamTrueInfoPt c f F η x = (threeParamProb c F η *
      (1 - threeParamProb c F η))⁻¹ • elemInfoMatrix (threeParamRegVec c f F η x) := by rfl

/-- True Fisher information matrix of a `k`-point design with weights `p`. -/
noncomputable def threeParamTrueInfo {k d : ℕ} (p : Fin k → ℝ) (c : ℝ) (f F : ℝ → ℝ)
    (η : Fin k → ℝ) (x : Fin k → Fin d → ℝ) : Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ :=
  ∑ i : Fin k, p i • threeParamTrueInfoPt c f F (η i) (x i)
theorem threeParamTrueInfo_def {k d : ℕ} : @threeParamTrueInfo k d = fun p c f F η x ↦
    ∑ i : Fin k, p i • threeParamTrueInfoPt c f F (η i) (x i) := by rfl
@[simp] theorem threeParamTrueInfo_apply {k d : ℕ} (p : Fin k → ℝ) (c : ℝ) (f F : ℝ → ℝ)
    (η : Fin k → ℝ) (x : Fin k → Fin d → ℝ) : threeParamTrueInfo p c f F η x =
    ∑ i : Fin k, p i • threeParamTrueInfoPt c f F (η i) (x i) := by rfl

/-- Paper's single-point information matrix using `(F η * (1 - F η))⁻¹`. -/
noncomputable def threeParamPaperInfoPt {d : ℕ} (c : ℝ) (f F : ℝ → ℝ) (η : ℝ) (x : Fin d → ℝ) :
    Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ :=
  (F η * (1 - F η))⁻¹ • elemInfoMatrix (threeParamRegVec c f F η x)
theorem threeParamPaperInfoPt_def {d : ℕ} : @threeParamPaperInfoPt d = fun c f F η x ↦
    (F η * (1 - F η))⁻¹ • elemInfoMatrix (threeParamRegVec c f F η x) := by rfl
@[simp] theorem threeParamPaperInfoPt_apply {d : ℕ} (c : ℝ) (f F : ℝ → ℝ) (η : ℝ)
    (x : Fin d → ℝ) : threeParamPaperInfoPt c f F η x =
    (F η * (1 - F η))⁻¹ • elemInfoMatrix (threeParamRegVec c f F η x) := by rfl

/-- Paper's `k`-point information matrix with weights `p`. -/
noncomputable def threeParamPaperInfo {k d : ℕ} (p : Fin k → ℝ) (c : ℝ) (f F : ℝ → ℝ)
    (η : Fin k → ℝ) (x : Fin k → Fin d → ℝ) : Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ :=
  ∑ i : Fin k, p i • threeParamPaperInfoPt c f F (η i) (x i)
theorem threeParamPaperInfo_def {k d : ℕ} : @threeParamPaperInfo k d = fun p c f F η x ↦
    ∑ i : Fin k, p i • threeParamPaperInfoPt c f F (η i) (x i) := by rfl
@[simp] theorem threeParamPaperInfo_apply {k d : ℕ} (p : Fin k → ℝ) (c : ℝ) (f F : ℝ → ℝ)
    (η : Fin k → ℝ) (x : Fin k → Fin d → ℝ) : threeParamPaperInfo p c f F η x =
    ∑ i : Fin k, p i • threeParamPaperInfoPt c f F (η i) (x i) := by rfl

theorem threeParamTrueInfoPt_zero {d : ℕ} (f F : ℝ → ℝ) (η : ℝ) (x : Fin d → ℝ) :
    threeParamTrueInfoPt 0 f F η x = threeParamPaperInfoPt 0 f F η x := by simp
theorem threeParamTrueInfo_zero {k d : ℕ} (p : Fin k → ℝ) (f F : ℝ → ℝ) (η : Fin k → ℝ)
    (x : Fin k → Fin d → ℝ) :
    threeParamTrueInfo p 0 f F η x = threeParamPaperInfo p 0 f F η x := by simp
theorem threeParamSinglePointFisher_eq {d : ℕ} (c : ℝ) (f F : ℝ → ℝ) {η : ℝ}
    (hπ0 : threeParamProb c F η ≠ 0) (hπ1 : 1 - threeParamProb c F η ≠ 0) (x : Fin d → ℝ) :
    let π := threeParamProb c F η
    π • elemInfoMatrix (((1 - π) / (π * (1 - π))) • threeParamRegVec c f F η x) +
      (1 - π) • elemInfoMatrix (((0 - π) / (π * (1 - π))) • threeParamRegVec c f F η x) =
      threeParamTrueInfoPt c f F η x := by
  have h := score_sq_expectation_eq (d := 1) hπ0 hπ1; simp only [mul_one, one_pow, one_div] at h
  dsimp only; rw [elemInfoMatrix_smul, elemInfoMatrix_smul, smul_smul, smul_smul, ← add_smul, h,
    threeParamTrueInfoPt_apply]

private lemma threeParamRegVec_eq_smul {d : ℕ} (c : ℝ) (f F : ℝ → ℝ) {η : ℝ}
    (hF1 : 1 - F η ≠ 0) (x : Fin d → ℝ) : threeParamRegVec c f F η x = (1 - F η) •
      Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (((f η / (1 - F η)) * (1 - c)) • x) := by
  ext (u | j); · simp [threeParamRegVec_apply]
  · simp only [threeParamRegVec_apply, Pi.smul_apply, Sum.elim_inr, smul_eq_mul]; field_simp [hF1]
theorem threeParamPaperInfoPt_eq_smul_elemInfoMatrix {d : ℕ} (c : ℝ) (f F : ℝ → ℝ) {η : ℝ}
    (hF0 : F η ≠ 0) (hF1 : 1 - F η ≠ 0) (x : Fin d → ℝ) :
    threeParamPaperInfoPt c f F η x = ((1 - F η) / F η) • elemInfoMatrix
      (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (((f η / (1 - F η)) * (1 - c)) • x)) := by
  rw [threeParamPaperInfoPt_apply, threeParamRegVec_eq_smul c f F hF1 x, elemInfoMatrix_smul,
    smul_smul]; congr 1; field_simp [hF0, hF1]
theorem threeParamTrueInfoPt_eq_smul_elemInfoMatrix {d : ℕ} (c : ℝ) (f F : ℝ → ℝ) {η : ℝ}
    (hc1 : 1 - c ≠ 0) (hF1 : 1 - F η ≠ 0) (hπ0 : threeParamProb c F η ≠ 0) (x : Fin d → ℝ) :
    threeParamTrueInfoPt c f F η x = ((1 - F η) / ((1 - c) * threeParamProb c F η)) •
      elemInfoMatrix (Sum.elim (fun _ : Unit ↦ (1 : ℝ))
        (((f η / (1 - F η)) * (1 - c)) • x)) := by
  rw [threeParamTrueInfoPt_apply, threeParamRegVec_eq_smul c f F hF1 x, elemInfoMatrix_smul,
    smul_smul, one_sub_threeParamProb]; congr 1; field_simp [hc1, hF1, hπ0]

/-! ### 2. General Block Tilted-Covariance Determinant Formula -/

/-- Tilted probability weights `p i * a i / ∑ j, p j * a j` on `Fin k`. -/
noncomputable def tiltedWeights {k : ℕ} (p a : Fin k → ℝ) (i : Fin k) : ℝ :=
  p i * a i / ∑ j : Fin k, p j * a j
theorem tiltedWeights_def {k : ℕ} :
    @tiltedWeights k = fun p a i ↦ p i * a i / ∑ j : Fin k, p j * a j := by rfl
@[simp] theorem tiltedWeights_apply {k : ℕ} (p a : Fin k → ℝ) (i : Fin k) :
    tiltedWeights p a i = p i * a i / ∑ j : Fin k, p j * a j := by rfl
theorem tiltedWeights_nonneg {k : ℕ} {p a : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, 0 ≤ a i)
    (i : Fin k) : 0 ≤ tiltedWeights p a i :=
  div_nonneg (mul_nonneg (hp i) (ha i)) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (ha j))
theorem sum_tiltedWeights_eq_one {k : ℕ} {p a : Fin k → ℝ} (hsum : ∑ j : Fin k, p j * a j ≠ 0) :
    ∑ i : Fin k, tiltedWeights p a i = 1 := by
  simp only [tiltedWeights_apply, ← Finset.sum_div]; exact div_self hsum

/-- Tilted covariance matrix `∑ w i • xtilde i (xtilde i)ᵀ - (∑ w i • xtilde i)(⋯)ᵀ`. -/
noncomputable def tiltedCov {k d : ℕ} (p a : Fin k → ℝ) (xtilde : Fin k → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (∑ i : Fin k, tiltedWeights p a i • elemInfoMatrix (xtilde i)) -
    elemInfoMatrix (∑ i : Fin k, tiltedWeights p a i • xtilde i)
theorem tiltedCov_def {k d : ℕ} : @tiltedCov k d = fun p a xtilde ↦
    (∑ i : Fin k, tiltedWeights p a i • elemInfoMatrix (xtilde i)) -
      elemInfoMatrix (∑ i : Fin k, tiltedWeights p a i • xtilde i) := by rfl
@[simp] theorem tiltedCov_apply {k d : ℕ} (p a : Fin k → ℝ) (xtilde : Fin k → Fin d → ℝ) :
    tiltedCov p a xtilde = (∑ i : Fin k, tiltedWeights p a i • elemInfoMatrix (xtilde i)) -
      elemInfoMatrix (∑ i : Fin k, tiltedWeights p a i • xtilde i) := by rfl
theorem tiltedCov_eq_centered_sum {k d : ℕ} {p a : Fin k → ℝ}
    (hsum : ∑ j : Fin k, p j * a j ≠ 0) (xtilde : Fin k → Fin d → ℝ) :
    tiltedCov p a xtilde = ∑ i : Fin k, tiltedWeights p a i •
      elemInfoMatrix (xtilde i - ∑ j : Fin k, tiltedWeights p a j • xtilde j) := by
  set w := tiltedWeights p a; set μ := ∑ j : Fin k, w j • xtilde j
  have hμ : ∀ t, ∑ i : Fin k, w i * xtilde i t = μ t := fun t ↦ by simp [μ]
  ext r s; simp only [tiltedCov_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, elemInfoMatrix_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  have h1 : ∀ i : Fin k, w i * ((xtilde i r - μ r) * (xtilde i s - μ s)) =
      w i * (xtilde i r * xtilde i s) - (w i * xtilde i r) * μ s -
      μ r * (w i * xtilde i s) + w i * (μ r * μ s) := fun i ↦ by ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hμ, show ∑ i : Fin k, w i = 1 from sum_tiltedWeights_eq_one hsum]
  simp only [w, μ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Block tilted-covariance determinant formula** on `Unit ⊕ Fin d`. -/
theorem det_tiltedBlockInfoMatrix {k d : ℕ} (p a : Fin k → ℝ) (xtilde : Fin k → Fin d → ℝ)
    (hA : ∑ i : Fin k, p i * a i ≠ 0) : (∑ i : Fin k, (p i * a i) •
      elemInfoMatrix (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (xtilde i))).det =
      (∑ i : Fin k, p i * a i) ^ (1 + d) * (tiltedCov p a xtilde).det := by
  set A := ∑ i : Fin k, p i * a i
  let Amat : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ A
  let Bmat : Matrix Unit (Fin d) ℝ := Matrix.of fun _ s ↦ ∑ i, p i * a i * xtilde i s
  let Cmat : Matrix (Fin d) Unit ℝ := Matrix.of fun r _ ↦ ∑ i, p i * a i * xtilde i r
  let Dmat := ∑ i : Fin k, (p i * a i) • elemInfoMatrix (xtilde i)
  let _ : Invertible Amat := ⟨Matrix.of fun _ _ ↦ A⁻¹,
    by ext; simp [Amat, Matrix.mul_apply, inv_mul_cancel₀ hA],
    by ext; simp [Amat, Matrix.mul_apply, mul_inv_cancel₀ hA]⟩
  have hblocks : ∑ i : Fin k, (p i * a i) • elemInfoMatrix (Sum.elim (fun _ : Unit ↦ (1 : ℝ))
      (xtilde i)) = fromBlocks Amat Bmat Cmat Dmat := by
    ext (r | r) (s | s) <;> simp [Amat, Bmat, Cmat, Dmat, A, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, elemInfoMatrix_apply, mul_assoc]
  have hschur : Dmat - Cmat * ⅟Amat * Bmat = A • tiltedCov p a xtilde := by
    ext r s; have hinv : ⅟Amat = Matrix.of fun _ _ ↦ A⁻¹ := rfl
    simp only [Dmat, Cmat, Bmat, hinv, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.of_apply, smul_eq_mul, elemInfoMatrix_apply, tiltedCov_apply,
      tiltedWeights_apply, Finset.sum_apply, Pi.smul_apply, Fintype.univ_punit,
      Finset.sum_singleton]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, show ∑ j, p j * a j = A from rfl]
    field_simp [hA]
  rw [hblocks, det_fromBlocks₁₁ Amat Bmat Cmat Dmat, det_unique, hschur, det_smul,
    Fintype.card_fin, show Amat default default = A from rfl, pow_add, pow_one, mul_assoc]

/-! ### 3. Lemma 3 (`eq:three_para_binary`) -/

private lemma det_tiltedBlock_three {a : Fin 3 → ℝ} (ha : ∀ i : Fin 3, 0 < a i)
    (xtilde : Fin 3 → Fin 2 → ℝ) : (∑ i : Fin 3, ((1 / 3 : ℝ) * a i) •
      elemInfoMatrix (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (xtilde i))).det = (1 / 27 : ℝ) *
      (∑ i : Fin 3, a i) ^ 3 * (tiltedCov (fun _ ↦ (1 / 3 : ℝ)) a xtilde).det := by
  have hsum : 0 < ∑ i : Fin 3, (1 / 3 : ℝ) * a i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (by norm_num) (ha i)) Finset.univ_nonempty
  rw [det_tiltedBlockInfoMatrix (fun _ ↦ (1 / 3 : ℝ)) a xtilde hsum.ne',
    show (∑ i : Fin 3, (1 / 3 : ℝ) * a i) ^ (1 + 2) = (1 / 27 : ℝ) * (∑ i : Fin 3, a i) ^ 3 by
      rw [← Finset.mul_sum, mul_pow]; norm_num]

/-- **Lemma 3 (`eq:three_para_binary`)** for `threeParamPaperInfo` (`d = 2, k = 3, p = 1/3`). -/
theorem three_para_binary_paper (c : ℝ) (f F : ℝ → ℝ) (η : Fin 3 → ℝ) (x : Fin 3 → Fin 2 → ℝ)
    (hF0 : ∀ i : Fin 3, 0 < F (η i)) (hF1 : ∀ i : Fin 3, F (η i) < 1) :
    (threeParamPaperInfo (fun _ ↦ (1 / 3 : ℝ)) c f F η x).det =
      (1 / 27 : ℝ) * (∑ i : Fin 3, (1 - F (η i)) / F (η i)) ^ 3 *
        (tiltedCov (fun _ ↦ (1 / 3 : ℝ)) (fun i ↦ (1 - F (η i)) / F (η i))
          (fun i ↦ ((f (η i) / (1 - F (η i))) * (1 - c)) • x i)).det := by
  rw [show threeParamPaperInfo (fun _ ↦ (1 / 3 : ℝ)) c f F η x = ∑ i : Fin 3, ((1 / 3 : ℝ) *
      ((1 - F (η i)) / F (η i))) • elemInfoMatrix (Sum.elim (fun _ ↦ 1) (((f (η i) /
        (1 - F (η i))) * (1 - c)) • x i)) from Finset.sum_congr rfl fun i _ ↦ by
    rw [threeParamPaperInfoPt_eq_smul_elemInfoMatrix c f F (hF0 i).ne'
      (sub_pos.mpr (hF1 i)).ne', smul_smul]]
  exact det_tiltedBlock_three (fun i ↦ div_pos (sub_pos.mpr (hF1 i)) (hF0 i)) _

/-- Repaired **Lemma 3 (`eq:three_para_binary`)** for `threeParamTrueInfo` (`0 ≤ c < 1`). -/
theorem three_para_binary_true {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (f F : ℝ → ℝ)
    (η : Fin 3 → ℝ) (x : Fin 3 → Fin 2 → ℝ) (hF0 : ∀ i : Fin 3, 0 < F (η i))
    (hF1 : ∀ i : Fin 3, F (η i) < 1) :
    (threeParamTrueInfo (fun _ ↦ (1 / 3 : ℝ)) c f F η x).det = (1 / 27 : ℝ) *
      (∑ i : Fin 3, (1 - F (η i)) / ((1 - c) * (c + (1 - c) * F (η i)))) ^ 3 *
      (tiltedCov (fun _ ↦ (1 / 3 : ℝ)) (fun i ↦ (1 - F (η i)) / ((1 - c) * (c + (1 - c) *
        F (η i)))) (fun i ↦ ((f (η i) / (1 - F (η i))) * (1 - c)) • x i)).det := by
  have hπ : ∀ i, 0 < threeParamProb c F (η i) := fun i ↦
    (threeParamProb_mem_Ioo hc0 hc1 (hF0 i) (hF1 i)).1
  rw [show threeParamTrueInfo (fun _ ↦ (1 / 3 : ℝ)) c f F η x = ∑ i : Fin 3, ((1 / 3 : ℝ) *
      ((1 - F (η i)) / ((1 - c) * threeParamProb c F (η i)))) • elemInfoMatrix (Sum.elim
        (fun _ ↦ 1) (((f (η i) / (1 - F (η i))) * (1 - c)) • x i)) from Finset.sum_congr rfl
    fun i _ ↦ by rw [threeParamTrueInfoPt_eq_smul_elemInfoMatrix c f F (sub_pos.mpr hc1).ne'
      (sub_pos.mpr (hF1 i)).ne' (hπ i).ne', smul_smul]]
  rw [det_tiltedBlock_three (fun i ↦ div_pos (sub_pos.mpr (hF1 i))
    (mul_pos (sub_pos.mpr hc1) (hπ i)))]; simp only [threeParamProb_apply]

/-! ### 4. $D_s$-Optimality Schur Complement and Three-Parameter Equivalence Theorem -/

/-- $D_s$-optimality objective for `c`: the `((), ())` entry of `schurComplement`. -/
noncomputable def dsOptimalityObjective {d : ℕ} (M : Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ) :
    ℝ := schurComplement M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ () ()
theorem dsOptimalityObjective_def {d : ℕ} : @dsOptimalityObjective d =
    fun M ↦ schurComplement M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ () () := by rfl
@[simp] theorem dsOptimalityObjective_apply {d : ℕ}
    (M : Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ) : dsOptimalityObjective M =
    schurComplement M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ () () := by rfl

private lemma fromBlocks_toBlocks_of_isSymm {d : ℕ} {M : Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ}
    (hM : M.IsSymm) : fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᴴ M.toBlocks₂₂ = M := by
  have h21 : M.toBlocks₂₁ = M.toBlocks₁₂ᴴ := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.toBlocks₂₁,
      Matrix.toBlocks₁₂, Matrix.of_apply]; exact (congrFun₂ hM.eq (Sum.inr i) (Sum.inl j)).symm
  rw [← h21, Matrix.fromBlocks_toBlocks]
theorem dsOptimalityObjective_eq_sub_dotProduct {d : ℕ}
    (M : Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ) : dsOptimalityObjective M =
      M (Sum.inl ()) (Sum.inl ()) - (fun j ↦ M (Sum.inl ()) (Sum.inr j)) ⬝ᵥ
        (M.toBlocks₂₂⁻¹ *ᵥ fun j ↦ M (Sum.inl ()) (Sum.inr j)) := by
  rw [dsOptimalityObjective_apply, schurComplement_eq_sub_transpose, Matrix.sub_apply]; congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.toBlocks₁₂, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
theorem det_eq_det_toBlocks₂₂_mul_dsOptimalityObjective {d : ℕ}
    {M : Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ} (hM : M.IsSymm) (hD : IsUnit M.toBlocks₂₂) :
    M.det = M.toBlocks₂₂.det * dsOptimalityObjective M := by
  let _ : Invertible M.toBlocks₂₂ := hD.invertible
  conv_lhs => rw [← fromBlocks_toBlocks_of_isSymm hM]
  rw [det_fromBlocks₂₂]; congr 1; rw [det_unique, dsOptimalityObjective_apply,
    schurComplement_def, (Matrix.inv_eq_right_inv (mul_invOf_self M.toBlocks₂₂)).symm]
theorem dsOptimalityObjective_pos {d : ℕ} {M : Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ}
    (hM : M.PosDef) : 0 < dsOptimalityObjective M := by
  have hS := Matrix.posDef_schurComplement_of_fromBlocks
    ((fromBlocks_toBlocks_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian)).symm ▸ hM)
  simpa only [dsOptimalityObjective_apply, dotProduct, Fintype.univ_punit, Finset.sum_singleton,
    star_trivial, Matrix.mulVec, one_mul, mul_one] using
    hS.dotProduct_mulVec_pos (x := fun _ : Unit ↦ (1 : ℝ)) (fun h ↦ one_ne_zero (congrFun h ()))
open scoped MatrixOrder in
theorem dsOptimalityObjective_mono {d : ℕ} {M₁ M₂ : Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ}
    (hM₁ : M₁.PosDef) (hM₂ : M₂.PosDef) (hle : M₁ ≤ M₂) :
    dsOptimalityObjective M₁ ≤ dsOptimalityObjective M₂ := by
  have h₁ := Matrix.isHermitian_iff_isSymm.mp hM₁.isHermitian
  have h₂ := Matrix.isHermitian_iff_isSymm.mp hM₂.isHermitian
  have hf₁ := fromBlocks_toBlocks_of_isSymm h₁; have hf₂ := fromBlocks_toBlocks_of_isSymm h₂
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hf₁ hf₂; rw [← hf₁, ← hf₂] at hle
  exact sub_nonneg.mp ((Matrix.le_iff.mp (Matrix.PosDef.schurComplement_real_le_of_fromBlocks_le
    (hM₁.submatrix Sum.inr_injective) (hM₂.submatrix Sum.inr_injective)
    (hf₁.symm ▸ h₁) (hf₂.symm ▸ h₂) hle)).diag_nonneg (i := ()))
private lemma matrix_inv_smul {n : Type*} [Fintype n] [DecidableEq n] {r : ℝ} (hr : r ≠ 0)
    (D : Matrix n n ℝ) : (r • D)⁻¹ = r⁻¹ • D⁻¹ := by
  by_cases hD : IsUnit D.det
  · exact Matrix.inv_eq_right_inv <| by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hr, one_smul, Matrix.mul_nonsing_inv D hD]
  · have hrD : ¬ IsUnit (r • D).det := fun h ↦ hD <| by
      rw [det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff] at h; exact isUnit_iff_ne_zero.mpr h.2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hrD, Matrix.nonsing_inv_apply_not_isUnit _ hD,
      smul_zero]
private lemma dsOptimalityObjective_smul {d : ℕ} {r : ℝ} (hr : r ≠ 0)
    (M : Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ) :
    dsOptimalityObjective (r • M) = r * dsOptimalityObjective M := by
  rw [dsOptimalityObjective_eq_sub_dotProduct, dsOptimalityObjective_eq_sub_dotProduct,
    Matrix.smul_apply, smul_eq_mul, show (fun j ↦ (r • M) (Sum.inl ()) (Sum.inr j)) = r •
      fun j ↦ M (Sum.inl ()) (Sum.inr j) from rfl, show (r • M).toBlocks₂₂ = r • M.toBlocks₂₂
      from rfl, matrix_inv_smul hr, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc r r⁻¹,
    mul_inv_cancel₀ hr, one_mul, mul_sub]
private lemma dsOptimalityObjective_sum_regVec_aux {k d : ℕ} (p q : Fin k → ℝ) {c : ℝ}
    (hc : c ≠ 1) (f F : ℝ → ℝ) (η : Fin k → ℝ) (x : Fin k → Fin d → ℝ)
    (hF1 : ∀ i, 1 - F (η i) ≠ 0) :
    let b₀ : Fin d → ℝ := ∑ i, (p i * (f (η i) / q i)) • x i
    let D₀ := ∑ i, (p i * (f (η i) ^ 2 / (q i * (1 - F (η i))))) • elemInfoMatrix (x i)
    dsOptimalityObjective (∑ i, (p i * (q i * (1 - F (η i)))⁻¹) •
        elemInfoMatrix (threeParamRegVec c f F (η i) (x i))) =
      (∑ i, p i * ((1 - F (η i)) / q i)) - b₀ ⬝ᵥ (D₀⁻¹ *ᵥ b₀) := by
  dsimp only; have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  set M := ∑ i, (p i * (q i * (1 - F (η i)))⁻¹) •
    elemInfoMatrix (threeParamRegVec c f F (η i) (x i))
  set b₀ := ∑ i, (p i * (f (η i) / q i)) • x i
  set D₀ := ∑ i, (p i * (f (η i) ^ 2 / (q i * (1 - F (η i))))) • elemInfoMatrix (x i)
  have ht : ∀ i, p i * (q i * (1 - F (η i)))⁻¹ * (1 - F (η i)) = p i / q i := fun i ↦ by
    by_cases hq : q i = 0 <;> [simp [hq]; field_simp [hq, hF1 i]]
  rw [dsOptimalityObjective_eq_sub_dotProduct]; congr 1
  · simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, elemInfoMatrix_apply,
      threeParamRegVec_apply, Sum.elim_inl]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ht i]; ring
  · have h12 : (fun j ↦ M (Sum.inl ()) (Sum.inr j)) = (1 - c) • b₀ := by
      ext j; simp only [M, b₀, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_apply, elemInfoMatrix_apply, threeParamRegVec_apply, Sum.elim_inl,
        Sum.elim_inr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc (p i * _), ht i]; ring
    have h22 : M.toBlocks₂₂ = (1 - c) ^ 2 • D₀ := by
      ext r s; simp only [M, D₀, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, elemInfoMatrix_apply, threeParamRegVec_apply,
        Sum.elim_inr, Finset.mul_sum, div_eq_mul_inv]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h12, h22, matrix_inv_smul (pow_ne_zero 2 h1c), Matrix.smul_mulVec, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp [h1c]

/-- Explicit $D_s$-optimality Schur complement for `threeParamPaperInfo` (`c ≠ 1`), with
weights `p i` restored in all blocks. -/
theorem dsOptimalityObjective_threeParamPaperInfo {k d : ℕ} (p : Fin k → ℝ) {c : ℝ} (hc : c ≠ 1)
    (f F : ℝ → ℝ) (η : Fin k → ℝ) (x : Fin k → Fin d → ℝ) (hF1 : ∀ i, 1 - F (η i) ≠ 0) :
    let b₀ : Fin d → ℝ := ∑ i, (p i * (f (η i) / F (η i))) • x i
    let D₀ := ∑ i, (p i * (f (η i) ^ 2 / (F (η i) * (1 - F (η i))))) • elemInfoMatrix (x i)
    dsOptimalityObjective (threeParamPaperInfo p c f F η x) =
      (∑ i, p i * ((1 - F (η i)) / F (η i))) - b₀ ⬝ᵥ (D₀⁻¹ *ᵥ b₀) := by
  rw [show threeParamPaperInfo p c f F η x = ∑ i, (p i * (F (η i) * (1 - F (η i)))⁻¹) •
      elemInfoMatrix (threeParamRegVec c f F (η i) (x i)) by
    simp [threeParamPaperInfo_apply, threeParamPaperInfoPt_apply, smul_smul]]
  exact dsOptimalityObjective_sum_regVec_aux p (fun i ↦ F (η i)) hc f F η x hF1

/-- Explicit $D_s$-optimality Schur complement for `threeParamTrueInfo` (`c ≠ 1`). -/
theorem dsOptimalityObjective_threeParamTrueInfo {k d : ℕ} (p : Fin k → ℝ) {c : ℝ} (hc : c ≠ 1)
    (f F : ℝ → ℝ) (η : Fin k → ℝ) (x : Fin k → Fin d → ℝ) (hF1 : ∀ i, 1 - F (η i) ≠ 0) :
    let π := fun i ↦ threeParamProb c F (η i)
    let b₀ : Fin d → ℝ := ∑ i, (p i * (f (η i) / π i)) • x i
    let D₀ := ∑ i, (p i * (f (η i) ^ 2 / (π i * (1 - F (η i))))) • elemInfoMatrix (x i)
    dsOptimalityObjective (threeParamTrueInfo p c f F η x) =
      (1 - c)⁻¹ * ((∑ i, p i * ((1 - F (η i)) / π i)) - b₀ ⬝ᵥ (D₀⁻¹ *ᵥ b₀)) := by
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc.symm
  rw [show threeParamTrueInfo p c f F η x = (1 - c)⁻¹ • ∑ i, (p i * (threeParamProb c F (η i) *
      (1 - F (η i)))⁻¹) • elemInfoMatrix (threeParamRegVec c f F (η i) (x i)) from by
    rw [threeParamTrueInfo_apply, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [threeParamTrueInfoPt_apply, one_sub_threeParamProb, smul_smul, smul_smul]; congr 1
      simp only [mul_inv_rev]; ring]
  rw [dsOptimalityObjective_smul (inv_ne_zero h1c)]
  exact congrArg ((1 - c)⁻¹ * ·)
    (dsOptimalityObjective_sum_regVec_aux p (fun i ↦ threeParamProb c F (η i)) hc f F η x hF1)

/-- Properly normalized `(d + 1)`-vector `u = √w • (1 - F η, (1 - c) * f η • x)`. -/
noncomputable def threeParamScoreVec {d : ℕ} (w c : ℝ) (f F : ℝ → ℝ) (η : ℝ) (x : Fin d → ℝ) :
    Unit ⊕ Fin d → ℝ := Real.sqrt w • threeParamRegVec c f F η x
theorem threeParamScoreVec_def {d : ℕ} : @threeParamScoreVec d =
    fun w c f F η x ↦ Real.sqrt w • threeParamRegVec c f F η x := by rfl
@[simp] theorem threeParamScoreVec_apply {d : ℕ} (w c : ℝ) (f F : ℝ → ℝ) (η : ℝ) (x : Fin d → ℝ) :
    threeParamScoreVec w c f F η x = Real.sqrt w • threeParamRegVec c f F η x := by rfl

/-- True scalar Fisher weight `(π(1 - π))⁻¹` for `π = threeParamProb c F (η z)`. -/
noncomputable def threeParamTrueWeight {X : Type*} (c : ℝ) (F : ℝ → ℝ) (η : X → ℝ) (z : X) : ℝ :=
  (threeParamProb c F (η z) * (1 - threeParamProb c F (η z)))⁻¹
theorem threeParamTrueWeight_def {X : Type*} : @threeParamTrueWeight X =
    fun c F η z ↦ (threeParamProb c F (η z) * (1 - threeParamProb c F (η z)))⁻¹ := by rfl
@[simp] theorem threeParamTrueWeight_apply {X : Type*} (c : ℝ) (F : ℝ → ℝ) (η : X → ℝ) (z : X) :
    threeParamTrueWeight c F η z =
      (threeParamProb c F (η z) * (1 - threeParamProb c F (η z)))⁻¹ := by rfl
theorem threeParamTrueWeight_nonneg {X : Type*} {c : ℝ} {F : ℝ → ℝ} {η : X → ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hF0 : ∀ z, 0 ≤ F (η z)) (hF1 : ∀ z, F (η z) ≤ 1) (z : X) :
    0 ≤ threeParamTrueWeight c F η z := by
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc1.le
  rw [threeParamTrueWeight_apply, one_sub_threeParamProb]
  exact inv_nonneg.mpr (mul_nonneg (add_nonneg hc0 (mul_nonneg h1c (hF0 z)))
    (mul_nonneg h1c (sub_nonneg.mpr (hF1 z))))

/-- Repaired `(d + 1)`-parameter sensitivity function `uᵀ M(ξ)⁻¹ u - (d + 1)`. -/
noncomputable def threeParamSensitivity {X : Type*} {d : ℕ} (w : X → ℝ) (c : ℝ) (f F : ℝ → ℝ)
    (η : X → ℝ) (x : X → Fin d → ℝ) (ξ : DiscreteDesign X) (z : X) : ℝ :=
  let u := threeParamScoreVec (w z) c f F (η z) (x z)
  u ⬝ᵥ ((binaryInfoMatrix w (fun y ↦ threeParamRegVec c f F (η y) (x y)) ξ)⁻¹ *ᵥ u) - (d + 1 : ℝ)
theorem threeParamSensitivity_def {X : Type*} {d : ℕ} : @threeParamSensitivity X d =
    fun w c f F η x ξ z ↦ threeParamScoreVec (w z) c f F (η z) (x z) ⬝ᵥ
      ((binaryInfoMatrix w (fun y ↦ threeParamRegVec c f F (η y) (x y)) ξ)⁻¹ *ᵥ
        threeParamScoreVec (w z) c f F (η z) (x z)) - ((d : ℝ) + 1) := by rfl
@[simp] theorem threeParamSensitivity_apply {X : Type*} {d : ℕ} (w : X → ℝ) (c : ℝ)
    (f F : ℝ → ℝ) (η : X → ℝ) (x : X → Fin d → ℝ) (ξ : DiscreteDesign X) (z : X) :
    threeParamSensitivity w c f F η x ξ z = threeParamScoreVec (w z) c f F (η z) (x z) ⬝ᵥ
      ((binaryInfoMatrix w (fun y ↦ threeParamRegVec c f F (η y) (x y)) ξ)⁻¹ *ᵥ
        threeParamScoreVec (w z) c f F (η z) (x z)) - ((d : ℝ) + 1) := by rfl
theorem threeParamSensitivity_eq_sensitivity {X : Type*} {d : ℕ} (w : X → ℝ) (c : ℝ)
    (f F : ℝ → ℝ) (η : X → ℝ) (x : X → Fin d → ℝ) (ξ : DiscreteDesign X) {z : X}
    (hw : 0 ≤ w z) : threeParamSensitivity w c f F η x ξ z =
      sensitivity w (fun y ↦ threeParamRegVec c f F (η y) (x y)) ξ z := by
  rw [threeParamSensitivity_apply, threeParamScoreVec_apply, sensitivity_apply,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt hw]; simp [Fintype.card_sum, Fintype.card_fin, add_comm]
private lemma threeParamScoreVec_eq_binaryRegressor {X : Type*} {d : ℕ} (w : X → ℝ) (c : ℝ)
    (f F : ℝ → ℝ) (η : X → ℝ) (x : X → Fin d → ℝ) :
    (fun z ↦ threeParamScoreVec (w z) c f F (η z) (x z)) =
      binaryRegressor w (fun y ↦ threeParamRegVec c f F (η y) (x y)) := by
  ext z i; simp [threeParamScoreVec_apply, binaryRegressor_apply]

/-- **Three-parameter equivalence theorem** (repaired with `d + 1` and normalized `u`). -/
theorem threeParam_equivalence_theorem {X : Type*} {d : ℕ} (w : X → ℝ) (c : ℝ) (f F : ℝ → ℝ)
    (η : X → ℝ) (x : X → Fin d → ℝ) (ξ_star : DiscreteDesign X) (hw : ∀ z, 0 ≤ w z)
    (hpos : (infoMatrix (fun z ↦ threeParamScoreVec (w z) c f F (η z) (x z)) ξ_star).PosDef) :
    IsLocallyDOptimal (fun z ↦ threeParamScoreVec (w z) c f F (η z) (x z)) ξ_star ↔
      ∀ z : X, threeParamSensitivity w c f F η x ξ_star z ≤ 0 := by
  have hscore := threeParamScoreVec_eq_binaryRegressor w c f F η x
  rw [hscore, equivalence_theorem w _ ξ_star hw
    (by rw [binaryInfoMatrix_apply, ← hscore]; exact hpos)]
  exact forall_congr' fun z ↦ by
    rw [threeParamSensitivity_eq_sensitivity w c f F η x ξ_star (hw z)]
theorem threeParamSensitivity_eq_zero_of_mem_support {X : Type*} {d : ℕ} (w : X → ℝ) (c : ℝ)
    (f F : ℝ → ℝ) (η : X → ℝ) (x : X → Fin d → ℝ) (ξ_star : DiscreteDesign X)
    (hw : ∀ z, 0 ≤ w z) (hopt : IsLocallyDOptimal
      (fun z ↦ threeParamScoreVec (w z) c f F (η z) (x z)) ξ_star) :
    ∀ z ∈ ξ_star.support, threeParamSensitivity w c f F η x ξ_star z = 0 := by
  rw [threeParamScoreVec_eq_binaryRegressor] at hopt
  intro z hz; rw [threeParamSensitivity_eq_sensitivity w c f F η x ξ_star (hw z)]
  exact sensitivity_eq_zero_of_mem_support w _ ξ_star hw hopt z hz

/-! ### 5. Joint Non-Vacuity Witness: Three-Parameter Logit Model -/

private lemma threeParamTrueInfo_posDef_of_ker {k d : ℕ} {p : Fin k → ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) {f F : ℝ → ℝ} {η : Fin k → ℝ} {x : Fin k → Fin d → ℝ} (hp : ∀ i, 0 < p i)
    (hF0 : ∀ i, 0 < F (η i)) (hF1 : ∀ i, F (η i) < 1) (hker : ∀ w : Unit ⊕ Fin d → ℝ,
      (∀ i : Fin k, w ⬝ᵥ threeParamRegVec c f F (η i) (x i) = 0) → w = 0) :
    (threeParamTrueInfo p c f F η x).PosDef := by
  let α := fun i ↦ p i * (threeParamProb c F (η i) * (1 - threeParamProb c F (η i)))⁻¹
  have hα : ∀ i, 0 < α i := fun i ↦ mul_pos (hp i) <| inv_pos.mpr <|
    have hπ := threeParamProb_mem_Ioo hc0 hc1 (hF0 i) (hF1 i); mul_pos hπ.1 (sub_pos.mpr hπ.2)
  have hHerm : (threeParamTrueInfo p c f F η x).IsHermitian := by
    rw [Matrix.IsHermitian, threeParamTrueInfo_apply, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [threeParamTrueInfoPt_apply,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, star_trivial, star_trivial,
      (elemInfoMatrix_isHermitian _).eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun w hw ↦ ?_
  rw [show star w ⬝ᵥ (threeParamTrueInfo p c f F η x *ᵥ w) =
      ∑ i, α i * (w ⬝ᵥ threeParamRegVec c f F (η i) (x i)) ^ 2 by simp only [star_trivial,
    threeParamTrueInfo_apply, threeParamTrueInfoPt_apply, smul_smul, Matrix.sum_mulVec,
    dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_elemInfoMatrix_mulVec, α]]
  by_contra hle; push Not at hle
  have hnn : ∀ i, 0 ≤ α i * (w ⬝ᵥ threeParamRegVec c f F (η i) (x i)) ^ 2 :=
    fun i ↦ mul_nonneg (hα i).le (sq_nonneg _)
  exact hw <| hker w fun i ↦ sq_eq_zero_iff.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun j _ ↦ hnn j).mp (le_antisymm hle (Finset.sum_nonneg fun j _ ↦ hnn j)) i
      (Finset.mem_univ i))).resolve_left (hα i).ne')

/-- Joint non-vacuity witness for the three-parameter Logit model (`a = 1, b = 0.5, c = 0.1` at
`![0, 0.5, 1]`, weights `1 / 3`): the true Fisher information matrix is positive definite. -/
theorem threeParamLogitWitness_posDef :
    let pts : Fin 3 → ℝ := ![0, (1 / 2 : ℝ), 1]
    let f : ℝ → ℝ := fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t)
    let η : Fin 3 → ℝ := fun i ↦ 1 + (1 / 2 : ℝ) * pts i
    let x : Fin 3 → Fin 2 → ℝ := fun i ↦ ![1, pts i]
    (threeParamTrueInfo (fun _ ↦ (1 / 3 : ℝ)) (1 / 10 : ℝ) f Real.sigmoid η x).PosDef := by
  intro pts f η x
  refine threeParamTrueInfo_posDef_of_ker (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ Real.sigmoid_pos _) (fun _ ↦ Real.sigmoid_lt_one _) fun w hdot0 ↦ ?_
  let w₀ := w (Sum.inl ()); let w₁ := w (Sum.inr 0); let w₂ := w (Sum.inr 1)
  have heq (i : Fin 3) : w₀ * (1 + Real.exp (-η i)) + (9 / 10 : ℝ) * (w₁ + w₂ * pts i) = 0 := by
    have hi := hdot0 i
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_two,
      PUnit.default_eq_unit, threeParamRegVec_apply, Sum.elim_inl, Sum.elim_inr, f, x,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hi
    have h1 := (mul_eq_zero.mp (by linarith : (1 - Real.sigmoid (η i)) * (w₀ + (9 / 10 : ℝ) *
      Real.sigmoid (η i) * (w₁ + w₂ * pts i)) = 0)).resolve_left
        (sub_pos.mpr (Real.sigmoid_lt_one _)).ne'
    rw [Real.sigmoid_def] at h1
    field_simp [(add_pos zero_lt_one (Real.exp_pos _)).ne'] at h1; linarith
  have h0 := heq 0; have h1 := heq 1; have h2 := heq 2
  simp only [η, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  have he : Real.exp (-1) - 2 * Real.exp (-(5 / 4 : ℝ)) + Real.exp (-(3 / 2 : ℝ)) =
      Real.exp (-1) * (1 - Real.exp (-(1 / 4 : ℝ))) ^ 2 := by
    rw [show -(5 / 4 : ℝ) = -1 + -(1 / 4 : ℝ) by norm_num,
      show -(3 / 2 : ℝ) = -1 + (-(1 / 4 : ℝ) + -(1 / 4 : ℝ)) by norm_num]
    simp only [Real.exp_add]; ring
  have hw0 : w₀ = 0 := (mul_eq_zero.mp (by linarith : w₀ * (Real.exp (-1) -
    2 * Real.exp (-(5 / 4 : ℝ)) + Real.exp (-(3 / 2 : ℝ))) = 0)).resolve_right
    (he ▸ mul_pos (Real.exp_pos _) (sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (by norm_num))))).ne'
  rw [hw0, zero_mul, zero_add] at h0 h2
  ext (u | j); · exact hw0
  · fin_cases j <;> [exact (by linarith : w₁ = 0); exact (by linarith : w₂ = 0)]
theorem threeParamLogitWitness_det_pos :
    let pts : Fin 3 → ℝ := ![0, (1 / 2 : ℝ), 1]
    let f : ℝ → ℝ := fun t ↦ Real.sigmoid t * (1 - Real.sigmoid t)
    let η : Fin 3 → ℝ := fun i ↦ 1 + (1 / 2 : ℝ) * pts i
    let x : Fin 3 → Fin 2 → ℝ := fun i ↦ ![1, pts i]
    0 < (threeParamTrueInfo (fun _ ↦ (1 / 3 : ℝ)) (1 / 10 : ℝ) f Real.sigmoid η x).det :=
  threeParamLogitWitness_posDef.det_pos

end Papers.arxiv_2209_13191
