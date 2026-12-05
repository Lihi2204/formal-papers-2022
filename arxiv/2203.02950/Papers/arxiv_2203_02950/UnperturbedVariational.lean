module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tere M-Seara, Mercè Ollé, Óscar Rodríguez,
   Jaume Soler, "Generalised analytical results on $n$-ejection-collision orbits in the RTBP.
   Analysis of bifurcations", arXiv:2203.02950, https://arxiv.org/abs/2203.02950, DOI:
   https://doi.org/10.1007/s00332-022-09873-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02950.UnperturbedFlow
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Unperturbed Variational Equations, Weighted Norms, and Fundamental Matrix

Formalizes the linearization $D\bm{\mathcal{F}}_0$ of the unperturbed synodic Levi-Civita vector
field, the weighted Banach space norm $\|\cdot\|_\chi$ and contraction principle on closed balls,
and the closed-form fundamental matrix $X(\theta_0, \hat{\mathcal{T}})$ together with its exact
twisted-symplectic inverse $X^{-1}(\theta_0, \hat{\mathcal{T}})$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_02950.unpertDF0Mat`, `Papers.arxiv_2203_02950.unpertDF0`,
  `Papers.arxiv_2203_02950.hasFDerivAt_unpertF0`,
  `Papers.arxiv_2203_02950.unpertDF0_phaseRot`,
  `Papers.arxiv_2203_02950.unpertDF0Mat_phaseRot`,
  `Papers.arxiv_2203_02950.continuous_unpertDF0_comp`.
- `Papers.arxiv_2203_02950.weightedStateNorm`, `Papers.arxiv_2203_02950.weightedSupNorm`,
  `Papers.arxiv_2203_02950.exists_fixedPoint_weightedSupNorm_ball`.
- `Papers.arxiv_2203_02950.harmonicFundMat`, `Papers.arxiv_2203_02950.harmonicFundMatInv`,
  `Papers.arxiv_2203_02950.unpertAuxA0`, `Papers.arxiv_2203_02950.unpertFundMat0`,
  `Papers.arxiv_2203_02950.unpertFundMat`, `Papers.arxiv_2203_02950.symplecticJ4`,
  `Papers.arxiv_2203_02950.twistedSymplecticMat`, `Papers.arxiv_2203_02950.unpertFundMatInv`,
  `Papers.arxiv_2203_02950.hasDerivAt_unpertFundMat`,
  `Papers.arxiv_2203_02950.hasDerivAt_unpertFundMat_mulVec`,
  `Papers.arxiv_2203_02950.unpertFundMat_transpose_twistedSymplectic`,
  `Papers.arxiv_2203_02950.unpertFundMatInv_mul_unpertFundMat`,
  `Papers.arxiv_2203_02950.unpertFundMat_mul_unpertFundMatInv`,
  `Papers.arxiv_2203_02950.hasDerivAt_unpertFundMatInv`.

## Source correspondence

From `main.tex` (`arXiv:2203.02950v1`):
- Section 7 (`main.tex:1370–1499`): `\eqref{eq:u1sysV2}`, `\eqref{eq:u1sysV2linear}`,
  `\eqref{eq:norm}`, `weightedStateNorm`, `weightedSupNorm`,
  `exists_fixedPoint_weightedSupNorm_ball`.
- Appendix B Lemma 8 (, `main.tex:2009–2126`) and Appendix C (`main.tex:2579–2772`):
  `harmonicFundMat`, `harmonicFundMatInv`, `unpertAuxA0`, `unpertFundMat`, `unpertFundMatInv`,
  `hasDerivAt_unpertFundMat`, `unpertFundMatInv_mul_unpertFundMat`.

## Formalization Notes

None (minor typographical misprints in Appendix C display formulas at `main.tex:2618` and
`main.tex:2711` do not affect the statement or proof of Lemma 8).
-/

public section

namespace Papers.arxiv_2203_02950

open scoped Matrix

noncomputable section

/-! ### 1. Linearization `unpertDF0` and rotation equivariance -/

/-- Explicit `4 × 4` Jacobian matrix of `unpertF0 n ξ` at state `z`. -/
@[expose] def unpertDF0Mat (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r2 := z 0 ^ 2 + z 1 ^ 2
  Matrix.of
    ![![0, 0, 1, 0],
      ![0, 0, 0, 1],
      ![-(n : ℝ) ^ 2 + 16 * z 0 * z 3 * ξ ^ 3 + (12 * r2 ^ 2 + 48 * r2 * z 0 ^ 2) * ξ ^ 6,
        16 * z 1 * z 3 * ξ ^ 3 + 48 * r2 * z 0 * z 1 * ξ ^ 6, 0, 8 * r2 * ξ ^ 3],
      ![-16 * z 0 * z 2 * ξ ^ 3 + 48 * r2 * z 0 * z 1 * ξ ^ 6,
        -(n : ℝ) ^ 2 - 16 * z 1 * z 2 * ξ ^ 3 + (12 * r2 ^ 2 + 48 * r2 * z 1 ^ 2) * ξ ^ 6,
        -8 * r2 * ξ ^ 3, 0]]

theorem unpertDF0Mat_def (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) : unpertDF0Mat n ξ z =
    let r2 := z 0 ^ 2 + z 1 ^ 2
    Matrix.of
      ![![0, 0, 1, 0],
        ![0, 0, 0, 1],
        ![-(n : ℝ) ^ 2 + 16 * z 0 * z 3 * ξ ^ 3 + (12 * r2 ^ 2 + 48 * r2 * z 0 ^ 2) * ξ ^ 6,
          16 * z 1 * z 3 * ξ ^ 3 + 48 * r2 * z 0 * z 1 * ξ ^ 6, 0, 8 * r2 * ξ ^ 3],
        ![-16 * z 0 * z 2 * ξ ^ 3 + 48 * r2 * z 0 * z 1 * ξ ^ 6,
          -(n : ℝ) ^ 2 - 16 * z 1 * z 2 * ξ ^ 3 + (12 * r2 ^ 2 + 48 * r2 * z 1 ^ 2) * ξ ^ 6,
          -8 * r2 * ξ ^ 3, 0]] := rfl

@[simp] theorem unpertDF0Mat_mulVec_zero (n : ℕ) (ξ : ℝ) (z h : Fin 4 → ℝ) :
    (unpertDF0Mat n ξ z *ᵥ h) 0 = h 2 := by
  simp [unpertDF0Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp] theorem unpertDF0Mat_mulVec_one (n : ℕ) (ξ : ℝ) (z h : Fin 4 → ℝ) :
    (unpertDF0Mat n ξ z *ᵥ h) 1 = h 3 := by
  simp [unpertDF0Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem unpertDF0Mat_mulVec_two (n : ℕ) (ξ : ℝ) (z h : Fin 4 → ℝ) :
    (unpertDF0Mat n ξ z *ᵥ h) 2 =
      (-(n : ℝ) ^ 2 + 16 * z 0 * z 3 * ξ ^ 3 +
          (12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 + 48 * (z 0 ^ 2 + z 1 ^ 2) * z 0 ^ 2) * ξ ^ 6) * h 0 +
        (16 * z 1 * z 3 * ξ ^ 3 + 48 * (z 0 ^ 2 + z 1 ^ 2) * z 0 * z 1 * ξ ^ 6) * h 1 +
        8 * (z 0 ^ 2 + z 1 ^ 2) * ξ ^ 3 * h 3 := by
  simp [unpertDF0Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem unpertDF0Mat_mulVec_three (n : ℕ) (ξ : ℝ) (z h : Fin 4 → ℝ) :
    (unpertDF0Mat n ξ z *ᵥ h) 3 =
      (-16 * z 0 * z 2 * ξ ^ 3 + 48 * (z 0 ^ 2 + z 1 ^ 2) * z 0 * z 1 * ξ ^ 6) * h 0 +
        (-(n : ℝ) ^ 2 - 16 * z 1 * z 2 * ξ ^ 3 +
          (12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 + 48 * (z 0 ^ 2 + z 1 ^ 2) * z 1 ^ 2) * ξ ^ 6) * h 1 -
        8 * (z 0 ^ 2 + z 1 ^ 2) * ξ ^ 3 * h 2 := by
  simp [unpertDF0Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

/-- Fréchet derivative of `unpertF0 n ξ` at `z` as a continuous linear map on `Fin 4 → ℝ`. -/
@[expose] def unpertDF0 (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  (unpertDF0Mat n ξ z).mulVecLin.toContinuousLinearMap

theorem unpertDF0_def (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    unpertDF0 n ξ z = (unpertDF0Mat n ξ z).mulVecLin.toContinuousLinearMap := rfl

@[simp] theorem unpertDF0_apply (n : ℕ) (ξ : ℝ) (z h : Fin 4 → ℝ) :
    unpertDF0 n ξ z h = unpertDF0Mat n ξ z *ᵥ h := rfl

theorem unpertDF0_apply_zero (n : ℕ) (ξ : ℝ) (z h : Fin 4 → ℝ) :
    unpertDF0 n ξ z h 0 = h 2 := by simp

theorem unpertDF0_apply_one (n : ℕ) (ξ : ℝ) (z h : Fin 4 → ℝ) :
    unpertDF0 n ξ z h 1 = h 3 := by simp

theorem unpertDF0_apply_two (n : ℕ) (ξ : ℝ) (z h : Fin 4 → ℝ) :
    unpertDF0 n ξ z h 2 =
      (-(n : ℝ) ^ 2 + 16 * z 0 * z 3 * ξ ^ 3 +
          (12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 + 48 * (z 0 ^ 2 + z 1 ^ 2) * z 0 ^ 2) * ξ ^ 6) * h 0 +
        (16 * z 1 * z 3 * ξ ^ 3 + 48 * (z 0 ^ 2 + z 1 ^ 2) * z 0 * z 1 * ξ ^ 6) * h 1 +
        8 * (z 0 ^ 2 + z 1 ^ 2) * ξ ^ 3 * h 3 :=
  unpertDF0Mat_mulVec_two n ξ z h

theorem unpertDF0_apply_three (n : ℕ) (ξ : ℝ) (z h : Fin 4 → ℝ) :
    unpertDF0 n ξ z h 3 =
      (-16 * z 0 * z 2 * ξ ^ 3 + 48 * (z 0 ^ 2 + z 1 ^ 2) * z 0 * z 1 * ξ ^ 6) * h 0 +
        (-(n : ℝ) ^ 2 - 16 * z 1 * z 2 * ξ ^ 3 +
          (12 * (z 0 ^ 2 + z 1 ^ 2) ^ 2 + 48 * (z 0 ^ 2 + z 1 ^ 2) * z 1 ^ 2) * ξ ^ 6) * h 1 -
        8 * (z 0 ^ 2 + z 1 ^ 2) * ξ ^ 3 * h 2 :=
  unpertDF0Mat_mulVec_three n ξ z h

/-- Continuity of `x ↦ unpertDF0 n ξ (f x) (g x)` for continuous state curves `f` and `g`. -/
theorem continuous_unpertDF0_comp {X : Type*} [TopologicalSpace X] (n : ℕ) (ξ : ℝ)
    {f g : X → (Fin 4 → ℝ)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ unpertDF0 n ξ (f x) (g x)) := by
  have hfc : ∀ j : Fin 4, Continuous (fun x ↦ f x j) := continuous_pi_iff.mp hf
  have hgc : ∀ j : Fin 4, Continuous (fun x ↦ g x j) := continuous_pi_iff.mp hg
  rw [continuous_pi_iff]; intro i; fin_cases i
  · change Continuous (fun x ↦ unpertDF0 n ξ (f x) (g x) 0)
    simp only [unpertDF0_apply, unpertDF0Mat_mulVec_zero]; exact hgc 2
  · change Continuous (fun x ↦ unpertDF0 n ξ (f x) (g x) 1)
    simp only [unpertDF0_apply, unpertDF0Mat_mulVec_one]; exact hgc 3
  · change Continuous (fun x ↦ unpertDF0 n ξ (f x) (g x) 2)
    simp only [unpertDF0_apply_two]; fun_prop
  · change Continuous (fun x ↦ unpertDF0 n ξ (f x) (g x) 3)
    simp only [unpertDF0_apply_three]; fun_prop

/-- Fréchet differentiability of `unpertF0 n ξ` at every state `z`. -/
theorem hasFDerivAt_unpertF0 (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    HasFDerivAt (unpertF0 n ξ) (unpertDF0 n ξ z) z := by
  have hp : ∀ i : Fin 4,
      HasFDerivAt (fun w : Fin 4 → ℝ ↦ w i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i) z :=
    fun i ↦ hasFDerivAt_apply i z
  have hr2 := ((hp 0).pow 2).add ((hp 1).pow 2)
  have hf2 := ((((hp 0).const_mul (-(n : ℝ) ^ 2)).add
    (((hr2.mul (hp 3)).const_mul 8).mul_const (ξ ^ 3))).add
    ((((hr2.pow 2).mul (hp 0)).const_mul 12).mul_const (ξ ^ 6)))
  have hf3 := ((((hp 1).const_mul (-(n : ℝ) ^ 2)).sub
    (((hr2.mul (hp 2)).const_mul 8).mul_const (ξ ^ 3))).add
    ((((hr2.pow 2).mul (hp 1)).const_mul 12).mul_const (ξ ^ 6)))
  rw [hasFDerivAt_pi']; intro i; fin_cases i
  · exact (hp 2).congr_fderiv (by ext h; simp)
  · exact (hp 3).congr_fderiv (by ext h; simp)
  · change HasFDerivAt (fun w ↦ unpertF0 n ξ w 2)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).comp (unpertDF0 n ξ z)) z
    exact (hf2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by dsimp; simp; ring)).congr_fderiv
      (by ext h; simp [unpertDF0Mat_mulVec_two]; ring)
  · change HasFDerivAt (fun w ↦ unpertF0 n ξ w 3)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).comp (unpertDF0 n ξ z)) z
    exact (hf3.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by dsimp; simp; ring)).congr_fderiv
      (by ext h; simp [unpertDF0Mat_mulVec_three]; ring)

/-- Rotation equivariance of `unpertDF0`. -/
theorem unpertDF0_phaseRot (n : ℕ) (ξ θ : ℝ) (z h : Fin 4 → ℝ) :
    unpertDF0 n ξ (phaseRot θ z) (phaseRot θ h) = phaseRot θ (unpertDF0 n ξ z h) := by
  have hr := phaseRot_sq_zero_add_one θ z
  have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  have hc3 : Real.cos θ ^ 3 = Real.cos θ * (1 - Real.sin θ ^ 2) := by
    linear_combination Real.cos θ * hc2
  ext i; fin_cases i
  · simp
  · simp
  · change unpertDF0 n ξ (phaseRot θ z) (phaseRot θ h) 2 = phaseRot θ (unpertDF0 n ξ z h) 2
    rw [unpertDF0_apply_two, hr]
    simp only [phaseRot_apply_two, unpertDF0_apply_two, unpertDF0_apply_three,
      phaseRot_apply_zero, phaseRot_apply_one, phaseRot_apply_three]
    ring_nf; simp only [hc3, hc2]; ring
  · change unpertDF0 n ξ (phaseRot θ z) (phaseRot θ h) 3 = phaseRot θ (unpertDF0 n ξ z h) 3
    rw [unpertDF0_apply_three, hr]
    simp only [phaseRot_apply_three, unpertDF0_apply_two, unpertDF0_apply_three,
      phaseRot_apply_zero, phaseRot_apply_one, phaseRot_apply_two]
    ring_nf; simp only [hc3, hc2]; ring

/-- Matrix equivariance of `unpertDF0Mat` under `phaseRotMat`. -/
theorem unpertDF0Mat_phaseRot (n : ℕ) (ξ θ : ℝ) (z : Fin 4 → ℝ) :
    unpertDF0Mat n ξ (phaseRot θ z) * phaseRotMat θ = phaseRotMat θ * unpertDF0Mat n ξ z :=
  Matrix.mulVec_injective <| funext fun h ↦ by
    rw [← Matrix.mulVec_mulVec, phaseRotMat_mulVec, ← unpertDF0_apply, unpertDF0_phaseRot,
      ← phaseRotMat_mulVec, unpertDF0_apply, Matrix.mulVec_mulVec]

/-! ### 2. Weighted state and function-space norms -/

/-- Pointwise weighted state norm `n |z 0| + n |z 1| + |z 2| + |z 3|`. -/
@[expose] def weightedStateNorm (n : ℕ) (z : Fin 4 → ℝ) : ℝ :=
  (n : ℝ) * |z 0| + (n : ℝ) * |z 1| + |z 2| + |z 3|

theorem weightedStateNorm_def (n : ℕ) (z : Fin 4 → ℝ) :
    weightedStateNorm n z = (n : ℝ) * |z 0| + (n : ℝ) * |z 1| + |z 2| + |z 3| := rfl

/-- Weighted supremum norm on `Set.Icc 0 T_max`. -/
@[expose] def weightedSupNorm (n : ℕ) (T_max : ℝ) (U : ℝ → (Fin 4 → ℝ)) : ℝ :=
  sSup ((fun T ↦ weightedStateNorm n (U T)) '' Set.Icc 0 T_max)

theorem weightedSupNorm_def (n : ℕ) (T_max : ℝ) (U : ℝ → (Fin 4 → ℝ)) :
    weightedSupNorm n T_max U = sSup ((fun T ↦ weightedStateNorm n (U T)) '' Set.Icc 0 T_max) := rfl

theorem weightedStateNorm_nonneg (n : ℕ) (z : Fin 4 → ℝ) : 0 ≤ weightedStateNorm n z := by
  rw [weightedStateNorm]; positivity

@[simp] theorem weightedStateNorm_zero (n : ℕ) : weightedStateNorm n 0 = 0 := by
  simp [weightedStateNorm]

@[simp] theorem weightedStateNorm_neg (n : ℕ) (z : Fin 4 → ℝ) :
    weightedStateNorm n (-z) = weightedStateNorm n z := by
  simp [weightedStateNorm]

theorem weightedStateNorm_add_le (n : ℕ) (z₁ z₂ : Fin 4 → ℝ) :
    weightedStateNorm n (z₁ + z₂) ≤ weightedStateNorm n z₁ + weightedStateNorm n z₂ := by
  simp only [weightedStateNorm, Pi.add_apply]
  have h0 := mul_le_mul_of_nonneg_left (abs_add_le (z₁ 0) (z₂ 0)) (Nat.cast_nonneg n)
  have h1 := mul_le_mul_of_nonneg_left (abs_add_le (z₁ 1) (z₂ 1)) (Nat.cast_nonneg n)
  linarith [abs_add_le (z₁ 2) (z₂ 2), abs_add_le (z₁ 3) (z₂ 3)]

theorem weightedStateNorm_sub_le (n : ℕ) (z₁ z₂ : Fin 4 → ℝ) :
    weightedStateNorm n (z₁ - z₂) ≤ weightedStateNorm n z₁ + weightedStateNorm n z₂ := by
  simpa [sub_eq_add_neg] using weightedStateNorm_add_le n z₁ (-z₂)

theorem weightedStateNorm_smul (n : ℕ) (c : ℝ) (z : Fin 4 → ℝ) :
    weightedStateNorm n (c • z) = |c| * weightedStateNorm n z := by
  simp only [weightedStateNorm, Pi.smul_apply, smul_eq_mul, abs_mul]; ring

theorem weightedStateNorm_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {z : Fin 4 → ℝ} :
    weightedStateNorm n z = 0 ↔ z = 0 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact weightedStateNorm_zero n⟩
  rw [weightedStateNorm] at h
  have h0 : |z 0| = 0 := by
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2), abs_nonneg (z 3)]
  have h1 : |z 1| = 0 := by
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2), abs_nonneg (z 3)]
  have h2 : |z 2| = 0 := by
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2), abs_nonneg (z 3)]
  have h3 : |z 3| = 0 := by
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2), abs_nonneg (z 3)]
  ext i; fin_cases i <;> exact abs_eq_zero.mp ‹_›

theorem abs_pos_sum_le_weightedStateNorm {n : ℕ} (hn : 1 ≤ n) (z : Fin 4 → ℝ) :
    |z 0| + |z 1| ≤ weightedStateNorm n z / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  rw [le_div_iff₀ hn_pos, weightedStateNorm]
  linarith [abs_nonneg (z 2), abs_nonneg (z 3)]

theorem abs_zero_le_weightedStateNorm {n : ℕ} (hn : 1 ≤ n) (z : Fin 4 → ℝ) :
    |z 0| ≤ weightedStateNorm n z / (n : ℝ) :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (abs_pos_sum_le_weightedStateNorm hn z)

theorem abs_one_le_weightedStateNorm {n : ℕ} (hn : 1 ≤ n) (z : Fin 4 → ℝ) :
    |z 1| ≤ weightedStateNorm n z / (n : ℝ) :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (abs_pos_sum_le_weightedStateNorm hn z)

theorem abs_vel_sum_le_weightedStateNorm (n : ℕ) (z : Fin 4 → ℝ) :
    |z 2| + |z 3| ≤ weightedStateNorm n z := by
  rw [weightedStateNorm]
  linarith [mul_nonneg (Nat.cast_nonneg n) (abs_nonneg (z 0)),
    mul_nonneg (Nat.cast_nonneg n) (abs_nonneg (z 1))]

theorem abs_two_le_weightedStateNorm (n : ℕ) (z : Fin 4 → ℝ) : |z 2| ≤ weightedStateNorm n z :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (abs_vel_sum_le_weightedStateNorm n z)

theorem abs_three_le_weightedStateNorm (n : ℕ) (z : Fin 4 → ℝ) : |z 3| ≤ weightedStateNorm n z :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (abs_vel_sum_le_weightedStateNorm n z)

theorem weightedStateNorm_phaseRot_le (n : ℕ) (θ : ℝ) (z : Fin 4 → ℝ) :
    weightedStateNorm n (phaseRot θ z) ≤ 2 * weightedStateNorm n z := by
  have hrot : ∀ a b : ℝ, |a * Real.cos θ - b * Real.sin θ| +
      |a * Real.sin θ + b * Real.cos θ| ≤ 2 * (|a| + |b|) := fun a b ↦ by
    have hc := Real.abs_cos_le_one θ; have hs := Real.abs_sin_le_one θ
    have h1 : |a * Real.cos θ - b * Real.sin θ| ≤ |a| + |b| :=
      (abs_sub _ _).trans <| by
        rw [abs_mul, abs_mul]
        nlinarith [mul_le_of_le_one_right (abs_nonneg a) hc,
          mul_le_of_le_one_right (abs_nonneg b) hs]
    have h2 : |a * Real.sin θ + b * Real.cos θ| ≤ |a| + |b| :=
      (abs_add_le _ _).trans <| by
        rw [abs_mul, abs_mul]
        nlinarith [mul_le_of_le_one_right (abs_nonneg a) hs,
          mul_le_of_le_one_right (abs_nonneg b) hc]
    linarith
  have hp := mul_le_mul_of_nonneg_left (hrot (z 0) (z 1)) (Nat.cast_nonneg n)
  have hv := hrot (z 2) (z 3)
  simp only [weightedStateNorm, phaseRot_apply_zero, phaseRot_apply_one, phaseRot_apply_two,
    phaseRot_apply_three]; linarith

theorem continuous_weightedStateNorm_comp {X : Type*} [TopologicalSpace X] (n : ℕ)
    {f : X → (Fin 4 → ℝ)} (hf : Continuous f) :
    Continuous (fun x ↦ weightedStateNorm n (f x)) := by
  unfold weightedStateNorm; fun_prop

theorem continuousOn_weightedStateNorm_comp {X : Type*} [TopologicalSpace X] (n : ℕ)
    {s : Set X} {f : X → (Fin 4 → ℝ)} (hf : ContinuousOn f s) :
    ContinuousOn (fun x ↦ weightedStateNorm n (f x)) s :=
  (continuous_weightedStateNorm_comp n continuous_id).comp_continuousOn hf

theorem weightedSupNorm_nonneg (n : ℕ) (T_max : ℝ) (U : ℝ → (Fin 4 → ℝ)) :
    0 ≤ weightedSupNorm n T_max U :=
  Real.sSup_nonneg fun _ ⟨T, _, hEq⟩ ↦ hEq ▸ weightedStateNorm_nonneg n (U T)

theorem bddAbove_weightedStateNorm_image (n : ℕ) (T_max : ℝ) {U : ℝ → (Fin 4 → ℝ)}
    (hU : ContinuousOn U (Set.Icc 0 T_max)) :
    BddAbove ((fun T ↦ weightedStateNorm n (U T)) '' Set.Icc 0 T_max) :=
  (isCompact_Icc.image_of_continuousOn (continuousOn_weightedStateNorm_comp n hU)).bddAbove

theorem weightedStateNorm_le_weightedSupNorm (n : ℕ) {T_max T : ℝ} {U : ℝ → (Fin 4 → ℝ)}
    (hU : ContinuousOn U (Set.Icc 0 T_max)) (hT : T ∈ Set.Icc 0 T_max) :
    weightedStateNorm n (U T) ≤ weightedSupNorm n T_max U :=
  le_csSup (bddAbove_weightedStateNorm_image n T_max hU) ⟨T, hT, rfl⟩

theorem weightedSupNorm_le_of_forall (n : ℕ) {T_max M : ℝ} (hM : 0 ≤ M) (U : ℝ → (Fin 4 → ℝ))
    (h : ∀ T ∈ Set.Icc 0 T_max, weightedStateNorm n (U T) ≤ M) :
    weightedSupNorm n T_max U ≤ M :=
  Real.sSup_le (fun _ ⟨T, hT, hEq⟩ ↦ hEq ▸ h T hT) hM

theorem weightedSupNorm_le_iff (n : ℕ) {T_max M : ℝ} (hM : 0 ≤ M) {U : ℝ → (Fin 4 → ℝ)}
    (hU : ContinuousOn U (Set.Icc 0 T_max)) :
    weightedSupNorm n T_max U ≤ M ↔ ∀ T ∈ Set.Icc 0 T_max, weightedStateNorm n (U T) ≤ M :=
  ⟨fun hle _ hT ↦ (weightedStateNorm_le_weightedSupNorm n hU hT).trans hle,
    weightedSupNorm_le_of_forall n hM U⟩

@[simp] theorem weightedSupNorm_zero (n : ℕ) (T_max : ℝ) :
    weightedSupNorm n T_max 0 = 0 :=
  le_antisymm (weightedSupNorm_le_of_forall n le_rfl 0 fun _ _ ↦ by simp)
    (weightedSupNorm_nonneg n T_max 0)

theorem weightedSupNorm_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {T_max : ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hU : ContinuousOn U (Set.Icc 0 T_max)) :
    weightedSupNorm n T_max U = 0 ↔ ∀ T ∈ Set.Icc 0 T_max, U T = 0 := by
  refine ⟨fun h0 T hT ↦ ?_, fun h ↦ le_antisymm
    (weightedSupNorm_le_of_forall n le_rfl U fun T hT ↦ by rw [h T hT, weightedStateNorm_zero])
    (weightedSupNorm_nonneg n T_max U)⟩
  have hle := (weightedStateNorm_le_weightedSupNorm n hU hT).trans_eq h0
  exact (weightedStateNorm_eq_zero_iff hn).mp
    (le_antisymm hle (weightedStateNorm_nonneg n (U T)))

theorem weightedSupNorm_congr_on (n : ℕ) (T_max : ℝ) {U₁ U₂ : ℝ → (Fin 4 → ℝ)}
    (heq : Set.EqOn U₁ U₂ (Set.Icc 0 T_max)) :
    weightedSupNorm n T_max U₁ = weightedSupNorm n T_max U₂ := by
  rw [weightedSupNorm, weightedSupNorm]
  congr 1; exact Set.image_congr fun T hT ↦ by rw [heq hT]

theorem weightedSupNorm_add_le (n : ℕ) (T_max : ℝ) {U₁ U₂ : ℝ → (Fin 4 → ℝ)}
    (h₁ : ContinuousOn U₁ (Set.Icc 0 T_max)) (h₂ : ContinuousOn U₂ (Set.Icc 0 T_max)) :
    weightedSupNorm n T_max (U₁ + U₂) ≤
      weightedSupNorm n T_max U₁ + weightedSupNorm n T_max U₂ :=
  weightedSupNorm_le_of_forall n
    (add_nonneg (weightedSupNorm_nonneg n T_max U₁) (weightedSupNorm_nonneg n T_max U₂)) _
    fun T hT ↦ (weightedStateNorm_add_le n (U₁ T) (U₂ T)).trans
      (add_le_add (weightedStateNorm_le_weightedSupNorm n h₁ hT)
        (weightedStateNorm_le_weightedSupNorm n h₂ hT))

theorem weightedSupNorm_sub_le (n : ℕ) (T_max : ℝ) {U₁ U₂ : ℝ → (Fin 4 → ℝ)}
    (h₁ : ContinuousOn U₁ (Set.Icc 0 T_max)) (h₂ : ContinuousOn U₂ (Set.Icc 0 T_max)) :
    weightedSupNorm n T_max (U₁ - U₂) ≤
      weightedSupNorm n T_max U₁ + weightedSupNorm n T_max U₂ :=
  weightedSupNorm_le_of_forall n
    (add_nonneg (weightedSupNorm_nonneg n T_max U₁) (weightedSupNorm_nonneg n T_max U₂)) _
    fun T hT ↦ (weightedStateNorm_sub_le n (U₁ T) (U₂ T)).trans
      (add_le_add (weightedStateNorm_le_weightedSupNorm n h₁ hT)
        (weightedStateNorm_le_weightedSupNorm n h₂ hT))

theorem abs_apply_zero_le_weightedSupNorm {n : ℕ} (hn : 1 ≤ n) {T_max T : ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hU : ContinuousOn U (Set.Icc 0 T_max)) (hT : T ∈ Set.Icc 0 T_max) :
    |U T 0| ≤ weightedSupNorm n T_max U / (n : ℝ) :=
  (abs_zero_le_weightedStateNorm hn (U T)).trans
    (div_le_div_of_nonneg_right (weightedStateNorm_le_weightedSupNorm n hU hT) (Nat.cast_nonneg n))

theorem abs_apply_one_le_weightedSupNorm {n : ℕ} (hn : 1 ≤ n) {T_max T : ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hU : ContinuousOn U (Set.Icc 0 T_max)) (hT : T ∈ Set.Icc 0 T_max) :
    |U T 1| ≤ weightedSupNorm n T_max U / (n : ℝ) :=
  (abs_one_le_weightedStateNorm hn (U T)).trans
    (div_le_div_of_nonneg_right (weightedStateNorm_le_weightedSupNorm n hU hT) (Nat.cast_nonneg n))

theorem abs_apply_two_le_weightedSupNorm (n : ℕ) {T_max T : ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hU : ContinuousOn U (Set.Icc 0 T_max)) (hT : T ∈ Set.Icc 0 T_max) :
    |U T 2| ≤ weightedSupNorm n T_max U :=
  (abs_two_le_weightedStateNorm n (U T)).trans (weightedStateNorm_le_weightedSupNorm n hU hT)

theorem abs_apply_three_le_weightedSupNorm (n : ℕ) {T_max T : ℝ}
    {U : ℝ → (Fin 4 → ℝ)} (hU : ContinuousOn U (Set.Icc 0 T_max)) (hT : T ∈ Set.Icc 0 T_max) :
    |U T 3| ≤ weightedSupNorm n T_max U :=
  (abs_three_le_weightedStateNorm n (U T)).trans (weightedStateNorm_le_weightedSupNorm n hU hT)

/-- Banach fixed-point theorem on the closed ball `weightedSupNorm n T_max U ≤ R` of continuous
curves on `[0, T_max]`. -/
theorem exists_fixedPoint_weightedSupNorm_ball {n : ℕ} (hn : 1 ≤ n) {T_max R K : ℝ}
    (hT_max : 0 ≤ T_max) (hR : 0 ≤ R) (hK₀ : 0 ≤ K) (hK₁ : K < 1)
    (H : (ℝ → (Fin 4 → ℝ)) → (ℝ → (Fin 4 → ℝ)))
    (hcong : ∀ U₁ U₂, Set.EqOn U₁ U₂ (Set.Icc 0 T_max) → Set.EqOn (H U₁) (H U₂) (Set.Icc 0 T_max))
    (hcont : ∀ U, ContinuousOn U (Set.Icc 0 T_max) → weightedSupNorm n T_max U ≤ R →
      ContinuousOn (H U) (Set.Icc 0 T_max))
    (hmap : ∀ U, ContinuousOn U (Set.Icc 0 T_max) → weightedSupNorm n T_max U ≤ R →
      weightedSupNorm n T_max (H U) ≤ R)
    (hlip : ∀ U₁ U₂, ContinuousOn U₁ (Set.Icc 0 T_max) → ContinuousOn U₂ (Set.Icc 0 T_max) →
      weightedSupNorm n T_max U₁ ≤ R → weightedSupNorm n T_max U₂ ≤ R →
      weightedSupNorm n T_max (H U₁ - H U₂) ≤ K * weightedSupNorm n T_max (U₁ - U₂)) :
    ∃ U : ℝ → (Fin 4 → ℝ), ContinuousOn U (Set.Icc 0 T_max) ∧ weightedSupNorm n T_max U ≤ R ∧
      (∀ T ∈ Set.Icc 0 T_max, H U T = U T) ∧
      (∀ V, ContinuousOn V (Set.Icc 0 T_max) → weightedSupNorm n T_max V ≤ R →
        (∀ T ∈ Set.Icc 0 T_max, H V T = V T) → Set.EqOn V U (Set.Icc 0 T_max)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let E := C(Set.Icc (0 : ℝ) T_max, PiLp 1 (fun _ : Fin 4 ↦ ℝ))
  let _ : Nonempty (Set.Icc (0 : ℝ) T_max) := ⟨⟨0, Set.left_mem_Icc.mpr hT_max⟩⟩
  let clamp : ℝ → Set.Icc (0 : ℝ) T_max := fun t ↦
    ⟨max 0 (min t T_max), le_max_left _ _, max_le hT_max (min_le_right _ _)⟩
  have hclampCont : Continuous clamp :=
    (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
  have hclampId : ∀ t : Set.Icc (0 : ℝ) T_max, clamp t.1 = t := fun ⟨t, ht⟩ ↦
    Subtype.ext ((max_eq_right (le_min ht.1 (ht.1.trans ht.2))).trans (min_eq_left ht.2))
  let unscale : E → (ℝ → (Fin 4 → ℝ)) := fun f t ↦
    let v := (f (clamp t)).ofLp
    ![v 0 / (n : ℝ), v 1 / (n : ℝ), v 2, v 3]
  have hunscaleCont : ∀ f : E, ContinuousOn (unscale f) (Set.Icc 0 T_max) := fun f ↦ by
    refine Continuous.continuousOn ?_
    rw [continuous_pi_iff]; intro i
    have hcomp : ∀ j : Fin 4, Continuous (fun t ↦ ((f (clamp t)).ofLp) j) :=
      continuous_pi_iff.mp ((PiLp.continuous_ofLp 1 _).comp (f.continuous.comp hclampCont))
    fin_cases i <;> dsimp [unscale]
    · exact (hcomp 0).div_const _
    · exact (hcomp 1).div_const _
    · exact hcomp 2
    · exact hcomp 3
  have hnormPt : ∀ (f : E) (x : Set.Icc (0 : ℝ) T_max),
      ‖f x‖ = weightedStateNorm n (unscale f x.1) := fun f x ↦ by
    rw [PiLp.norm_eq_sum (by norm_num : 0 < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, Fin.sum_univ_four, Real.norm_eq_abs,
      unscale, hclampId x, weightedStateNorm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, abs_div, abs_of_pos hn_pos]
    field_simp [hn_ne]
  have hnormEq : ∀ f : E, ‖f‖ = weightedSupNorm n T_max (unscale f) := fun f ↦ by
    apply le_antisymm
    · rw [ContinuousMap.norm_le _ (weightedSupNorm_nonneg n T_max (unscale f))]
      intro x; rw [hnormPt]
      exact weightedStateNorm_le_weightedSupNorm n (hunscaleCont f) x.2
    · refine weightedSupNorm_le_of_forall n (norm_nonneg f) _ fun T hT ↦ ?_
      rw [← hnormPt f ⟨T, hT⟩]; exact f.norm_coe_le_norm ⟨T, hT⟩
  have hnormSub : ∀ f₁ f₂ : E, ‖f₁ - f₂‖ = weightedSupNorm n T_max (unscale f₁ - unscale f₂) :=
    fun f₁ f₂ ↦ (hnormEq (f₁ - f₂)).trans <| weightedSupNorm_congr_on n T_max fun T _ ↦ by
      ext i; fin_cases i <;>
        simp [E, unscale, ContinuousMap.sub_apply, PiLp.sub_apply] <;> ring
  let toE : (U : ℝ → (Fin 4 → ℝ)) → ContinuousOn U (Set.Icc 0 T_max) → E := fun U hU ↦
    ⟨fun x ↦ WithLp.toLp 1 ![(n : ℝ) * U x.1 0, (n : ℝ) * U x.1 1, U x.1 2, U x.1 3], by
      refine (PiLp.continuous_toLp 1 _).comp (continuous_pi fun i ↦ ?_)
      have hc : ∀ j : Fin 4, Continuous (fun x : Set.Icc (0 : ℝ) T_max ↦ U x.1 j) := fun j ↦
        (continuousOn_pi.mp hU j).comp_continuous continuous_subtype_val fun x ↦ x.2
      fin_cases i <;> dsimp
      · exact continuous_const.mul (hc 0)
      · exact continuous_const.mul (hc 1)
      · exact hc 2
      · exact hc 3⟩
  have hunscaleToE : ∀ U hU, Set.EqOn (unscale (toE U hU)) U (Set.Icc 0 T_max) :=
    fun U hU T hT ↦ by
      ext i; fin_cases i <;> dsimp [E, unscale, toE] <;> rw [hclampId ⟨T, hT⟩] <;>
        simp [hn_ne]
  let B : Set E := Metric.closedBall 0 R
  have hBcomp : IsComplete B := Metric.isClosed_closedBall.isComplete
  have hcF : ∀ (f : E), ‖f‖ ≤ R → ContinuousOn (H (unscale f)) (Set.Icc 0 T_max) :=
    fun f hf ↦ hcont (unscale f) (hunscaleCont f) (hnormEq f ▸ hf)
  let F : E → E := fun f ↦
    if hf : ‖f‖ ≤ R then toE (H (unscale f)) (hcF f hf) else 0
  have hF_pos : ∀ (f : E) (hf : ‖f‖ ≤ R), F f = toE (H (unscale f)) (hcF f hf) :=
    fun f hf ↦ by simp only [F, hf, ↓reduceDIte]
  have hMaps : Set.MapsTo F B B := fun f hf ↦ by
    have hfn : ‖f‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hf
    simp only [B, Metric.mem_closedBall, dist_zero_right]
    rw [hF_pos f hfn, hnormEq, weightedSupNorm_congr_on n T_max (hunscaleToE _ (hcF f hfn))]
    exact hmap (unscale f) (hunscaleCont f) (hnormEq f ▸ hfn)
  have hContr : ContractingWith (Real.toNNReal K) (hMaps.restrict F B B) := by
    refine ⟨by rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal K hK₀]; exact hK₁,
      LipschitzWith.of_dist_le_mul fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ ↦ ?_⟩
    have hf₁n : ‖f₁‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hf₁
    have hf₂n : ‖f₂‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hf₂
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.coe_toNNReal K hK₀, dist_eq_norm, dist_eq_norm]
    change ‖F f₁ - F f₂‖ ≤ K * ‖f₁ - f₂‖
    rw [hF_pos f₁ hf₁n, hF_pos f₂ hf₂n, hnormSub, hnormSub]
    have heqDiff :
        Set.EqOn (unscale (toE (H (unscale f₁)) (hcF f₁ hf₁n)) -
            unscale (toE (H (unscale f₂)) (hcF f₂ hf₂n)))
          (H (unscale f₁) - H (unscale f₂)) (Set.Icc 0 T_max) := fun T hT ↦ by
      simp [Pi.sub_apply, hunscaleToE _ _ hT]
    rw [weightedSupNorm_congr_on n T_max heqDiff]
    exact hlip (unscale f₁) (unscale f₂) (hunscaleCont f₁) (hunscaleCont f₂)
      (hnormEq f₁ ▸ hf₁n) (hnormEq f₂ ▸ hf₂n)
  have h0B : (0 : E) ∈ B := by simp [B, hR]
  let ffp := ContractingWith.efixedPoint' F hBcomp hMaps hContr 0 h0B (edist_ne_top _ _)
  have hfpMem : ffp ∈ B :=
    ContractingWith.efixedPoint_mem' hBcomp hMaps hContr h0B (edist_ne_top _ _)
  have hfpEq : F ffp = ffp :=
    ContractingWith.efixedPoint_isFixedPt' hBcomp hMaps hContr h0B (edist_ne_top _ _)
  have hfpNorm : ‖ffp‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hfpMem
  have hfpFixed : ∀ s ∈ Set.Icc 0 T_max, H (unscale ffp) s = unscale ffp s := fun s hs ↦ by
    have h1 := hunscaleToE (H (unscale ffp)) (hcF ffp hfpNorm) hs
    rw [← h1, ← hF_pos ffp hfpNorm, hfpEq]
  refine ⟨unscale ffp, hunscaleCont ffp, hnormEq ffp ▸ hfpNorm, hfpFixed,
    fun V hVc hVR hVfp T hT ↦ ?_⟩
  have _ := hcong (unscale ffp) (unscale ffp) (Set.eqOn_refl _ _)
  have hdiffLe : weightedSupNorm n T_max (V - unscale ffp) ≤
      K * weightedSupNorm n T_max (V - unscale ffp) :=
    calc weightedSupNorm n T_max (V - unscale ffp)
        = weightedSupNorm n T_max (H V - H (unscale ffp)) :=
          weightedSupNorm_congr_on n T_max fun s hs ↦ by
            simp [Pi.sub_apply, hVfp s hs, hfpFixed s hs]
      _ ≤ K * weightedSupNorm n T_max (V - unscale ffp) :=
          hlip V (unscale ffp) hVc (hunscaleCont ffp) hVR (hnormEq ffp ▸ hfpNorm)
  have h0Le := weightedSupNorm_nonneg n T_max (V - unscale ffp)
  have h0Eq : weightedSupNorm n T_max (V - unscale ffp) = 0 := by nlinarith
  exact sub_eq_zero.mp
    ((weightedSupNorm_eq_zero_iff hn (hVc.sub (hunscaleCont ffp))).mp h0Eq T hT)

/-! ### 3. Fundamental matrix and twisted-symplectic inverse (Lemma 8 & Appendix C) -/

/-- Harmonic oscillator fundamental matrix (`ξ = 0` limit of `unpertFundMat`). -/
@[expose] def harmonicFundMat (n : ℕ) (T : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let c := Real.cos ((n : ℝ) * T)
  let s := Real.sin ((n : ℝ) * T)
  Matrix.of
    ![![c, 0, s / (n : ℝ), 0],
      ![0, c, 0, s / (n : ℝ)],
      ![-(n : ℝ) * s, 0, c, 0],
      ![0, -(n : ℝ) * s, 0, c]]

theorem harmonicFundMat_def (n : ℕ) (T : ℝ) : harmonicFundMat n T =
    let c := Real.cos ((n : ℝ) * T)
    let s := Real.sin ((n : ℝ) * T)
    Matrix.of
      ![![c, 0, s / (n : ℝ), 0],
        ![0, c, 0, s / (n : ℝ)],
        ![-(n : ℝ) * s, 0, c, 0],
        ![0, -(n : ℝ) * s, 0, c]] := rfl

/-- Harmonic oscillator inverse fundamental matrix (`ξ = 0` limit of `unpertFundMatInv`). -/
@[expose] def harmonicFundMatInv (n : ℕ) (T : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let c := Real.cos ((n : ℝ) * T)
  let s := Real.sin ((n : ℝ) * T)
  Matrix.of
    ![![c, 0, -s / (n : ℝ), 0],
      ![0, c, 0, -s / (n : ℝ)],
      ![(n : ℝ) * s, 0, c, 0],
      ![0, (n : ℝ) * s, 0, c]]

theorem harmonicFundMatInv_def (n : ℕ) (T : ℝ) : harmonicFundMatInv n T =
    let c := Real.cos ((n : ℝ) * T)
    let s := Real.sin ((n : ℝ) * T)
    Matrix.of
      ![![c, 0, -s / (n : ℝ), 0],
        ![0, c, 0, -s / (n : ℝ)],
        ![(n : ℝ) * s, 0, c, 0],
        ![0, (n : ℝ) * s, 0, c]] := rfl

@[simp] theorem harmonicFundMat_zero (n : ℕ) : harmonicFundMat n 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [harmonicFundMat]

@[simp] theorem harmonicFundMatInv_zero (n : ℕ) : harmonicFundMatInv n 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [harmonicFundMatInv]

/-- Closed-form auxiliary matrix `A^e` at initial ejection angle `θ₀ = 0` (Appendix C). -/
@[expose] def unpertAuxA0 (n : ℕ) (ξ T : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := Real.sin ((n : ℝ) * T)
  let c := Real.cos ((n : ℝ) * T)
  let τ := T - c * s / (n : ℝ)
  let q := T * (1 + 2 * c ^ 2) - 3 * c * s / (n : ℝ)
  Matrix.of
    ![![c, 2 * (T * c - s / (n : ℝ)) * ξ ^ 3, s / (n : ℝ), 0],
      ![-2 * s ^ 3 / (n : ℝ) * ξ ^ 3, c + 2 * s / (n : ℝ) * q * ξ ^ 6,
        -2 * s / (n : ℝ) * τ * ξ ^ 3, s / (n : ℝ)],
      ![-(n : ℝ) * s - 4 * s ^ 5 / (n : ℝ) * ξ ^ 6,
        (-2 * (n : ℝ) * T * s + 2 * s ^ 2 * c) * ξ ^ 3 + 4 * s ^ 3 / (n : ℝ) * q * ξ ^ 9,
        c - 4 * s ^ 3 / (n : ℝ) * τ * ξ ^ 6, 2 * s ^ 3 / (n : ℝ) * ξ ^ 3],
      ![-8 * s ^ 2 * c * ξ ^ 3,
        -(n : ℝ) * s + (-12 * s ^ 2 * (T * c - s / (n : ℝ)) + 2 * c * q) * ξ ^ 6,
        -2 * (c * τ + 3 * s ^ 3 / (n : ℝ)) * ξ ^ 3, c]]

theorem unpertAuxA0_def (n : ℕ) (ξ T : ℝ) : unpertAuxA0 n ξ T =
    let s := Real.sin ((n : ℝ) * T)
    let c := Real.cos ((n : ℝ) * T)
    let τ := T - c * s / (n : ℝ)
    let q := T * (1 + 2 * c ^ 2) - 3 * c * s / (n : ℝ)
    Matrix.of
      ![![c, 2 * (T * c - s / (n : ℝ)) * ξ ^ 3, s / (n : ℝ), 0],
        ![-2 * s ^ 3 / (n : ℝ) * ξ ^ 3, c + 2 * s / (n : ℝ) * q * ξ ^ 6,
          -2 * s / (n : ℝ) * τ * ξ ^ 3, s / (n : ℝ)],
        ![-(n : ℝ) * s - 4 * s ^ 5 / (n : ℝ) * ξ ^ 6,
          (-2 * (n : ℝ) * T * s + 2 * s ^ 2 * c) * ξ ^ 3 + 4 * s ^ 3 / (n : ℝ) * q * ξ ^ 9,
          c - 4 * s ^ 3 / (n : ℝ) * τ * ξ ^ 6, 2 * s ^ 3 / (n : ℝ) * ξ ^ 3],
        ![-8 * s ^ 2 * c * ξ ^ 3,
          -(n : ℝ) * s + (-12 * s ^ 2 * (T * c - s / (n : ℝ)) + 2 * c * q) * ξ ^ 6,
          -2 * (c * τ + 3 * s ^ 3 / (n : ℝ)) * ξ ^ 3, c]] := rfl

@[simp] theorem unpertAuxA0_zero (n : ℕ) (ξ : ℝ) : unpertAuxA0 n ξ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unpertAuxA0]

/-- Fundamental matrix at initial ejection angle `θ₀ = 0`: `X(0, T) = R(-t/2) A^e(0, T)`. -/
@[expose] def unpertFundMat0 (n : ℕ) (ξ T : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  phaseRotMat (-ejectionRotHalf n ξ T) * unpertAuxA0 n ξ T

theorem unpertFundMat0_def (n : ℕ) (ξ T : ℝ) :
    unpertFundMat0 n ξ T = phaseRotMat (-ejectionRotHalf n ξ T) * unpertAuxA0 n ξ T := rfl

@[simp] theorem unpertFundMat0_zero (n : ℕ) (ξ : ℝ) : unpertFundMat0 n ξ 0 = 1 := by
  simp [unpertFundMat0]

/-- Fundamental matrix `X(θ₀, T)` of the linearized unperturbed synodic two-body system along
`unpertEjection n ξ θ₀`. -/
@[expose] def unpertFundMat (n : ℕ) (ξ θ₀ T : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  phaseRotMat θ₀ * unpertFundMat0 n ξ T * phaseRotMat (-θ₀)

theorem unpertFundMat_def (n : ℕ) (ξ θ₀ T : ℝ) :
    unpertFundMat n ξ θ₀ T = phaseRotMat θ₀ * unpertFundMat0 n ξ T * phaseRotMat (-θ₀) := rfl

@[simp] theorem unpertFundMat_zero_angle (n : ℕ) (ξ T : ℝ) :
    unpertFundMat n ξ 0 T = unpertFundMat0 n ξ T := by
  simp [unpertFundMat]

@[simp] theorem unpertFundMat_zero (n : ℕ) (ξ θ₀ : ℝ) : unpertFundMat n ξ θ₀ 0 = 1 := by
  simp [unpertFundMat]

private def rotGenMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]]

private def unpertAuxM0 (n : ℕ) (ξ T : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := Real.sin ((n : ℝ) * T)
  let c := Real.cos ((n : ℝ) * T)
  Matrix.of
    ![![0, -2 * s ^ 2 * ξ ^ 3, 1, 0],
      ![2 * s ^ 2 * ξ ^ 3, 0, 0, 1],
      ![-(n : ℝ) ^ 2 + 28 * s ^ 4 * ξ ^ 6, 0, 0, 6 * s ^ 2 * ξ ^ 3],
      ![-16 * (n : ℝ) * s * c * ξ ^ 3, -(n : ℝ) ^ 2 + 12 * s ^ 4 * ξ ^ 6, -6 * s ^ 2 * ξ ^ 3, 0]]

private lemma hasDerivAt_of_eq_fn {f g : ℝ → ℝ} {f' g' T : ℝ} (hg : HasDerivAt g g' T)
    (hfg : ∀ t, f t = g t) (hd : f' = g') : HasDerivAt f f' T := by
  rw [show f = g from funext hfg, hd]; exact hg

private lemma forall_fin4 {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := by
  intro i; fin_cases i; exacts [h0, h1, h2, h3]

private lemma forall_fin4_sq {P : Fin 4 → Fin 4 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3)
    (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2) (h13 : P 1 3)
    (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) (h23 : P 2 3)
    (h30 : P 3 0) (h31 : P 3 1) (h32 : P 3 2) (h33 : P 3 3) : ∀ i j, P i j :=
  forall_fin4
    (forall_fin4 h00 h01 h02 h03) (forall_fin4 h10 h11 h12 h13)
    (forall_fin4 h20 h21 h22 h23) (forall_fin4 h30 h31 h32 h33)

private lemma hasDerivAt_unpertAuxA0 {n : ℕ} (hn : 1 ≤ n) (ξ T : ℝ) (i j : Fin 4) :
    HasDerivAt (fun t ↦ unpertAuxA0 n ξ t i j)
      ((unpertAuxM0 n ξ T * unpertAuxA0 n ξ T) i j) T := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_of_ne_zero (by omega) |>.ne'
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 T := hasDerivAt_id' T
  have hlin : HasDerivAt (fun t ↦ (n : ℝ) * t) (n : ℝ) T := by simpa using hid.const_mul (n : ℝ)
  have hs : HasDerivAt (fun t ↦ Real.sin ((n : ℝ) * t)) (Real.cos ((n : ℝ) * T) * (n : ℝ)) T :=
    hlin.sin
  have hc : HasDerivAt (fun t ↦ Real.cos ((n : ℝ) * t)) (-Real.sin ((n : ℝ) * T) * (n : ℝ)) T :=
    hlin.cos
  have hsc := Real.cos_sq_add_sin_sq ((n : ℝ) * T)
  have hc2_eq : Real.cos ((n : ℝ) * T) ^ 2 = 1 - Real.sin ((n : ℝ) * T) ^ 2 := by linarith [hsc]
  have hτ : HasDerivAt (fun t ↦ t - Real.cos ((n : ℝ) * t) * Real.sin ((n : ℝ) * t) / (n : ℝ))
      (2 * Real.sin ((n : ℝ) * T) ^ 2) T :=
    hasDerivAt_of_eq_fn (hid.sub ((hc.mul hs).div_const (n : ℝ))) (fun _ ↦ rfl)
      (by field_simp [hn_ne]; rw [hc2_eq]; ring)
  have htc : HasDerivAt (fun t ↦ t * Real.cos ((n : ℝ) * t) - Real.sin ((n : ℝ) * t) / (n : ℝ))
      (-T * (n : ℝ) * Real.sin ((n : ℝ) * T)) T :=
    hasDerivAt_of_eq_fn ((hid.mul hc).sub (hs.div_const (n : ℝ))) (fun _ ↦ rfl)
      (by field_simp [hn_ne]; ring)
  have hq : HasDerivAt
      (fun t ↦ t * (1 + 2 * Real.cos ((n : ℝ) * t) ^ 2) -
        3 * Real.cos ((n : ℝ) * t) * Real.sin ((n : ℝ) * t) / (n : ℝ))
      (-4 * (n : ℝ) * Real.sin ((n : ℝ) * T) *
        (T * Real.cos ((n : ℝ) * T) - Real.sin ((n : ℝ) * T) / (n : ℝ))) T := by
    have hc2 : HasDerivAt (fun t ↦ 1 + 2 * Real.cos ((n : ℝ) * t) ^ 2)
        (-4 * (n : ℝ) * Real.cos ((n : ℝ) * T) * Real.sin ((n : ℝ) * T)) T :=
      hasDerivAt_of_eq_fn ((hasDerivAt_const T (1 : ℝ)).add ((hc.pow 2).const_mul 2))
        (fun _ ↦ by simp) (by simp; ring)
    have hcs3 : HasDerivAt (fun t ↦ 3 * Real.cos ((n : ℝ) * t) * Real.sin ((n : ℝ) * t) / (n : ℝ))
        (3 * (Real.cos ((n : ℝ) * T) ^ 2 - Real.sin ((n : ℝ) * T) ^ 2)) T :=
      hasDerivAt_of_eq_fn (((hc.const_mul 3).mul hs).div_const (n : ℝ)) (fun _ ↦ rfl)
        (by field_simp [hn_ne]; ring)
    exact hasDerivAt_of_eq_fn ((hid.mul hc2).sub hcs3) (fun _ ↦ rfl)
      (by field_simp [hn_ne]; rw [hc2_eq]; ring)
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  revert i j
  refine forall_fin4_sq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp [Fin.isValue, unpertAuxA0, unpertAuxM0, Matrix.of_apply,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
     try dsimp [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])
  · exact hasDerivAt_of_eq_fn hc (fun _ ↦ rfl) (by field_simp [hn_ne]; ring)
  · exact hasDerivAt_of_eq_fn ((htc.const_mul 2).mul_const (ξ ^ 3)) (fun _ ↦ rfl)
      (by field_simp [hn_ne]; ring)
  · exact hasDerivAt_of_eq_fn (hs.div_const (n : ℝ)) (fun _ ↦ rfl) (by field_simp [hn_ne]; ring)
  · exact hasDerivAt_of_eq_fn (hasDerivAt_const T (0 : ℝ)) (fun _ ↦ rfl) (by ring)
  · exact hasDerivAt_of_eq_fn ((((hs.pow 3).const_mul (-2)).div_const (n : ℝ)).mul_const (ξ ^ 3))
      (fun _ ↦ by dsimp) (by dsimp; field_simp [hn_ne]; ring)
  · exact hasDerivAt_of_eq_fn
      (hc.add ((((hs.const_mul 2).div_const (n : ℝ)).mul hq).mul_const (ξ ^ 6)))
      (fun _ ↦ by dsimp) (by field_simp [hn_ne]; ring)
  · exact hasDerivAt_of_eq_fn ((((hs.const_mul (-2)).div_const (n : ℝ)).mul hτ).mul_const (ξ ^ 3))
      (fun _ ↦ by dsimp) (by field_simp [hn_ne]; ring)
  · exact hasDerivAt_of_eq_fn (hs.div_const (n : ℝ)) (fun _ ↦ rfl) (by field_simp [hn_ne]; ring)
  · exact hasDerivAt_of_eq_fn ((hs.const_mul (-(n : ℝ))).sub
      ((((hs.pow 5).const_mul 4).div_const (n : ℝ)).mul_const (ξ ^ 6)))
      (fun _ ↦ by dsimp) (by dsimp; field_simp [hn_ne]; ring)
  · have hpart1 := (((hid.mul hs).const_mul (-2 * (n : ℝ))).add
      (((hs.pow 2).mul hc).const_mul 2)).mul_const (ξ ^ 3)
    have hpart2 := ((((hs.pow 3).const_mul 4).div_const (n : ℝ)).mul hq).mul_const (ξ ^ 9)
    exact hasDerivAt_of_eq_fn (hpart1.add hpart2) (fun _ ↦ by dsimp; ring)
      (by dsimp; field_simp [hn_ne]; rw [hc2_eq]; ring)
  · exact hasDerivAt_of_eq_fn
      (hc.sub (((((hs.pow 3).const_mul 4).div_const (n : ℝ)).mul hτ).mul_const (ξ ^ 6)))
      (fun _ ↦ by dsimp) (by dsimp; field_simp [hn_ne]; ring)
  · exact hasDerivAt_of_eq_fn ((((hs.pow 3).const_mul 2).div_const (n : ℝ)).mul_const (ξ ^ 3))
      (fun _ ↦ by dsimp) (by dsimp; field_simp [hn_ne]; ring)
  · exact hasDerivAt_of_eq_fn ((((hs.pow 2).mul hc).const_mul (-8)).mul_const (ξ ^ 3))
      (fun _ ↦ by dsimp; ring) (by dsimp; field_simp [hn_ne]; rw [hc2_eq]; ring)
  · have hpart := (((hs.pow 2).const_mul (-12)).mul htc).add ((hc.const_mul 2).mul hq)
    exact hasDerivAt_of_eq_fn ((hs.const_mul (-(n : ℝ))).add (hpart.mul_const (ξ ^ 6)))
      (fun _ ↦ by dsimp) (by dsimp; field_simp [hn_ne]; rw [hc2_eq]; ring)
  · exact hasDerivAt_of_eq_fn
      ((((hc.mul hτ).add (((hs.pow 3).const_mul 3).div_const (n : ℝ))).const_mul (-2)).mul_const
        (ξ ^ 3))
      (fun _ ↦ by dsimp) (by dsimp; field_simp [hn_ne]; ring)
  · exact hasDerivAt_of_eq_fn hc (fun _ ↦ rfl) (by field_simp [hn_ne]; ring)

private lemma hasDerivAt_phaseRotMat_entry {φ : ℝ → ℝ} {φ' T : ℝ} (hφ : HasDerivAt φ φ' T)
    (i j : Fin 4) :
    HasDerivAt (fun t ↦ phaseRotMat (φ t) i j)
      ((φ' • (phaseRotMat (φ T) * rotGenMat)) i j) T := by
  have hc := hφ.cos
  have hs := hφ.sin
  fin_cases i <;> fin_cases j
  · exact hasDerivAt_of_eq_fn hc (fun _ ↦ by simp)
      (by simp [rotGenMat, Matrix.mul_apply, Fin.sum_univ_four]; ring)
  · exact hasDerivAt_of_eq_fn hs.neg (fun _ ↦ by simp)
      (by simp [rotGenMat, Matrix.mul_apply, Fin.sum_univ_four]; ring)
  · exact hasDerivAt_of_eq_fn (hasDerivAt_const T (0 : ℝ)) (fun _ ↦ by simp)
      (by simp [rotGenMat, Matrix.mul_apply, Fin.sum_univ_four])
  · exact hasDerivAt_of_eq_fn (hasDerivAt_const T (0 : ℝ)) (fun _ ↦ by simp)
      (by simp [rotGenMat, Matrix.mul_apply, Fin.sum_univ_four])
  · exact hasDerivAt_of_eq_fn hs (fun _ ↦ by simp)
      (by simp [rotGenMat, Matrix.mul_apply, Fin.sum_univ_four]; ring)
  · exact hasDerivAt_of_eq_fn hc (fun _ ↦ by simp)
      (by simp [rotGenMat, Matrix.mul_apply, Fin.sum_univ_four]; ring)
  · exact hasDerivAt_of_eq_fn (hasDerivAt_const T (0 : ℝ)) (fun _ ↦ by simp)
      (by simp [rotGenMat, Matrix.mul_apply, Fin.sum_univ_four])
  · exact hasDerivAt_of_eq_fn (hasDerivAt_const T (0 : ℝ)) (fun _ ↦ by simp)
      (by simp [rotGenMat, Matrix.mul_apply, Fin.sum_univ_four])
  · exact hasDerivAt_of_eq_fn (hasDerivAt_const T (0 : ℝ)) (fun _ ↦ by simp)
      (by simp [rotGenMat, Matrix.mul_apply, Fin.sum_univ_four])
  · exact hasDerivAt_of_eq_fn (hasDerivAt_const T (0 : ℝ)) (fun _ ↦ by simp)
      (by simp [rotGenMat, Matrix.mul_apply, Fin.sum_univ_four])
  · exact hasDerivAt_of_eq_fn hc (fun _ ↦ by simp)
      (by simp [rotGenMat, Matrix.mul_apply, Fin.sum_univ_four]; ring)
  · exact hasDerivAt_of_eq_fn hs.neg (fun _ ↦ by simp)
      (by simp [rotGenMat, Matrix.mul_apply, Fin.sum_univ_four]; ring)
  · exact hasDerivAt_of_eq_fn (hasDerivAt_const T (0 : ℝ)) (fun _ ↦ by simp)
      (by simp [rotGenMat, Matrix.mul_apply, Fin.sum_univ_four])
  · exact hasDerivAt_of_eq_fn (hasDerivAt_const T (0 : ℝ)) (fun _ ↦ by simp)
      (by simp [rotGenMat, Matrix.mul_apply, Fin.sum_univ_four])
  · exact hasDerivAt_of_eq_fn hs (fun _ ↦ by simp)
      (by simp [rotGenMat, Matrix.mul_apply, Fin.sum_univ_four]; ring)
  · exact hasDerivAt_of_eq_fn hc (fun _ ↦ by simp)
      (by simp [rotGenMat, Matrix.mul_apply, Fin.sum_univ_four]; ring)

private lemma hasDerivAt_mat_mul {A B A' B' : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {T : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' T i j) T)
    (hB : ∀ i j, HasDerivAt (fun t ↦ B t i j) (B' T i j) T) (i j : Fin 4) :
    HasDerivAt (fun t ↦ (A t * B t) i j) ((A' T * B T + A T * B' T) i j) T := by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact hasDerivAt_of_eq_fn
    (HasDerivAt.sum (u := Finset.univ) fun k _ ↦ (hA i k).mul (hB k j))
    (fun _ ↦ by simp) rfl

private lemma hasDerivAt_unpertFundMat0 {n : ℕ} (hn : 1 ≤ n) (ξ T : ℝ) (i j : Fin 4) :
    HasDerivAt (fun s ↦ unpertFundMat0 n ξ s i j)
      ((unpertDF0Mat n ξ (unpertEjection n ξ 0 T) * unpertFundMat0 n ξ T) i j) T := by
  set φ : ℝ → ℝ := fun s ↦ -ejectionRotHalf n ξ s
  set φ' : ℝ := -2 * Real.sin ((n : ℝ) * T) ^ 2 * ξ ^ 3
  have hφ : HasDerivAt φ φ' T :=
    hasDerivAt_of_eq_fn (hasDerivAt_ejectionRotHalf hn ξ T).neg (fun _ ↦ rfl) (by dsimp [φ']; ring)
  have hprod := hasDerivAt_mat_mul
    (A := fun s ↦ phaseRotMat (φ s)) (B := unpertAuxA0 n ξ)
    (A' := fun s ↦ φ' • (phaseRotMat (φ s) * rotGenMat))
    (B' := fun s ↦ unpertAuxM0 n ξ s * unpertAuxA0 n ξ s)
    (hasDerivAt_phaseRotMat_entry hφ) (hasDerivAt_unpertAuxA0 hn ξ T) i j
  set w0 : Fin 4 → ℝ := ![Real.sin ((n : ℝ) * T), 0, (n : ℝ) * Real.cos ((n : ℝ) * T),
    -2 * Real.sin ((n : ℝ) * T) ^ 3 * ξ ^ 3]
  have hw0 : unpertEjection n ξ 0 T = phaseRot (φ T) w0 := by
    ext k; fin_cases k <;> simp [w0, φ] <;> ring
  have hm0 : φ' • rotGenMat + unpertAuxM0 n ξ T = unpertDF0Mat n ξ w0 := by
    ext p q; fin_cases p <;> fin_cases q <;>
      simp only [Fin.isValue, rotGenMat, unpertAuxM0, unpertDF0Mat, w0, φ', Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.cons_val_zero', Matrix.cons_val_succ', smul_eq_mul] <;>
      ring
  have hmat : φ' • (phaseRotMat (φ T) * rotGenMat) * unpertAuxA0 n ξ T +
      phaseRotMat (φ T) * (unpertAuxM0 n ξ T * unpertAuxA0 n ξ T) =
      unpertDF0Mat n ξ (unpertEjection n ξ 0 T) * unpertFundMat0 n ξ T := by
    calc φ' • (phaseRotMat (φ T) * rotGenMat) * unpertAuxA0 n ξ T +
          phaseRotMat (φ T) * (unpertAuxM0 n ξ T * unpertAuxA0 n ξ T)
        = phaseRotMat (φ T) * (φ' • rotGenMat + unpertAuxM0 n ξ T) * unpertAuxA0 n ξ T := by
          rw [← Matrix.mul_smul, ← Matrix.mul_assoc (phaseRotMat (φ T)) (unpertAuxM0 n ξ T),
            ← Matrix.add_mul, ← Matrix.mul_add]
      _ = (phaseRotMat (φ T) * unpertDF0Mat n ξ w0) * unpertAuxA0 n ξ T := by rw [hm0]
      _ = (unpertDF0Mat n ξ (phaseRot (φ T) w0) * phaseRotMat (φ T)) * unpertAuxA0 n ξ T := by
          rw [unpertDF0Mat_phaseRot]
      _ = unpertDF0Mat n ξ (unpertEjection n ξ 0 T) * unpertFundMat0 n ξ T := by
          rw [← hw0, Matrix.mul_assoc]; rfl
  exact hasDerivAt_of_eq_fn hprod (fun _ ↦ rfl) (by rw [hmat])

/-- Entrywise variational ODE satisfied by `unpertFundMat` along `unpertEjection`. -/
theorem hasDerivAt_unpertFundMat {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ T : ℝ) (i j : Fin 4) :
    HasDerivAt (fun s ↦ unpertFundMat n ξ θ₀ s i j)
      ((unpertDF0Mat n ξ (unpertEjection n ξ θ₀ T) * unpertFundMat n ξ θ₀ T) i j) T := by
  have hconstL : ∀ p q, HasDerivAt (fun _ : ℝ ↦ phaseRotMat θ₀ p q) 0 T :=
    fun _ _ ↦ hasDerivAt_const T _
  have hconstR : ∀ p q, HasDerivAt (fun _ : ℝ ↦ phaseRotMat (-θ₀) p q) 0 T :=
    fun _ _ ↦ hasDerivAt_const T _
  have hL := hasDerivAt_mat_mul (A := fun _ ↦ phaseRotMat θ₀) (B := unpertFundMat0 n ξ)
    (A' := fun _ ↦ 0)
    (B' := fun s ↦ unpertDF0Mat n ξ (unpertEjection n ξ 0 s) * unpertFundMat0 n ξ s)
    hconstL (hasDerivAt_unpertFundMat0 hn ξ T)
  have hLR := hasDerivAt_mat_mul
    (A := fun s ↦ phaseRotMat θ₀ * unpertFundMat0 n ξ s) (B := fun _ ↦ phaseRotMat (-θ₀))
    (A' := fun s ↦ 0 * unpertFundMat0 n ξ s +
      phaseRotMat θ₀ * (unpertDF0Mat n ξ (unpertEjection n ξ 0 s) * unpertFundMat0 n ξ s))
    (B' := fun _ ↦ 0) hL hconstR i j
  have hmat :
      (0 * unpertFundMat0 n ξ T +
          phaseRotMat θ₀ * (unpertDF0Mat n ξ (unpertEjection n ξ 0 T) * unpertFundMat0 n ξ T)) *
        phaseRotMat (-θ₀) + (phaseRotMat θ₀ * unpertFundMat0 n ξ T) * 0 =
      unpertDF0Mat n ξ (unpertEjection n ξ θ₀ T) * unpertFundMat n ξ θ₀ T := by
    rw [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, ← Matrix.mul_assoc,
      ← unpertDF0Mat_phaseRot, ← unpertEjection_eq_phaseRot, unpertFundMat_def]
    simp only [Matrix.mul_assoc]
  exact hasDerivAt_of_eq_fn hLR (fun _ ↦ rfl) (by rw [hmat])

/-- Vector variational ODE satisfied by `s ↦ unpertFundMat n ξ θ₀ s *ᵥ c`. -/
theorem hasDerivAt_unpertFundMat_mulVec {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ T : ℝ) (c : Fin 4 → ℝ) :
    HasDerivAt (fun s ↦ unpertFundMat n ξ θ₀ s *ᵥ c)
      (unpertDF0 n ξ (unpertEjection n ξ θ₀ T) (unpertFundMat n ξ θ₀ T *ᵥ c)) T := by
  rw [hasDerivAt_pi]; intro i
  rw [unpertDF0_apply, Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  exact hasDerivAt_of_eq_fn
    (HasDerivAt.sum (u := Finset.univ) fun j _ ↦
      (hasDerivAt_unpertFundMat hn ξ θ₀ T i j).mul_const (c j))
    (fun _ ↦ by simp) rfl

/-- Standard `4 × 4` symplectic matrix `J₄`. -/
@[expose] def symplecticJ4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]]

theorem symplecticJ4_def : symplecticJ4 =
    Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]] := rfl

@[simp] theorem symplecticJ4_mul_self : symplecticJ4 * symplecticJ4 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [symplecticJ4, Matrix.mul_apply, Fin.sum_univ_four]

theorem neg_symplecticJ4_mul_self : -symplecticJ4 * symplecticJ4 = 1 := by
  simp

/-- Twisted-symplectic matrix `Ω₄(ξ, z)` preserved by the synodic Levi-Civita two-body flow. -/
@[expose] def twistedSymplecticMat (ξ : ℝ) (z : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r2 := z 0 ^ 2 + z 1 ^ 2
  Matrix.of
    ![![0, -8 * r2 * ξ ^ 3, 1, 0],
      ![8 * r2 * ξ ^ 3, 0, 0, 1],
      ![-1, 0, 0, 0],
      ![0, -1, 0, 0]]

theorem twistedSymplecticMat_def (ξ : ℝ) (z : Fin 4 → ℝ) : twistedSymplecticMat ξ z =
    let r2 := z 0 ^ 2 + z 1 ^ 2
    Matrix.of
      ![![0, -8 * r2 * ξ ^ 3, 1, 0],
        ![8 * r2 * ξ ^ 3, 0, 0, 1],
        ![-1, 0, 0, 0],
        ![0, -1, 0, 0]] := rfl

@[simp] theorem twistedSymplecticMat_zero_pos (ξ a b : ℝ) :
    twistedSymplecticMat ξ ![0, 0, a, b] = symplecticJ4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [twistedSymplecticMat, symplecticJ4]

theorem twistedSymplecticMat_unpertEjection_zero (n : ℕ) (ξ θ₀ : ℝ) :
    twistedSymplecticMat ξ (unpertEjection n ξ θ₀ 0) = symplecticJ4 := by
  simp

private lemma unpertDF0Mat_twistedSymplectic_liouville (n : ℕ) (ξ : ℝ) (z : Fin 4 → ℝ) :
    (unpertDF0Mat n ξ z)ᵀ * twistedSymplecticMat ξ z +
      twistedSymplecticMat ξ z * unpertDF0Mat n ξ z +
      Matrix.of
        ![![0, -16 * (z 0 * z 2 + z 1 * z 3) * ξ ^ 3, 0, 0],
          ![16 * (z 0 * z 2 + z 1 * z 3) * ξ ^ 3, 0, 0, 0],
          ![0, 0, 0, 0],
          ![0, 0, 0, 0]] = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [unpertDF0Mat, twistedSymplecticMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma hasDerivAt_twistedSymplecticMat_unpertEjection {n : ℕ} (hn : 1 ≤ n)
    (ξ θ₀ T : ℝ) (i j : Fin 4) :
    HasDerivAt (fun s ↦ twistedSymplecticMat ξ (unpertEjection n ξ θ₀ s) i j)
      (let z := unpertEjection n ξ θ₀ T
       Matrix.of
        ![![0, -16 * (z 0 * z 2 + z 1 * z 3) * ξ ^ 3, 0, 0],
          ![16 * (z 0 * z 2 + z 1 * z 3) * ξ ^ 3, 0, 0, 0],
          ![0, 0, 0, 0],
          ![0, 0, 0, 0]] i j) T := by
  have hz := hasDerivAt_pi.mp (hasDerivAt_unpertEjection hn ξ θ₀ T)
  have hz0 : HasDerivAt (fun s ↦ unpertEjection n ξ θ₀ s 0) (unpertEjection n ξ θ₀ T 2) T := hz 0
  have hz1 : HasDerivAt (fun s ↦ unpertEjection n ξ θ₀ s 1) (unpertEjection n ξ θ₀ T 3) T := hz 1
  have hr2 : HasDerivAt
      (fun s ↦ unpertEjection n ξ θ₀ s 0 ^ 2 + unpertEjection n ξ θ₀ s 1 ^ 2)
      (2 * (unpertEjection n ξ θ₀ T 0 * unpertEjection n ξ θ₀ T 2 +
        unpertEjection n ξ θ₀ T 1 * unpertEjection n ξ θ₀ T 3)) T :=
    hasDerivAt_of_eq_fn ((hz0.pow 2).add (hz1.pow 2)) (fun _ ↦ by simp) (by simp; ring)
  fin_cases i <;> fin_cases j
  · exact hasDerivAt_const T 0
  · exact hasDerivAt_of_eq_fn ((hr2.const_mul (-8)).mul_const (ξ ^ 3))
      (fun _ ↦ by dsimp [twistedSymplecticMat]) (by dsimp; ring)
  · exact hasDerivAt_const T 1
  · exact hasDerivAt_const T 0
  · exact hasDerivAt_of_eq_fn ((hr2.const_mul 8).mul_const (ξ ^ 3))
      (fun _ ↦ by dsimp [twistedSymplecticMat]) (by dsimp; ring)
  · exact hasDerivAt_const T 0
  · exact hasDerivAt_const T 0
  · exact hasDerivAt_const T 1
  · exact hasDerivAt_const T (-1)
  · exact hasDerivAt_const T 0
  · exact hasDerivAt_const T 0
  · exact hasDerivAt_const T 0
  · exact hasDerivAt_const T 0
  · exact hasDerivAt_const T (-1)
  · exact hasDerivAt_const T 0
  · exact hasDerivAt_const T 0

/-- Exact twisted-symplectic invariance `X(T)ᵀ Ω₄(U₀^e(T)) X(T) = J₄`. -/
theorem unpertFundMat_transpose_twistedSymplectic {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ T : ℝ) :
    (unpertFundMat n ξ θ₀ T)ᵀ * twistedSymplecticMat ξ (unpertEjection n ξ θ₀ T) *
      unpertFundMat n ξ θ₀ T = symplecticJ4 := by
  ext i j
  set f : ℝ → ℝ := fun s ↦
    ((unpertFundMat n ξ θ₀ s)ᵀ * twistedSymplecticMat ξ (unpertEjection n ξ θ₀ s) *
      unpertFundMat n ξ θ₀ s) i j
  have hdf : ∀ s, HasDerivAt f 0 s := fun s ↦ by
    have hXT : ∀ p q, HasDerivAt (fun t ↦ (unpertFundMat n ξ θ₀ t)ᵀ p q)
        ((unpertDF0Mat n ξ (unpertEjection n ξ θ₀ s) * unpertFundMat n ξ θ₀ s)ᵀ p q) s :=
      fun p q ↦ hasDerivAt_unpertFundMat hn ξ θ₀ s q p
    have hL := hasDerivAt_mat_mul
      (A := fun t ↦ (unpertFundMat n ξ θ₀ t)ᵀ)
      (B := fun t ↦ twistedSymplecticMat ξ (unpertEjection n ξ θ₀ t))
      (A' := fun t ↦ (unpertDF0Mat n ξ (unpertEjection n ξ θ₀ t) * unpertFundMat n ξ θ₀ t)ᵀ)
      (B' := fun t ↦
        let z := unpertEjection n ξ θ₀ t
        Matrix.of
          ![![0, -16 * (z 0 * z 2 + z 1 * z 3) * ξ ^ 3, 0, 0],
            ![16 * (z 0 * z 2 + z 1 * z 3) * ξ ^ 3, 0, 0, 0],
            ![0, 0, 0, 0],
            ![0, 0, 0, 0]])
      hXT (hasDerivAt_twistedSymplecticMat_unpertEjection hn ξ θ₀ s)
    have hLR := hasDerivAt_mat_mul
      (A := fun t ↦ (unpertFundMat n ξ θ₀ t)ᵀ * twistedSymplecticMat ξ (unpertEjection n ξ θ₀ t))
      (B := unpertFundMat n ξ θ₀)
      (A' := fun t ↦
        let z := unpertEjection n ξ θ₀ t
        (unpertDF0Mat n ξ z * unpertFundMat n ξ θ₀ t)ᵀ * twistedSymplecticMat ξ z +
          (unpertFundMat n ξ θ₀ t)ᵀ *
            Matrix.of
              ![![0, -16 * (z 0 * z 2 + z 1 * z 3) * ξ ^ 3, 0, 0],
                ![16 * (z 0 * z 2 + z 1 * z 3) * ξ ^ 3, 0, 0, 0],
                ![0, 0, 0, 0],
                ![0, 0, 0, 0]])
      (B' := fun t ↦ unpertDF0Mat n ξ (unpertEjection n ξ θ₀ t) * unpertFundMat n ξ θ₀ t)
      hL (hasDerivAt_unpertFundMat hn ξ θ₀ s) i j
    set z := unpertEjection n ξ θ₀ s
    set X := unpertFundMat n ξ θ₀ s
    set Ω' : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
      ![![0, -16 * (z 0 * z 2 + z 1 * z 3) * ξ ^ 3, 0, 0],
        ![16 * (z 0 * z 2 + z 1 * z 3) * ξ ^ 3, 0, 0, 0],
        ![0, 0, 0, 0],
        ![0, 0, 0, 0]]
    have hzero : ((unpertDF0Mat n ξ z * X)ᵀ * twistedSymplecticMat ξ z + Xᵀ * Ω') * X +
        (Xᵀ * twistedSymplecticMat ξ z) * (unpertDF0Mat n ξ z * X) = 0 := by
      calc ((unpertDF0Mat n ξ z * X)ᵀ * twistedSymplecticMat ξ z + Xᵀ * Ω') * X +
            (Xᵀ * twistedSymplecticMat ξ z) * (unpertDF0Mat n ξ z * X)
          = Xᵀ * ((unpertDF0Mat n ξ z)ᵀ * twistedSymplecticMat ξ z +
              twistedSymplecticMat ξ z * unpertDF0Mat n ξ z + Ω') * X := by
            rw [Matrix.transpose_mul]; noncomm_ring
        _ = Xᵀ * 0 * X := by rw [unpertDF0Mat_twistedSymplectic_liouville]
        _ = 0 := by simp
    exact hasDerivAt_of_eq_fn hLR (fun _ ↦ rfl) (by rw [hzero]; rfl)
  have hconst : f T = f 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hdf s).differentiableAt) (fun s ↦ (hdf s).deriv) T 0
  simpa [f] using hconst

/-- Exact inverse fundamental matrix `X⁻¹(θ₀, T) = -J₄ X(θ₀, T)ᵀ Ω₄(ξ, U₀^e(θ₀, T))`. -/
@[expose] def unpertFundMatInv (n : ℕ) (ξ θ₀ T : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  -symplecticJ4 * (unpertFundMat n ξ θ₀ T)ᵀ * twistedSymplecticMat ξ (unpertEjection n ξ θ₀ T)

theorem unpertFundMatInv_def (n : ℕ) (ξ θ₀ T : ℝ) : unpertFundMatInv n ξ θ₀ T =
    -symplecticJ4 * (unpertFundMat n ξ θ₀ T)ᵀ *
      twistedSymplecticMat ξ (unpertEjection n ξ θ₀ T) := rfl

@[simp] theorem unpertFundMatInv_zero (n : ℕ) (ξ θ₀ : ℝ) : unpertFundMatInv n ξ θ₀ 0 = 1 := by
  simp [unpertFundMatInv]

/-- Left inverse identity `X⁻¹(θ₀, T) * X(θ₀, T) = 1`. -/
theorem unpertFundMatInv_mul_unpertFundMat {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ T : ℝ) :
    unpertFundMatInv n ξ θ₀ T * unpertFundMat n ξ θ₀ T = 1 := by
  calc unpertFundMatInv n ξ θ₀ T * unpertFundMat n ξ θ₀ T
      = -symplecticJ4 * ((unpertFundMat n ξ θ₀ T)ᵀ *
          twistedSymplecticMat ξ (unpertEjection n ξ θ₀ T) * unpertFundMat n ξ θ₀ T) := by
        simp only [unpertFundMatInv, Matrix.mul_assoc]
    _ = -symplecticJ4 * symplecticJ4 := by rw [unpertFundMat_transpose_twistedSymplectic hn]
    _ = 1 := neg_symplecticJ4_mul_self

/-- Right inverse identity `X(θ₀, T) * X⁻¹(θ₀, T) = 1`. -/
theorem unpertFundMat_mul_unpertFundMatInv {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ T : ℝ) :
    unpertFundMat n ξ θ₀ T * unpertFundMatInv n ξ θ₀ T = 1 :=
  mul_eq_one_comm.mp (unpertFundMatInv_mul_unpertFundMat hn ξ θ₀ T)

/-- Entrywise adjoint variational ODE satisfied by `unpertFundMatInv`. -/
theorem hasDerivAt_unpertFundMatInv {n : ℕ} (hn : 1 ≤ n) (ξ θ₀ T : ℝ) (i j : Fin 4) :
    HasDerivAt (fun s ↦ unpertFundMatInv n ξ θ₀ s i j)
      (-(unpertFundMatInv n ξ θ₀ T * unpertDF0Mat n ξ (unpertEjection n ξ θ₀ T)) i j) T := by
  have hJ : ∀ p q, HasDerivAt (fun _ : ℝ ↦ (-symplecticJ4) p q) 0 T :=
    fun _ _ ↦ hasDerivAt_const T _
  have hXT : ∀ p q, HasDerivAt (fun s ↦ (unpertFundMat n ξ θ₀ s)ᵀ p q)
      ((unpertDF0Mat n ξ (unpertEjection n ξ θ₀ T) * unpertFundMat n ξ θ₀ T)ᵀ p q) T :=
    fun p q ↦ hasDerivAt_unpertFundMat hn ξ θ₀ T q p
  have h1 := hasDerivAt_mat_mul (A := fun _ ↦ -symplecticJ4)
    (B := fun s ↦ (unpertFundMat n ξ θ₀ s)ᵀ) (A' := fun _ ↦ 0)
    (B' := fun s ↦ (unpertDF0Mat n ξ (unpertEjection n ξ θ₀ s) * unpertFundMat n ξ θ₀ s)ᵀ)
    hJ hXT
  have h2 := hasDerivAt_mat_mul
    (A := fun s ↦ -symplecticJ4 * (unpertFundMat n ξ θ₀ s)ᵀ)
    (B := fun s ↦ twistedSymplecticMat ξ (unpertEjection n ξ θ₀ s))
    (A' := fun s ↦ 0 * (unpertFundMat n ξ θ₀ s)ᵀ +
      (-symplecticJ4) * (unpertDF0Mat n ξ (unpertEjection n ξ θ₀ s) * unpertFundMat n ξ θ₀ s)ᵀ)
    (B' := fun s ↦
      let z := unpertEjection n ξ θ₀ s
      Matrix.of
        ![![0, -16 * (z 0 * z 2 + z 1 * z 3) * ξ ^ 3, 0, 0],
          ![16 * (z 0 * z 2 + z 1 * z 3) * ξ ^ 3, 0, 0, 0],
          ![0, 0, 0, 0],
          ![0, 0, 0, 0]])
    h1 (hasDerivAt_twistedSymplecticMat_unpertEjection hn ξ θ₀ T)
  set Y : Matrix (Fin 4) (Fin 4) ℝ :=
    (0 * (unpertFundMat n ξ θ₀ T)ᵀ +
        (-symplecticJ4) * (unpertDF0Mat n ξ (unpertEjection n ξ θ₀ T) * unpertFundMat n ξ θ₀ T)ᵀ) *
      twistedSymplecticMat ξ (unpertEjection n ξ θ₀ T) +
    (-symplecticJ4 * (unpertFundMat n ξ θ₀ T)ᵀ) *
      (let z := unpertEjection n ξ θ₀ T
       Matrix.of
        ![![0, -16 * (z 0 * z 2 + z 1 * z 3) * ξ ^ 3, 0, 0],
          ![16 * (z 0 * z 2 + z 1 * z 3) * ξ ^ 3, 0, 0, 0],
          ![0, 0, 0, 0],
          ![0, 0, 0, 0]])
  have hY : ∀ p q, HasDerivAt (fun s ↦ unpertFundMatInv n ξ θ₀ s p q) (Y p q) T := h2
  have hYX : Y * unpertFundMat n ξ θ₀ T +
      unpertFundMatInv n ξ θ₀ T *
        (unpertDF0Mat n ξ (unpertEjection n ξ θ₀ T) * unpertFundMat n ξ θ₀ T) = 0 := by
    ext p q
    have hprod := hasDerivAt_mat_mul (A := unpertFundMatInv n ξ θ₀) (B := unpertFundMat n ξ θ₀)
      (A' := fun _ ↦ Y)
      (B' := fun s ↦ unpertDF0Mat n ξ (unpertEjection n ξ θ₀ s) * unpertFundMat n ξ θ₀ s)
      hY (hasDerivAt_unpertFundMat hn ξ θ₀ T) p q
    have hconst : HasDerivAt (fun s ↦ (unpertFundMatInv n ξ θ₀ s * unpertFundMat n ξ θ₀ s) p q)
        0 T := by
      have heq : (fun s ↦ (unpertFundMatInv n ξ θ₀ s * unpertFundMat n ξ θ₀ s) p q) =
          fun _ ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ) p q :=
        funext fun s ↦ by rw [unpertFundMatInv_mul_unpertFundMat hn]
      rw [heq]; exact hasDerivAt_const T _
    exact hprod.unique hconst
  have hYeq : Y = -(unpertFundMatInv n ξ θ₀ T * unpertDF0Mat n ξ (unpertEjection n ξ θ₀ T)) := by
    have hmul : (Y * unpertFundMat n ξ θ₀ T +
        unpertFundMatInv n ξ θ₀ T *
          (unpertDF0Mat n ξ (unpertEjection n ξ θ₀ T) * unpertFundMat n ξ θ₀ T)) *
        unpertFundMatInv n ξ θ₀ T = 0 := by rw [hYX, Matrix.zero_mul]
    rw [Matrix.add_mul, Matrix.mul_assoc, unpertFundMat_mul_unpertFundMatInv hn, Matrix.mul_one,
      Matrix.mul_assoc, Matrix.mul_assoc, unpertFundMat_mul_unpertFundMatInv hn,
      Matrix.mul_one] at hmul
    exact add_eq_zero_iff_eq_neg.mp hmul
  exact hasDerivAt_of_eq_fn (hY i j) (fun _ ↦ rfl) (congr_fun (congr_fun hYeq i) j).symm

private lemma continuous_unpertAuxA0 (n : ℕ) (ξ : ℝ) (i j : Fin 4) :
    Continuous (fun T ↦ unpertAuxA0 n ξ T i j) := by
  unfold unpertAuxA0
  fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;>
    fun_prop

theorem continuous_unpertFundMat (n : ℕ) (ξ θ₀ : ℝ) (i j : Fin 4) :
    Continuous (fun T ↦ unpertFundMat n ξ θ₀ T i j) := by
  have hrot : ∀ p q : Fin 4, Continuous (fun T ↦ phaseRotMat (-ejectionRotHalf n ξ T) p q) :=
    fun p q ↦ continuous_phaseRotMat_entry (continuous_ejectionRotHalf n ξ).neg p q
  have hA0 := continuous_unpertAuxA0 n ξ
  simp only [unpertFundMat_def, unpertFundMat0_def, Matrix.mul_apply, Fin.sum_univ_four]
  fun_prop

theorem continuous_unpertFundMatInv (n : ℕ) (ξ θ₀ : ℝ) (i j : Fin 4) :
    Continuous (fun T ↦ unpertFundMatInv n ξ θ₀ T i j) := by
  have hX := continuous_unpertFundMat n ξ θ₀
  have hz : ∀ k : Fin 4, Continuous (fun T ↦ unpertEjection n ξ θ₀ T k) :=
    continuous_pi_iff.mp (continuous_unpertEjection n ξ θ₀)
  have hΩ : ∀ p q : Fin 4,
      Continuous (fun T ↦ twistedSymplecticMat ξ (unpertEjection n ξ θ₀ T) p q) := by
    intro p q; fin_cases p <;> fin_cases q <;>
      dsimp only [twistedSymplecticMat, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  unfold unpertFundMatInv
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  fun_prop

end

end Papers.arxiv_2203_02950
