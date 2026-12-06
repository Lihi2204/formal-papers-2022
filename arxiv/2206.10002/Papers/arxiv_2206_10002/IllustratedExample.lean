module

/- Source paper attribution (adapted work):
   Adapted from: Mustafa Aydin and Nazim I. Mahmudov, "The $\mu$-neutral fractional multi-delayed
   differential equations", arXiv:2206.10002v1 (2022-06-20), https://arxiv.org/abs/2206.10002.
   Copyright (c) 2022 Mustafa Aydin and Nazim I. Mahmudov, licensed under Creative Commons
   Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.FractionalCalculus.PsiVolterra
public import Papers.arxiv_2206_10002.KernelMatrix
public import Papers.arxiv_2206_10002.SemilinearWellPosedness
public import Papers.arxiv_2206_10002.SystemDefs

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 3 Numerical Example: Noncommuting Matrices, Well-Posedness, and Stability

Formalizes the $2 \times 2$ semilinear $\mu$-neutral fractional multi-delayed example from Section 3
(`main.tex`, Eq. (15), lines 591–622): coefficient matrices $A_1, A_2, B, F_1$
(both the literal matrix `exF₁` with entry `470` and the rescaled variant `exF₁Fixed` with entry
`0.470`), delays $r_0 = 0.3, r_1 = 0.2$, initial history $\varphi(t) = (t^3, 2t + 1)^\top$, and
nonlinearity $g(t, x)_i = \frac{e^t}{4(1 + e^t)} \sin(x_i)$.

## Main declarations

- `Papers.arxiv_2206_10002.exA₁`, `Papers.arxiv_2206_10002.exA₂`,
  `Papers.arxiv_2206_10002.exB`, `Papers.arxiv_2206_10002.exF₁`,
  `Papers.arxiv_2206_10002.exF₁Fixed`: $2 \times 2$ coefficient matrices from Section 3.
- `Papers.arxiv_2206_10002.exA`, `Papers.arxiv_2206_10002.exF`,
  `Papers.arxiv_2206_10002.exFFixed`, `Papers.arxiv_2206_10002.exR`,
  `Papers.arxiv_2206_10002.exPhi`, `Papers.arxiv_2206_10002.exG`: operator families, delay
  tuple, initial history, and semilinear forcing on $\mathbb{R}^2$.
- `Papers.arxiv_2206_10002.ex_noncomm`: pairwise noncommutativity of the coefficient matrices.
- `Papers.arxiv_2206_10002.norm_matrixOp_exA₁`, `Papers.arxiv_2206_10002.norm_matrixOp_exA₂`,
  `Papers.arxiv_2206_10002.norm_matrixOp_exB`, `Papers.arxiv_2206_10002.norm_matrixOp_exF₁`,
  `Papers.arxiv_2206_10002.norm_matrixOp_exF₁Fixed`: exact $L^\infty$ operator norms.
- `Papers.arxiv_2206_10002.continuousOn_exG`, `Papers.arxiv_2206_10002.exG_lipschitz`:
  continuity and global Lipschitz bound $L_g = 1 / 4$.
- `Papers.arxiv_2206_10002.not_isFractionalScale_sqrt`: $\sqrt{\cdot}$ is not admissible on
  $[0, 0.6]$.
- `Papers.arxiv_2206_10002.exists_unique_ex_sqrt_shift`,
  `Papers.arxiv_2206_10002.isUlamHyersStable_ex_sqrt_shift`,
  `Papers.arxiv_2206_10002.exists_unique_ex_id`,
  `Papers.arxiv_2206_10002.isUlamHyersStable_ex_id`: unconditional existence, uniqueness, and
  uniform Ulam–Hyers stability under both $\mu(t) = \sqrt{t + 1}$ and $\mu = \mathrm{id}$ (for
  both `exF` and `exFFixed`).
- `Papers.arxiv_2206_10002.ex_majorant_bound_gt_paper`: disproof of the `0.0509175` numerical
  approximation in `main.tex` line 621.

## Source correspondence

* `main.tex` (`arXiv:2206.10002v1`, Section 3, Eq. (15), lines 591–622).

## Formalization notes

- Entry `(0, 1)` of $F_1$ is printed as `470` (`main.tex` line 618), yielding
  $\|F_1\|_\infty = 47043 / 100 \ne 1$; restoring the decimal point to `0.470` (`exF₁Fixed`) gives
  $\|F_1^{\mathrm{fixed}}\|_\infty = 0.43 + 0.470 = 9 / 10 < 1$.
- The scale $\mu(t) = \sqrt{t}$ fails differentiability and positive derivative at $t = 0$
  (`not_isFractionalScale_sqrt`), whereas $\mu(t) = \sqrt{t + 1}$ and $\mu = \mathrm{id}$ satisfy
  `IsFractionalScale` on $[0, 0.6]$, giving unconditional well-posedness and Ulam–Hyers stability
  for both `exF` and `exFFixed`.
- For every choice of nonnegative majorant parameters $(A, B, F)$ in the scalar kernel, the
  $k = 0, \iota = 0$ term alone gives
  $\frac{1}{4}\sqrt{0.6}\,\mathcal{X}_{\sqrt{\cdot}}^{0.8,0.8}(0.6, 0) > 0.16 > 0.0509175$,
  refuting the numerical approximation `0.0509175` in line 621.
-/

namespace Papers.arxiv_2206_10002

public section

open Filter FractionalCalculus MeasureTheory Set
open scoped Topology

/-! ### 1. Coefficient Matrices, Noncommutativity, and Operator Norms -/

/-- First neutral matrix $A_1$ from `main.tex` lines 605–608. -/
@[expose] noncomputable def exA₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 17 / 100
    | 0, 1 => 83 / 100
    | 1, 0 => 0
    | 1, 1 => 35 / 100

/-- Definitional unfolding of `Papers.arxiv_2206_10002.exA₁`. -/
lemma exA₁_def :
    exA₁ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 17 / 100
      | 0, 1 => 83 / 100
      | 1, 0 => 0
      | 1, 1 => 35 / 100 := rfl

/-- Second neutral matrix $A_2$ from `main.tex` lines 609–612. -/
@[expose] noncomputable def exA₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 36 / 100
    | 0, 1 => 64 / 100
    | 1, 0 => 7 / 100
    | 1, 1 => 11 / 100

/-- Definitional unfolding of `Papers.arxiv_2206_10002.exA₂`. -/
lemma exA₂_def :
    exA₂ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 36 / 100
      | 0, 1 => 64 / 100
      | 1, 0 => 7 / 100
      | 1, 1 => 11 / 100 := rfl

/-- Linear non-delayed matrix $B$ from `main.tex` lines 613–616. -/
@[expose] noncomputable def exB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 33 / 100
    | 0, 1 => 0
    | 1, 0 => 3 / 100
    | 1, 1 => 125 / 1000

/-- Definitional unfolding of `Papers.arxiv_2206_10002.exB`. -/
lemma exB_def :
    exB = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 33 / 100
      | 0, 1 => 0
      | 1, 0 => 3 / 100
      | 1, 1 => 125 / 1000 := rfl

/-- Literal delayed matrix $F_1$ from `main.tex` line 618 (with entry `470`). -/
@[expose] noncomputable def exF₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 43 / 100
    | 0, 1 => 470
    | 1, 0 => 3 / 100
    | 1, 1 => 125 / 1000

/-- Definitional unfolding of `Papers.arxiv_2206_10002.exF₁`. -/
lemma exF₁_def :
    exF₁ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 43 / 100
      | 0, 1 => 470
      | 1, 0 => 3 / 100
      | 1, 1 => 125 / 1000 := rfl

/-- Decimal-restored delayed matrix $F_1^{\mathrm{fixed}}$ with `(0, 1)` entry `0.470`. -/
@[expose] noncomputable def exF₁Fixed : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 43 / 100
    | 0, 1 => 47 / 100
    | 1, 0 => 3 / 100
    | 1, 1 => 125 / 1000

/-- Definitional unfolding of `Papers.arxiv_2206_10002.exF₁Fixed`. -/
lemma exF₁Fixed_def :
    exF₁Fixed = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 43 / 100
      | 0, 1 => 47 / 100
      | 1, 0 => 3 / 100
      | 1, 1 => 125 / 1000 := rfl

private lemma ne_mul_comm_of_entry_ne (M N : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2)
    (h : (M * N) i j ≠ (N * M) i j) : M * N ≠ N * M := fun heq ↦
  h (by rw [heq])

/-- Pairwise noncommutativity of the Section 3 coefficient matrices. -/
theorem ex_noncomm :
    exA₁ * exA₂ ≠ exA₂ * exA₁ ∧ exA₁ * exB ≠ exB * exA₁ ∧
      exA₂ * exB ≠ exB * exA₂ ∧ exF₁ * exA₂ ≠ exA₂ * exF₁ ∧
      exF₁Fixed * exA₂ ≠ exA₂ * exF₁Fixed := by
  refine ⟨ne_mul_comm_of_entry_ne _ _ 0 0 ?_, ne_mul_comm_of_entry_ne _ _ 0 1 ?_,
    ne_mul_comm_of_entry_ne _ _ 0 1 ?_, ne_mul_comm_of_entry_ne _ _ 0 0 ?_,
    ne_mul_comm_of_entry_ne _ _ 0 0 ?_⟩ <;>
  · simp [Matrix.mul_apply, Fin.sum_univ_two, exA₁, exA₂, exB, exF₁, exF₁Fixed]
    norm_num

section MatrixNorms

open scoped Matrix.Norms.Operator

private lemma linfty_opNorm_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M‖ = max (|M 0 0| + |M 0 1|) (|M 1 0| + |M 1 1|) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [Matrix.linfty_opNorm_def, huniv, Finset.sup_insert, Finset.sup_singleton,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
    NNReal.coe_max, NNReal.coe_add, NNReal.coe_add]
  simp

/-- Exact $L^\infty$ operator norm `‖matrixOp exA₁‖ = 1`. -/
theorem norm_matrixOp_exA₁ : ‖matrixOp exA₁‖ = 1 := by
  rw [norm_matrixOp, linfty_opNorm_fin2]
  simp [exA₁]; norm_num

/-- Exact $L^\infty$ operator norm `‖matrixOp exA₂‖ = 1`. -/
theorem norm_matrixOp_exA₂ : ‖matrixOp exA₂‖ = 1 := by
  rw [norm_matrixOp, linfty_opNorm_fin2]
  simp [exA₂]; norm_num

/-- Exact $L^\infty$ operator norm `‖matrixOp exB‖ = 33 / 100`. -/
theorem norm_matrixOp_exB : ‖matrixOp exB‖ = 33 / 100 := by
  rw [norm_matrixOp, linfty_opNorm_fin2]
  simp [exB]; norm_num

/-- Exact $L^\infty$ operator norm of the literal `exF₁`: `‖matrixOp exF₁‖ = 47043 / 100 ≠ 1`. -/
theorem norm_matrixOp_exF₁ : ‖matrixOp exF₁‖ = 47043 / 100 ∧ ‖matrixOp exF₁‖ ≠ 1 := by
  have hnorm : ‖matrixOp exF₁‖ = 47043 / 100 := by
    rw [norm_matrixOp, linfty_opNorm_fin2]
    simp [exF₁]; norm_num
  exact ⟨hnorm, by rw [hnorm]; norm_num⟩

/-- Exact $L^\infty$ operator norm of `exF₁Fixed`: `‖matrixOp exF₁Fixed‖ = 9 / 10` (so `≤ 1`). -/
theorem norm_matrixOp_exF₁Fixed :
    ‖matrixOp exF₁Fixed‖ = 9 / 10 ∧ ‖matrixOp exF₁Fixed‖ ≤ 1 := by
  have hnorm : ‖matrixOp exF₁Fixed‖ = 9 / 10 := by
    rw [norm_matrixOp, linfty_opNorm_fin2]
    simp [exF₁Fixed]; norm_num
  exact ⟨hnorm, by rw [hnorm]; norm_num⟩

end MatrixNorms

/-! ### 2. Delays, History, Nonlinearity, and Scale Admissibility -/

/-- Neutral continuous linear operator family `(matrixOp exA₁, matrixOp exA₂)` on `Fin 2 → ℝ`. -/
@[expose] noncomputable def exA : Fin 2 → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :=
  fun m ↦ if m = 0 then matrixOp exA₁ else matrixOp exA₂

/-- Definitional unfolding of `Papers.arxiv_2206_10002.exA`. -/
lemma exA_def : exA = fun m ↦ if m = 0 then matrixOp exA₁ else matrixOp exA₂ := rfl

/-- Literal delayed continuous linear operator family `(matrixOp exF₁, 0)` on `Fin 2 → ℝ`. -/
@[expose] noncomputable def exF : Fin 2 → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :=
  fun m ↦ if m = 0 then matrixOp exF₁ else 0

/-- Definitional unfolding of `Papers.arxiv_2206_10002.exF`. -/
lemma exF_def : exF = fun m ↦ if m = 0 then matrixOp exF₁ else 0 := rfl

/-- Decimal-restored delayed operator family `(matrixOp exF₁Fixed, 0)` on `Fin 2 → ℝ`. -/
@[expose] noncomputable def exFFixed : Fin 2 → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :=
  fun m ↦ if m = 0 then matrixOp exF₁Fixed else 0

/-- Definitional unfolding of `Papers.arxiv_2206_10002.exFFixed`. -/
lemma exFFixed_def : exFFixed = fun m ↦ if m = 0 then matrixOp exF₁Fixed else 0 := rfl

/-- Delay tuple `(0.3, 0.2)` from `main.tex` Eq. (15). -/
@[expose] noncomputable def exR : Fin 2 → ℝ :=
  fun m ↦ if m = 0 then 3 / 10 else 1 / 5

/-- Definitional unfolding of `Papers.arxiv_2206_10002.exR`. -/
lemma exR_def : exR = fun m ↦ if m = 0 then 3 / 10 else 1 / 5 := rfl

/-- Initial history $\varphi(t) = (t^3, 2t + 1)^\top$ from `main.tex` line 600. -/
@[expose] noncomputable def exPhi : ℝ → (Fin 2 → ℝ) :=
  fun t i ↦ if i = 0 then t ^ 3 else 2 * t + 1

/-- Definitional unfolding of `Papers.arxiv_2206_10002.exPhi`. -/
lemma exPhi_def : exPhi = fun t i ↦ if i = 0 then t ^ 3 else 2 * t + 1 := rfl

/-- Nonlinear forcing $g(t, x)_i = \frac{e^t}{4(1 + e^t)} \sin(x_i)$ from `main.tex` line 597. -/
@[expose] noncomputable def exG : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun t x i ↦ Real.exp t / (4 * (1 + Real.exp t)) * Real.sin (x i)

/-- Definitional unfolding of `Papers.arxiv_2206_10002.exG`. -/
lemma exG_def : exG = fun t x i ↦ Real.exp t / (4 * (1 + Real.exp t)) * Real.sin (x i) := rfl

private lemma exR_pos : ∀ m : Fin 2, 0 < exR m := fun m ↦ by
  fin_cases m <;> norm_num [exR]

/-- The delay radius of `exR` equals `3 / 10`. -/
theorem delayRadius_exR : delayRadius exR = 3 / 10 := by
  refine le_antisymm ?_ ?_
  · rw [delayRadius_le_iff (by norm_num)]
    intro m; fin_cases m <;> norm_num [exR]
  · simpa [exR] using le_delayRadius exR 0

/-- Continuity of `exPhi` on `[-delayRadius exR, 0]`. -/
theorem continuousOn_exPhi : ContinuousOn exPhi (Icc (-delayRadius exR) 0) := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  fin_cases i
  · change ContinuousOn (fun y : ℝ ↦ y ^ 3) _; fun_prop
  · change ContinuousOn (fun y : ℝ ↦ 2 * y + 1) _; fun_prop

/-- Joint continuity of `exG` on `[0, 3 / 5] ×ˢ univ`. -/
theorem continuousOn_exG :
    ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) ↦ exG p.1 p.2) (Icc (0 : ℝ) (3 / 5) ×ˢ univ) := by
  have hden : ∀ p : ℝ × (Fin 2 → ℝ), 4 * (1 + Real.exp p.1) ≠ 0 := fun p ↦ by
    have := Real.exp_pos p.1; positivity
  have hfrac : Continuous fun p : ℝ × (Fin 2 → ℝ) ↦ Real.exp p.1 / (4 * (1 + Real.exp p.1)) :=
    (Real.continuous_exp.comp continuous_fst).div
      (continuous_const.mul (continuous_const.add (Real.continuous_exp.comp continuous_fst))) hden
  exact continuousOn_pi.mpr fun i ↦
    (hfrac.mul (Real.continuous_sin.comp ((continuous_apply i).comp continuous_snd))).continuousOn

/-- Global Lipschitz bound `1 / 4` for `exG` in the state variable on `[0, 3 / 5]`. -/
theorem exG_lipschitz :
    ∀ t ∈ Icc (0 : ℝ) (3 / 5), ∀ x y : Fin 2 → ℝ, ‖exG t x - exG t y‖ ≤ (1 / 4) * ‖x - y‖ := by
  intro t _ x y
  rw [Pi.norm_def]
  have hcoeff_nn : 0 ≤ Real.exp t / (4 * (1 + Real.exp t)) := by
    have := Real.exp_pos t; positivity
  have hcoeff_le : Real.exp t / (4 * (1 + Real.exp t)) ≤ 1 / 4 := by
    have hexp : 0 < Real.exp t := Real.exp_pos t
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hcoord : ∀ i : Fin 2, ‖exG t x i - exG t y i‖ ≤ (1 / 4) * ‖x - y‖ := fun i ↦ by
    have hsin : |Real.sin (x i) - Real.sin (y i)| ≤ |x i - y i| := Real.abs_sin_sub_sin_le _ _
    have hxy : |x i - y i| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) i
    rw [Real.norm_eq_abs]
    calc |exG t x i - exG t y i|
        = (Real.exp t / (4 * (1 + Real.exp t))) * |Real.sin (x i) - Real.sin (y i)| := by
          simp only [exG, ← mul_sub, abs_mul, abs_of_nonneg hcoeff_nn]
      _ ≤ (1 / 4) * |x i - y i| := mul_le_mul hcoeff_le hsin (abs_nonneg _) (by norm_num)
      _ ≤ (1 / 4) * ‖x - y‖ := mul_le_mul_of_nonneg_left hxy (by norm_num)
  have hnn : 0 ≤ ((1 / 4 : ℝ) * ‖x - y‖) := by positivity
  exact (pi_norm_le_iff_of_nonneg hnn).mpr hcoord

/-- The unshifted scale $\mu(t) = \sqrt{t}$ fails `IsFractionalScale` on $[0, 3 / 5]$ because
$\sqrt{\cdot}$ is not differentiable at $0$ (and its totalized derivative at $0$ vanishes). -/
theorem not_isFractionalScale_sqrt : ¬ IsFractionalScale Real.sqrt 0 (3 / 5) := by
  intro hμ
  have hd0 : DifferentiableAt ℝ Real.sqrt 0 := hμ.differentiableAt ⟨le_rfl, by norm_num⟩
  have hlim : Tendsto (fun x : ℝ ↦ x⁻¹ * (Real.sqrt x - Real.sqrt 0)) (𝓝[>] 0)
      (𝓝 (deriv Real.sqrt 0)) := by
    have ht := (hd0.hasDerivAt.tendsto_slope_zero_right)
    simpa [slope_def_field, div_eq_inv_mul] using ht
  have hneg : ∀ x ∈ Iio (0 : ℝ), Real.sqrt x = 0 := fun x hx ↦
    Real.sqrt_eq_zero_of_nonpos (mem_Iio.mp hx).le
  have hd_val : deriv Real.sqrt 0 = 0 := by
    have hlim_neg : Tendsto (fun x : ℝ ↦ x⁻¹ * (Real.sqrt x - Real.sqrt 0)) (𝓝[<] 0)
        (𝓝 (deriv Real.sqrt 0)) := by
      have ht := (hd0.hasDerivAt.tendsto_slope_zero_left)
      simpa [slope_def_field, div_eq_inv_mul] using ht
    have hzero : Tendsto (fun x : ℝ ↦ x⁻¹ * (Real.sqrt x - Real.sqrt 0)) (𝓝[<] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦ by
        simp [hneg x hx])
    exact tendsto_nhds_unique hlim_neg hzero
  have hpos_d : 0 < deriv Real.sqrt 0 := hμ.deriv_pos 0 ⟨le_rfl, by norm_num⟩
  linarith

/-! ### 3. Existence, Uniqueness, and Ulam–Hyers Stability for Admissible Scales -/

/-- Existence and uniqueness on $[-0.3, 0.6]$ for Eq. (15) with shifted scale
$\mu(t) = \sqrt{t + 1}$ and literal `exF`. -/
theorem exists_unique_ex_sqrt_shift :
    ∃ w : ℝ → (Fin 2 → ℝ),
      IsSemilinearNeutralSol (4 / 5) (3 / 5) (fun t ↦ Real.sqrt (t + 1))
        exR exA (matrixOp exB) exF exPhi exG w ∧
      ∀ w' : ℝ → (Fin 2 → ℝ),
        IsSemilinearNeutralSol (4 / 5) (3 / 5) (fun t ↦ Real.sqrt (t + 1))
          exR exA (matrixOp exB) exF exPhi exG w' →
        EqOn w' w (Icc (-delayRadius exR) (3 / 5)) :=
  exists_unique_semilinearNeutralSol (by norm_num) (by norm_num) (by norm_num)
    (isFractionalScale_sqrt_shift (3 / 5)) exR_pos continuousOn_exPhi continuousOn_exG exG_lipschitz

/-- Uniform Ulam–Hyers stability on $[0, 0.6]$ for Eq. (15) with shifted scale
$\mu(t) = \sqrt{t + 1}$ and literal `exF`. -/
theorem isUlamHyersStable_ex_sqrt_shift :
    IsUlamHyersStable (4 / 5) (3 / 5) (fun t ↦ Real.sqrt (t + 1))
      exR exA (matrixOp exB) exF exPhi exG :=
  isUlamHyersStable_semilinear (by norm_num) (by norm_num) (by norm_num)
    (isFractionalScale_sqrt_shift (3 / 5)) exR_pos continuousOn_exG exG_lipschitz

/-- Existence and uniqueness on $[-0.3, 0.6]$ for Eq. (15) with shifted scale
$\mu(t) = \sqrt{t + 1}$ and decimal-restored `exFFixed`. -/
theorem exists_unique_exFixed_sqrt_shift :
    ∃ w : ℝ → (Fin 2 → ℝ),
      IsSemilinearNeutralSol (4 / 5) (3 / 5) (fun t ↦ Real.sqrt (t + 1))
        exR exA (matrixOp exB) exFFixed exPhi exG w ∧
      ∀ w' : ℝ → (Fin 2 → ℝ),
        IsSemilinearNeutralSol (4 / 5) (3 / 5) (fun t ↦ Real.sqrt (t + 1))
          exR exA (matrixOp exB) exFFixed exPhi exG w' →
        EqOn w' w (Icc (-delayRadius exR) (3 / 5)) :=
  exists_unique_semilinearNeutralSol (by norm_num) (by norm_num) (by norm_num)
    (isFractionalScale_sqrt_shift (3 / 5)) exR_pos continuousOn_exPhi continuousOn_exG exG_lipschitz

/-- Uniform Ulam–Hyers stability on $[0, 0.6]$ for Eq. (15) with shifted scale
$\mu(t) = \sqrt{t + 1}$ and decimal-restored `exFFixed`. -/
theorem isUlamHyersStable_exFixed_sqrt_shift :
    IsUlamHyersStable (4 / 5) (3 / 5) (fun t ↦ Real.sqrt (t + 1))
      exR exA (matrixOp exB) exFFixed exPhi exG :=
  isUlamHyersStable_semilinear (by norm_num) (by norm_num) (by norm_num)
    (isFractionalScale_sqrt_shift (3 / 5)) exR_pos continuousOn_exG exG_lipschitz

/-- Existence and uniqueness on $[-0.3, 0.6]$ for Eq. (15) with classical scale
$\mu = \mathrm{id}$. -/
theorem exists_unique_ex_id :
    ∃ w : ℝ → (Fin 2 → ℝ),
      IsSemilinearNeutralSol (4 / 5) (3 / 5) id
        exR exA (matrixOp exB) exF exPhi exG w ∧
      ∀ w' : ℝ → (Fin 2 → ℝ),
        IsSemilinearNeutralSol (4 / 5) (3 / 5) id
          exR exA (matrixOp exB) exF exPhi exG w' →
        EqOn w' w (Icc (-delayRadius exR) (3 / 5)) :=
  exists_unique_semilinearNeutralSol (by norm_num) (by norm_num) (by norm_num)
    (isFractionalScale_id 0 (3 / 5)) exR_pos continuousOn_exPhi continuousOn_exG exG_lipschitz

/-- Uniform Ulam–Hyers stability on $[0, 0.6]$ for Eq. (15) with classical scale
$\mu = \mathrm{id}$. -/
theorem isUlamHyersStable_ex_id :
    IsUlamHyersStable (4 / 5) (3 / 5) id exR exA (matrixOp exB) exF exPhi exG :=
  isUlamHyersStable_semilinear (by norm_num) (by norm_num) (by norm_num)
    (isFractionalScale_id 0 (3 / 5)) exR_pos continuousOn_exG exG_lipschitz

/-! ### 4. Refutation of the Scalar Contraction Estimate `0.0509175` in Line 621 -/

private lemma neutralResolve_nonneg {d : ℕ} {A : Fin d → ℝ} {G : (Fin d → ℕ) → ℝ}
    (hA : ∀ m, 0 ≤ A m) (hG : ∀ ι, 0 ≤ G ι) (ι : Fin d → ℕ) :
    0 ≤ neutralResolve A G ι := by
  suffices h : ∀ n ι', ∑ m : Fin d, ι' m = n → 0 ≤ neutralResolve A G ι' from h _ ι rfl
  intro n
  refine Nat.strong_induction_on n fun n ih ι' hn ↦ ?_
  rw [neutralResolve_eq]
  refine add_nonneg (hG ι') (Finset.sum_nonneg fun m _ ↦ ?_)
  split_ifs with hm
  · have hlt : ∑ j : Fin d, Function.update ι' m (ι' m - 1) j < ∑ j : Fin d, ι' j := by
      have h1 := Finset.add_sum_erase Finset.univ (Function.update ι' m (ι' m - 1))
        (Finset.mem_univ m)
      have h2 := Finset.add_sum_erase Finset.univ ι' (Finset.mem_univ m)
      have heq : ∑ j ∈ Finset.univ.erase m, Function.update ι' m (ι' m - 1) j =
          ∑ j ∈ Finset.univ.erase m, ι' j :=
        Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [← h1, ← h2, heq, Function.update_self]; omega
    exact mul_nonneg (hA m) (ih _ (by omega) _ rfl)
  · exact le_rfl

private lemma delayedMatrixCoeff_nonneg {d : ℕ} {A : Fin d → ℝ} {B : ℝ} {F : Fin d → ℝ}
    (hA : ∀ m, 0 ≤ A m) (hB : 0 ≤ B) (hF : ∀ m, 0 ≤ F m) (k : ℕ) (ι : Fin d → ℕ) :
    0 ≤ delayedMatrixCoeff A B F k ι := by
  induction k generalizing ι with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      suffices h : ∀ n ι', ∑ m : Fin d, ι' m = n → 0 ≤ delayedMatrixCoeff A B F 1 ι' from
        h _ ι rfl
      intro n
      refine Nat.strong_induction_on n fun n ih' ι' hn ↦ ?_
      rw [delayedMatrixCoeff_one_eq_sum]
      refine add_nonneg (by split_ifs <;> norm_num) (Finset.sum_nonneg fun m _ ↦ ?_)
      split_ifs with hm
      · have h1 := Finset.add_sum_erase Finset.univ (Function.update ι' m (ι' m - 1))
          (Finset.mem_univ m)
        have h2 := Finset.add_sum_erase Finset.univ ι' (Finset.mem_univ m)
        have heq : ∑ j ∈ Finset.univ.erase m, Function.update ι' m (ι' m - 1) j =
            ∑ j ∈ Finset.univ.erase m, ι' j :=
          Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        have hlt : ∑ j : Fin d, Function.update ι' m (ι' m - 1) j < ∑ j : Fin d, ι' j := by
          rw [← h1, ← h2, heq, Function.update_self]; omega
        exact mul_nonneg (hA m) (ih' _ (by omega) _ rfl)
      · exact le_rfl
    | succ j =>
      rw [delayedMatrixCoeff_succ_succ]
      refine neutralResolve_nonneg hA (fun ι' ↦ add_nonneg (mul_nonneg hB (ih ι'))
        (Finset.sum_nonneg fun m _ ↦ ?_)) ι
      split_ifs with hm
      · exact mul_nonneg (hF m) (ih _)
      · exact le_rfl

private lemma gamma_four_fifths_le : Real.Gamma (4 / 5) ≤ 5 / 4 := by
  have hconv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) (show (0 : ℝ) ≤ 1 / 5 by norm_num)
    (show (0 : ℝ) ≤ 4 / 5 by norm_num) (show (1 / 5 : ℝ) + 4 / 5 = 1 by norm_num)
  have h95 : (1 / 5 : ℝ) * 1 + (4 / 5 : ℝ) * 2 = 9 / 5 := by norm_num
  have h2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have hgam : Real.Gamma (9 / 5) ≤ 1 := by
    simp only [Real.Gamma_one, h2, smul_eq_mul, mul_one] at hconv
    have h95' : (1 / 5 : ℝ) + 4 / 5 * 2 = 9 / 5 := by norm_num
    rw [h95'] at hconv
    linarith
  have hrec : Real.Gamma (9 / 5) = (4 / 5 : ℝ) * Real.Gamma (4 / 5) := by
    rw [show (9 / 5 : ℝ) = 4 / 5 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  linarith

/-- For any nonnegative scalar parameters $(A, B, F)$ and positive delays `exR`, the `k = 0, ι = 0`
summand of `delayedMittagLeffler A B F exR Real.sqrt (4 / 5) (4 / 5) (3 / 5) 0` forces
`L_g * (√0.6 - √0) * X(0.6, 0) > 16 / 100 > 0.0509175`. -/
theorem ex_majorant_bound_gt_of_nonneg (A : Fin 2 → ℝ) (B : ℝ) (F : Fin 2 → ℝ)
    (hA : ∀ m, 0 ≤ A m) (hB : 0 ≤ B) (hF : ∀ m, 0 ≤ F m) :
    509175 / 10000000 <
      (1 / 4 : ℝ) * (Real.sqrt (3 / 5) - Real.sqrt 0) *
        delayedMittagLeffler A B F exR Real.sqrt (4 / 5) (4 / 5) (3 / 5) 0 := by
  have hterm_nn : ∀ k : ℕ, ∀ ι ∈ delayBox exR (3 / 5 - 0),
      0 ≤ delayedMittagLefflerTerm A B F exR Real.sqrt (4 / 5) (4 / 5) (3 / 5) 0 k ι := by
    intro k ι _
    rw [delayedMittagLefflerTerm_def]
    split_ifs with hle
    · have h0s : 0 ≤ 0 + delaySum exR ι := by
        rw [zero_add]; exact delaySum_nonneg (fun m ↦ (exR_pos m).le) ι
      have hdiff : 0 ≤ Real.sqrt (3 / 5) - Real.sqrt (0 + delaySum exR ι) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt hle)
      have hG : 0 < Real.Gamma ((k : ℝ) * (4 / 5) + 4 / 5) :=
        Real.Gamma_pos_of_pos (by positivity)
      rw [smul_eq_mul]
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg hdiff _) hG.le)
        (delayedMatrixCoeff_nonneg hA hB hF (k + 1) ι)
    · exact le_rfl
  have hsum_nn : ∀ k : ℕ,
      0 ≤ ∑ ι ∈ delayBox exR (3 / 5 - 0),
        delayedMittagLefflerTerm A B F exR Real.sqrt (4 / 5) (4 / 5) (3 / 5) 0 k ι :=
    fun k ↦ Finset.sum_nonneg fun ι hι ↦ hterm_nn k ι hι
  have hs_sqrt : MonotoneOn Real.sqrt (Icc 0 (max (3 / 5 : ℝ) 0)) :=
    fun _ _ _ _ hxy ↦ Real.sqrt_le_sqrt hxy
  have hsumm : Summable fun k : ℕ ↦ ∑ ι ∈ delayBox exR (3 / 5 - 0),
      delayedMittagLefflerTerm A B F exR Real.sqrt (4 / 5) (4 / 5) (3 / 5) 0 k ι :=
    summable_delayedMittagLeffler_sum A B F (fun m ↦ (exR_pos m).le) (by norm_num)
      (by norm_num) le_rfl hs_sqrt
  have hk0 : ∑ ι ∈ delayBox exR (3 / 5 - 0),
        delayedMittagLefflerTerm A B F exR Real.sqrt (4 / 5) (4 / 5) (3 / 5) 0 0 ι ≤
      delayedMittagLeffler A B F exR Real.sqrt (4 / 5) (4 / 5) (3 / 5) 0 := by
    rw [delayedMittagLeffler_def, ite_eq_left ⟨by norm_num, le_rfl⟩]
    exact Summable.le_tsum hsumm 0 fun k _ ↦ hsum_nn k
  have h0_mem : (0 : Fin 2 → ℕ) ∈ delayBox exR (3 / 5 - 0) :=
    (mem_delayBox_iff exR_pos).mpr (by simp; norm_num)
  have h0_term :
      delayedMittagLefflerTerm A B F exR Real.sqrt (4 / 5) (4 / 5) (3 / 5) 0 0 0 ≤
        ∑ ι ∈ delayBox exR (3 / 5 - 0),
          delayedMittagLefflerTerm A B F exR Real.sqrt (4 / 5) (4 / 5) (3 / 5) 0 0 ι :=
    Finset.single_le_sum (f := fun ι ↦
      delayedMittagLefflerTerm A B F exR Real.sqrt (4 / 5) (4 / 5) (3 / 5) 0 0 ι)
      (fun ι hι ↦ hterm_nn 0 ι hι) h0_mem
  have hterm_val :
      delayedMittagLefflerTerm A B F exR Real.sqrt (4 / 5) (4 / 5) (3 / 5) 0 0 0 =
        Real.sqrt (3 / 5) ^ (-(1 / 5 : ℝ)) / Real.Gamma (4 / 5) := by
    rw [delayedMittagLefflerTerm_def, delaySum_zero, add_zero, ite_eq_left (by norm_num),
      Real.sqrt_zero, sub_zero, zero_add, delayedMatrixCoeff_one_zero, smul_eq_mul, mul_one]
    norm_num
  have hsqrt_pos : 0 < Real.sqrt (3 / 5) := Real.sqrt_pos.mpr (by norm_num)
  have hpow_eq : Real.sqrt (3 / 5) * Real.sqrt (3 / 5) ^ (-(1 / 5 : ℝ)) =
      (3 / 5 : ℝ) ^ (2 / 5 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; norm_num
  have hpow_gt : (8 / 10 : ℝ) < (3 / 5 : ℝ) ^ (2 / 5 : ℝ) := by
    have hpow5 : ((8 / 10 : ℝ) ^ (5 : ℕ)) < ((3 / 5 : ℝ) ^ (2 : ℕ)) := by norm_num
    have hlt := Real.rpow_lt_rpow (by positivity) hpow5 (by norm_num : (0 : ℝ) < 1 / 5)
    rw [← Real.rpow_natCast (8 / 10 : ℝ) 5, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (3 / 5 : ℝ) 2, ← Real.rpow_mul (by norm_num),
      show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one,
      show ((2 : ℕ) : ℝ) * (1 / 5) = 2 / 5 by norm_num] at hlt
    exact hlt
  have hG45_pos : 0 < Real.Gamma (4 / 5) := Real.Gamma_pos_of_pos (by norm_num)
  have hlow : (16 / 100 : ℝ) <
      (1 / 4 : ℝ) * (Real.sqrt (3 / 5) - Real.sqrt 0) *
        delayedMittagLeffler A B F exR Real.sqrt (4 / 5) (4 / 5) (3 / 5) 0 := calc
    (16 / 100 : ℝ) = (1 / 4 : ℝ) * (8 / 10) / (5 / 4) := by norm_num
    _ < (1 / 4 : ℝ) * ((3 / 5 : ℝ) ^ (2 / 5 : ℝ)) / Real.Gamma (4 / 5) := by
        have h1 : (1 / 4 : ℝ) * (8 / 10) < (1 / 4 : ℝ) * ((3 / 5 : ℝ) ^ (2 / 5 : ℝ)) := by
          gcongr
        have h2 : (1 / 4 : ℝ) * (8 / 10) / (5 / 4) <
            (1 / 4 : ℝ) * ((3 / 5 : ℝ) ^ (2 / 5 : ℝ)) / (5 / 4) := by gcongr
        have h3 : (1 / 4 : ℝ) * ((3 / 5 : ℝ) ^ (2 / 5 : ℝ)) / (5 / 4) ≤
            (1 / 4 : ℝ) * ((3 / 5 : ℝ) ^ (2 / 5 : ℝ)) / Real.Gamma (4 / 5) :=
          div_le_div_of_nonneg_left (by positivity) hG45_pos gamma_four_fifths_le
        linarith
    _ = (1 / 4 : ℝ) * (Real.sqrt (3 / 5) - Real.sqrt 0) *
          delayedMittagLefflerTerm A B F exR Real.sqrt (4 / 5) (4 / 5) (3 / 5) 0 0 0 := by
        rw [Real.sqrt_zero, sub_zero, hterm_val, ← mul_div_assoc, mul_assoc, hpow_eq]
    _ ≤ (1 / 4 : ℝ) * (Real.sqrt (3 / 5) - Real.sqrt 0) *
          delayedMittagLeffler A B F exR Real.sqrt (4 / 5) (4 / 5) (3 / 5) 0 :=
        mul_le_mul_of_nonneg_left (h0_term.trans hk0)
          (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.sqrt_le_sqrt (by norm_num))))
  linarith

/-- Refutation of the `0.0509175` numerical value in `main.tex` line 621 for the Section 3
norm majorant `(‖A₁ + A₂‖_∞ = 2, ‖B‖_∞ = 0.33, ‖F₁^fixed‖_∞ ≤ 1)`. -/
theorem ex_majorant_bound_gt_paper :
    509175 / 10000000 <
      (1 / 4 : ℝ) * (Real.sqrt (3 / 5) - Real.sqrt 0) *
        delayedMittagLeffler (fun m : Fin 2 ↦ if m = 0 then (2 : ℝ) else 0) (33 / 100)
          (fun m : Fin 2 ↦ if m = 0 then (1 : ℝ) else 0) exR Real.sqrt (4 / 5) (4 / 5) (3 / 5) 0 :=
  ex_majorant_bound_gt_of_nonneg _ (33 / 100) _
    (fun m ↦ by fin_cases m <;> norm_num) (by norm_num) (fun m ↦ by fin_cases m <;> norm_num)

end

end Papers.arxiv_2206_10002
