module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Hansen, "Reduced relative quantum
   entropy", arXiv:2209.06118 (v1), https://arxiv.org/abs/2209.06118. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2209_06118.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Convexity of Reduced Relative Quantum Entropy and Trace Exponential Concavity

This module formalizes the two main theorems of Frank Hansen's "Reduced relative quantum entropy"
(`arXiv:2209.06118v1`, `main.tex:89-159`), working strictly under standard Lean axioms:

- **Derivative of Lieb's power trace** (`main.tex:109, 113`): `hasDerivAt_re_trace_mul_rpow`
  differentiates `t ↦ RCLike.re (H * B ^ t * Hᴴ * A ^ (1 - t)).trace`, and
  `hasDerivAt_re_trace_mul_rpow_zero` evaluates the derivative at `t = 0`.
- **Logarithmic difference-quotient concavity** (`main.tex:100-118`): letting `p → 0⁺` in the
  difference quotient of rectangular Lieb concavity yields joint concavity of
  `(A, B) ↦ RCLike.re (Hᴴ * A * H * cfc Real.log B).trace -`
  `RCLike.re (H * Hᴴ * A * cfc Real.log A).trace`
  (`concaveOn_re_trace_conj_cfc_log_sub_mul_cfc_log`).
- **Joint convexity of reduced relative quantum entropy** (`main.tex:89-128`): via the
  decomposition `reducedRelativeEntropy_eq_decomp`, contraction `‖H‖ ≤ 1` (`H * Hᴴ ≤ 1`), and
  operator convexity of `A ↦ A * cfc Real.log A`, we establish
  `jointConvex_reducedRelativeEntropy` and `convexOn_reducedRelativeEntropy`.
- **Variational formula and Carlen–Lieb partial maximization** (`main.tex:132, 141-159`): Tropp's
  variational Legendre formula (`re_trace_mul_cfc_log_sub_le`, `isGreatest_re_trace_legendre`,
  `re_trace_eq_sSup_legendre`), the variational identity
  `re_trace_exp_add_conj_cfc_log_eq_neg_reducedRelativeEntropy` and its attainment
  `isGreatest_re_trace_exp_add_conj_cfc_log`, general partial maximization
  `concaveOn_partialMax_of_isGreatest`, and concavity of
  `A ↦ RCLike.re (NormedSpace.exp (L + Hᴴ * cfc Real.log A * H)).trace`
  (`concaveOn_re_trace_exp_add_conj_cfc_log`, `concave_re_trace_exp_add_conj_cfc_log`).

## Main declarations

- `Papers.«arxiv-2209.06118».hasDerivAt_re_trace_mul_rpow`
- `Papers.«arxiv-2209.06118».hasDerivAt_re_trace_mul_rpow_zero`
- `Papers.«arxiv-2209.06118».concaveOn_re_trace_conj_cfc_log_sub_mul_cfc_log`
- `Papers.«arxiv-2209.06118».reducedRelativeEntropy_eq_decomp`
- `Papers.«arxiv-2209.06118».jointConvex_reducedRelativeEntropy`
- `Papers.«arxiv-2209.06118».convexOn_reducedRelativeEntropy`
- `Papers.«arxiv-2209.06118».re_trace_mul_cfc_log_sub_le`
- `Papers.«arxiv-2209.06118».isGreatest_re_trace_legendre`
- `Papers.«arxiv-2209.06118».re_trace_eq_sSup_legendre`
- `Papers.«arxiv-2209.06118».re_trace_exp_add_conj_cfc_log_eq_neg_reducedRelativeEntropy`
- `Papers.«arxiv-2209.06118».isGreatest_re_trace_exp_add_conj_cfc_log`
- `Papers.«arxiv-2209.06118».concaveOn_partialMax_of_isGreatest`
- `Papers.«arxiv-2209.06118».concaveOn_re_trace_exp_add_conj_cfc_log`
- `Papers.«arxiv-2209.06118».concave_re_trace_exp_add_conj_cfc_log`

## Source correspondence

- `main.tex:89-91`, `main.tex:119-128`: `reducedRelativeEntropy_eq_decomp`,
  `jointConvex_reducedRelativeEntropy`, `convexOn_reducedRelativeEntropy`.
- `main.tex:99-118` (`\label{first concave map}`): `hasDerivAt_re_trace_mul_rpow`,
  `hasDerivAt_re_trace_mul_rpow_zero`, `concaveOn_re_trace_conj_cfc_log_sub_mul_cfc_log`.
- `main.tex:130-145`: `re_trace_mul_cfc_log_sub_le`, `isGreatest_re_trace_legendre`,
  `re_trace_eq_sSup_legendre`, `re_trace_exp_add_conj_cfc_log_eq_neg_reducedRelativeEntropy`,
  `isGreatest_re_trace_exp_add_conj_cfc_log`.
- `main.tex:147-159` (`\label{second concave map}`): `concaveOn_partialMax_of_isGreatest`,
  `concaveOn_re_trace_exp_add_conj_cfc_log`, `concave_re_trace_exp_add_conj_cfc_log`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_06118

open Filter Matrix NormedSpace Set Topology
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

/-! ### Derivative of Lieb Power Traces and Joint Concavity of the Limit Map -/

section FirstConcaveMap

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Derivative of `t ↦ RCLike.re (H * B ^ t * Hᴴ * A ^ (1 - t)).trace` at `p : ℝ` for positive
definite matrices `A` and `B`. -/
theorem hasDerivAt_re_trace_mul_rpow (H : Matrix m n 𝕜) {A : Matrix m m 𝕜} (hA : A.PosDef)
    {B : Matrix n n 𝕜} (hB : B.PosDef) (p : ℝ) :
    HasDerivAt (fun t : ℝ ↦ RCLike.re (H * B ^ t * Hᴴ * A ^ (1 - t)).trace)
      (RCLike.re (H * (B ^ p * cfc Real.log B) * Hᴴ * A ^ (1 - p) -
        H * B ^ p * Hᴴ * (A ^ (1 - p) * cfc Real.log A)).trace) p := by
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
  let hB_deriv := hasDerivAt_exp_smul_const (cfc Real.log B) p
  let hA_deriv :=
    (hasDerivAt_exp_smul_const (cfc Real.log A) (1 - p)).scomp p
      ((hasDerivAt_id p).const_sub (1 : ℝ))
  let conjLin : Matrix n n 𝕜 →ₗ[ℝ] Matrix m m 𝕜 :=
    { toFun := fun X ↦ H * X * Hᴴ
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  let φ := conjLin.mkContinuous (‖H‖ * ‖Hᴴ‖) fun X ↦ by
    calc
      ‖H * X * Hᴴ‖ ≤ ‖H * X‖ * ‖Hᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖H‖ * ‖X‖ * ‖Hᴴ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul H X) (norm_nonneg _)
      _ = ‖H‖ * ‖Hᴴ‖ * ‖X‖ := by ring
  let hHBH := φ.hasFDerivAt.comp_hasDerivAt p hB_deriv
  let hprod := hHBH.mul hA_deriv
  let trReLin : Matrix m m 𝕜 →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ RCLike.re M.trace
      map_add' := fun M N ↦ by simp
      map_smul' := fun r M ↦ by simp [RCLike.smul_re] }
  let trRe := trReLin.mkContinuous (Fintype.card m : ℝ) fun M ↦ by
    rw [Real.norm_eq_abs]
    exact (RCLike.abs_re_le_norm M.trace).trans (Matrix.norm_trace_le_card_mul_l2_opNorm M)
  have htr := trRe.hasFDerivAt.comp_hasDerivAt p hprod
  simp only [Function.comp_def, Pi.mul_apply, trRe, trReLin, φ, conjLin,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ← hB.rpow_eq_exp_smul_cfc_log, ← hA.rpow_eq_exp_smul_cfc_log,
    neg_smul, one_smul, mul_neg, ← sub_eq_add_neg] at htr
  exact htr

/-- Evaluation at `t = 0` of the derivative of `t ↦ RCLike.re (H * B ^ t * Hᴴ * A ^ (1 - t)).trace`
for positive definite `A` and `B`. -/
theorem hasDerivAt_re_trace_mul_rpow_zero (H : Matrix m n 𝕜) {A : Matrix m m 𝕜} (hA : A.PosDef)
    {B : Matrix n n 𝕜} (hB : B.PosDef) :
    HasDerivAt (fun t : ℝ ↦ RCLike.re (H * B ^ t * Hᴴ * A ^ (1 - t)).trace)
      (RCLike.re (Hᴴ * A * H * cfc Real.log B).trace -
        RCLike.re (H * Hᴴ * A * cfc Real.log A).trace) 0 := by
  have h0 := hasDerivAt_re_trace_mul_rpow H hA hB 0
  rw [sub_zero, CFC.rpow_zero _ hB.posSemidef.nonneg, CFC.rpow_one _ hA.posSemidef.nonneg,
    Matrix.one_mul, Matrix.mul_one] at h0
  convert h0 using 1
  rw [trace_sub, map_sub, ← Matrix.mul_assoc (H * Hᴴ) A (cfc Real.log A)]
  refine congrArg (fun x ↦ RCLike.re x - _) ?_
  rw [Matrix.mul_assoc H (cfc Real.log B) Hᴴ, Matrix.mul_assoc H (cfc Real.log B * Hᴴ) A,
    Matrix.trace_mul_comm H (cfc Real.log B * Hᴴ * A),
    Matrix.trace_mul_comm (Hᴴ * A * H) (cfc Real.log B)]
  simp only [Matrix.mul_assoc]

/-- Joint concavity of
`(A, B) ↦ RCLike.re (Hᴴ * A * H * cfc Real.log B).trace -
  RCLike.re (H * Hᴴ * A * cfc Real.log A).trace` on pairs of positive definite matrices. -/
theorem concaveOn_re_trace_conj_cfc_log_sub_mul_cfc_log (H : Matrix m n 𝕜) :
    ConcaveOn ℝ ({A : Matrix m m 𝕜 | A.PosDef} ×ˢ {B : Matrix n n 𝕜 | B.PosDef})
      (fun q : Matrix m m 𝕜 × Matrix n n 𝕜 ↦
        RCLike.re (Hᴴ * q.1 * H * cfc Real.log q.2).trace -
          RCLike.re (H * Hᴴ * q.1 * cfc Real.log q.1).trace) := by
  refine ⟨TauCeti.convex_setOfPred_posDef.prod TauCeti.convex_setOfPred_posDef,
    fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
  set q : Matrix m m 𝕜 × Matrix n n 𝕜 := a • q₁ + b • q₂
  have hA : q.1.PosDef := TauCeti.convex_setOfPred_posDef hq₁.1 hq₂.1 ha hb hab
  have hB : q.2.PosDef := TauCeti.convex_setOfPred_posDef hq₁.2 hq₂.2 ha hb hab
  let g : (Matrix m m 𝕜 × Matrix n n 𝕜) → ℝ → ℝ :=
    fun p t ↦ RCLike.re (H * p.2 ^ t * Hᴴ * p.1 ^ (1 - t)).trace
  let L₀ : (Matrix m m 𝕜 × Matrix n n 𝕜) → ℝ := fun p ↦ RCLike.re (H * Hᴴ * p.1).trace
  let f : (Matrix m m 𝕜 × Matrix n n 𝕜) → ℝ := fun p ↦
    RCLike.re (Hᴴ * p.1 * H * cfc Real.log p.2).trace -
      RCLike.re (H * Hᴴ * p.1 * cfc Real.log p.1).trace
  have hg₀ (p : Matrix m m 𝕜 × Matrix n n 𝕜) (hp₁ : p.1.PosDef) (hp₂ : p.2.PosDef) :
      g p 0 = L₀ p := by
    simp only [g, L₀, sub_zero, CFC.rpow_zero _ hp₂.posSemidef.nonneg,
      CFC.rpow_one _ hp₁.posSemidef.nonneg, Matrix.mul_one]
  have htend (p : Matrix m m 𝕜 × Matrix n n 𝕜) (hp₁ : p.1.PosDef) (hp₂ : p.2.PosDef) :
      Tendsto (fun t : ℝ ↦ t⁻¹ * (g p t - L₀ p)) (𝓝[>] 0) (𝓝 (f p)) := by
    have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp
      (hasDerivAt_re_trace_mul_rpow_zero H hp₁ hp₂)).2
    refine hs.congr' (eventually_mem_nhdsWithin.mono fun t _ ↦ ?_)
    simp only [slope_def_field, div_eq_inv_mul]
    rw [sub_zero, ← hg₀ p hp₁ hp₂]
  have hLHS : Tendsto (fun t : ℝ ↦ a * (t⁻¹ * (g q₁ t - L₀ q₁)) +
      b * (t⁻¹ * (g q₂ t - L₀ q₂))) (𝓝[>] 0) (𝓝 (a * f q₁ + b * f q₂)) :=
    ((htend q₁ hq₁.1 hq₁.2).const_mul a).add ((htend q₂ hq₂.1 hq₂.2).const_mul b)
  have hRHS : Tendsto (fun t : ℝ ↦ t⁻¹ * (g q t - L₀ q)) (𝓝[>] 0) (𝓝 (f q)) :=
    htend q hA hB
  refine le_of_tendsto_of_tendsto hLHS hRHS ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have hlieb := jointConcave_re_trace_mul_rpow_rect H ⟨ht.1.le, ht.2.le⟩
    hq₁.1 hq₂.1 hq₁.2 hq₂.2 ha hb hab
  have hL_lin : L₀ q = a * L₀ q₁ + b * L₀ q₂ := by
    simp only [L₀, q, Prod.fst_add, Prod.smul_fst, Matrix.mul_add, Matrix.mul_smul,
      trace_add, trace_smul, map_add, RCLike.smul_re]
  have hdiff : a * (g q₁ t - L₀ q₁) + b * (g q₂ t - L₀ q₂) ≤ g q t - L₀ q := by
    dsimp only [g, q, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd] at hlieb ⊢
    linarith
  have ht_pos : 0 ≤ t⁻¹ := (inv_pos.mpr ht.1).le
  calc
    a * (t⁻¹ * (g q₁ t - L₀ q₁)) + b * (t⁻¹ * (g q₂ t - L₀ q₂))
      = t⁻¹ * (a * (g q₁ t - L₀ q₁) + b * (g q₂ t - L₀ q₂)) := by ring
    _ ≤ t⁻¹ * (g q t - L₀ q) := mul_le_mul_of_nonneg_left hdiff ht_pos

end FirstConcaveMap

/-! ### Joint Convexity of Reduced Relative Quantum Entropy -/

section ReducedEntropyConvex

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Algebraic decomposition of `reducedRelativeEntropy` isolating the jointly concave logarithmic
trace term and the operator-convex term weighted by `1 - H * Hᴴ`. -/
theorem reducedRelativeEntropy_eq_decomp (H : Matrix m n 𝕜) (A : Matrix m m 𝕜)
    (B : Matrix n n 𝕜) :
    reducedRelativeEntropy H A B =
      -(RCLike.re (Hᴴ * A * H * cfc Real.log B).trace -
          RCLike.re (H * Hᴴ * A * cfc Real.log A).trace) +
        RCLike.re ((1 - H * Hᴴ) * (A * cfc Real.log A)).trace -
        RCLike.re A.trace + RCLike.re B.trace := by
  rw [reducedRelativeEntropy_apply, sub_mul, one_mul, Matrix.mul_assoc (H * Hᴴ) A (cfc Real.log A),
    trace_sub, map_sub]
  ring

/-- **Joint convexity of reduced relative quantum entropy (convex combination form):** for any
contraction `H` (`‖H‖ ≤ 1`), positive definite matrices `A₁, A₂` and `B₁, B₂`, and `a, b ≥ 0`
with `a + b = 1`, `S_H(a A₁ + b A₂ | a B₁ + b B₂) ≤ a S_H(A₁ | B₁) + b S_H(A₂ | B₂)`. -/
theorem jointConvex_reducedRelativeEntropy {H : Matrix m n 𝕜} (hH : ‖H‖ ≤ 1)
    {A₁ A₂ : Matrix m m 𝕜} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    {B₁ B₂ : Matrix n n 𝕜} (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    reducedRelativeEntropy H (a • A₁ + b • A₂) (a • B₁ + b • B₂) ≤
      a * reducedRelativeEntropy H A₁ B₁ + b * reducedRelativeEntropy H A₂ B₂ := by
  rw [reducedRelativeEntropy_eq_decomp, reducedRelativeEntropy_eq_decomp H A₁ B₁,
    reducedRelativeEntropy_eq_decomp H A₂ B₂]
  have h1 := (concaveOn_re_trace_conj_cfc_log_sub_mul_cfc_log H).2
    (⟨hA₁, hB₁⟩ : (A₁, B₁) ∈ {A : Matrix m m 𝕜 | A.PosDef} ×ˢ {B : Matrix n n 𝕜 | B.PosDef})
    (⟨hA₂, hB₂⟩ : (A₂, B₂) ∈ {A : Matrix m m 𝕜 | A.PosDef} ×ˢ {B : Matrix n n 𝕜 | B.PosDef})
    ha hb hab
  dsimp only [smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] at h1
  obtain rfl : a = 1 - b := by linarith
  have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have h2_op := mul_cfc_log_one_sub_smul_add_smul_le hA₁ hA₂ hb_mem
  have hP : (1 - H * Hᴴ).PosSemidef := posSemidef_one_sub_mul_conjTranspose_of_l2_opNorm_le_one hH
  have h2 := re_trace_mul_le_of_le hP h2_op
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
    map_add, RCLike.smul_re, RCLike.smul_re] at h2
  have h3 : -RCLike.re (((1 - b) • A₁ + b • A₂).trace) +
      RCLike.re (((1 - b) • B₁ + b • B₂).trace) =
      (1 - b) * (-RCLike.re A₁.trace + RCLike.re B₁.trace) +
        b * (-RCLike.re A₂.trace + RCLike.re B₂.trace) := by
    simp only [trace_add, trace_smul, map_add, RCLike.smul_re]
    ring
  linarith

/-- **Joint convexity of reduced relative quantum entropy (`ConvexOn` form):** for any contraction
`H` (`‖H‖ ≤ 1`), `(A, B) ↦ reducedRelativeEntropy H A B` is jointly convex on
`{A : Matrix m m 𝕜 | A.PosDef} ×ˢ {B : Matrix n n 𝕜 | B.PosDef}`. -/
theorem convexOn_reducedRelativeEntropy {H : Matrix m n 𝕜} (hH : ‖H‖ ≤ 1) :
    ConvexOn ℝ ({A : Matrix m m 𝕜 | A.PosDef} ×ˢ {B : Matrix n n 𝕜 | B.PosDef})
      (fun q : Matrix m m 𝕜 × Matrix n n 𝕜 ↦ reducedRelativeEntropy H q.1 q.2) :=
  ⟨TauCeti.convex_setOfPred_posDef.prod TauCeti.convex_setOfPred_posDef,
    fun _ hq₁ _ hq₂ _ _ ha hb hab ↦
      jointConvex_reducedRelativeEntropy hH hq₁.1 hq₂.1 hq₁.2 hq₂.2 ha hb hab⟩

end ReducedEntropyConvex

/-! ### Variational Formula and Carlen–Lieb Partial Maximization -/

section Variational

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Trace Legendre upper bound: for positive semidefinite `X` and positive definite `B`,
`RCLike.re (X * cfc Real.log B - X * cfc Real.log X + X).trace ≤ RCLike.re B.trace`. -/
theorem re_trace_mul_cfc_log_sub_le {X B : Matrix n n 𝕜} (hX : X.PosSemidef) (hB : B.PosDef) :
    RCLike.re (X * cfc Real.log B - X * cfc Real.log X + X).trace ≤ RCLike.re B.trace := by
  have hnonneg := reducedRelativeEntropy_one_nonneg hX hB
  rw [reducedRelativeEntropy_one_eq] at hnonneg
  simp only [trace_add, trace_sub, map_add, map_sub] at hnonneg ⊢
  linarith

/-- Attainment of the variational trace formula: `RCLike.re B.trace` is the greatest value of
`X ↦ RCLike.re (X * cfc Real.log B - X * cfc Real.log X + X).trace` over positive definite `X`. -/
theorem isGreatest_re_trace_legendre {B : Matrix n n 𝕜} (hB : B.PosDef) :
    IsGreatest
      ((fun X ↦ RCLike.re (X * cfc Real.log B - X * cfc Real.log X + X).trace) ''
        {X : Matrix n n 𝕜 | X.PosDef})
      (RCLike.re B.trace) := by
  refine ⟨⟨B, hB, ?_⟩, ?_⟩
  · simp only [sub_self, zero_add]
  · rintro _ ⟨X, hX, rfl⟩
    exact re_trace_mul_cfc_log_sub_le hX.posSemidef hB

/-- Supremum form of the variational trace formula for positive definite `B`. -/
theorem re_trace_eq_sSup_legendre {B : Matrix n n 𝕜} (hB : B.PosDef) :
    RCLike.re B.trace =
      sSup ((fun X ↦ RCLike.re (X * cfc Real.log B - X * cfc Real.log X + X).trace) ''
        {X : Matrix n n 𝕜 | X.PosDef}) :=
  (isGreatest_re_trace_legendre hB).csSup_eq.symm

/-- Algebraic identity expressing the Legendre objective at `L + Hᴴ * cfc Real.log A * H` in terms
of `-reducedRelativeEntropy Hᴴ X A + (RCLike.re (X * L).trace + RCLike.re A.trace)`. -/
theorem re_trace_exp_add_conj_cfc_log_eq_neg_reducedRelativeEntropy (H : Matrix m n 𝕜)
    (L X : Matrix n n 𝕜) (A : Matrix m m 𝕜) :
    RCLike.re (X * (L + Hᴴ * cfc Real.log A * H) - X * cfc Real.log X + X).trace =
      -reducedRelativeEntropy Hᴴ X A + (RCLike.re (X * L).trace + RCLike.re A.trace) := by
  rw [reducedRelativeEntropy_apply, conjTranspose_conjTranspose]
  have hcyc : (X * (Hᴴ * cfc Real.log A * H)).trace = (H * X * Hᴴ * cfc Real.log A).trace := by
    rw [Matrix.trace_mul_comm X, Matrix.mul_assoc (Hᴴ * cfc Real.log A) H X,
      Matrix.trace_mul_comm (Hᴴ * cfc Real.log A) (H * X)]
    simp only [Matrix.mul_assoc]
  simp only [mul_add, trace_add, trace_sub, map_add, map_sub]
  rw [hcyc]
  ring

/-- Variational attainment for `RCLike.re (NormedSpace.exp (L + Hᴴ * cfc Real.log A * H)).trace`
as the maximum over positive definite `X` of
`-reducedRelativeEntropy Hᴴ X A + (RCLike.re (X * L).trace + RCLike.re A.trace)`. -/
theorem isGreatest_re_trace_exp_add_conj_cfc_log (H : Matrix m n 𝕜) {L : Matrix n n 𝕜}
    (hL : L.IsHermitian) {A : Matrix m m 𝕜} (hA : A.PosDef) :
    IsGreatest
      ((fun X ↦ -reducedRelativeEntropy Hᴴ X A +
          (RCLike.re (X * L).trace + RCLike.re A.trace)) ''
        {X : Matrix n n 𝕜 | X.PosDef})
      (RCLike.re (NormedSpace.exp (L + Hᴴ * cfc Real.log A * H)).trace) := by
  have hlogA : (cfc Real.log A).IsHermitian := by
    rw [hA.isHermitian.cfc_eq Real.log, Matrix.IsHermitian, Matrix.IsHermitian.cfc,
      ← Matrix.star_eq_conjTranspose, ← map_star]
    congr 1
    ext i j
    by_cases hij : i = j
    · simp [Matrix.diagonal, hij]
    · simp [Matrix.diagonal, hij, Ne.symm hij]
  have hconj : (Hᴴ * cfc Real.log A * H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      conjTranspose_conjTranspose, hlogA.eq, Matrix.mul_assoc]
  have hM : (L + Hᴴ * cfc Real.log A * H).IsHermitian := hL.add hconj
  have hgl := isGreatest_re_trace_legendre hM.posDef_exp
  rw [hM.cfc_log_exp] at hgl
  have hfun :
      (fun X ↦ RCLike.re (X * (L + Hᴴ * cfc Real.log A * H) - X * cfc Real.log X + X).trace) =
        fun X ↦ -reducedRelativeEntropy Hᴴ X A +
          (RCLike.re (X * L).trace + RCLike.re A.trace) :=
    funext fun X ↦ re_trace_exp_add_conj_cfc_log_eq_neg_reducedRelativeEntropy H L X A
  rwa [hfun] at hgl

/-- General partial maximization theorem: if `f : E → F → ℝ` is jointly concave on `S ×ˢ T` and
for each `y ∈ T` the supremum over `x ∈ S` is attained by `g y`, then `g` is concave on `T`. -/
theorem concaveOn_partialMax_of_isGreatest {E F : Type*}
    [AddCommMonoid E] [SMul ℝ E] [AddCommMonoid F] [SMul ℝ F]
    {S : Set E} {T : Set F} {f : E → F → ℝ} {g : F → ℝ}
    (hf : ConcaveOn ℝ (S ×ˢ T) (fun p : E × F ↦ f p.1 p.2))
    (hmax : ∀ y ∈ T, IsGreatest ((fun x ↦ f x y) '' S) (g y)) :
    ConcaveOn ℝ T g := by
  have hconv : Convex ℝ T := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    obtain ⟨x₁, hx₁, _⟩ := (hmax y₁ hy₁).1
    obtain ⟨x₂, hx₂, _⟩ := (hmax y₂ hy₂).1
    exact (hf.1 (mk_mem_prod hx₁ hy₁) (mk_mem_prod hx₂ hy₂) ha hb hab).2
  refine ⟨hconv, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨x₁, hx₁, hgx₁⟩ := (hmax y₁ hy₁).1
  obtain ⟨x₂, hx₂, hgx₂⟩ := (hmax y₂ hy₂).1
  have hmem : a • (x₁, y₁) + b • (x₂, y₂) ∈ S ×ˢ T :=
    hf.1 (mk_mem_prod hx₁ hy₁) (mk_mem_prod hx₂ hy₂) ha hb hab
  have hconc := hf.2 (mk_mem_prod hx₁ hy₁) (mk_mem_prod hx₂ hy₂) ha hb hab
  have hle : f (a • x₁ + b • x₂) (a • y₁ + b • y₂) ≤ g (a • y₁ + b • y₂) :=
    (hmax (a • y₁ + b • y₂) hmem.2).2 ⟨a • x₁ + b • x₂, hmem.1, rfl⟩
  dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hconc
  rw [← hgx₁, ← hgx₂]
  exact hconc.trans hle

end Variational

/-! ### Concavity of `A ↦ Re Tr exp(L + Hᴴ log(A) H)` -/

section SecondConcaveMap

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- For a contraction `H` (`‖H‖ ≤ 1`) and Hermitian `L`, the function
`A ↦ RCLike.re (NormedSpace.exp (L + Hᴴ * cfc Real.log A * H)).trace` is concave on the positive
definite matrices `{A : Matrix m m 𝕜 | A.PosDef}`. -/
theorem concaveOn_re_trace_exp_add_conj_cfc_log {H : Matrix m n 𝕜} (hH : ‖H‖ ≤ 1)
    {L : Matrix n n 𝕜} (hL : L.IsHermitian) :
    ConcaveOn ℝ {A : Matrix m m 𝕜 | A.PosDef}
      (fun A ↦ RCLike.re (NormedSpace.exp (L + Hᴴ * cfc Real.log A * H)).trace) := by
  have hH' : ‖Hᴴ‖ ≤ 1 := by simpa only [Matrix.l2_opNorm_conjTranspose] using hH
  have hneg : ConcaveOn ℝ ({X : Matrix n n 𝕜 | X.PosDef} ×ˢ {A : Matrix m m 𝕜 | A.PosDef})
      (fun p : Matrix n n 𝕜 × Matrix m m 𝕜 ↦ -reducedRelativeEntropy Hᴴ p.1 p.2) :=
    (convexOn_reducedRelativeEntropy hH').neg
  have hlin : ConcaveOn ℝ ({X : Matrix n n 𝕜 | X.PosDef} ×ˢ {A : Matrix m m 𝕜 | A.PosDef})
      (fun p : Matrix n n 𝕜 × Matrix m m 𝕜 ↦
        RCLike.re (p.1 * L).trace + RCLike.re p.2.trace) := by
    refine ⟨TauCeti.convex_setOfPred_posDef.prod TauCeti.convex_setOfPred_posDef,
      fun p₁ _ p₂ _ a b _ _ _ ↦ ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, map_add, RCLike.smul_re]
    linarith
  exact concaveOn_partialMax_of_isGreatest (hneg.add hlin)
    fun A hA ↦ isGreatest_re_trace_exp_add_conj_cfc_log H hL hA

/-- Convex-combination form of concavity of
`A ↦ RCLike.re (NormedSpace.exp (L + Hᴴ * cfc Real.log A * H)).trace` on positive definite
matrices. -/
theorem concave_re_trace_exp_add_conj_cfc_log {H : Matrix m n 𝕜} (hH : ‖H‖ ≤ 1)
    {L : Matrix n n 𝕜} (hL : L.IsHermitian) {A₁ A₂ : Matrix m m 𝕜}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * RCLike.re (NormedSpace.exp (L + Hᴴ * cfc Real.log A₁ * H)).trace +
        b * RCLike.re (NormedSpace.exp (L + Hᴴ * cfc Real.log A₂ * H)).trace ≤
      RCLike.re (NormedSpace.exp (L + Hᴴ * cfc Real.log (a • A₁ + b • A₂) * H)).trace :=
  (concaveOn_re_trace_exp_add_conj_cfc_log hH hL).2 hA₁ hA₂ ha hb hab

end SecondConcaveMap

end Papers.arxiv_2209_06118

end
