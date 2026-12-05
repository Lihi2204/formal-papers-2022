module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cai, Zhuoran Yang, Zhaoran Wang,
   "Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable
   Sample Efficiency", arXiv:2204.09787 (v1), https://arxiv.org/abs/2204.09787. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09787.LinearKernelAsmp1
public import PaperLib.Analysis.ReproducingKernel.MeanEmbedding
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Verification of Assumption 2 via RKHS Bridge Construction

This module constructs the RKHS bridge kernel $\mathcal{Z}^\theta_h$ and verifies the invertible
observation operator assumption (`HasInvertibleEmission`, Assumption 2) for linear kernel POMDPs
under the RKHS Gram positive-definiteness assumption (`HasBridgeRKHSKernel`, Assumption 4,
`appendix.tex` §A.2, `Lemma \ref{22520303}`), and inhabits all assumptions simultaneously on a
non-uniform two-state, two-observation, two-action tabular witness, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_09787.LinearKernelPOMDP.nu`,
  `Papers.arxiv_2204_09787.LinearKernelPOMDP.Lambda`: induced observation densities
  $\nu^\theta_{h, i} = \mathbb{O}^\theta_h \psi_i$ and their RKHS Gram matrix $\Lambda^\theta_h$.
* `Papers.arxiv_2204_09787.LinearKernelPOMDP.HasBridgeRKHSKernel`: Assumption 4.
* `Papers.arxiv_2204_09787.LinearKernelPOMDP.linearKernelZ`,
  `Papers.arxiv_2204_09787.LinearKernelPOMDP.gammaBound`,
  `Papers.arxiv_2204_09787.LinearKernelPOMDP.hasInvertibleEmission`: explicit bridge kernel,
  uniform $L^1$ bound, and Assumption 2 witnesses (`Lemma \ref{22520303}`).
* `Papers.arxiv_2204_09787.exists_linearKernelPOMDP_asmp1_asmp4`: concrete non-uniform
  two-state, two-observation, two-action, horizon-two tabular witness jointly satisfying
  `HasLinearApprox`, `HasBridgeRKHSKernel`, and `HasInvertibleEmission`.
* `Papers.arxiv_2204_09787.exists_linearKernelPOMDP_hasBridgeRKHSKernel_not_hasInvertibleEmission`
  exhibits a concrete horizon-three counterexample with $\Theta = \mathbb{N}$ showing that
  unguarded `HasBridgeRKHSKernel` neither bounds `invLambdaNormSet` nor implies
  `HasInvertibleEmission`.

## Source correspondence

* `appendix.tex` §A.2 (Assumption `\ref{asmp4}`, Lemma `\ref{22520303}`).

## Formalization notes

* `hasInvertibleEmission` tracks $\theta$ explicitly in $\Lambda^\theta_h$ and
  $\mathcal{Z}^\theta_h$, requiring uniform boundedness `hbdd` of the inverse-Gram column $L^1$
  norms when $\Theta$ is infinite with $\theta$-varying emissions (discharged automatically in
  `hasInvertibleEmissionOfFinite` and `hasInvertibleEmissionOfEmitIndep`).
  `exists_linearKernelPOMDP_hasBridgeRKHSKernel_not_hasInvertibleEmission` constructs an explicit
  counterexample showing that `HasBridgeRKHSKernel` alone is insufficient for
  `HasInvertibleEmission` (or bounded `invLambdaNormSet`) when $\Theta$ is infinite and emissions
  vary with $\theta$.
-/

public section

noncomputable section

open MeasureTheory Filter Finset Set Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2204_09787

open scoped EpisodicPOMDP

/-! ### Assumption 4 and Verification of Assumption 2 (`Lemma \ref{22520303}`) -/

namespace LinearKernelPOMDP

section Asmp2Verification

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (LK : LinearKernelPOMDP S O A Θ)

/-- Induced observation distribution $\nu^\theta_{h, i}(o) =
\int_{\mathcal{S}} \mathcal{E}^\theta_h(o \mid s)\,\psi_i(s)\,d\mu_{\mathcal{S}}(s)$. -/
def nu {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    (θ : Θ) (h : ℕ) (i : Fin ds) (o : O) : ℝ :=
  LK.M.emissionFun θ h (A1.ψ i) o

theorem nu_def {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    (θ : Θ) (h : ℕ) (i : Fin ds) :
    LK.nu A1 θ h i = LK.M.emissionFun θ h (A1.ψ i) := by rfl

@[simp, grind =]
theorem nu_apply {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    (θ : Θ) (h : ℕ) (i : Fin ds) (o : O) :
    LK.nu A1 θ h i o = ∫ s, LK.M.emitDensity θ h o s * A1.ψ i s ∂LK.M.μS := by
  simp [nu]

lemma nu_nonneg {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    (θ : Θ) (h : ℕ) (i : Fin ds) (o : O) : 0 ≤ LK.nu A1 θ h i o := by
  rw [nu_apply]
  exact integral_nonneg fun s ↦ mul_nonneg (LK.M.emit_nonneg θ h o s) (A1.ψ_nonneg i s)

lemma measurable_nu {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    (θ : Θ) (h : ℕ) (i : Fin ds) : Measurable (LK.nu A1 θ h i) := by
  have heq : LK.nu A1 θ h i = fun o ↦ ∫ s, LK.M.emitDensity θ h o s * A1.ψ i s ∂LK.M.μS :=
    funext (LK.nu_apply A1 θ h i)
  rw [heq]
  exact ((LK.M.measurable_emit θ h).mul
    ((A1.measurable_ψ i).comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

lemma integrable_nu {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    (θ : Θ) (h : ℕ) (i : Fin ds) : Integrable (LK.nu A1 θ h i) LK.M.μO :=
  LK.M.integrable_emissionFun (LK.M.integrable_of_mem_span A1 (Submodule.subset_span ⟨i, rfl⟩))

lemma nu_integral {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    (θ : Θ) (h : ℕ) (i : Fin ds) : ∫ o, LK.nu A1 θ h i o ∂LK.M.μO = 1 := by
  have h_of := ofReal_integral_eq_lintegral_ofReal (LK.integrable_nu A1 θ h i)
    (ae_of_all _ (LK.nu_nonneg A1 θ h i))
  have hker : Measurable (fun p : O × S ↦
      ENNReal.ofReal (LK.M.emitDensity θ h p.1 p.2 * A1.ψ i p.2)) :=
    ((LK.M.measurable_emit θ h).mul ((A1.measurable_ψ i).comp measurable_snd)).ennreal_ofReal
  have h_ton : ∫⁻ o : O, ENNReal.ofReal (LK.nu A1 θ h i o) ∂LK.M.μO = 1 := by
    have hae : ∀ o : O, ∫⁻ s : S,
        ENNReal.ofReal (LK.M.emitDensity θ h o s * A1.ψ i s) ∂LK.M.μS =
        ENNReal.ofReal (LK.nu A1 θ h i o) := fun o ↦ by
      have hint_o : Integrable (fun s ↦ LK.M.emitDensity θ h o s * A1.ψ i s) LK.M.μS :=
        (LK.integrable_mul_emitDensity (integrable_of_integral_eq_one (A1.ψ_integral i)) θ h o)
          |>.congr (ae_of_all _ fun s ↦ mul_comm _ _)
      rw [nu_apply, ofReal_integral_eq_lintegral_ofReal hint_o
        (ae_of_all _ fun s ↦ mul_nonneg (LK.M.emit_nonneg θ h o s) (A1.ψ_nonneg i s))]
    simp_rw [← hae]
    rw [← MeasureTheory.lintegral_prod _ hker.aemeasurable,
      MeasureTheory.lintegral_prod_symm _ hker.aemeasurable]
    have hs : ∀ s : S, ∫⁻ o : O,
        ENNReal.ofReal (LK.M.emitDensity θ h o s * A1.ψ i s) ∂LK.M.μO =
        ENNReal.ofReal (A1.ψ i s) := fun s ↦ by
      have heq : (fun o : O ↦ ENNReal.ofReal (LK.M.emitDensity θ h o s * A1.ψ i s)) =
          fun o ↦ ENNReal.ofReal (LK.M.emitDensity θ h o s) * ENNReal.ofReal (A1.ψ i s) :=
        funext fun o ↦ ENNReal.ofReal_mul (LK.M.emit_nonneg θ h o s)
      have hme : Measurable (fun o : O ↦ ENNReal.ofReal (LK.M.emitDensity θ h o s)) :=
        ((LK.M.measurable_emit θ h).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
      rw [heq, lintegral_mul_const _ hme,
        ← ofReal_integral_eq_lintegral_ofReal
          (integrable_of_integral_eq_one (LK.M.emit_integral θ h s))
          (ae_of_all _ fun o ↦ LK.M.emit_nonneg θ h o s),
        LK.M.emit_integral θ h s, ENNReal.ofReal_one, one_mul]
    simp_rw [hs]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_of_integral_eq_one (A1.ψ_integral i)) (ae_of_all _ (A1.ψ_nonneg i)),
      A1.ψ_integral i, ENNReal.ofReal_one]
  rwa [h_ton, ENNReal.ofReal_eq_one] at h_of

/-- RKHS Gram matrix $\Lambda^\theta_h \in \mathbb{R}^{d_{\rm s} \times d_{\rm s}}$ of the
induced observation densities $\{\nu^\theta_{h, i}\}_{i=1}^{d_{\rm s}}$ with respect to a
positive-semidefinite kernel $\tilde{\mathcal{K}}$. -/
def Lambda {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    (k : O → O → ℝ) [Fact (RKHS.toOpKernel k).PosSemidef] (θ : Θ) (h : ℕ) :
    Matrix (Fin ds) (Fin ds) ℝ :=
  RKHS.kernelEmbedGram k LK.M.μO (LK.nu A1 θ h)

theorem Lambda_def {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    (k : O → O → ℝ) [Fact (RKHS.toOpKernel k).PosSemidef] (θ : Θ) (h : ℕ) :
    LK.Lambda A1 k θ h = RKHS.kernelEmbedGram k LK.M.μO (LK.nu A1 θ h) := by rfl

@[simp, grind =]
theorem Lambda_apply {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    (k : O → O → ℝ) [Fact (RKHS.toOpKernel k).PosSemidef] (θ : Θ) (h : ℕ) (i j : Fin ds) :
    LK.Lambda A1 k θ h i j =
      ⟪RKHS.kernelMeanEmbed k LK.M.μO (LK.nu A1 θ h i),
       RKHS.kernelMeanEmbed k LK.M.μO (LK.nu A1 θ h j)⟫_ℝ :=
  RKHS.kernelEmbedGram_apply k LK.M.μO (LK.nu A1 θ h) i j

/-- Bounded continuous PSD kernel regularity and positive-definiteness of the observation Gram
matrices $\Lambda^\theta_h \succ 0$. -/
structure HasBridgeRKHSKernel {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O] where
  /-- RKHS kernel $\tilde{\mathcal{K}} : \mathcal{O} \times \mathcal{O} \to \mathbb{R}$. -/
  k : O → O → ℝ
  /-- Positive semidefiniteness of $\tilde{\mathcal{K}}$. -/
  psd_k : RKHS.IsPsdKernel k
  /-- Joint continuity of $\tilde{\mathcal{K}}$. -/
  cont_k : Continuous (Function.uncurry k)
  /-- Uniform bound $|\tilde{\mathcal{K}}(x, y)| \le 1$. -/
  abs_k_le_one : ∀ x y, |k x y| ≤ 1
  /-- Positive definiteness $\Lambda^\theta_h \succ 0$ for all $(h, \theta) \in [H] \times
  \Theta$. -/
  posDef_Lambda : ∀ θ h, 1 ≤ h → h ≤ LK.M.H →
    ∀ [Fact (RKHS.toOpKernel k).PosSemidef], (LK.Lambda A1 k θ h).PosDef

lemma HasBridgeRKHSKernel.factPosSemidef {ds do_ : ℕ} {A1 : LK.M.HasLinearApprox ds do_}
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    (A4 : LK.HasBridgeRKHSKernel A1) : Fact (RKHS.toOpKernel A4.k).PosSemidef :=
  ⟨A4.psd_k.posSemidef_toOpKernel⟩

/-- Explicit bridge kernel $\mathcal{Z}^\theta_h(s, o) = \sum_{i, j} \psi_i(s)
[(\Lambda^\theta_h)^{-1}]_{i, j} \int_{\mathcal{O}} \nu^\theta_{h, j}(o') \tilde{\mathcal{K}}(o',
o)\,d\mu_{\mathcal{O}}(o')$ for $1 \le h \le H$ (and $0$ outside $[1, H]$). -/
def linearKernelZ {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    (k : O → O → ℝ) [Fact (RKHS.toOpKernel k).PosSemidef]
    (θ : Θ) (h : ℕ) (s : S) (o : O) : ℝ :=
  if 1 ≤ h ∧ h ≤ LK.M.H then
    ∑ i, ∑ j, A1.ψ i s * (LK.Lambda A1 k θ h)⁻¹ i j *
      ∫ o', LK.nu A1 θ h j o' * k o' o ∂LK.M.μO
  else 0

theorem linearKernelZ_def {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    (k : O → O → ℝ) [Fact (RKHS.toOpKernel k).PosSemidef] (θ : Θ) (h : ℕ) :
    LK.linearKernelZ A1 k θ h = fun s o ↦
      if 1 ≤ h ∧ h ≤ LK.M.H then
        ∑ i, ∑ j, A1.ψ i s * (LK.Lambda A1 k θ h)⁻¹ i j *
          ∫ o', LK.nu A1 θ h j o' * k o' o ∂LK.M.μO
      else 0 := by rfl

theorem linearKernelZ_apply {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    (k : O → O → ℝ) [Fact (RKHS.toOpKernel k).PosSemidef]
    (θ : Θ) (h : ℕ) (s : S) (o : O) :
    LK.linearKernelZ A1 k θ h s o =
      if 1 ≤ h ∧ h ≤ LK.M.H then
        ∑ i, ∑ j, A1.ψ i s * (LK.Lambda A1 k θ h)⁻¹ i j *
          ∫ o', LK.nu A1 θ h j o' * k o' o ∂LK.M.μO
      else 0 := by rfl

private lemma integrable_nu_smul_kerFun {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    (A4 : LK.HasBridgeRKHSKernel A1) [Fact (RKHS.toOpKernel A4.k).PosSemidef]
    (θ : Θ) (h : ℕ) (j : Fin ds) :
    Integrable (fun o' ↦ LK.nu A1 θ h j o' •
      RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel A4.k)) o' 1) LK.M.μO :=
  RKHS.integrable_smul_kerFun_one_of_abs_le A4.cont_k
    (LK.integrable_nu A1 θ h j) A4.abs_k_le_one

private lemma integral_nu_mul_k_eq_embed {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    (A4 : LK.HasBridgeRKHSKernel A1) [Fact (RKHS.toOpKernel A4.k).PosSemidef]
    (θ : Θ) (h : ℕ) (j : Fin ds) (o : O) :
    ∫ o', LK.nu A1 θ h j o' * A4.k o' o ∂LK.M.μO =
      (RKHS.kernelMeanEmbed A4.k LK.M.μO (LK.nu A1 θ h j)) o := by
  have heq : (fun o' ↦ LK.nu A1 θ h j o' * A4.k o' o) =
      fun o' ↦ A4.k o o' * LK.nu A1 θ h j o' :=
    funext fun o' ↦ by rw [A4.psd_k.symm o' o, mul_comm]
  rw [heq, RKHS.kernelMeanEmbed_apply (LK.integrable_nu_smul_kerFun A1 A4 θ h j) o]

private lemma continuous_integral_nu_mul_k {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    (A4 : LK.HasBridgeRKHSKernel A1) (θ : Θ) (h : ℕ) (j : Fin ds) :
    Continuous (fun o ↦ ∫ o', LK.nu A1 θ h j o' * A4.k o' o ∂LK.M.μO) := by
  have _ := A4.factPosSemidef
  have heq : (fun o ↦ ∫ o', LK.nu A1 θ h j o' * A4.k o' o ∂LK.M.μO) =
      fun o ↦ ⟪RKHS.kernelMeanEmbed A4.k LK.M.μO (LK.nu A1 θ h j),
        RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel A4.k)) o 1⟫_ℝ := by
    ext o; rw [LK.integral_nu_mul_k_eq_embed A1 A4 θ h j o, RKHS.inner_kerFun_one]
  rw [heq]
  exact continuous_const.inner (RKHS.continuous_kerFun_one A4.cont_k)

private lemma abs_integral_nu_mul_k_le_one {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    (A4 : LK.HasBridgeRKHSKernel A1) (θ : Θ) (h : ℕ) (j : Fin ds) (o : O) :
    |∫ o', LK.nu A1 θ h j o' * A4.k o' o ∂LK.M.μO| ≤ 1 := by
  have hint := LK.integrable_nu A1 θ h j
  have hm : AEStronglyMeasurable (fun o' ↦ LK.nu A1 θ h j o' * A4.k o' o) LK.M.μO :=
    (LK.measurable_nu A1 θ h j).aestronglyMeasurable.mul
      (A4.cont_k.comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
  have hint_mul : Integrable (fun o' ↦ LK.nu A1 θ h j o' * A4.k o' o) LK.M.μO := by
    refine hint.norm.mono' hm (ae_of_all _ fun o' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (LK.nu_nonneg A1 θ h j o')]
    exact mul_le_of_le_one_right (LK.nu_nonneg A1 θ h j o') (A4.abs_k_le_one o' o)
  calc |∫ o', LK.nu A1 θ h j o' * A4.k o' o ∂LK.M.μO|
      ≤ ∫ o', |LK.nu A1 θ h j o' * A4.k o' o| ∂LK.M.μO := abs_integral_le_integral_abs
    _ ≤ ∫ o', LK.nu A1 θ h j o' ∂LK.M.μO := integral_mono hint_mul.abs hint fun o' ↦ by
        rw [abs_mul, abs_of_nonneg (LK.nu_nonneg A1 θ h j o')]
        exact mul_le_of_le_one_right (LK.nu_nonneg A1 θ h j o') (A4.abs_k_le_one o' o)
    _ = 1 := LK.nu_integral A1 θ h j

private lemma abs_Lambda_le_one {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    (A4 : LK.HasBridgeRKHSKernel A1) [Fact (RKHS.toOpKernel A4.k).PosSemidef]
    (θ : Θ) (h : ℕ) (i j : Fin ds) :
    |LK.Lambda A1 A4.k θ h i j| ≤ 1 := by
  have hle_norm : ∀ r : Fin ds, ‖RKHS.kernelMeanEmbed A4.k LK.M.μO (LK.nu A1 θ h r)‖ ≤ 1 := by
    intro r
    have h1 := RKHS.norm_kernelMeanEmbed_le (k := A4.k) (μ := LK.M.μO) (p := LK.nu A1 θ h r)
      (C := 1) (fun z ↦ (le_abs_self _).trans (A4.abs_k_le_one z z))
      (LK.integrable_nu A1 θ h r)
    have hint_abs : ∫ z, |LK.nu A1 θ h r z| ∂LK.M.μO = 1 :=
      (integral_congr_ae
        (ae_of_all _ fun z ↦ abs_of_nonneg (LK.nu_nonneg A1 θ h r z))).trans
        (LK.nu_integral A1 θ h r)
    calc ‖RKHS.kernelMeanEmbed A4.k LK.M.μO (LK.nu A1 θ h r)‖
        ≤ √1 * ∫ z, |LK.nu A1 θ h r z| ∂LK.M.μO := h1
      _ = 1 := by rw [Real.sqrt_one, one_mul, hint_abs]
  rw [Lambda_apply]
  calc |⟪RKHS.kernelMeanEmbed A4.k LK.M.μO (LK.nu A1 θ h i),
          RKHS.kernelMeanEmbed A4.k LK.M.μO (LK.nu A1 θ h j)⟫_ℝ|
      ≤ ‖RKHS.kernelMeanEmbed A4.k LK.M.μO (LK.nu A1 θ h i)‖ *
          ‖RKHS.kernelMeanEmbed A4.k LK.M.μO (LK.nu A1 θ h j)‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul (hle_norm i) (hle_norm j) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Every column $L^1$ norm $\sum_i |[(\Lambda^\theta_h)^{-1}]_{i, j}|$ is at least $1$. -/
lemma one_le_colNorm_inv_Lambda {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    (A4 : LK.HasBridgeRKHSKernel A1) [Fact (RKHS.toOpKernel A4.k).PosSemidef]
    {θ : Θ} {h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ LK.M.H) (j : Fin ds) :
    1 ≤ ∑ i, |(LK.Lambda A1 A4.k θ h)⁻¹ i j| := by
  have hunit : IsUnit (LK.Lambda A1 A4.k θ h).det :=
    isUnit_iff_ne_zero.mpr (A4.posDef_Lambda θ h h1 h2).det_pos.ne'
  have hmul : (LK.Lambda A1 A4.k θ h * (LK.Lambda A1 A4.k θ h)⁻¹) j j = 1 := by
    rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hmul
  calc (1 : ℝ)
      = ∑ i, LK.Lambda A1 A4.k θ h j i * (LK.Lambda A1 A4.k θ h)⁻¹ i j := hmul.symm
    _ ≤ ∑ i, |LK.Lambda A1 A4.k θ h j i * (LK.Lambda A1 A4.k θ h)⁻¹ i j| :=
        Finset.sum_le_sum fun i _ ↦ le_abs_self _
    _ = ∑ i, |LK.Lambda A1 A4.k θ h j i| * |(LK.Lambda A1 A4.k θ h)⁻¹ i j| :=
        Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i, 1 * |(LK.Lambda A1 A4.k θ h)⁻¹ i j| := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (LK.abs_Lambda_le_one A1 A4 θ h j i) (abs_nonneg _)
    _ = ∑ i, |(LK.Lambda A1 A4.k θ h)⁻¹ i j| := Finset.sum_congr rfl fun i _ ↦ one_mul _

/-- Per-$(\theta, h)$ left-inversion identity $\mathbb{Z}^\theta_h \mathbb{O}^\theta_h f = f$ on
$\mathrm{span}(\psi)$. -/
theorem linearKernelZ_left_inv_on_span {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    (A4 : LK.HasBridgeRKHSKernel A1) [Fact (RKHS.toOpKernel A4.k).PosSemidef]
    {θ : Θ} {h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ LK.M.H)
    {f : S → ℝ} (hf : f ∈ Submodule.span ℝ (Set.range A1.ψ)) (s : S) :
    ∫ o, LK.linearKernelZ A1 A4.k θ h s o * LK.M.emissionFun θ h f o ∂LK.M.μO = f s := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨c, rfl⟩ := hf
  have hemit_span : ∀ o, LK.M.emissionFun θ h (∑ l, c l • A1.ψ l) o =
      ∑ l, c l * LK.nu A1 θ h l o := fun o ↦ by
    rw [LK.M.emissionFun_apply]
    have hker : (fun s' ↦ LK.M.emitDensity θ h o s' * (∑ l, c l • A1.ψ l) s') =
        fun s' ↦ ∑ l, c l * (LK.M.emitDensity θ h o s' * A1.ψ l s') := by
      ext s'; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hint_l : ∀ l, Integrable (fun s' ↦ LK.M.emitDensity θ h o s' * A1.ψ l s') LK.M.μS :=
      fun l ↦ (LK.integrable_mul_emitDensity
        (integrable_of_integral_eq_one (A1.ψ_integral l)) θ h o).congr
        (ae_of_all _ fun s' ↦ mul_comm _ _)
    rw [hker, integral_finsetSum Finset.univ fun l _ ↦ (hint_l l).const_mul _]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, nu_apply]
  have hint_ijl : ∀ i j l : Fin ds, Integrable (fun o : O ↦
      (A1.ψ i s * (LK.Lambda A1 A4.k θ h)⁻¹ i j * c l) *
        ((∫ o', LK.nu A1 θ h j o' * A4.k o' o ∂LK.M.μO) * LK.nu A1 θ h l o)) LK.M.μO :=
    fun i j l ↦ ((LK.integrable_nu A1 θ h l).norm.const_mul
      |A1.ψ i s * (LK.Lambda A1 A4.k θ h)⁻¹ i j * c l|).mono'
      ((((LK.continuous_integral_nu_mul_k A1 A4 θ h j).measurable.mul
        (LK.measurable_nu A1 θ h l)).const_mul _).aestronglyMeasurable)
      (ae_of_all _ fun o ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_mul, abs_of_nonneg (LK.nu_nonneg A1 θ h l o)]
        exact mul_le_of_le_one_left (LK.nu_nonneg A1 θ h l o)
          (LK.abs_integral_nu_mul_k_le_one A1 A4 θ h j o))
  have hprod : (fun o ↦ LK.linearKernelZ A1 A4.k θ h s o *
      LK.M.emissionFun θ h (∑ l, c l • A1.ψ l) o) =
      fun o ↦ ∑ i, ∑ j, ∑ l, (A1.ψ i s * (LK.Lambda A1 A4.k θ h)⁻¹ i j * c l) *
        ((∫ o', LK.nu A1 θ h j o' * A4.k o' o ∂LK.M.μO) * LK.nu A1 θ h l o) := by
    ext o
    rw [linearKernelZ_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨h1, h2⟩ hn), hemit_span o,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have h_gram : ∀ j l : Fin ds,
      ∫ o, (∫ o', LK.nu A1 θ h j o' * A4.k o' o ∂LK.M.μO) * LK.nu A1 θ h l o ∂LK.M.μO =
        LK.Lambda A1 A4.k θ h j l := fun j l ↦ by
    let emb := RKHS.kernelMeanEmbed A4.k LK.M.μO (LK.nu A1 θ h j)
    let L : RKHS.OfKernel (RKHS.toOpKernel A4.k) →L[ℝ] ℝ := innerSL ℝ emb
    have heq : (fun o ↦ (∫ o', LK.nu A1 θ h j o' * A4.k o' o ∂LK.M.μO) * LK.nu A1 θ h l o) =
        fun o ↦ L (LK.nu A1 θ h l o • RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel A4.k)) o 1) :=
      by
        ext o; rw [LK.integral_nu_mul_k_eq_embed A1 A4 θ h j o, ← RKHS.inner_kerFun_one emb o]
        simp only [L, innerSL_apply_apply, map_smul, smul_eq_mul, mul_comm]
    rw [heq, L.integral_comp_comm (LK.integrable_nu_smul_kerFun A1 A4 θ h l),
      ← RKHS.kernelMeanEmbed_def]
    exact (LK.Lambda_apply A1 A4.k θ h j l).symm
  rw [hprod, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ hint_ijl i j l]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hint_ijl _ j l]
  simp_rw [integral_finsetSum Finset.univ fun l _ ↦ hint_ijl _ _ l, integral_const_mul, h_gram]
  have hinv : (LK.Lambda A1 A4.k θ h)⁻¹ * LK.Lambda A1 A4.k θ h = 1 := Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (A4.posDef_Lambda θ h h1 h2).det_pos.ne')
  calc ∑ i, ∑ j, ∑ l, A1.ψ i s * (LK.Lambda A1 A4.k θ h)⁻¹ i j * c l *
          LK.Lambda A1 A4.k θ h j l
      = ∑ i, A1.ψ i s * ∑ l,
          (∑ j, (LK.Lambda A1 A4.k θ h)⁻¹ i j * LK.Lambda A1 A4.k θ h j l) * c l := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i, A1.ψ i s * ∑ l, (if i = l then (1 : ℝ) else 0) * c l :=
        Finset.sum_congr rfl fun i _ ↦ congrArg (A1.ψ i s * ·)
          (Finset.sum_congr rfl fun l _ ↦ by
            have hij := congrArg (fun M : Matrix (Fin ds) (Fin ds) ℝ ↦ M i l) hinv
            rw [Matrix.mul_apply, Matrix.one_apply] at hij; rw [hij])
    _ = ∑ i, c i * A1.ψ i s := Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    _ = (∑ i, c i • A1.ψ i) s := by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Per-$(\theta, h)$ $L^1$ bound $\int_{\mathcal{S}} |\mathcal{Z}^\theta_h(s, o)|\,
d\mu_{\mathcal{S}}(s) \le d_{\rm s} \max_{j} \sum_{i} |[(\Lambda^\theta_h)^{-1}]_{i, j}|$. -/
theorem linearKernelZ_l1_le {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    (A4 : LK.HasBridgeRKHSKernel A1) [Fact (RKHS.toOpKernel A4.k).PosSemidef]
    {θ : Θ} {h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ LK.M.H) (o : O) :
    ∫ s, |LK.linearKernelZ A1 A4.k θ h s o| ∂LK.M.μS ≤
      (ds : ℝ) * Finset.sup' Finset.univ ⟨⟨0, A1.ds_pos⟩, Finset.mem_univ _⟩
        (fun j ↦ ∑ i, |(LK.Lambda A1 A4.k θ h)⁻¹ i j|) := by
  let w : Fin ds → ℝ := fun i ↦
    ∑ j, (LK.Lambda A1 A4.k θ h)⁻¹ i j * ∫ o', LK.nu A1 θ h j o' * A4.k o' o ∂LK.M.μO
  have hZ_eq : ∀ s, LK.linearKernelZ A1 A4.k θ h s o = ∑ i, A1.ψ i s * w i := fun s ↦ by
    rw [linearKernelZ_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨h1, h2⟩ hn)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_i : ∀ i, Integrable (fun s ↦ A1.ψ i s * |w i|) LK.M.μS := fun i ↦
    (integrable_of_integral_eq_one (A1.ψ_integral i)).mul_const _
  have hint_Z : Integrable (fun s ↦ |∑ i, A1.ψ i s * w i|) LK.M.μS :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_of_integral_eq_one (A1.ψ_integral i)).mul_const (w i)).abs
  calc ∫ s, |LK.linearKernelZ A1 A4.k θ h s o| ∂LK.M.μS
      = ∫ s, |∑ i, A1.ψ i s * w i| ∂LK.M.μS :=
        integral_congr_ae (ae_of_all _ fun s ↦ congrArg abs (hZ_eq s))
    _ ≤ ∫ s, ∑ i, A1.ψ i s * |w i| ∂LK.M.μS :=
        integral_mono hint_Z (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i)
          fun s ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (A1.ψ_nonneg i s)])
    _ = ∑ i, |w i| := by
        rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_mul_const, A1.ψ_integral i, one_mul]
    _ ≤ ∑ i, ∑ j, |(LK.Lambda A1 A4.k θ h)⁻¹ i j| :=
        Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _)
              (LK.abs_integral_nu_mul_k_le_one A1 A4 θ h j o))
    _ = ∑ j, ∑ i, |(LK.Lambda A1 A4.k θ h)⁻¹ i j| := Finset.sum_comm
    _ ≤ ∑ _j : Fin ds, Finset.sup' Finset.univ ⟨⟨0, A1.ds_pos⟩, Finset.mem_univ _⟩
          (fun j ↦ ∑ i, |(LK.Lambda A1 A4.k θ h)⁻¹ i j|) := Finset.sum_le_sum fun j _ ↦
        Finset.le_sup' (fun j ↦ ∑ i, |(LK.Lambda A1 A4.k θ h)⁻¹ i j|) (Finset.mem_univ j)
    _ = (ds : ℝ) * Finset.sup' Finset.univ ⟨⟨0, A1.ds_pos⟩, Finset.mem_univ _⟩
          (fun j ↦ ∑ i, |(LK.Lambda A1 A4.k θ h)⁻¹ i j|) := by simp

/-- Set of column $L^1$ norms $\sum_i |[(\Lambda^\theta_h)^{-1}]_{i, j}|$ across $(h, \theta, j)$
for $1 \le h \le H$. -/
def invLambdaNormSet {ds do_ : ℕ} (A1 : LK.M.HasLinearApprox ds do_)
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    (A4 : LK.HasBridgeRKHSKernel A1) : Set ℝ :=
  let _ := A4.factPosSemidef
  {r : ℝ | ∃ (θ : Θ) (h : ℕ) (_ : 1 ≤ h) (_ : h ≤ LK.M.H) (j : Fin ds),
    r = ∑ i, |(LK.Lambda A1 A4.k θ h)⁻¹ i j|}

/-- Uniform $L^1 \to L^1$ bridge norm bound $\gamma = d_{\rm s} \sup_{\theta, h, j}
\sum_i |[(\Lambda^\theta_h)^{-1}]_{i, j}|$. -/
def gammaBound {ds do_ : ℕ} {A1 : LK.M.HasLinearApprox ds do_}
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    (A4 : LK.HasBridgeRKHSKernel A1) : ℝ :=
  (ds : ℝ) * sSup (LK.invLambdaNormSet A1 A4)

lemma gammaBound_pos {ds do_ : ℕ} {A1 : LK.M.HasLinearApprox ds do_}
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    (A4 : LK.HasBridgeRKHSKernel A1) (hbdd : BddAbove (LK.invLambdaNormSet A1 A4)) :
    0 < LK.gammaBound A4 := by
  have _ := A4.factPosSemidef
  have h1 : 1 ≤ sSup (LK.invLambdaNormSet A1 A4) :=
    (LK.one_le_colNorm_inv_Lambda A1 A4 le_rfl LK.M.H_pos ⟨0, A1.ds_pos⟩).trans
      (le_csSup hbdd ⟨LK.M.thetaStar, 1, le_rfl, LK.M.H_pos, ⟨0, A1.ds_pos⟩, rfl⟩)
  exact mul_pos (Nat.cast_pos.mpr A1.ds_pos) (lt_of_lt_of_le zero_lt_one h1)

/-- Verification of Assumption 2 (`HasInvertibleEmission`) under `HasBridgeRKHSKernel` and
uniform boundedness of the column $L^1$ norms of $(\Lambda^\theta_h)^{-1}$. -/
def hasInvertibleEmission {ds do_ : ℕ} {A1 : LK.M.HasLinearApprox ds do_}
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    (A4 : LK.HasBridgeRKHSKernel A1) (hbdd : BddAbove (LK.invLambdaNormSet A1 A4)) :
    LK.M.HasInvertibleEmission A1 := by
  have _ := A4.factPosSemidef
  refine
    { Z := LK.linearKernelZ A1 A4.k
      γ := LK.gammaBound A4
      γ_pos := LK.gammaBound_pos A4 hbdd
      measurable_Z := fun θ h ↦ ?_
      integrable_Z_left := fun θ h o ↦ ?_
      l1_Z_le := fun θ h o ↦ ?_
      left_inv_on_span := fun θ h h1 h2 f hf s ↦
        LK.linearKernelZ_left_inv_on_span A1 A4 h1 h2 hf s }
  · by_cases hh : 1 ≤ h ∧ h ≤ LK.M.H
    · have heq : (fun p : S × O ↦ LK.linearKernelZ A1 A4.k θ h p.1 p.2) =
          fun p ↦ ∑ i, ∑ j, (A1.ψ i p.1 * (LK.Lambda A1 A4.k θ h)⁻¹ i j) *
            ∫ o', LK.nu A1 θ h j o' * A4.k o' p.2 ∂LK.M.μO := by
        ext p; simp [linearKernelZ_apply, hh]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          (((A1.measurable_ψ i).comp measurable_fst).mul_const _).mul
            ((LK.continuous_integral_nu_mul_k A1 A4 θ h j).measurable.comp measurable_snd)
    · have heq : (fun p : S × O ↦ LK.linearKernelZ A1 A4.k θ h p.1 p.2) = fun _ ↦ 0 := by
        ext p; simp [linearKernelZ_apply, hh]
      rw [heq]; exact measurable_const
  · by_cases hh : 1 ≤ h ∧ h ≤ LK.M.H
    · have heq : (fun s ↦ LK.linearKernelZ A1 A4.k θ h s o) =
          fun s ↦ ∑ i, (∑ j, (LK.Lambda A1 A4.k θ h)⁻¹ i j *
            ∫ o', LK.nu A1 θ h j o' * A4.k o' o ∂LK.M.μO) * A1.ψ i s := by
        ext s; rw [linearKernelZ_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd hh hn)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        (integrable_of_integral_eq_one (A1.ψ_integral i)).const_mul _
    · have heq : (fun s ↦ LK.linearKernelZ A1 A4.k θ h s o) = fun _ ↦ 0 := by
        ext s; simp [linearKernelZ_apply, hh]
      rw [heq]; exact integrable_zero S ℝ LK.M.μS
  · by_cases hh : 1 ≤ h ∧ h ≤ LK.M.H
    · refine (LK.linearKernelZ_l1_le A1 A4 hh.1 hh.2 o).trans ?_
      rw [gammaBound]
      exact mul_le_mul_of_nonneg_left
        (Finset.sup'_le _ _ fun j _ ↦ le_csSup hbdd ⟨θ, h, hh.1, hh.2, j, rfl⟩)
        (Nat.cast_nonneg ds)
    · have heq : (fun s ↦ |LK.linearKernelZ A1 A4.k θ h s o|) = fun _ ↦ 0 := by
        ext s; simp [linearKernelZ_apply, hh]
      rw [heq, integral_zero]; exact (LK.gammaBound_pos A4 hbdd).le

/-- Specialization of `hasInvertibleEmission` when the parameter set $\Theta$ is finite
(uniform boundedness of $\|(\Lambda^\theta_h)^{-1}\|_{1 \to 1}$ holds automatically). -/
def hasInvertibleEmissionOfFinite [Finite Θ] {ds do_ : ℕ} {A1 : LK.M.HasLinearApprox ds do_}
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    (A4 : LK.HasBridgeRKHSKernel A1) :
    LK.M.HasInvertibleEmission A1 := by
  classical
  let _ := Fintype.ofFinite Θ
  have _ := A4.factPosSemidef
  have hsub : LK.invLambdaNormSet A1 A4 ⊆ Set.range fun p : Θ × Fin (LK.M.H + 1) × Fin ds ↦
      ∑ i, |(LK.Lambda A1 A4.k p.1 p.2.1.1)⁻¹ i p.2.2| := by
    rintro r ⟨θ, h, _h1, h2, j, rfl⟩
    exact ⟨⟨θ, ⟨h, Nat.lt_succ_of_le h2⟩, j⟩, rfl⟩
  exact LK.hasInvertibleEmission A4 ((Set.finite_range _).bddAbove.mono hsub)

/-- Specialization of `hasInvertibleEmission` when the emission kernel does not depend on
$\theta$ (matching $\Lambda^\theta_h = \Lambda^{\theta^*}_h$). -/
def hasInvertibleEmissionOfEmitIndep {ds do_ : ℕ} {A1 : LK.M.HasLinearApprox ds do_}
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    (A4 : LK.HasBridgeRKHSKernel A1)
    (hemit : ∀ θ, LK.M.emitDensity θ = LK.M.emitDensity LK.M.thetaStar) :
    LK.M.HasInvertibleEmission A1 := by
  have _ := A4.factPosSemidef
  have hnu : ∀ θ h i, LK.nu A1 θ h i = LK.nu A1 LK.M.thetaStar h i := fun θ h i ↦ by
    ext o; simp only [nu_apply, hemit θ]
  have hsub : LK.invLambdaNormSet A1 A4 ⊆ Set.range fun p : Fin (LK.M.H + 1) × Fin ds ↦
      ∑ i, |(LK.Lambda A1 A4.k LK.M.thetaStar p.1.1)⁻¹ i p.2| := by
    rintro r ⟨θ, h, _h1, h2, j, rfl⟩
    refine ⟨⟨⟨h, Nat.lt_succ_of_le h2⟩, j⟩, ?_⟩
    have hL : LK.Lambda A1 A4.k θ h = LK.Lambda A1 A4.k LK.M.thetaStar h := by
      ext a b; simp only [Lambda_apply, hnu]
    rw [hL]
  exact LK.hasInvertibleEmission A4 ((Set.finite_range _).bddAbove.mono hsub)

end Asmp2Verification

end LinearKernelPOMDP

/-! ### Concrete Joint Witness for Assumptions 1, 2, and 4 -/

section ConcreteWitness

private def concreteInitDensity (s : Bool) : ℝ :=
  if s then 2 / 3 else 1 / 3

private lemma concreteInitDensity_nonneg (s : Bool) : 0 ≤ concreteInitDensity s := by
  cases s <;> norm_num [concreteInitDensity]

private lemma concreteInitDensity_sum : ∑ s : Bool, concreteInitDensity s = 1 := by
  simp [concreteInitDensity]
  norm_num

private def concreteTrans₁ (s' s a : Bool) : ℝ :=
  if a then (if s' = s then 3 / 4 else 1 / 4) else (if s' = !s then 2 / 3 else 1 / 3)

private def concreteEmit (o s : Bool) : ℝ :=
  if o = s then 3 / 4 else 1 / 4

private def concreteReward (o a : Bool) : ℝ :=
  if o = a then 1 else 0

private def concreteThetaStar :
    TabularKernelCandidate Bool Bool Bool concreteTrans₁ concreteEmit concreteEmit where
  T h s' s a :=
    if h = 1 then concreteTrans₁ s' s a
    else if a then (if s' = s then 4 / 5 else 1 / 5) else (if s' = !s then 3 / 5 else 2 / 5)
  T_nonneg h s' s a := by
    by_cases hh : h = 1 <;> cases a <;> cases s' <;> cases s <;>
      norm_num [concreteTrans₁, hh]
  T_sum h s a := by
    by_cases hh : h = 1 <;> cases a <;> cases s <;>
      simp [concreteTrans₁, hh] <;> norm_num
  T_one := by ext h s' s; simp
  E _ := concreteEmit
  E_nonneg _ o s := by cases o <;> cases s <;> norm_num [concreteEmit]
  E_sum _ s := by cases s <;> simp [concreteEmit] <;> norm_num
  E_one := rfl
  E_two := rfl

private lemma isPsdKernel_boolEq :
    RKHS.IsPsdKernel (fun x y : Bool ↦ if x = y then (1 : ℝ) else 0) := by
  rw [RKHS.isPsdKernel_iff]
  refine ⟨fun z₁ z₂ ↦ by by_cases h : z₁ = z₂ <;> simp [h, eq_comm], fun T z ↦ ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [RKHS.gramMatrix_apply, eq_comm], fun x ↦ ?_⟩
  have hquad :
      star x ⬝ᵥ RKHS.gramMatrix (fun a b : Bool ↦ if a = b then (1 : ℝ) else 0) z *ᵥ x =
        (∑ i, if z i = true then x i else 0) ^ 2 +
          (∑ i, if z i = false then x i else 0) ^ 2 := by
    have h1 : star x ⬝ᵥ
        RKHS.gramMatrix (fun a b : Bool ↦ if a = b then (1 : ℝ) else 0) z *ᵥ x =
        ∑ i, ∑ j, x i * ((if z i = z j then (1 : ℝ) else 0) * x j) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
        RKHS.gramMatrix_apply, Finset.mul_sum]
    have h2 : (∑ i, if z i = true then x i else 0) ^ 2 +
          (∑ i, if z i = false then x i else 0) ^ 2 =
        ∑ i, ∑ j, ((if z i = true then x i else 0) * (if z j = true then x j else 0) +
          (if z i = false then x i else 0) * (if z j = false then x j else 0)) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    cases z i <;> cases z j <;> simp
  rw [hquad]
  positivity

private lemma mem_bool_basis_hull (ψ : Fin 2 → Bool → ℝ)
    (hψ0 : ψ 0 = fun s ↦ if s then 1 else 0) (hψ1 : ψ 1 = fun s ↦ if s then 0 else 1)
    {f : Bool → ℝ} (hf_nn : ∀ s, 0 ≤ f s) (hf_sum : ∑ s : Bool, f s = 1) :
    f ∈ convexHull ℝ (Set.range ψ) := by
  have hsum_w : ∑ i : Fin 2, (if i = 0 then f true else f false) = 1 := by
    rw [Fin.sum_univ_two]
    simpa [Fintype.sum_bool] using hf_sum
  have heq : f = ∑ i : Fin 2, (if i = 0 then f true else f false) • ψ i := by
    ext s; rw [Finset.sum_apply, Fin.sum_univ_two]
    cases s <;> simp [hψ0, hψ1]
  rw [heq]
  exact (convex_convexHull ℝ (Set.range ψ)).sum_mem
    (fun i _ ↦ by fin_cases i <;> exact hf_nn _) hsum_w
    (fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩)

/-- Concrete non-uniform two-state, two-observation, two-action, horizon-two tabular linear
kernel POMDP jointly satisfying Assumption 1 (`HasLinearApprox`), Assumption 4
(`HasBridgeRKHSKernel`), and Assumption 2 (`HasInvertibleEmission`). -/
theorem exists_linearKernelPOMDP_asmp1_asmp4 :
    ∃ (T₁ : Bool → Bool → Bool → ℝ) (E₁ : Bool → Bool → ℝ)
      (initDensity : Bool → ℝ) (init_nonneg : ∀ s, 0 ≤ initDensity s)
      (init_sum : ∑ s, initDensity s = 1) (reward : Bool → Bool → ℝ)
      (measurable_reward : Measurable (Function.uncurry reward))
      (reward_nonneg : ∀ o a, 0 ≤ reward o a) (reward_le_one : ∀ o a, reward o a ≤ 1)
      (thetaStar : TabularKernelCandidate Bool Bool Bool T₁ E₁ E₁),
      (∃ s s' a, T₁ s' s a ≠ 1 / 2) ∧ (∃ o s, E₁ o s ≠ 1 / 2) ∧
      (let LK := tabularLinearKernelPOMDP 2 (by norm_num) initDensity init_nonneg init_sum
          reward measurable_reward reward_nonneg reward_le_one thetaStar
        ∃ (ds do_ : ℕ) (A1 : LK.M.HasLinearApprox ds do_),
          ds ≤ LK.du * (LK.dv + 1) ∧ do_ ≤ LK.dq ^ 3 ∧
          Nonempty (LK.HasBridgeRKHSKernel A1) ∧ Nonempty (LK.M.HasInvertibleEmission A1)) := by
  have hr_meas : Measurable (Function.uncurry concreteReward) := measurable_of_finite _
  have hr_nn : ∀ o a, 0 ≤ concreteReward o a := fun o a ↦ by
    cases o <;> cases a <;> norm_num [concreteReward]
  have hr_le : ∀ o a, concreteReward o a ≤ 1 := fun o a ↦ by
    cases o <;> cases a <;> norm_num [concreteReward]
  refine ⟨concreteTrans₁, concreteEmit, concreteInitDensity, concreteInitDensity_nonneg,
    concreteInitDensity_sum, concreteReward, hr_meas, hr_nn, hr_le, concreteThetaStar,
    ⟨true, true, true, by norm_num [concreteTrans₁]⟩,
    ⟨true, true, by norm_num [concreteEmit]⟩, ?_⟩
  let LK := tabularLinearKernelPOMDP 2 (by norm_num) concreteInitDensity
    concreteInitDensity_nonneg concreteInitDensity_sum concreteReward hr_meas hr_nn hr_le
    concreteThetaStar
  let A1_base := LK.hasLinearApprox
  let ψ : Fin 2 → Bool → ℝ := fun i s ↦
    if i = 0 then (if s then 1 else 0) else (if s then 0 else 1)
  have hψ0 : ψ 0 = fun s ↦ if s then 1 else 0 := by ext s; simp [ψ]
  have hψ1 : ψ 1 = fun s ↦ if s then 0 else 1 := by ext s; simp [ψ]
  have hsub_hull : convexHull ℝ (Set.range A1_base.ψ) ⊆ convexHull ℝ (Set.range ψ) := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨j, rfl⟩
    refine mem_bool_basis_hull ψ hψ0 hψ1 (A1_base.ψ_nonneg j) ?_
    have hint := A1_base.ψ_integral j
    have hμS : LK.M.μS = Measure.count := by simp [LK]
    rwa [hμS, integral_count] at hint
  let A1 : LK.M.HasLinearApprox 2 LK.obsBasisDim :=
    { ds_pos := by norm_num
      do_pos := A1_base.do_pos
      ψ := ψ
      measurable_ψ := fun _ ↦ measurable_of_finite _
      ψ_nonneg := fun i s ↦ by fin_cases i <;> cases s <;> norm_num [ψ]
      ψ_integral := fun i ↦ by
        have hμS : LK.M.μS = Measure.count := by simp [LK]
        rw [hμS, integral_count]
        fin_cases i <;> simp [ψ]
      φ := A1_base.φ
      measurable_φ := A1_base.measurable_φ
      φ_nonneg := A1_base.φ_nonneg
      φ_integral := A1_base.φ_integral
      forward_mem_hull := A1_base.forward_mem_hull.trans hsub_hull
      backward_mem_hull := fun f hf ↦
        let ⟨g, hg, hfg⟩ := A1_base.backward_mem_hull f hf
        ⟨g, hsub_hull hg, hfg⟩
      obsTriple_mem_hull := A1_base.obsTriple_mem_hull }
  let k : Bool → Bool → ℝ := fun x y ↦ if x = y then 1 else 0
  have hemit_step : ∀ (θ : TabularKernelCandidate Bool Bool Bool concreteTrans₁
      concreteEmit concreteEmit) (h : ℕ), 1 ≤ h → h ≤ LK.M.H →
      ∀ o s, LK.M.emitDensity θ h o s = concreteEmit o s := by
    intro θ h h1 h2 o s
    have hH : LK.M.H = 2 := by simp [LK]
    have h12 : h = 1 ∨ h = 2 := by omega
    rcases h12 with rfl | rfl
    · rw [LK.M.emit_one_eq θ]
      simp [LK, concreteThetaStar]
    · rw [LK.M.emit_two_eq θ]
      simp [LK, concreteThetaStar]
  have hnu_eval : ∀ θ h, 1 ≤ h → h ≤ LK.M.H → ∀ i o,
      LK.nu A1 θ h i o = concreteEmit o (decide (i = 0)) := by
    intro θ h h1 h2 i o
    have hμS : LK.M.μS = Measure.count := by simp [LK]
    rw [LK.nu_apply, hμS, integral_count, Fintype.sum_bool]
    simp_rw [hemit_step θ h h1 h2]
    fin_cases i <;> simp [A1, ψ]
  have hLambda_eval : ∀ θ h, 1 ≤ h → h ≤ LK.M.H →
      ∀ [Fact (RKHS.toOpKernel k).PosSemidef],
      (LK.Lambda A1 k θ h 0 0 = 5 / 8) ∧ (LK.Lambda A1 k θ h 0 1 = 3 / 8) ∧
      (LK.Lambda A1 k θ h 1 0 = 3 / 8) ∧ (LK.Lambda A1 k θ h 1 1 = 5 / 8) := by
    intro θ h h1 h2 _
    have hcont : Continuous (Function.uncurry k) := continuous_of_discreteTopology
    have hbdd : ∀ x y, |k x y| ≤ 1 := fun x y ↦ by cases x <;> cases y <;> norm_num [k]
    have hint_nu : ∀ i : Fin 2, Integrable (fun z ↦ LK.nu A1 θ h i z •
        RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel k)) z 1) LK.M.μO := fun i ↦
      RKHS.integrable_smul_kerFun_one_of_abs_le hcont (LK.integrable_nu A1 θ h i) hbdd
    have hμO : LK.M.μO = Measure.count := by simp [LK]
    have hentry : ∀ i j : Fin 2, LK.Lambda A1 k θ h i j =
        ∑ x : Bool, LK.nu A1 θ h i x * LK.nu A1 θ h j x := fun i j ↦ by
      rw [LK.Lambda_apply, RKHS.inner_kernelMeanEmbed (hint_nu i) (hint_nu j), hμO,
        integral_count]
      simp_rw [integral_count]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases x <;> simp [k]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · rw [hentry]
        simp_rw [hnu_eval θ h h1 h2]
        simp [concreteEmit]
        norm_num
  let A4 : LK.HasBridgeRKHSKernel A1 :=
    { k := k
      psd_k := isPsdKernel_boolEq
      cont_k := continuous_of_discreteTopology
      abs_k_le_one := fun x y ↦ by cases x <;> cases y <;> norm_num [k]
      posDef_Lambda := fun θ h h1 h2 _ ↦ by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨RKHS.isHermitian_kernelEmbedGram k LK.M.μO (LK.nu A1 θ h), fun x hx ↦ ?_⟩
        obtain ⟨h00, h01, h10, h11⟩ := hLambda_eval θ h h1 h2
        have hquad : star x ⬝ᵥ (LK.Lambda A1 k θ h) *ᵥ x =
            (1 / 4) * (x 0 ^ 2 + x 1 ^ 2) + (3 / 8) * (x 0 + x 1) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fin.sum_univ_two,
            h00, h01, h10, h11]
          ring
        have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
          by_contra hle
          push Not at hle
          have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
          have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
          exact hx (funext fun i ↦ by fin_cases i <;> assumption)
        rw [hquad]
        have hsq2 : 0 ≤ (3 / 8 : ℝ) * (x 0 + x 1) ^ 2 := by positivity
        linarith }
  have hbdd : BddAbove (LK.invLambdaNormSet A1 A4) := by
    have _ := A4.factPosSemidef
    have hsub : LK.invLambdaNormSet A1 A4 ⊆ Set.range fun j : Fin 2 ↦
        ∑ i, |(LK.Lambda A1 A4.k LK.M.thetaStar 1)⁻¹ i j| := by
      rintro r ⟨θ, h, h1, h2, j, rfl⟩
      refine ⟨j, ?_⟩
      have hL : LK.Lambda A1 A4.k θ h = LK.Lambda A1 A4.k LK.M.thetaStar 1 := by
        ext a b
        have hnu : ∀ r o, LK.nu A1 θ h r o = LK.nu A1 LK.M.thetaStar 1 r o := fun r o ↦ by
          rw [hnu_eval θ h h1 h2 r o, hnu_eval LK.M.thetaStar 1 le_rfl LK.M.H_pos r o]
        simp only [LK.Lambda_apply, show LK.nu A1 θ h a = LK.nu A1 LK.M.thetaStar 1 a from
          funext (hnu a), show LK.nu A1 θ h b = LK.nu A1 LK.M.thetaStar 1 b from funext (hnu b)]
      rw [hL]
    exact (Set.finite_range _).bddAbove.mono hsub
  refine ⟨2, LK.obsBasisDim, A1, ?_, (LK.obsBasisDim_def).le,
    ⟨A4⟩, ⟨LK.hasInvertibleEmission A4 hbdd⟩⟩
  have hdu : LK.du = 2 := by simp [LK]
  have hdv : LK.dv = 2 := by simp [LK]
  rw [hdu, hdv]
  norm_num

end ConcreteWitness

/-! ### Counterexample for Unguarded Lemma `\ref{22520303}` with Infinite $\Theta$ -/

section Case1Counterexample

private def ceEmitDensity (θ h : ℕ) (o s : Bool) : ℝ :=
  if h = 3 then
    if s then (if o then 1 else 0)
    else (if o then (θ : ℝ) / ((θ : ℝ) + 1) else 1 / ((θ : ℝ) + 1))
  else
    if o = s then 1 else 0

private lemma ceEmitDensity_nonneg (θ h : ℕ) (o s : Bool) : 0 ≤ ceEmitDensity θ h o s := by
  dsimp [ceEmitDensity]
  split_ifs <;> positivity

private lemma ceEmitDensity_sum (θ h : ℕ) (s : Bool) :
    ∑ o : Bool, ceEmitDensity θ h o s = 1 := by
  rw [Fintype.sum_bool]
  by_cases hh : h = 3
  · cases s
    · simp only [ceEmitDensity, hh, ↓reduceIte, Bool.false_eq_true]
      have hpos : (θ : ℝ) + 1 ≠ 0 := by positivity
      rw [← add_div, div_self hpos]
    · simp [ceEmitDensity, hh]
  · cases s <;> simp [ceEmitDensity, hh]

private def cePOMDP : EpisodicPOMDP Bool Bool Unit ℕ where
  μS := Measure.count
  μO := Measure.count
  sigmaFinite_μS := inferInstance
  sigmaFinite_μO := inferInstance
  H := 3
  H_pos := by norm_num
  initDensity := concreteInitDensity
  measurable_init := measurable_of_finite _
  init_nonneg := concreteInitDensity_nonneg
  init_integral := by rw [integral_count]; exact concreteInitDensity_sum
  transDensity := fun _ _ _ _ _ ↦ 1 / 2
  measurable_trans := fun _ _ _ ↦ measurable_of_finite _
  trans_nonneg := fun _ _ _ _ _ ↦ by norm_num
  trans_integral := fun _ _ _ _ ↦ by rw [integral_count, Fintype.sum_bool]; norm_num
  emitDensity := ceEmitDensity
  measurable_emit := fun _ _ ↦ measurable_of_finite _
  emit_nonneg := ceEmitDensity_nonneg
  emit_integral := fun θ h s ↦ by rw [integral_count]; exact ceEmitDensity_sum θ h s
  reward := fun _ _ ↦ 0
  measurable_reward := measurable_const
  reward_nonneg := fun _ _ ↦ le_rfl
  reward_le_one := fun _ _ ↦ zero_le_one
  thetaStar := 0
  trans_one_eq := fun _ ↦ rfl
  emit_one_eq := fun _ ↦ rfl
  emit_two_eq := fun _ ↦ rfl

private def ceLK : LinearKernelPOMDP Bool Bool Unit ℕ :=
  LinearKernelPOMDP.ofCountingPOMDP cePOMDP rfl rfl

private lemma ceLK_M : ceLK.M = cePOMDP :=
  LinearKernelPOMDP.ofCountingPOMDP_M cePOMDP rfl rfl

private def cePsi (i : Fin 2) (s : Bool) : ℝ :=
  if i = 0 then (if s then 1 else 0) else (if s then 0 else 1)

private def ceA1 : ceLK.M.HasLinearApprox 2 ceLK.obsBasisDim :=
  let base := ceLK.hasLinearApprox
  have hsub : convexHull ℝ (Set.range base.ψ) ⊆ convexHull ℝ (Set.range cePsi) := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨j, rfl⟩
    refine mem_bool_basis_hull cePsi (by ext s; simp [cePsi]) (by ext s; simp [cePsi])
      (base.ψ_nonneg j) ?_
    have hint := base.ψ_integral j
    have hμS : ceLK.M.μS = Measure.count := by rw [ceLK_M]; rfl
    rwa [hμS, integral_count] at hint
  { ds_pos := by norm_num
    do_pos := base.do_pos
    ψ := cePsi
    measurable_ψ := fun _ ↦ measurable_of_finite _
    ψ_nonneg := fun i s ↦ by fin_cases i <;> cases s <;> norm_num [cePsi]
    ψ_integral := fun i ↦ by
      have hμS : ceLK.M.μS = Measure.count := by rw [ceLK_M]; rfl
      rw [hμS, integral_count]
      fin_cases i <;> simp [cePsi]
    φ := base.φ
    measurable_φ := base.measurable_φ
    φ_nonneg := base.φ_nonneg
    φ_integral := base.φ_integral
    forward_mem_hull := base.forward_mem_hull.trans hsub
    backward_mem_hull := fun f hf ↦
      let ⟨g, hg, hfg⟩ := base.backward_mem_hull f hf
      ⟨g, hsub hg, hfg⟩
    obsTriple_mem_hull := base.obsTriple_mem_hull }

private def ceKernel (x y : Bool) : ℝ :=
  if x = y then 1 else 0

private lemma ceNu_eval (θ h : ℕ) (i : Fin 2) (o : Bool) :
    ceLK.nu ceA1 θ h i o = ceEmitDensity θ h o (decide (i = 0)) := by
  have hμS : ceLK.M.μS = Measure.count := by rw [ceLK_M]; rfl
  rw [ceLK.nu_apply, hμS, integral_count, Fintype.sum_bool]
  fin_cases i <;> simp [ceA1, cePsi, ceLK_M, cePOMDP]

private lemma ceLambda_apply (k : Bool → Bool → ℝ) [Fact (RKHS.toOpKernel k).PosSemidef]
    (hk : ∀ x y, k x y = if x = y then 1 else 0) (θ h : ℕ) (i j : Fin 2) :
    ceLK.Lambda ceA1 k θ h i j =
      ∑ o : Bool, ceLK.nu ceA1 θ h i o * ceLK.nu ceA1 θ h j o := by
  have hcont : Continuous (Function.uncurry k) := continuous_of_discreteTopology
  have hbdd : ∀ x y, |k x y| ≤ 1 := fun x y ↦ by rw [hk]; cases x <;> cases y <;> norm_num
  have hint_nu : ∀ r : Fin 2, Integrable (fun z ↦ ceLK.nu ceA1 θ h r z •
      RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel k)) z 1) ceLK.M.μO := fun r ↦
    RKHS.integrable_smul_kerFun_one_of_abs_le hcont (ceLK.integrable_nu ceA1 θ h r) hbdd
  have hμO : ceLK.M.μO = Measure.count := by rw [ceLK_M]; rfl
  rw [ceLK.Lambda_apply, RKHS.inner_kernelMeanEmbed (hint_nu i) (hint_nu j), hμO,
    integral_count]
  simp_rw [integral_count, hk]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases x <;> simp

private def ceA4 : ceLK.HasBridgeRKHSKernel ceA1 where
  k := ceKernel
  psd_k := isPsdKernel_boolEq
  cont_k := continuous_of_discreteTopology
  abs_k_le_one := fun x y ↦ by cases x <;> cases y <;> norm_num [ceKernel]
  posDef_Lambda := fun θ h _ _ _ ↦ by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨RKHS.isHermitian_kernelEmbedGram ceKernel ceLK.M.μO (ceLK.nu ceA1 θ h), fun x hx ↦ ?_⟩
    have hquad : star x ⬝ᵥ (ceLK.Lambda ceA1 ceKernel θ h) *ᵥ x =
        (x 0 * ceLK.nu ceA1 θ h 0 true + x 1 * ceLK.nu ceA1 θ h 1 true) ^ 2 +
          (x 0 * ceLK.nu ceA1 θ h 0 false + x 1 * ceLK.nu ceA1 θ h 1 false) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fin.sum_univ_two,
        ceLambda_apply ceKernel (fun _ _ ↦ rfl), Fintype.sum_bool]
      ring
    have h0t : ceLK.nu ceA1 θ h 0 true = 1 := by
      rw [ceNu_eval]; by_cases hh : h = 3 <;> simp [ceEmitDensity, hh]
    have h0f : ceLK.nu ceA1 θ h 0 false = 0 := by
      rw [ceNu_eval]; by_cases hh : h = 3 <;> simp [ceEmitDensity, hh]
    have h1f_pos : 0 < ceLK.nu ceA1 θ h 1 false := by
      rw [ceNu_eval]
      by_cases hh : h = 3
      · have heq : ceEmitDensity θ h false (decide ((1 : Fin 2) = 0)) = 1 / ((θ : ℝ) + 1) := by
          simp [ceEmitDensity, hh]
        rw [heq]
        positivity
      · simp [ceEmitDensity, hh]
    have hpos_sum : 0 <
        (x 0 * ceLK.nu ceA1 θ h 0 true + x 1 * ceLK.nu ceA1 θ h 1 true) ^ 2 +
          (x 0 * ceLK.nu ceA1 θ h 0 false + x 1 * ceLK.nu ceA1 θ h 1 false) ^ 2 := by
      by_contra hle
      push Not at hle
      have hsq1 : (x 0 * ceLK.nu ceA1 θ h 0 true + x 1 * ceLK.nu ceA1 θ h 1 true) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x 0 * ceLK.nu ceA1 θ h 0 false + x 1 * ceLK.nu ceA1 θ h 1 false)]
      have hsq2 : (x 0 * ceLK.nu ceA1 θ h 0 false + x 1 * ceLK.nu ceA1 θ h 1 false) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x 0 * ceLK.nu ceA1 θ h 0 true + x 1 * ceLK.nu ceA1 θ h 1 true)]
      have hz1 : x 0 * ceLK.nu ceA1 θ h 0 true + x 1 * ceLK.nu ceA1 θ h 1 true = 0 :=
        sq_eq_zero_iff.mp hsq1
      have hz2 : x 0 * ceLK.nu ceA1 θ h 0 false + x 1 * ceLK.nu ceA1 θ h 1 false = 0 :=
        sq_eq_zero_iff.mp hsq2
      rw [h0f, mul_zero, zero_add] at hz2
      have hx1 : x 1 = 0 := (mul_eq_zero.mp hz2).resolve_right h1f_pos.ne'
      rw [h0t, mul_one, hx1, zero_mul, add_zero] at hz1
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
    rwa [hquad]

/-- Concrete horizon-three linear kernel POMDP with $\Theta = \mathbb{N}$ satisfying Assumptions 1
and 4 (`HasLinearApprox` and `HasBridgeRKHSKernel`) for which the inverse-Gram column $L^1$ norms
are unbounded (`¬ BddAbove (LK.invLambdaNormSet A1 A4)`) and Assumption 2 fails
(`IsEmpty (LK.M.HasInvertibleEmission A1)`). -/
theorem exists_linearKernelPOMDP_hasBridgeRKHSKernel_not_hasInvertibleEmission :
    ∃ (S O A Θ : Type) (_ : MeasurableSpace S) (_ : MeasurableSpace O)
      (_ : MeasurableSpace A) (_ : TopologicalSpace O) (_ : OpensMeasurableSpace O)
      (_ : TopologicalSpace.SeparableSpace O) (_ : Finite A)
      (_ : MeasurableSingletonClass A) (LK : LinearKernelPOMDP S O A Θ)
      (ds do_ : ℕ) (A1 : LK.M.HasLinearApprox ds do_) (A4 : LK.HasBridgeRKHSKernel A1),
      ¬ BddAbove (LK.invLambdaNormSet A1 A4) ∧
        IsEmpty (LK.M.HasInvertibleEmission A1) := by
  refine ⟨Bool, Bool, Unit, ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ceLK, 2, ceLK.obsBasisDim,
    ceA1, ceA4, ?_, ?_⟩
  · rintro ⟨B, hB⟩
    obtain ⟨θ, hθ⟩ := exists_nat_gt B
    have _ := ceA4.factPosSemidef
    have hH : ceLK.M.H = 3 := by rw [ceLK_M]; rfl
    have hk : ∀ x y, ceA4.k x y = if x = y then 1 else 0 := fun _ _ ↦ rfl
    have hmem : (∑ i : Fin 2, |(ceLK.Lambda ceA1 ceA4.k θ 3)⁻¹ i 1|) ∈
        ceLK.invLambdaNormSet ceA1 ceA4 :=
      ⟨θ, 3, by omega, hH.ge, 1, rfl⟩
    have hleB : ∑ i : Fin 2, |(ceLK.Lambda ceA1 ceA4.k θ 3)⁻¹ i 1| ≤ B := hB hmem
    have hunit : IsUnit (ceLK.Lambda ceA1 ceA4.k θ 3).det :=
      isUnit_iff_ne_zero.mpr (ceA4.posDef_Lambda θ 3 (by omega) hH.ge).det_pos.ne'
    have hmul := Matrix.mul_nonsing_inv (ceLK.Lambda ceA1 ceA4.k θ 3) hunit
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hmul
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hmul
    rw [Matrix.mul_apply, Matrix.one_apply_ne (by decide), Fin.sum_univ_two] at h01
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at h11
    have hL00 : ceLK.Lambda ceA1 ceA4.k θ 3 0 0 = 1 := by
      rw [ceLambda_apply ceA4.k hk, Fintype.sum_bool]; simp_rw [ceNu_eval]
      simp [ceEmitDensity]
    have hL01 : ceLK.Lambda ceA1 ceA4.k θ 3 0 1 = (θ : ℝ) / ((θ : ℝ) + 1) := by
      rw [ceLambda_apply ceA4.k hk, Fintype.sum_bool]; simp_rw [ceNu_eval]
      simp [ceEmitDensity]
    have hL10 : ceLK.Lambda ceA1 ceA4.k θ 3 1 0 = (θ : ℝ) / ((θ : ℝ) + 1) := by
      rw [ceLambda_apply ceA4.k hk, Fintype.sum_bool]; simp_rw [ceNu_eval]
      simp [ceEmitDensity]
    have hL11 : ceLK.Lambda ceA1 ceA4.k θ 3 1 1 =
        ((θ : ℝ) / ((θ : ℝ) + 1)) ^ 2 + (1 / ((θ : ℝ) + 1)) ^ 2 := by
      rw [ceLambda_apply ceA4.k hk, Fintype.sum_bool]; simp_rw [ceNu_eval]
      simp [ceEmitDensity, sq]
    rw [hL00, one_mul, hL01] at h01
    rw [hL10, hL11] at h11
    have hinv01 : (ceLK.Lambda ceA1 ceA4.k θ 3)⁻¹ 0 1 =
        -((θ : ℝ) / ((θ : ℝ) + 1) * (ceLK.Lambda ceA1 ceA4.k θ 3)⁻¹ 1 1) := by linarith
    rw [hinv01] at h11
    have hden : (θ : ℝ) + 1 ≠ 0 := by positivity
    have hsq_eq : (1 / ((θ : ℝ) + 1)) ^ 2 * (ceLK.Lambda ceA1 ceA4.k θ 3)⁻¹ 1 1 = 1 := by
      linarith
    have hinv11 : (ceLK.Lambda ceA1 ceA4.k θ 3)⁻¹ 1 1 = ((θ : ℝ) + 1) ^ 2 := by
      have _hq : (1 / ((θ : ℝ) + 1)) ^ 2 ≠ 0 := by positivity
      field_simp at hsq_eq ⊢
      linarith
    have hθ1_le : (θ : ℝ) + 1 ≤ ((θ : ℝ) + 1) ^ 2 := by
      have _hnn : (0 : ℝ) ≤ θ := Nat.cast_nonneg θ
      nlinarith
    have hsum_ge : ((θ : ℝ) + 1) ^ 2 ≤ ∑ i : Fin 2, |(ceLK.Lambda ceA1 ceA4.k θ 3)⁻¹ i 1| := by
      rw [Fin.sum_univ_two, ← hinv11]
      exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
    linarith
  · refine ⟨fun A2 ↦ ?_⟩
    obtain ⟨θ, hθ⟩ := exists_nat_gt A2.γ
    have hH : ceLK.M.H = 3 := by rw [ceLK_M]; rfl
    have hμO : ceLK.M.μO = Measure.count := by rw [ceLK_M]; rfl
    have hμS : ceLK.M.μS = Measure.count := by rw [ceLK_M]; rfl
    have hleft0 := A2.left_inv_on_span θ 3 (by omega) hH.ge (ceA1.ψ 0)
      (Submodule.subset_span ⟨0, rfl⟩) false
    have hleft1 := A2.left_inv_on_span θ 3 (by omega) hH.ge (ceA1.ψ 1)
      (Submodule.subset_span ⟨1, rfl⟩) false
    have hemit0 : ∀ o, ceLK.M.emissionFun θ 3 (ceA1.ψ 0) o = if o then 1 else 0 := fun o ↦ by
      change ceLK.nu ceA1 θ 3 0 o = _
      rw [ceNu_eval]; simp [ceEmitDensity]
    have hemit1 : ∀ o, ceLK.M.emissionFun θ 3 (ceA1.ψ 1) o =
        if o then (θ : ℝ) / ((θ : ℝ) + 1) else 1 / ((θ : ℝ) + 1) := fun o ↦ by
      change ceLK.nu ceA1 θ 3 1 o = _
      rw [ceNu_eval]; simp [ceEmitDensity]
    rw [hμO, integral_count, Fintype.sum_bool] at hleft0 hleft1
    simp_rw [hemit0] at hleft0
    simp_rw [hemit1] at hleft1
    have hpsi0 : ceA1.ψ 0 false = 0 := by simp [ceA1, cePsi]
    have hpsi1 : ceA1.ψ 1 false = 1 := by simp [ceA1, cePsi]
    rw [hpsi0] at hleft0
    rw [hpsi1] at hleft1
    have hZtrue : A2.Z θ 3 false true = 0 := by simpa using hleft0
    have hleft1' : A2.Z θ 3 false false * (1 / ((θ : ℝ) + 1)) = 1 := by
      simpa [hZtrue] using hleft1
    have hden : (θ : ℝ) + 1 ≠ 0 := by positivity
    have hZfalse : A2.Z θ 3 false false = (θ : ℝ) + 1 := by
      field_simp at hleft1'
      linarith
    have hl1 := A2.l1_Z_le θ 3 false
    rw [hμS, integral_count, Fintype.sum_bool, hZfalse,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (θ : ℝ) + 1)] at hl1
    have habs_nn : 0 ≤ |A2.Z θ 3 true false| := abs_nonneg _
    linarith

end Case1Counterexample

end Papers.arxiv_2204_09787
