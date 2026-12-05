module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Tallman, Mike West, "On Entropic
   Tilting and Predictive Conditioning", arXiv:2207.10013 (v1),
   https://arxiv.org/abs/2207.10013. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2207_10013.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Variational Proofs of Entropic Tilting

This module formalizes Section 2.1–2.4 (`ET.tex` lines 188–261) of Tallman and West, *On Entropic
Tilting and Predictive Conditioning* (`arXiv:2207.10013v1`), on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers:

1. **Discrete Lagrange multipliers and positive-definite Hessian (§2.1)**: first and second
   partial derivatives of `discreteLagrangian`, diagonal positive-definite Hessian
   `Matrix.diagonal (fun i ↦ (f i)⁻¹)`, stationary-point characterization, strict global
   optimality via `klFun`, and equivalence with appending a normalization coordinate (`s₀ = 1`).
2. **Partition discretization (§2.2)**: piecewise-constant score on a finite measurable
   partition reduces `scoreTiltedMeasure` and `klDiv` to discrete tilting and `discreteKLDiv`.
3. **First-principles functional calculus / Gâteaux variations (§2.3)**: first and second
   variations of expected score (including Dirac point-mass perturbations), negative entropy,
   and the Lagrangian under dominated differentiation, yielding strict convexity and stationarity.
4. **Euler–Lagrange functional derivative (§2.4)**: general functional derivative for
   `a(f) = ∫ y, H y (f y) ∂μ` specialized to the entropic tilting integrand, together with
   its pointwise stationarity characterization `etEulerLagrange_stationary_iff`.

## Source correspondence

- `ET.tex` §2.1–§2.4 (lines 188–261).
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2207_10013

/-! ### §2.1 Direct Proof of ET Solution: Discrete Cases -/

section DiscreteVariational

variable {α ι : Type*} [Fintype α] [Fintype ι]

/-- Discrete Entropic Tilting Lagrangian
$R(\mathbf{f}, \boldsymbol{\tau}) = \sum_i f_i \log(f_i / p_i) +
\langle \boldsymbol{\tau}, \mathbf{s} - \sum_i f_i \mathbf{s}(\mathbf{y}_i) \rangle$
(`ET.tex` §2.1, line 192). -/
noncomputable def discreteLagrangian (p : α → ℝ) (score : α → EuclideanSpace ℝ ι)
    (s : EuclideanSpace ℝ ι) (f : α → ℝ) (τ : EuclideanSpace ℝ ι) : ℝ :=
  discreteKLDiv f p + ⟪τ, s - ∑ i, f i • score i⟫_ℝ

/-- Definitional expansion of `discreteLagrangian`. -/
lemma discreteLagrangian_def (p : α → ℝ) (score : α → EuclideanSpace ℝ ι)
    (s : EuclideanSpace ℝ ι) (f : α → ℝ) (τ : EuclideanSpace ℝ ι) :
    discreteLagrangian p score s f τ =
      discreteKLDiv f p + ⟪τ, s - ∑ i, f i • score i⟫_ℝ := by
  rfl

/-- Explicit sum formula for `discreteLagrangian`. -/
theorem discreteLagrangian_eq_sum (p : α → ℝ) (score : α → EuclideanSpace ℝ ι)
    (s : EuclideanSpace ℝ ι) (f : α → ℝ) (τ : EuclideanSpace ℝ ι) :
    discreteLagrangian p score s f τ =
      ∑ i, f i * Real.log (f i / p i) + ⟪τ, s - ∑ i, f i • score i⟫_ℝ := by
  rw [discreteLagrangian_def, discreteKLDiv_eq_sum]

/-- Coordinate-expanded form of `discreteLagrangian` matching `ET.tex:192`. -/
theorem discreteLagrangian_eq_sum_coords (p : α → ℝ) (score : α → EuclideanSpace ℝ ι)
    (s : EuclideanSpace ℝ ι) (f : α → ℝ) (τ : EuclideanSpace ℝ ι) :
    discreteLagrangian p score s f τ =
      ∑ i, f i * Real.log (f i / p i) +
        ∑ j, τ j * (s j - ∑ i, f i * score i j) := by
  rw [discreteLagrangian_eq_sum, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm, Finset.sum_apply]

private lemma hasDerivAt_mul_log_div {c t : ℝ} (hc : c ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ x * Real.log (x / c)) (1 + Real.log (t / c)) t := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / c) c⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const c⁻¹
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / c)) (c⁻¹ / (t / c)) t :=
    hdiv.log (div_ne_zero ht hc)
  have hmul := (hasDerivAt_id t).mul hlog
  convert hmul using 1
  · ext x; simp [div_eq_mul_inv]
  · simp only [id_eq]
    field_simp [ht, hc]
    ring

private lemma hasDerivAt_one_add_log_div_sub {c t k : ℝ} (hc : c ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 1 + Real.log (x / c) - k) t⁻¹ t := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / c) c⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const c⁻¹
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / c)) (c⁻¹ / (t / c)) t :=
    hdiv.log (div_ne_zero ht hc)
  convert ((hasDerivAt_const t (1 : ℝ)).add hlog).sub (hasDerivAt_const t k) using 1
  field_simp [ht, hc]
  ring

private lemma discreteLagrangian_update_eq [DecidableEq α] (p : α → ℝ)
    (score : α → EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ ι) (f : α → ℝ)
    (τ : EuclideanSpace ℝ ι) (i : α) (t : ℝ) :
    discreteLagrangian p score s (Function.update f i t) τ =
      t * Real.log (t / p i) - t * ⟪τ, score i⟫_ℝ +
        ((∑ k ∈ Finset.univ.erase i, f k * Real.log (f k / p k)) +
          ⟪τ, s - ∑ k ∈ Finset.univ.erase i, f k • score k⟫_ℝ) := by
  rw [discreteLagrangian_eq_sum]
  have hsum1 : ∑ k, Function.update f i t k * Real.log (Function.update f i t k / p k) =
      t * Real.log (t / p i) + ∑ k ∈ Finset.univ.erase i, f k * Real.log (f k / p k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hsum2 : ∑ k, Function.update f i t k • score k =
      t • score i + ∑ k ∈ Finset.univ.erase i, f k • score k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hsum1, hsum2]
  simp only [sub_add_eq_sub_sub, inner_sub_right, real_inner_smul_right]
  ring

/-- First partial derivative of `discreteLagrangian` with respect to coordinate `f i`
(`ET.tex` §2.1, line 197): $\partial R / \partial f_i = 1 + \log(f_i / p_i) -
\langle \boldsymbol{\tau}, \mathbf{s}(\mathbf{y}_i) \rangle$. -/
theorem hasDerivAt_discreteLagrangian_coord [DecidableEq α] {p : α → ℝ}
    (score : α → EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ ι) {f : α → ℝ}
    (τ : EuclideanSpace ℝ ι) {i : α} (hp : 0 < p i) (hf : 0 < f i) :
    HasDerivAt (fun t ↦ discreteLagrangian p score s (Function.update f i t) τ)
      (1 + Real.log (f i / p i) - ⟪τ, score i⟫_ℝ) (f i) := by
  have heq : (fun t ↦ discreteLagrangian p score s (Function.update f i t) τ) =
      fun t ↦ t * Real.log (t / p i) - t * ⟪τ, score i⟫_ℝ +
        ((∑ k ∈ Finset.univ.erase i, f k * Real.log (f k / p k)) +
          ⟪τ, s - ∑ k ∈ Finset.univ.erase i, f k • score k⟫_ℝ) :=
    funext (discreteLagrangian_update_eq p score s f τ i)
  rw [heq]
  have h1 := hasDerivAt_mul_log_div hp.ne' hf.ne'
  have h2 := (hasDerivAt_id (f i)).mul_const ⟪τ, score i⟫_ℝ
  have h3 := hasDerivAt_const (f i)
    ((∑ k ∈ Finset.univ.erase i, f k * Real.log (f k / p k)) +
      ⟪τ, s - ∑ k ∈ Finset.univ.erase i, f k • score k⟫_ℝ)
  convert (h1.sub h2).add h3 using 1
  · ext t; simp
  · ring

/-- Second partial derivative of `discreteLagrangian` with respect to the same coordinate `f i`
(`ET.tex` §2.1, line 201): $\partial^2 R / \partial f_i^2 = 1 / f_i$. -/
theorem hasDerivAt_deriv_discreteLagrangian_coord [DecidableEq α] {p : α → ℝ}
    (score : α → EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ ι) {f : α → ℝ}
    (τ : EuclideanSpace ℝ ι) {i : α} (hp : 0 < p i) (hf : 0 < f i) :
    HasDerivAt
      (fun t ↦ deriv (fun u ↦ discreteLagrangian p score s (Function.update f i u) τ) t)
      (f i)⁻¹ (f i) := by
  have hev : (fun t ↦ deriv (fun u ↦ discreteLagrangian p score s (Function.update f i u) τ) t) =ᶠ[
      𝓝 (f i)] fun t ↦ 1 + Real.log (t / p i) - ⟪τ, score i⟫_ℝ := by
    filter_upwards [lt_mem_nhds hf] with t ht
    have hd := hasDerivAt_discreteLagrangian_coord score s (f := Function.update f i t) τ hp
      (by rwa [Function.update_self])
    simp_rw [Function.update_self, Function.update_idem] at hd
    exact hd.deriv
  exact (hasDerivAt_one_add_log_div_sub hp.ne' hf.ne').congr_of_eventuallyEq hev

/-- Off-diagonal mixed second partial derivative of `discreteLagrangian` vanishes (`k ≠ i`). -/
theorem hasDerivAt_deriv_discreteLagrangian_mixed [DecidableEq α] {p : α → ℝ}
    (score : α → EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ ι) {f : α → ℝ}
    (τ : EuclideanSpace ℝ ι) {i k : α} (hki : k ≠ i) (hp : 0 < p i) (hf : 0 < f i) :
    HasDerivAt
      (fun t ↦ deriv (fun u ↦
        discreteLagrangian p score s (Function.update (Function.update f k t) i u) τ) (f i))
      0 (f k) := by
  have heq : (fun t ↦ deriv (fun u ↦
        discreteLagrangian p score s (Function.update (Function.update f k t) i u) τ) (f i)) =
      fun _ ↦ 1 + Real.log (f i / p i) - ⟪τ, score i⟫_ℝ := by
    ext t
    have hfi : Function.update f k t i = f i := Function.update_of_ne hki.symm _ _
    have hd := hasDerivAt_discreteLagrangian_coord score s (f := Function.update f k t) τ hp
      (hfi ▸ hf)
    rw [hfi] at hd
    exact hd.deriv
  rw [heq]
  exact hasDerivAt_const (f k) _

/-- Hessian matrix of `discreteLagrangian`:
$H_{i,k} = \frac{\partial}{\partial f_k}\frac{\partial R}{\partial f_i} = \delta_{i,k} f_i^{-1}$
(`ET.tex` §2.1, line 201). -/
@[expose] noncomputable def discreteLagrangianHessian [DecidableEq α] (p : α → ℝ)
    (score : α → EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ ι) (f : α → ℝ)
    (τ : EuclideanSpace ℝ ι) : Matrix α α ℝ :=
  fun i k ↦ deriv (fun t ↦ deriv (fun u ↦
    discreteLagrangian p score s (Function.update (Function.update f k t) i u) τ)
      (Function.update f k t i)) (f k)

/-- Definitional expansion of `discreteLagrangianHessian`. -/
lemma discreteLagrangianHessian_def [DecidableEq α] (p : α → ℝ)
    (score : α → EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ ι) (f : α → ℝ)
    (τ : EuclideanSpace ℝ ι) :
    discreteLagrangianHessian p score s f τ = fun i k ↦ deriv (fun t ↦ deriv (fun u ↦
      discreteLagrangian p score s (Function.update (Function.update f k t) i u) τ)
        (Function.update f k t i)) (f k) :=
  rfl

/-- The Hessian of `discreteLagrangian` equals `Matrix.diagonal (fun i ↦ (f i)⁻¹)`. -/
theorem discreteLagrangianHessian_eq_diagonal [DecidableEq α] {p : α → ℝ}
    (score : α → EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ ι) {f : α → ℝ}
    (τ : EuclideanSpace ℝ ι) (hp : ∀ i, 0 < p i) (hf : ∀ i, 0 < f i) :
    discreteLagrangianHessian p score s f τ = Matrix.diagonal (fun i ↦ (f i)⁻¹) := by
  ext i k
  rw [discreteLagrangianHessian_def]
  by_cases hik : i = k
  · subst hik
    simp only [Matrix.diagonal_apply_eq, Function.update_self, Function.update_idem]
    exact (hasDerivAt_deriv_discreteLagrangian_coord score s τ (hp i) (hf i)).deriv
  · rw [Matrix.diagonal_apply_ne _ hik]
    dsimp only
    have hcongr : (fun t ↦ deriv (fun u ↦
          discreteLagrangian p score s (Function.update (Function.update f k t) i u) τ)
          (Function.update f k t i)) =
        fun t ↦ deriv (fun u ↦
          discreteLagrangian p score s (Function.update (Function.update f k t) i u) τ) (f i) := by
      ext t; rw [Function.update_of_ne hik]
    rw [hcongr]
    exact (hasDerivAt_deriv_discreteLagrangian_mixed score s τ (Ne.symm hik) (hp i) (hf i)).deriv

/-- Positive definiteness of the Hessian of `discreteLagrangian` for strictly positive `f`
(`ET.tex` §2.1, line 201). -/
theorem posDef_discreteLagrangianHessian [DecidableEq α] {p : α → ℝ}
    (score : α → EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ ι) {f : α → ℝ}
    (τ : EuclideanSpace ℝ ι) (hp : ∀ i, 0 < p i) (hf : ∀ i, 0 < f i) :
    (discreteLagrangianHessian p score s f τ).PosDef := by
  rw [discreteLagrangianHessian_eq_diagonal score s τ hp hf, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hx
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have : x i * ((f i)⁻¹ * x i) = (f i)⁻¹ * (x i) ^ 2 := by ring
      rw [this]
      exact mul_nonneg (inv_nonneg.2 (hf i).le) (sq_nonneg _)
    · have : x i₀ * ((f i₀)⁻¹ * x i₀) = (f i₀)⁻¹ * (x i₀) ^ 2 := by ring
      rw [this]
      exact mul_pos (inv_pos.2 (hf i₀)) (sq_pos_of_ne_zero hi₀)

omit [Fintype α] in
/-- Stationarity of `discreteLagrangian` (`ET.tex` §2.1, lines 197–200):
$1 + \log(f_i / p_i) - \langle \boldsymbol{\tau}, \mathbf{s}(\mathbf{y}_i) \rangle = 0$ for all
$i$ iff $f_i = p_i \exp(\langle \boldsymbol{\tau}, \mathbf{s}(\mathbf{y}_i) \rangle - 1)$. -/
theorem discreteLagrangian_stationary_iff {p : α → ℝ} (score : α → EuclideanSpace ℝ ι)
    {f : α → ℝ} (τ : EuclideanSpace ℝ ι) (hp : ∀ i, 0 < p i) (hf : ∀ i, 0 < f i) :
    (∀ i, 1 + Real.log (f i / p i) - ⟪τ, score i⟫_ℝ = 0) ↔
      ∀ i, f i = p i * Real.exp (⟪τ, score i⟫_ℝ - 1) := by
  refine forall_congr' fun i ↦ ?_
  have hpi : p i ≠ 0 := (hp i).ne'
  constructor
  · intro h
    have hlog : Real.log (f i / p i) = ⟪τ, score i⟫_ℝ - 1 := by linarith
    have hdiv : f i / p i = Real.exp (⟪τ, score i⟫_ℝ - 1) := by
      rw [← hlog, Real.exp_log (div_pos (hf i) (hp i))]
    exact ((div_eq_iff hpi).1 hdiv).trans (mul_comm _ _)
  · intro h
    have hdiv : f i / p i = Real.exp (⟪τ, score i⟫_ℝ - 1) :=
      (div_eq_iff hpi).2 (h.trans (mul_comm _ _))
    rw [hdiv, Real.log_exp]
    ring

/-- Global optimality of the stationary solution for `discreteLagrangian` (`ET.tex` §2.1,
lines 201–203): for $f^*_i = p_i \exp(\langle \boldsymbol{\tau}, \mathbf{s}(\mathbf{y}_i)
\rangle - 1)$ and any nonnegative $f$,
$R(\mathbf{f}, \boldsymbol{\tau}) = R(\mathbf{f}^*, \boldsymbol{\tau}) +
\sum_i f^*_i \, \mathrm{klFun}(f_i / f^*_i) \ge R(\mathbf{f}^*, \boldsymbol{\tau})$. -/
theorem discreteLagrangian_eq_stationary_add_klFun {p : α → ℝ}
    (score : α → EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ ι) (f : α → ℝ)
    (τ : EuclideanSpace ℝ ι) (hp : ∀ i, 0 < p i) :
    let fStar : α → ℝ := fun i ↦ p i * Real.exp (⟪τ, score i⟫_ℝ - 1)
    discreteLagrangian p score s f τ =
      discreteLagrangian p score s fStar τ + ∑ i, fStar i * klFun (f i / fStar i) := by
  intro fStar
  rw [discreteLagrangian_eq_sum, discreteLagrangian_eq_sum]
  have hstat : ∀ i, Real.log (fStar i / p i) - ⟪τ, score i⟫_ℝ = -1 := fun i ↦ by
    have hdiv : fStar i / p i = Real.exp (⟪τ, score i⟫_ℝ - 1) :=
      mul_div_cancel_left₀ _ (hp i).ne'
    rw [hdiv, Real.log_exp]
    ring
  have hterm : ∀ i, f i * Real.log (f i / p i) - f i * ⟪τ, score i⟫_ℝ =
      (fStar i * Real.log (fStar i / p i) - fStar i * ⟪τ, score i⟫_ℝ) +
        fStar i * klFun (f i / fStar i) := fun i ↦ by
    have hfStar_pos : 0 < fStar i := mul_pos (hp i) (Real.exp_pos _)
    have hfStar_ne : fStar i ≠ 0 := hfStar_pos.ne'
    have hpi_ne : p i ≠ 0 := (hp i).ne'
    rw [klFun_apply]
    by_cases hfi : f i = 0
    · simp only [hfi, zero_mul, zero_div, Real.log_zero, sub_zero]
      have hs := hstat i
      nlinarith
    · have hlog_split : Real.log (f i / p i) =
          Real.log (f i / fStar i) + Real.log (fStar i / p i) := by
        rw [← Real.log_mul (div_ne_zero hfi hfStar_ne) (div_ne_zero hfStar_ne hpi_ne),
          div_mul_div_cancel₀ hfStar_ne]
      have hmul : fStar i * (f i / fStar i) = f i := mul_div_cancel₀ _ hfStar_ne
      have h1 : fStar i * (f i / fStar i * Real.log (f i / fStar i)) =
          f i * Real.log (f i / fStar i) := by rw [← mul_assoc, hmul]
      have hfs1 : f i * Real.log (fStar i / p i) - f i * ⟪τ, score i⟫_ℝ = -f i := by
        calc f i * Real.log (fStar i / p i) - f i * ⟪τ, score i⟫_ℝ
            = f i * (Real.log (fStar i / p i) - ⟪τ, score i⟫_ℝ) := by ring
          _ = -f i := by rw [hstat i]; ring
      have hfs2 : fStar i * Real.log (fStar i / p i) - fStar i * ⟪τ, score i⟫_ℝ = -fStar i := by
        calc fStar i * Real.log (fStar i / p i) - fStar i * ⟪τ, score i⟫_ℝ
            = fStar i * (Real.log (fStar i / p i) - ⟪τ, score i⟫_ℝ) := by ring
          _ = -fStar i := by rw [hstat i]; ring
      rw [hlog_split, mul_add, mul_sub, mul_add, mul_one, h1, hmul]
      linarith
  have hinner : ∀ g : α → ℝ, ⟪τ, s - ∑ i, g i • score i⟫_ℝ =
      ⟪τ, s⟫_ℝ - ∑ i, g i * ⟪τ, score i⟫_ℝ := fun g ↦ by
    rw [inner_sub_right, inner_sum]; simp [real_inner_smul_right]
  rw [hinner f, hinner fStar]
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hterm i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum ⊢
  linarith

/-- Nonnegativity of the gap $R(\mathbf{f}, \boldsymbol{\tau}) -
R(\mathbf{f}^*, \boldsymbol{\tau}) \ge 0$ for every nonnegative $\mathbf{f}$. -/
theorem discreteLagrangian_ge_stationary {p : α → ℝ} (score : α → EuclideanSpace ℝ ι)
    (s : EuclideanSpace ℝ ι) {f : α → ℝ} (τ : EuclideanSpace ℝ ι)
    (hp : ∀ i, 0 < p i) (hf : ∀ i, 0 ≤ f i) :
    discreteLagrangian p score s (fun i ↦ p i * Real.exp (⟪τ, score i⟫_ℝ - 1)) τ ≤
      discreteLagrangian p score s f τ := by
  rw [discreteLagrangian_eq_stationary_add_klFun score s f τ hp]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ ?_)
  have hfStar_pos : 0 < p i * Real.exp (⟪τ, score i⟫_ℝ - 1) :=
    mul_pos (hp i) (Real.exp_pos _)
  exact mul_nonneg hfStar_pos.le (klFun_nonneg (div_nonneg (hf i) hfStar_pos.le))

/-- Normalized discrete entropic tilting density
$f^*_i = k_\tau p_i \exp\langle \boldsymbol{\tau}, \mathbf{s}(\mathbf{y}_i) \rangle$ with
$k_\tau = (\sum_l p_l \exp\langle \boldsymbol{\tau}, \mathbf{s}(\mathbf{y}_l) \rangle)^{-1}$
(`ET.tex` §2.1, line 203). -/
noncomputable def discreteTiltedDensity (p : α → ℝ) (score : α → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) (i : α) : ℝ :=
  (∑ l, p l * Real.exp ⟪τ, score l⟫_ℝ)⁻¹ * (p i * Real.exp ⟪τ, score i⟫_ℝ)

/-- Definitional expansion of `discreteTiltedDensity`. -/
lemma discreteTiltedDensity_def (p : α → ℝ) (score : α → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) :
    discreteTiltedDensity p score τ =
      fun i ↦ (∑ l, p l * Real.exp ⟪τ, score l⟫_ℝ)⁻¹ * (p i * Real.exp ⟪τ, score i⟫_ℝ) := by
  rfl

/-- Pointwise evaluation of `discreteTiltedDensity`. -/
@[simp]
lemma discreteTiltedDensity_apply (p : α → ℝ) (score : α → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) (i : α) :
    discreteTiltedDensity p score τ i =
      (∑ l, p l * Real.exp ⟪τ, score l⟫_ℝ)⁻¹ * (p i * Real.exp ⟪τ, score i⟫_ℝ) := by
  rfl

/-- `discreteTiltedDensity` is strictly positive when `p` is positive. -/
theorem discreteTiltedDensity_pos {p : α → ℝ} (score : α → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) (hp : ∀ i, 0 < p i) (i : α) :
    0 < discreteTiltedDensity p score τ i := by
  rw [discreteTiltedDensity_apply]
  have hne : Nonempty α := ⟨i⟩
  have hZ : 0 < ∑ l, p l * Real.exp ⟪τ, score l⟫_ℝ :=
    Finset.sum_pos (fun l _ ↦ mul_pos (hp l) (Real.exp_pos _)) Finset.univ_nonempty
  exact mul_pos (inv_pos.2 hZ) (mul_pos (hp i) (Real.exp_pos _))

/-- `discreteTiltedDensity` sums to `1` on any nonempty finite space. -/
theorem sum_discreteTiltedDensity_eq_one [Nonempty α] {p : α → ℝ}
    (score : α → EuclideanSpace ℝ ι) (τ : EuclideanSpace ℝ ι) (hp : ∀ i, 0 < p i) :
    ∑ i, discreteTiltedDensity p score τ i = 1 := by
  simp_rw [discreteTiltedDensity_apply, ← Finset.mul_sum]
  have hZ : 0 < ∑ l, p l * Real.exp ⟪τ, score l⟫_ℝ :=
    Finset.sum_pos (fun l _ ↦ mul_pos (hp l) (Real.exp_pos _)) Finset.univ_nonempty
  exact inv_mul_cancel₀ hZ.ne'

/-- Discrete Pythagorean decomposition for `discreteTiltedDensity`: for any probability vector `f`
with the same expected score $\sum_i f_i \mathbf{s}(\mathbf{y}_i) = \sum_i f^*_i
\mathbf{s}(\mathbf{y}_i)$,
$D(f \Vert p) = D(f \Vert f^*) + D(f^* \Vert p)$. -/
theorem discreteKLDiv_eq_discreteKLDiv_tilted_add [Nonempty α] {p : α → ℝ}
    (score : α → EuclideanSpace ℝ ι) {f : α → ℝ} (τ : EuclideanSpace ℝ ι)
    (hp : ∀ i, 0 < p i) (hf_sum : ∑ i, f i = 1)
    (hmoment : ∑ i, f i • score i = ∑ i, discreteTiltedDensity p score τ i • score i) :
    discreteKLDiv f p =
      discreteKLDiv f (discreteTiltedDensity p score τ) +
        discreteKLDiv (discreteTiltedDensity p score τ) p := by
  set fStar := discreteTiltedDensity p score τ
  set Z := ∑ l, p l * Real.exp ⟪τ, score l⟫_ℝ
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun l _ ↦ mul_pos (hp l) (Real.exp_pos _)) Finset.univ_nonempty
  have hfStar_sum : ∑ i, fStar i = 1 := sum_discreteTiltedDensity_eq_one score τ hp
  have hlog_ratio : ∀ i, Real.log (fStar i / p i) = ⟪τ, score i⟫_ℝ - Real.log Z := fun i ↦ by
    have hdiv : fStar i / p i = Z⁻¹ * Real.exp ⟪τ, score i⟫_ℝ := by
      dsimp only [fStar, Z]
      rw [discreteTiltedDensity_apply]
      have hZ_ne : ∑ l, p l * Real.exp ⟪τ, score l⟫_ℝ ≠ 0 := hZ_pos.ne'
      field_simp [(hp i).ne', hZ_ne]
    rw [hdiv, Real.log_mul (inv_ne_zero hZ_pos.ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp]
    ring
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
  have hsplit : ∑ i, f i * Real.log (f i / p i) =
      ∑ i, f i * Real.log (f i / fStar i) + ∑ i, f i * Real.log (fStar i / p i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hfi : f i = 0
    · simp [hfi]
    · have hfStar_ne : fStar i ≠ 0 := (discreteTiltedDensity_pos score τ hp i).ne'
      rw [← mul_add, ← Real.log_mul (div_ne_zero hfi hfStar_ne) (div_ne_zero hfStar_ne (hp i).ne'),
        div_mul_div_cancel₀ hfStar_ne]
  have hcross : ∑ i, f i * Real.log (fStar i / p i) =
      ∑ i, fStar i * Real.log (fStar i / p i) := by
    simp_rw [hlog_ratio, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hf_sum, hfStar_sum]
    congr 1
    have h1 : ∑ i, f i * ⟪τ, score i⟫_ℝ = ⟪τ, ∑ i, f i • score i⟫_ℝ := by
      rw [inner_sum]; simp [real_inner_smul_right]
    have h2 : ∑ i, fStar i * ⟪τ, score i⟫_ℝ = ⟪τ, ∑ i, fStar i • score i⟫_ℝ := by
      rw [inner_sum]; simp [real_inner_smul_right]
    rw [h1, h2, hmoment]
  linarith

/-- Global optimality and uniqueness of `discreteTiltedDensity` (`ET.tex` §2.1, line 203):
among all probability distributions `f` matching the tilted expected score, `discreteKLDiv f p`
is minimized uniquely at `discreteTiltedDensity p score τ`. -/
theorem discreteKLDiv_minimizer_eq_tilted [Nonempty α] {p : α → ℝ}
    (score : α → EuclideanSpace ℝ ι) {f : α → ℝ} (τ : EuclideanSpace ℝ ι)
    (hp : ∀ i, 0 < p i) (hf_nn : ∀ i, 0 ≤ f i) (hf_sum : ∑ i, f i = 1)
    (hmoment : ∑ i, f i • score i = ∑ i, discreteTiltedDensity p score τ i • score i) :
    discreteKLDiv (discreteTiltedDensity p score τ) p ≤ discreteKLDiv f p ∧
      (discreteKLDiv f p = discreteKLDiv (discreteTiltedDensity p score τ) p ↔
        f = discreteTiltedDensity p score τ) := by
  set fStar := discreteTiltedDensity p score τ
  have hpyth := discreteKLDiv_eq_discreteKLDiv_tilted_add score τ hp hf_sum hmoment
  have hfStar_pos : ∀ i, 0 < fStar i := discreteTiltedDensity_pos score τ hp
  have hfStar_sum : ∑ i, fStar i = 1 := sum_discreteTiltedDensity_eq_one score τ hp
  have hkl_nn : 0 ≤ discreteKLDiv f fStar :=
    discreteKLDiv_nonneg hf_nn (fun i ↦ (hfStar_pos i).le) hf_sum hfStar_sum
      fun i h0 ↦ absurd h0 (hfStar_pos i).ne'
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  have hzero : discreteKLDiv f fStar = 0 := by linarith
  have hklfun_sum : ∑ i, fStar i * klFun (f i / fStar i) = 0 := by
    have hrew : ∑ i, fStar i * klFun (f i / fStar i) = discreteKLDiv f fStar := by
      simp_rw [klFun_apply, mul_sub, mul_add, mul_one, ← mul_assoc,
        mul_div_cancel₀ _ (hfStar_pos _).ne']
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hfStar_sum, hf_sum]
      rw [discreteKLDiv_eq_sum]
      ring
    linarith
  have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ fStar i * klFun (f i / fStar i) := fun i _ ↦
    mul_nonneg (hfStar_pos i).le (klFun_nonneg (div_nonneg (hf_nn i) (hfStar_pos i).le))
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hklfun_sum
  ext i
  have hi := hklfun_sum i (Finset.mem_univ i)
  rw [mul_eq_zero] at hi
  have hkl0 : klFun (f i / fStar i) = 0 := hi.resolve_left (hfStar_pos i).ne'
  rw [klFun_eq_zero_iff (div_nonneg (hf_nn i) (hfStar_pos i).le),
    div_eq_one_iff_eq (hfStar_pos i).ne'] at hkl0
  exact hkl0

/-- Appending the normalization score coordinate $s_0(\mathbf{y}_i) = 1$ with target $s_0 = 1$
and multiplier $\tau_0$ (`ET.tex` §2.1, line 205) augments the Lagrangian by
$\tau_0 (1 - \sum_i f_i)$ and equates stationarity to $f_i = k_\tau p_i \exp\langle
\boldsymbol{\tau}, \mathbf{s}(\mathbf{y}_i) \rangle$ with $\sum_i f_i = 1$. -/
theorem discreteLagrangian_append_norm_coord {p : α → ℝ} (score : α → EuclideanSpace ℝ ι)
    (s : EuclideanSpace ℝ ι) (f : α → ℝ) (τ : EuclideanSpace ℝ ι) (τ₀ : ℝ) :
    let scoreAug : α → EuclideanSpace ℝ (Option ι) := fun i ↦
      WithLp.toLp 2 (Option.rec (1 : ℝ) (fun j ↦ score i j))
    let sAug : EuclideanSpace ℝ (Option ι) :=
      WithLp.toLp 2 (Option.rec (1 : ℝ) (fun j ↦ s j))
    let τAug : EuclideanSpace ℝ (Option ι) :=
      WithLp.toLp 2 (Option.rec τ₀ (fun j ↦ τ j))
    discreteLagrangian p scoreAug sAug f τAug =
      discreteLagrangian p score s f τ + τ₀ * (1 - ∑ i, f i) := by
  intro scoreAug sAug τAug
  rw [discreteLagrangian_eq_sum_coords, discreteLagrangian_eq_sum_coords]
  simp only [Fintype.sum_option, scoreAug, sAug, τAug, mul_one]
  ring

end DiscreteVariational

/-! ### §2.2 Partition Discretization -/

section PartitionDiscretization

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measurable_of_partition {E : Type*} [MeasurableSpace E] {n : ℕ}
    {A : Fin n → Set Ω} (hAm : ∀ i, MeasurableSet (A i)) (hAu : ⋃ i, A i = Set.univ)
    {score : Ω → E} {sVal : Fin n → E}
    (hscore : ∀ i, ∀ y ∈ A i, score y = sVal i) :
    Measurable score := by
  classical
  intro U _
  have heq : score ⁻¹' U = ⋃ i : Fin n, if sVal i ∈ U then A i else ∅ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hy
      have hyu : y ∈ ⋃ i, A i := hAu.symm ▸ Set.mem_univ y
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hyu
      refine ⟨i, ?_⟩
      rw [hscore i y hi] at hy
      simp [hy, hi]
    · rintro ⟨i, hi⟩
      split_ifs at hi with hsU
      · rwa [hscore i y hi]
      · exact False.elim hi
  rw [heq]
  refine MeasurableSet.iUnion fun i ↦ ?_
  split_ifs
  · exact hAm i
  · exact MeasurableSet.empty

private lemma integrable_exp_inner_of_partition {ι : Type*} [Fintype ι] {p : Measure Ω}
    [IsFiniteMeasure p] {n : ℕ} {A : Fin n → Set Ω} (hAm : ∀ i, MeasurableSet (A i))
    (hAu : ⋃ i, A i = Set.univ) {score : Ω → EuclideanSpace ℝ ι}
    {sVal : Fin n → EuclideanSpace ℝ ι} (hscore : ∀ i, ∀ y ∈ A i, score y = sVal i)
    (τ : EuclideanSpace ℝ ι) :
    τ ∈ tiltedIntegrableExpSet p score := by
  rw [mem_tiltedIntegrableExpSet_iff]
  have hmeas := measurable_of_partition hAm hAu hscore
  let M : ℝ := ∑ i : Fin n, ‖sVal i‖
  refine Integrable.of_mem_Icc (0 : ℝ) (Real.exp (‖τ‖ * M))
    (((innerSL ℝ τ).continuous.measurable.exp).comp hmeas).aemeasurable
    (ae_of_all _ fun y ↦ ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 ?_⟩)
  have hyu : y ∈ ⋃ i, A i := hAu.symm ▸ Set.mem_univ y
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hyu
  have hnorm : ‖score y‖ ≤ M := by
    rw [hscore i y hi]
    exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (sVal j)) (Finset.mem_univ i)
  exact (le_abs_self _).trans ((abs_real_inner_le_norm τ (score y)).trans
    (mul_le_mul_of_nonneg_left hnorm (norm_nonneg τ)))

private lemma sum_measureReal_partition_eq_one (q : Measure Ω) [IsProbabilityMeasure q]
    {n : ℕ} {A : Fin n → Set Ω} (hAm : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise fun i j ↦ Disjoint (A i) (A j)) (hAu : ⋃ i, A i = Set.univ) :
    ∑ l : Fin n, q.real (A l) = 1 := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) A :=
    fun a _ b _ hab ↦ hAd hab
  have hmeas_sum := measure_biUnion_finset (μ := q) hdisj (fun l _ ↦ hAm l)
  simp only [Finset.mem_univ, Set.iUnion_true] at hmeas_sum
  rw [hAu, measure_univ] at hmeas_sum
  simp only [Measure.real_def]
  rw [← ENNReal.toReal_sum (fun l _ ↦ measure_ne_top q (A l)), ← hmeas_sum, ENNReal.toReal_one]

private lemma integral_exp_inner_partition {ι : Type*} [Fintype ι] {p : Measure Ω}
    [IsFiniteMeasure p] {n : ℕ} {A : Fin n → Set Ω} (hAm : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise fun i j ↦ Disjoint (A i) (A j)) (hAu : ⋃ i, A i = Set.univ)
    {score : Ω → EuclideanSpace ℝ ι} {sVal : Fin n → EuclideanSpace ℝ ι}
    (hscore : ∀ i, ∀ y ∈ A i, score y = sVal i) (τ : EuclideanSpace ℝ ι) :
    ∫ y, Real.exp ⟪τ, score y⟫_ℝ ∂p = ∑ l : Fin n, p.real (A l) * Real.exp ⟪τ, sVal l⟫_ℝ := by
  have hτ' := (mem_tiltedIntegrableExpSet_iff p score τ).1
    (integrable_exp_inner_of_partition hAm hAu hscore τ)
  rw [← setIntegral_univ, ← hAu, integral_iUnion_fintype hAm hAd (fun l ↦ hτ'.integrableOn)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcongr : ∫ y in A l, Real.exp ⟪τ, score y⟫_ℝ ∂p =
      ∫ _ in A l, Real.exp ⟪τ, sVal l⟫_ℝ ∂p :=
    setIntegral_congr_fun (hAm l) fun y hy ↦ by rw [hscore l y hy]
  rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def]

/-- On a finite measurable partition `{A_i}_{i < n}` with piecewise-constant score `score y = s_i`
on `A_i` (`ET.tex` §2.2, lines 208–211), the tilted measure cell probabilities satisfy
`scoreTiltedMeasure p score τ (A i) = ENNReal.ofReal (k_τ * p.real (A i) * exp ⟪τ, s_i⟫_ℝ)`
with `k_τ = (∑ l, p.real (A l) * exp ⟪τ, s_l⟫_ℝ)⁻¹`. -/
theorem scoreTiltedMeasure_partition_apply {ι : Type*} [Fintype ι] {p : Measure Ω}
    [IsProbabilityMeasure p] {n : ℕ} {A : Fin n → Set Ω} (hAm : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise fun i j ↦ Disjoint (A i) (A j)) (hAu : ⋃ i, A i = Set.univ)
    {score : Ω → EuclideanSpace ℝ ι} {sVal : Fin n → EuclideanSpace ℝ ι}
    (hscore : ∀ i, ∀ y ∈ A i, score y = sVal i) (τ : EuclideanSpace ℝ ι) (i : Fin n) :
    scoreTiltedMeasure p score τ (A i) =
      ENNReal.ofReal ((∑ l : Fin n, p.real (A l) * Real.exp ⟪τ, sVal l⟫_ℝ)⁻¹ *
        p.real (A i) * Real.exp ⟪τ, sVal i⟫_ℝ) := by
  rw [scoreTiltedMeasure_def, tilted_apply_eq_ofReal_integral' _ (hAm i)]
  congr 1
  have hcell : ∫ y in A i, Real.exp ⟪τ, score y⟫_ℝ / ∫ z, Real.exp ⟪τ, score z⟫_ℝ ∂p ∂p =
      ∫ _ in A i, Real.exp ⟪τ, sVal i⟫_ℝ / ∫ z, Real.exp ⟪τ, score z⟫_ℝ ∂p ∂p :=
    setIntegral_congr_fun (hAm i) fun y hy ↦ by rw [hscore i y hy]
  rw [hcell, setIntegral_const, smul_eq_mul, Measure.real_def,
    integral_exp_inner_partition hAm hAd hAu hscore τ]
  ring

/-- Partition discretization reduces `klDiv (scoreTiltedMeasure p score τ) p` to
`discreteKLDiv` on `Fin n` (`ET.tex` §2.2, lines 208–211). -/
theorem klDiv_scoreTiltedMeasure_partition_eq_discreteKLDiv {ι : Type*} [Fintype ι]
    {p : Measure Ω} [IsProbabilityMeasure p] {n : ℕ} {A : Fin n → Set Ω}
    (hAm : ∀ i, MeasurableSet (A i)) (hAd : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hAu : ⋃ i, A i = Set.univ) {score : Ω → EuclideanSpace ℝ ι}
    {sVal : Fin n → EuclideanSpace ℝ ι} (hscore : ∀ i, ∀ y ∈ A i, score y = sVal i)
    (τ : EuclideanSpace ℝ ι) :
    klDiv (scoreTiltedMeasure p score τ) p =
      ENNReal.ofReal (discreteKLDiv
        (fun i ↦ (scoreTiltedMeasure p score τ).real (A i))
        (fun i ↦ p.real (A i))) := by
  have hτ := integrable_exp_inner_of_partition (p := p) hAm hAu hscore τ
  have hmeas := measurable_of_partition hAm hAu hscore
  have hint_score : Integrable score (scoreTiltedMeasure p score τ) := by
    have hτ' := (mem_tiltedIntegrableExpSet_iff p score τ).1 hτ
    rw [scoreTiltedMeasure_def, integrable_tilted_iff hτ']
    let M : ℝ := ∑ i : Fin n, ‖sVal i‖
    refine (hτ'.mul_const M).mono'
      (((measurable_exp.comp ((innerSL ℝ τ).continuous.measurable.comp hmeas)).smul
        hmeas).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hyu : y ∈ ⋃ i, A i := hAu.symm ▸ Set.mem_univ y
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hyu
    have hnorm : ‖score y‖ ≤ M := by
      rw [hscore i y hi]
      exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (sVal j)) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
  have _ : IsProbabilityMeasure (scoreTiltedMeasure p score τ) :=
    isProbabilityMeasure_scoreTiltedMeasure hτ
  rw [klDiv_scoreTiltedMeasure hτ hint_score]
  congr 1
  set f := scoreTiltedMeasure p score τ
  set Z : ℝ := ∑ l : Fin n, p.real (A l) * Real.exp ⟪τ, sVal l⟫_ℝ
  have hZ_pos : 0 < Z := by
    have hsum_p := sum_measureReal_partition_eq_one p hAm hAd hAu
    by_contra hle
    push Not at hle
    have hzero : ∀ l ∈ (Finset.univ : Finset (Fin n)),
        p.real (A l) * Real.exp ⟪τ, sVal l⟫_ℝ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
        mul_nonneg measureReal_nonneg (Real.exp_pos _).le).1
        (le_antisymm hle (Finset.sum_nonneg fun l _ ↦
          mul_nonneg measureReal_nonneg (Real.exp_pos _).le))
    have hp0 : ∀ l : Fin n, p.real (A l) = 0 := fun l ↦
      (mul_eq_zero.1 (hzero l (Finset.mem_univ l))).resolve_right (Real.exp_pos _).ne'
    simp [hp0] at hsum_p
  have hf_cell : ∀ i : Fin n, f.real (A i) = Z⁻¹ * p.real (A i) * Real.exp ⟪τ, sVal i⟫_ℝ :=
    fun i ↦ by
      rw [Measure.real, scoreTiltedMeasure_partition_apply hAm hAd hAu hscore τ i,
        ENNReal.toReal_ofReal (by positivity)]
  have hmean : scoreMean p score τ = ∑ i : Fin n, f.real (A i) • sVal i := by
    rw [scoreMean_def, ← setIntegral_univ, ← hAu,
      integral_iUnion_fintype hAm hAd (fun l ↦ hint_score.integrableOn)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcongr : ∫ y in A l, score y ∂f = ∫ _ in A l, sVal l ∂f :=
      setIntegral_congr_fun (hAm l) fun y hy ↦ by rw [hscore l y hy]
    rw [hcongr, setIntegral_const, Measure.real_def]
  have hf_sum := sum_measureReal_partition_eq_one f hAm hAd hAu
  rw [discreteKLDiv_eq_sum, scoreCumulant_def,
    integral_exp_inner_partition hAm hAd hAu hscore τ, hmean, inner_sum]
  have hsum_terms : ∑ i : Fin n, f.real (A i) * Real.log (f.real (A i) / p.real (A i)) =
      ∑ i : Fin n, (f.real (A i) * ⟪τ, sVal i⟫_ℝ - f.real (A i) * Real.log Z) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hpi : p.real (A i) = 0
    · have hfi : f.real (A i) = 0 := by rw [hf_cell i, hpi]; ring
      simp [hfi]
    · have hdiv : f.real (A i) / p.real (A i) = Z⁻¹ * Real.exp ⟪τ, sVal i⟫_ℝ := by
        rw [hf_cell i]; field_simp [hpi]
      rw [hdiv, Real.log_mul (inv_ne_zero hZ_pos.ne') (Real.exp_pos _).ne',
        Real.log_inv, Real.log_exp]
      ring
  rw [hsum_terms, Finset.sum_sub_distrib, ← Finset.sum_mul, hf_sum, one_mul]
  simp [Z, real_inner_smul_right]

end PartitionDiscretization

/-! ### §2.3 First-Principles Functional Calculus / Gâteaux Variations -/

section GateauxVariations

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]

/-- First-principles Gâteaux variation of the expected score functional
$a(f) = \int s(y) f(y) \, d\mu(y)$ (`ET.tex` §2.3, lines 222–228):
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon = 0} \int s(y)(f(y) + \varepsilon h(y)) \,
d\mu(y) = \int s(y) h(y) \, d\mu(y)$. -/
theorem hasDerivAt_expectedScore_add_smul {μ : Measure Ω} {s f h : Ω → ℝ}
    (hfs : Integrable (fun y ↦ s y * f y) μ) (hhs : Integrable (fun y ↦ s y * h y) μ) :
    HasDerivAt (fun ε : ℝ ↦ ∫ y, s y * (f y + ε * h y) ∂μ) (∫ y, s y * h y ∂μ) 0 := by
  have heq : (fun ε : ℝ ↦ ∫ y, s y * (f y + ε * h y) ∂μ) =
      fun ε ↦ (∫ y, s y * f y ∂μ) + ε * (∫ y, s y * h y ∂μ) := by
    ext ε
    have hadd : (fun y ↦ s y * (f y + ε * h y)) =
        (fun y ↦ s y * f y + ε * (s y * h y)) := by
      ext y; ring
    rw [hadd, integral_add hfs (hhs.const_mul ε), integral_const_mul]
  rw [heq]
  convert (hasDerivAt_const (0 : ℝ) (∫ y, s y * f y ∂μ)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (∫ y, s y * h y ∂μ)) using 1
  · ext ε; simp
  · ring

/-- Point-mass Dirac perturbation specialization (`ET.tex` §2.3, lines 224–228): for an atom
$\mu(\{y_0\}) = 1$ and $h = \mathbf{1}_{\{y_0\}}$, the directional derivative of the expected
score equals $s(y_0)$. -/
theorem hasDerivAt_expectedScore_add_smul_singleton [MeasurableSingletonClass Ω]
    {μ : Measure Ω} {y₀ : Ω} (hy₀ : μ {y₀} = 1) {s f : Ω → ℝ}
    (hfs : Integrable (fun y ↦ s y * f y) μ) :
    HasDerivAt (fun ε : ℝ ↦ ∫ y, s y * (f y + ε * Set.indicator {y₀} (1 : Ω → ℝ) y) ∂μ)
      (s y₀) 0 := by
  have hhs_eq : (fun y ↦ s y * Set.indicator {y₀} (1 : Ω → ℝ) y) =
      Set.indicator {y₀} s := by
    ext y
    by_cases hy : y ∈ ({y₀} : Set Ω) <;> simp [hy]
  have hhs : Integrable (fun y ↦ s y * Set.indicator {y₀} (1 : Ω → ℝ) y) μ := by
    rw [hhs_eq, integrable_indicator_iff (measurableSet_singleton y₀)]
    exact integrableOn_singleton eNorm_ne_top (by rw [hy₀]; exact ENNReal.one_lt_top)
  have hd := hasDerivAt_expectedScore_add_smul hfs hhs
  have hint : ∫ y, s y * Set.indicator {y₀} (1 : Ω → ℝ) y ∂μ = s y₀ := by
    rw [hhs_eq, integral_indicator (measurableSet_singleton y₀), Measure.restrict_singleton,
      hy₀, one_smul, integral_dirac]
  rwa [hint] at hd

private lemma abs_log_div_perturbation_le {c u p0 w : ℝ} (hc : 0 < c) (hcu : c ≤ u)
    (hp0 : 0 < p0) (hw : |w| ≤ c / 2) :
    |Real.log ((u + w) / p0)| ≤
      |Real.log (c / 2)| + Real.log 2 + c⁻¹ * |u * Real.log (u / p0)| + 2 * |Real.log p0| := by
  have hlow : c / 2 ≤ u + w := by linarith [(abs_le.1 hw).1]
  have hhigh : u + w ≤ 2 * u := by linarith [(abs_le.1 hw).2]
  have hpos : 0 < u + w := lt_of_lt_of_le (half_pos hc) hlow
  have hu_pos : 0 < u := hc.trans_le hcu
  have hlog_div_uw : Real.log ((u + w) / p0) = Real.log (u + w) - Real.log p0 :=
    Real.log_div hpos.ne' hp0.ne'
  have hlog_div_u : Real.log (u / p0) = Real.log u - Real.log p0 :=
    Real.log_div hu_pos.ne' hp0.ne'
  have hlog_ratio_le : Real.log (u / p0) ≤ c⁻¹ * |u * Real.log (u / p0)| := by
    by_cases hlr : Real.log (u / p0) ≤ 0
    · exact hlr.trans (by positivity)
    · push Not at hlr
      have hmul : c * Real.log (u / p0) ≤ u * Real.log (u / p0) :=
        mul_le_mul_of_nonneg_right hcu hlr.le
      have habs : u * Real.log (u / p0) ≤ |u * Real.log (u / p0)| := le_abs_self _
      exact ((le_div_iff₀ hc).2 (by rw [mul_comm]; linarith)).trans_eq (div_eq_inv_mul _ _)
  have habs_uw : |Real.log (u + w)| ≤
      |Real.log (c / 2)| + Real.log 2 + c⁻¹ * |u * Real.log (u / p0)| + |Real.log p0| := by
    by_cases huw1 : u + w ≤ 1
    · have hlog_nonpos : Real.log (u + w) ≤ 0 := Real.log_nonpos hpos.le huw1
      have hlog_ge : Real.log (c / 2) ≤ Real.log (u + w) := Real.log_le_log (half_pos hc) hlow
      rw [abs_of_nonpos hlog_nonpos, abs_of_nonpos (hlog_ge.trans hlog_nonpos)]
      have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h2 : 0 ≤ c⁻¹ * |u * Real.log (u / p0)| := by positivity
      have h3 : 0 ≤ |Real.log p0| := abs_nonneg _
      linarith
    · push Not at huw1
      have hlog_pos : 0 < Real.log (u + w) := Real.log_pos huw1
      rw [abs_of_pos hlog_pos]
      have hlog_le : Real.log (u + w) ≤ Real.log 2 + Real.log u := by
        rw [← Real.log_mul (by norm_num) hu_pos.ne']
        exact Real.log_le_log hpos hhigh
      have h0 : 0 ≤ |Real.log (c / 2)| := abs_nonneg _
      have hp_abs : Real.log p0 ≤ |Real.log p0| := le_abs_self _
      linarith
  rw [hlog_div_uw]
  calc |Real.log (u + w) - Real.log p0|
      ≤ |Real.log (u + w)| + |Real.log p0| := abs_sub _ _
    _ ≤ |Real.log (c / 2)| + Real.log 2 + c⁻¹ * |u * Real.log (u / p0)| + 2 * |Real.log p0| := by
        linarith

private lemma hasDerivAt_kl_perturbation_ball {μ : Measure Ω} [IsFiniteMeasure μ]
    {p f h : Ω → ℝ} {c M : ℝ} (hc : 0 < c)
    (hp_meas : AEStronglyMeasurable p μ) (hf_meas : AEStronglyMeasurable f μ)
    (hh_meas : AEStronglyMeasurable h μ)
    (hp_pos : ∀ᵐ y ∂μ, 0 < p y) (hf_lower : ∀ᵐ y ∂μ, c ≤ f y)
    (hh_bound : ∀ᵐ y ∂μ, |h y| ≤ M)
    (hf_int : Integrable f μ)
    (hfp_int : Integrable (fun y ↦ f y * Real.log (f y / p y)) μ)
    (hlogp_int : Integrable (fun y ↦ Real.log (p y)) μ) :
    let M' : ℝ := max M 1
    let δ : ℝ := c / (2 * M')
    ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      Integrable (fun y ↦ (1 + Real.log ((f y + ε * h y) / p y)) * h y) μ ∧
        HasDerivAt (fun t : ℝ ↦ ∫ y, (f y + t * h y) * Real.log ((f y + t * h y) / p y) ∂μ)
          (∫ y, (1 + Real.log ((f y + ε * h y) / p y)) * h y ∂μ) ε := by
  intro M' δ ε hε
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hδ_pos : 0 < δ := div_pos hc (by positivity)
  let F : ℝ → Ω → ℝ := fun t y ↦ (f y + t * h y) * Real.log ((f y + t * h y) / p y)
  let F' : ℝ → Ω → ℝ := fun t y ↦ (1 + Real.log ((f y + t * h y) / p y)) * h y
  let bound : Ω → ℝ := fun y ↦
    M' * (|Real.log (c / 2)| + Real.log 2 + 1 +
      c⁻¹ * |f y * Real.log (f y / p y)| + 2 * |Real.log (p y)|)
  have hF_meas : ∀ᶠ t in 𝓝 ε, AEStronglyMeasurable (F t) μ := by
    refine Eventually.of_forall fun t ↦ ?_
    have hlin : AEStronglyMeasurable (fun y ↦ f y + t * h y) μ :=
      hf_meas.add (hh_meas.const_mul t)
    have hdiv : AEStronglyMeasurable (fun y ↦ (f y + t * h y) / p y) μ :=
      (hlin.aemeasurable.div hp_meas.aemeasurable).aestronglyMeasurable
    exact hlin.mul (Real.measurable_log.comp_aemeasurable hdiv.aemeasurable).aestronglyMeasurable
  have hbound_int : Integrable bound μ :=
    (((integrable_const (|Real.log (c / 2)| + Real.log 2 + 1)).add
      (hfp_int.abs.const_mul c⁻¹)).add (hlogp_int.abs.const_mul 2)).const_mul M'
  have h_all : ∀ᵐ y ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) δ,
      ‖F' t y‖ ≤ bound y ∧ HasDerivAt (F · y) (F' t y) t := by
    filter_upwards [hp_pos, hf_lower, hh_bound] with y hpy hfy hhy t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have hhM' : |h y| ≤ M' := hhy.trans (le_max_left M 1)
    have hth : |t * h y| ≤ c / 2 := by
      rw [abs_mul]
      calc |t| * |h y| ≤ δ * M' := mul_le_mul ht.le hhM' (abs_nonneg _) hδ_pos.le
        _ = c / 2 := by dsimp only [δ]; field_simp [hM'_pos.ne']
    have hlow : c / 2 ≤ f y + t * h y := by linarith [(abs_le.1 hth).1]
    have hpos : 0 < f y + t * h y := lt_of_lt_of_le (half_pos hc) hlow
    have hlog_bnd := abs_log_div_perturbation_le hc hfy hpy hth
    refine ⟨?_, ?_⟩
    · rw [Real.norm_eq_abs, abs_mul, mul_comm]
      refine mul_le_mul hhM' ?_ (abs_nonneg _) hM'_pos.le
      calc |1 + Real.log ((f y + t * h y) / p y)|
          ≤ |1| + |Real.log ((f y + t * h y) / p y)| := abs_add_le _ _
        _ ≤ |Real.log (c / 2)| + Real.log 2 + 1 +
              c⁻¹ * |f y * Real.log (f y / p y)| + 2 * |Real.log (p y)| := by
            rw [abs_one]; linarith
    · have hlin : HasDerivAt (fun u : ℝ ↦ f y + u * h y) (h y) t := by
        convert (hasDerivAt_const t (f y)).add ((hasDerivAt_id t).mul_const (h y)) using 1
        · ext u; simp
        · ring
      have hmul := (hasDerivAt_mul_log_div hpy.ne' hpos.ne').comp t hlin
      convert hmul using 1
      ext u; simp [F, div_eq_mul_inv]
  have hF'_meas : AEStronglyMeasurable (F' ε) μ := by
    have hlin : AEStronglyMeasurable (fun y ↦ f y + ε * h y) μ :=
      hf_meas.add (hh_meas.const_mul ε)
    have hdiv : AEStronglyMeasurable (fun y ↦ (f y + ε * h y) / p y) μ :=
      (hlin.aemeasurable.div hp_meas.aemeasurable).aestronglyMeasurable
    exact ((aestronglyMeasurable_const (b := (1 : ℝ))).add
      (Real.measurable_log.comp_aemeasurable hdiv.aemeasurable).aestronglyMeasurable).mul hh_meas
  have hFε_int : Integrable (F ε) μ := by
    refine ((hfp_int.abs.const_mul (2 : ℝ)).add
      (hf_int.abs.const_mul (2 * Real.log 2))).mono' (hF_meas.self_of_nhds) ?_
    filter_upwards [hp_pos, hf_lower, hh_bound] with y hpy hfy hhy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    have hhM' : |h y| ≤ M' := hhy.trans (le_max_left M 1)
    have hεh : |ε * h y| ≤ c / 2 := by
      rw [abs_mul]
      calc |ε| * |h y| ≤ δ * M' := mul_le_mul hε.le hhM' (abs_nonneg _) hδ_pos.le
        _ = c / 2 := by dsimp only [δ]; field_simp [hM'_pos.ne']
    have hlow : c / 2 ≤ f y + ε * h y := by linarith [(abs_le.1 hεh).1]
    have hhigh : f y + ε * h y ≤ 2 * f y := by linarith [(abs_le.1 hεh).2]
    have hpos : 0 < f y + ε * h y := lt_of_lt_of_le (half_pos hc) hlow
    have hfy_pos : 0 < f y := hc.trans_le hfy
    have hlog_sub : Real.log ((f y + ε * h y) / p y) =
        Real.log (f y / p y) + Real.log ((f y + ε * h y) / f y) := by
      rw [← Real.log_mul (div_pos hfy_pos hpy).ne' (div_pos hpos hfy_pos).ne',
        mul_comm (f y / p y), div_mul_div_cancel₀ hfy_pos.ne']
    have hratio_bnd : |Real.log ((f y + ε * h y) / f y)| ≤ Real.log 2 := by
      have hge_half : (1 / 2 : ℝ) ≤ (f y + ε * h y) / f y := by
        rw [div_le_div_iff₀ (by norm_num) hfy_pos]
        linarith [(abs_le.1 hεh).1]
      have hle_two : (f y + ε * h y) / f y ≤ 2 := (div_le_iff₀ hfy_pos).2 hhigh
      by_cases hr1 : (f y + ε * h y) / f y ≤ 1
      · rw [abs_of_nonpos (Real.log_nonpos (div_pos hpos hfy_pos).le hr1)]
        have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log ((f y + ε * h y) / f y) :=
          Real.log_le_log (by norm_num) hge_half
        rw [one_div, Real.log_inv] at h1
        linarith
      · push Not at hr1
        rw [abs_of_pos (Real.log_pos hr1)]
        exact Real.log_le_log (div_pos hpos hfy_pos) hle_two
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos, abs_of_pos hfy_pos]
    calc (f y + ε * h y) * |Real.log ((f y + ε * h y) / p y)|
        ≤ (2 * f y) * (|Real.log (f y / p y)| + Real.log 2) := by
          refine mul_le_mul hhigh ?_ (abs_nonneg _) (by positivity)
          rw [hlog_sub]
          exact (abs_add_le _ _).trans (by linarith)
      _ = 2 * |f y * Real.log (f y / p y)| + 2 * Real.log 2 * f y := by
          rw [abs_mul, abs_of_pos hfy_pos]; ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds hε) hF_meas hFε_int hF'_meas
    (h_all.mono fun y hy t ht ↦ (hy t ht).1) hbound_int
    (h_all.mono fun y hy t ht ↦ (hy t ht).2)
  simpa [F, F'] using hmain

/-- First-principles Gâteaux variation of negative Shannon/Boltzmann entropy
$a(f) = \int f(y) \log f(y) \, d\mu(y)$ (`ET.tex` §2.3, lines 229–237):
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon = 0} \int (f(y) + \varepsilon h(y))
\log(f(y) + \varepsilon h(y)) \, d\mu(y) = \int (\log f(y) + 1) h(y) \, d\mu(y)$. -/
theorem hasDerivAt_negEntropy_add_smul {μ : Measure Ω} [IsFiniteMeasure μ]
    {f h : Ω → ℝ} {c M : ℝ} (hc : 0 < c)
    (hf_meas : AEStronglyMeasurable f μ) (hh_meas : AEStronglyMeasurable h μ)
    (hf_lower : ∀ᵐ y ∂μ, c ≤ f y) (hh_bound : ∀ᵐ y ∂μ, |h y| ≤ M)
    (hf_int : Integrable (fun y ↦ f y * Real.log (f y)) μ) :
    HasDerivAt (fun ε : ℝ ↦ ∫ y, (f y + ε * h y) * Real.log (f y + ε * h y) ∂μ)
      (∫ y, (Real.log (f y) + 1) * h y ∂μ) 0 := by
  have hf_int_f : Integrable f μ := by
    refine ((integrable_const (2 : ℝ)).add (hf_int.abs.const_mul (Real.log 2)⁻¹)).mono'
      hf_meas ?_
    filter_upwards [hf_lower] with y hfy
    have hfpos : 0 < f y := hc.trans_le hfy
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_pos hfpos]
    by_cases hle2 : f y ≤ 2
    · have hnn : 0 ≤ (Real.log 2)⁻¹ * |f y * Real.log (f y)| := by positivity
      linarith
    · push Not at hle2
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmul : f y * Real.log 2 ≤ f y * Real.log (f y) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hle2.le) hfpos.le
      have hdiv : f y ≤ (Real.log 2)⁻¹ * |f y * Real.log (f y)| := by
        calc f y = (Real.log 2)⁻¹ * (f y * Real.log 2) := by field_simp [hlog2.ne']
          _ ≤ (Real.log 2)⁻¹ * |f y * Real.log (f y)| :=
              mul_le_mul_of_nonneg_left (hmul.trans (le_abs_self _)) (by positivity)
      linarith
  have hM'_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hδ_pos : 0 < c / (2 * max M 1) := div_pos hc (by positivity)
  have hd := (hasDerivAt_kl_perturbation_ball (p := fun _ : Ω ↦ (1 : ℝ)) hc
    aestronglyMeasurable_const hf_meas hh_meas (Eventually.of_forall fun _ ↦ zero_lt_one)
    hf_lower hh_bound hf_int_f (by simpa using hf_int)
    (by simp) 0 (Metric.mem_ball_self hδ_pos)).2
  have heq1 : (fun ε : ℝ ↦ ∫ y, (f y + ε * h y) * Real.log (f y + ε * h y) ∂μ) =
      fun ε : ℝ ↦ ∫ y, (f y + ε * h y) * Real.log ((f y + ε * h y) / 1) ∂μ := by
    ext ε; simp [div_one]
  have heq2 : (∫ y, (Real.log (f y) + 1) * h y ∂μ) =
      ∫ y, (1 + Real.log ((f y + 0 * h y) / 1)) * h y ∂μ := by
    congr 1 with y; simp [div_one, add_comm]
  rw [heq1, heq2]
  exact hd

/-- Continuous Entropic Tilting Lagrangian
$R(f, \boldsymbol{\tau}) = \int f(y) \log(f(y)/p(y)) \, d\mu(y) +
\langle \boldsymbol{\tau}, \mathbf{s} - \int \mathbf{s}(y) f(y) \, d\mu(y) \rangle$
(`ET.tex` §2.3, line 240). -/
noncomputable def continuousLagrangian (μ : Measure Ω) (p : Ω → ℝ)
    (score : Ω → EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ ι)
    (f : Ω → ℝ) (τ : EuclideanSpace ℝ ι) : ℝ :=
  (∫ y, f y * Real.log (f y / p y) ∂μ) + ⟪τ, s - ∫ y, f y • score y ∂μ⟫_ℝ

/-- Definitional expansion of `continuousLagrangian`. -/
lemma continuousLagrangian_def (μ : Measure Ω) (p : Ω → ℝ)
    (score : Ω → EuclideanSpace ℝ ι) (s : EuclideanSpace ℝ ι)
    (f : Ω → ℝ) (τ : EuclideanSpace ℝ ι) :
    continuousLagrangian μ p score s f τ =
      (∫ y, f y * Real.log (f y / p y) ∂μ) + ⟪τ, s - ∫ y, f y • score y ∂μ⟫_ℝ := by
  rfl

private lemma hasDerivAt_lagrangian_perturbation_ball {μ : Measure Ω} [IsFiniteMeasure μ]
    {p f h : Ω → ℝ} {score : Ω → EuclideanSpace ℝ ι} (s τ : EuclideanSpace ℝ ι)
    {c M : ℝ} (hc : 0 < c)
    (hp_meas : AEStronglyMeasurable p μ) (hf_meas : AEStronglyMeasurable f μ)
    (hh_meas : AEStronglyMeasurable h μ)
    (hp_pos : ∀ᵐ y ∂μ, 0 < p y) (hf_lower : ∀ᵐ y ∂μ, c ≤ f y)
    (hh_bound : ∀ᵐ y ∂μ, |h y| ≤ M)
    (hf_int : Integrable f μ)
    (hfp_int : Integrable (fun y ↦ f y * Real.log (f y / p y)) μ)
    (hlogp_int : Integrable (fun y ↦ Real.log (p y)) μ)
    (hf_score_int : Integrable (fun y ↦ f y • score y) μ)
    (hs_int : Integrable score μ) :
    let M' : ℝ := max M 1
    let δ : ℝ := c / (2 * M')
    ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt
        (fun t : ℝ ↦ continuousLagrangian μ p score s (fun y ↦ f y + t * h y) τ)
        (∫ y, (1 + Real.log ((f y + ε * h y) / p y) - ⟪τ, score y⟫_ℝ) * h y ∂μ) ε := by
  intro M' δ ε hε
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  obtain ⟨hlog_h_int, hkl⟩ := hasDerivAt_kl_perturbation_ball hc hp_meas hf_meas hh_meas
    hp_pos hf_lower hh_bound hf_int hfp_int hlogp_int ε hε
  have hh_score_int : Integrable (fun y ↦ h y • score y) μ := by
    refine (hs_int.norm.const_mul M').mono' (hh_meas.smul hs_int.1) ?_
    filter_upwards [hh_bound] with y hhy
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hhy.trans (le_max_left M 1)) (norm_nonneg _)
  have hscore_lin : (fun t : ℝ ↦ ⟪τ, s - ∫ y, (f y + t * h y) • score y ∂μ⟫_ℝ) =
      fun t ↦ ⟪τ, s - ∫ y, f y • score y ∂μ⟫_ℝ - t * ⟪τ, ∫ y, h y • score y ∂μ⟫_ℝ := by
    ext t
    have hadd : (fun y ↦ (f y + t * h y) • score y) =
        (fun y ↦ f y • score y + t • (h y • score y)) := by
      ext y; rw [add_smul, smul_smul]
    have hsmul_int : Integrable (fun y ↦ t • (h y • score y)) μ := hh_score_int.smul t
    rw [hadd, integral_add hf_score_int hsmul_int, integral_smul,
      sub_add_eq_sub_sub, inner_sub_right, real_inner_smul_right]
  have hscore_deriv :
      HasDerivAt (fun t : ℝ ↦ ⟪τ, s - ∫ y, (f y + t * h y) • score y ∂μ⟫_ℝ)
        (-⟪τ, ∫ y, h y • score y ∂μ⟫_ℝ) ε := by
    rw [hscore_lin]
    convert (hasDerivAt_const ε ⟪τ, s - ∫ y, f y • score y ∂μ⟫_ℝ).sub
      ((hasDerivAt_id ε).mul_const ⟪τ, ∫ y, h y • score y ∂μ⟫_ℝ) using 1
    · ext t; simp
    · ring
  have hsum := hkl.add hscore_deriv
  have hinner_h : ⟪τ, ∫ y, h y • score y ∂μ⟫_ℝ = ∫ y, ⟪τ, score y⟫_ℝ * h y ∂μ := by
    rw [← innerSL_apply_apply ℝ τ, ← (innerSL ℝ τ).integral_comp_comm hh_score_int]
    congr 1 with y
    simp [innerSL_apply_apply, mul_comm]
  have htau_h_int : Integrable (fun y ↦ ⟪τ, score y⟫_ℝ * h y) μ := by
    refine (((innerSL ℝ τ).integrable_comp hs_int).abs.const_mul M').mono'
      (((innerSL ℝ τ).continuous.measurable.comp_aemeasurable
        hs_int.1.aemeasurable).aestronglyMeasurable.mul hh_meas) ?_
    filter_upwards [hh_bound] with y hhy
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul (hhy.trans (le_max_left M 1)) le_rfl (abs_nonneg _) hM'_pos.le
  convert hsum using 1
  · ext t; simp [continuousLagrangian_def]
  · rw [hinner_h, ← sub_eq_add_neg, ← integral_sub hlog_h_int htau_h_int]
    congr 1 with y
    ring

/-- First Gâteaux variation of `continuousLagrangian` (`ET.tex` §2.3, line 243):
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon = 0} R(f + \varepsilon h, \boldsymbol{\tau}) =
\int (1 + \log(f(y)/p(y)) - \langle \boldsymbol{\tau}, \mathbf{s}(y) \rangle) h(y) \, d\mu(y)$. -/
theorem hasDerivAt_lagrangian_add_smul {μ : Measure Ω} [IsFiniteMeasure μ]
    {p f h : Ω → ℝ} {score : Ω → EuclideanSpace ℝ ι} (s τ : EuclideanSpace ℝ ι)
    {c M : ℝ} (hc : 0 < c)
    (hp_meas : AEStronglyMeasurable p μ) (hf_meas : AEStronglyMeasurable f μ)
    (hh_meas : AEStronglyMeasurable h μ)
    (hp_pos : ∀ᵐ y ∂μ, 0 < p y) (hf_lower : ∀ᵐ y ∂μ, c ≤ f y)
    (hh_bound : ∀ᵐ y ∂μ, |h y| ≤ M)
    (hf_int : Integrable f μ)
    (hfp_int : Integrable (fun y ↦ f y * Real.log (f y / p y)) μ)
    (hlogp_int : Integrable (fun y ↦ Real.log (p y)) μ)
    (hf_score_int : Integrable (fun y ↦ f y • score y) μ)
    (hs_int : Integrable score μ) :
    HasDerivAt
      (fun ε : ℝ ↦ continuousLagrangian μ p score s (fun y ↦ f y + ε * h y) τ)
      (∫ y, (1 + Real.log (f y / p y) - ⟪τ, score y⟫_ℝ) * h y ∂μ) 0 := by
  have hM'_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hδ_pos : 0 < c / (2 * max M 1) := div_pos hc (by positivity)
  simpa using hasDerivAt_lagrangian_perturbation_ball s τ hc hp_meas hf_meas hh_meas
    hp_pos hf_lower hh_bound hf_int hfp_int hlogp_int hf_score_int hs_int 0
    (Metric.mem_ball_self hδ_pos)

/-- Second Gâteaux variation of `continuousLagrangian` (`ET.tex` §2.3, lines 246–247):
$\left.\frac{d^2}{d\varepsilon^2}\right|_{\varepsilon = 0} R(f + \varepsilon h, \boldsymbol{\tau})
= \int \frac{h(y)^2}{f(y)} \, d\mu(y)$. -/
theorem hasSecondDerivAt_lagrangian_add_smul {μ : Measure Ω} [IsFiniteMeasure μ]
    {p f h : Ω → ℝ} {score : Ω → EuclideanSpace ℝ ι} (s τ : EuclideanSpace ℝ ι)
    {c M : ℝ} (hc : 0 < c)
    (hp_meas : AEStronglyMeasurable p μ) (hf_meas : AEStronglyMeasurable f μ)
    (hh_meas : AEStronglyMeasurable h μ)
    (hp_pos : ∀ᵐ y ∂μ, 0 < p y) (hf_lower : ∀ᵐ y ∂μ, c ≤ f y)
    (hh_bound : ∀ᵐ y ∂μ, |h y| ≤ M)
    (hf_int : Integrable f μ)
    (hfp_int : Integrable (fun y ↦ f y * Real.log (f y / p y)) μ)
    (hlogp_int : Integrable (fun y ↦ Real.log (p y)) μ)
    (hf_score_int : Integrable (fun y ↦ f y • score y) μ)
    (hs_int : Integrable score μ) :
    HasDerivAt
      (fun ε : ℝ ↦
        deriv (fun t : ℝ ↦ continuousLagrangian μ p score s (fun y ↦ f y + t * h y) τ) ε)
      (∫ y, h y ^ 2 / f y ∂μ) 0 := by
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let δ : ℝ := c / (2 * M')
  have hδ_pos : 0 < δ := div_pos hc (by positivity)
  let G : ℝ → Ω → ℝ := fun ε y ↦ (1 + Real.log ((f y + ε * h y) / p y) - ⟪τ, score y⟫_ℝ) * h y
  let G' : ℝ → Ω → ℝ := fun ε y ↦ h y ^ 2 / (f y + ε * h y)
  have hev : (fun ε : ℝ ↦
      deriv (fun t : ℝ ↦ continuousLagrangian μ p score s (fun y ↦ f y + t * h y) τ) ε) =ᶠ[
      𝓝 (0 : ℝ)] fun ε ↦ ∫ y, G ε y ∂μ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with ε hε
    exact (hasDerivAt_lagrangian_perturbation_ball s τ hc hp_meas hf_meas hh_meas
      hp_pos hf_lower hh_bound hf_int hfp_int hlogp_int hf_score_int hs_int ε hε).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hG_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (G ε) μ := by
    refine Eventually.of_forall fun ε ↦ ?_
    have hdiv : AEStronglyMeasurable (fun y ↦ (f y + ε * h y) / p y) μ :=
      ((hf_meas.add (hh_meas.const_mul ε)).aemeasurable.div
        hp_meas.aemeasurable).aestronglyMeasurable
    exact (((aestronglyMeasurable_const (b := (1 : ℝ))).add
      (Real.measurable_log.comp_aemeasurable hdiv.aemeasurable).aestronglyMeasurable).sub
      ((innerSL ℝ τ).continuous.measurable.comp_aemeasurable
        hs_int.1.aemeasurable).aestronglyMeasurable).mul hh_meas
  have hG0_int : Integrable (G 0) μ := by
    have h1 : Integrable (fun y ↦ (1 + Real.log (f y / p y)) * h y) μ := by
      refine ((((integrable_const (|Real.log (c / 2)| + Real.log 2 + 1)).add
        (hfp_int.abs.const_mul c⁻¹)).add (hlogp_int.abs.const_mul 2)).const_mul M').mono'
        (by
          have hdiv : AEStronglyMeasurable (fun y ↦ f y / p y) μ :=
            (hf_meas.aemeasurable.div hp_meas.aemeasurable).aestronglyMeasurable
          exact ((aestronglyMeasurable_const (b := (1 : ℝ))).add
            (Real.measurable_log.comp_aemeasurable hdiv.aemeasurable).aestronglyMeasurable).mul
            hh_meas) ?_
      filter_upwards [hp_pos, hf_lower, hh_bound] with y hpy hfy hhy
      have hlog_bnd := abs_log_div_perturbation_le hc hfy hpy
        (show |(0 : ℝ)| ≤ c / 2 by rw [abs_zero]; exact (half_pos hc).le)
      simp only [add_zero] at hlog_bnd
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      refine mul_le_mul (hhy.trans (le_max_left M 1)) ?_ (abs_nonneg _) hM'_pos.le
      calc |1 + Real.log (f y / p y)| ≤ |1| + |Real.log (f y / p y)| := abs_add_le _ _
        _ ≤ _ := by rw [abs_one]; linarith
    have h2 : Integrable (fun y ↦ ⟪τ, score y⟫_ℝ * h y) μ := by
      refine (((innerSL ℝ τ).integrable_comp hs_int).abs.const_mul M').mono'
        (((innerSL ℝ τ).continuous.measurable.comp_aemeasurable
          hs_int.1.aemeasurable).aestronglyMeasurable.mul hh_meas) ?_
      filter_upwards [hh_bound] with y hhy
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul (hhy.trans (le_max_left M 1)) le_rfl (abs_nonneg _) hM'_pos.le
    have heq0 : G 0 = fun y ↦ (1 + Real.log (f y / p y)) * h y - ⟪τ, score y⟫_ℝ * h y := by
      ext y; simp [G, sub_mul]
    rw [heq0]
    exact h1.sub h2
  have hG'0_meas : AEStronglyMeasurable (G' 0) μ := by
    have heq : G' 0 = fun y ↦ h y ^ 2 / f y := by ext y; simp [G']
    rw [heq]
    exact ((hh_meas.pow 2).aemeasurable.div hf_meas.aemeasurable).aestronglyMeasurable
  have h_all : ∀ᵐ y ∂μ, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      ‖G' ε y‖ ≤ M' ^ 2 / (c / 2) ∧ HasDerivAt (G · y) (G' ε y) ε := by
    filter_upwards [hp_pos, hf_lower, hh_bound] with y hpy hfy hhy ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    have hhM' : |h y| ≤ M' := hhy.trans (le_max_left M 1)
    have hεh : |ε * h y| ≤ c / 2 := by
      rw [abs_mul]
      calc |ε| * |h y| ≤ δ * M' := mul_le_mul hε.le hhM' (abs_nonneg _) hδ_pos.le
        _ = c / 2 := by dsimp only [δ]; field_simp [hM'_pos.ne']
    have hlow : c / 2 ≤ f y + ε * h y := by linarith [(abs_le.1 hεh).1]
    have hpos : 0 < f y + ε * h y := lt_of_lt_of_le (half_pos hc) hlow
    refine ⟨?_, ?_⟩
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, abs_pow]
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hhM' 2) (half_pos hc) hlow
    · have hlin : HasDerivAt (fun t : ℝ ↦ f y + t * h y) (h y) ε := by
        convert (hasDerivAt_const ε (f y)).add ((hasDerivAt_id ε).mul_const (h y)) using 1
        · ext t; simp
        · ring
      have hdiv : HasDerivAt (fun t : ℝ ↦ (f y + t * h y) / p y) (h y / p y) ε := by
        simpa [div_eq_mul_inv] using hlin.mul_const (p y)⁻¹
      have hlog : HasDerivAt (fun t : ℝ ↦ Real.log ((f y + t * h y) / p y))
          ((h y / p y) / ((f y + ε * h y) / p y)) ε :=
        hdiv.log (div_pos hpos hpy).ne'
      have hsub := ((hasDerivAt_const ε (1 : ℝ)).add hlog).sub
        (hasDerivAt_const ε ⟪τ, score y⟫_ℝ)
      have hmul := hsub.mul_const (h y)
      convert hmul using 1
      dsimp only [G']; field_simp [hpos.ne', hpy.ne']; ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) hδ_pos) hG_meas hG0_int hG'0_meas
    (h_all.mono fun y hy ε hε ↦ (hy ε hε).1) (integrable_const _)
    (h_all.mono fun y hy ε hε ↦ (hy ε hε).2)
  simpa [G'] using hmain.2

/-- Strict positivity of the second Gâteaux variation $\int h(y)^2 / f(y) \, d\mu(y) > 0$
whenever $f(y) \ge c > 0$ a.e. and $h \ne 0$ in $L^2(\mu)$ (`ET.tex` §2.3, line 247). -/
theorem secondVariation_lagrangian_pos {μ : Measure Ω} [IsFiniteMeasure μ]
    {f h : Ω → ℝ} {c M : ℝ} (hc : 0 < c)
    (hf_meas : AEStronglyMeasurable f μ) (hh_meas : AEStronglyMeasurable h μ)
    (hf_lower : ∀ᵐ y ∂μ, c ≤ f y) (hh_bound : ∀ᵐ y ∂μ, |h y| ≤ M)
    (hh_ne : ¬ (h =ᵐ[μ] 0)) :
    0 < ∫ y, h y ^ 2 / f y ∂μ := by
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hint : Integrable (fun y ↦ h y ^ 2 / f y) μ := by
    refine (integrable_const (M' ^ 2 / c)).mono'
      (((hh_meas.pow 2).aemeasurable.div hf_meas.aemeasurable).aestronglyMeasurable) ?_
    filter_upwards [hf_lower, hh_bound] with y hfy hhy
    have hpos : 0 < f y := hc.trans_le hfy
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, abs_pow]
    exact div_le_div₀ (sq_nonneg _)
      (pow_le_pow_left₀ (abs_nonneg _) (hhy.trans (le_max_left M 1)) 2) hc hfy
  have hnonneg : 0 ≤ᵐ[μ] fun y ↦ h y ^ 2 / f y := by
    filter_upwards [hf_lower] with y hfy
    exact div_nonneg (sq_nonneg _) (hc.trans_le hfy).le
  rw [integral_pos_iff_support_of_nonneg_ae hnonneg hint]
  by_contra hsupp
  rw [not_lt, nonpos_iff_eq_zero] at hsupp
  apply hh_ne
  have hae0 : (fun y ↦ h y ^ 2 / f y) =ᵐ[μ] 0 := by
    change ∀ᵐ y ∂μ, h y ^ 2 / f y = 0
    rw [ae_iff]
    exact hsupp
  filter_upwards [hae0, hf_lower] with y hy hfy
  simp only [Pi.zero_apply, div_eq_zero_iff] at hy
  rcases hy with hsq | hf0
  · exact sq_eq_zero_iff.1 hsq
  · exact absurd hf0 (hc.trans_le hfy).ne'

/-- Vanishing of the first Gâteaux variation for all bounded measurable perturbations forces
$f(y) = p(y) \exp(\langle \boldsymbol{\tau}, \mathbf{s}(y) \rangle - 1)$ almost everywhere
(`ET.tex` §2.3, lines 245–246). -/
theorem ae_eq_exp_tilted_of_firstVariation_eq_zero {μ : Measure Ω}
    {p f : Ω → ℝ} {score : Ω → EuclideanSpace ℝ ι} {τ : EuclideanSpace ℝ ι}
    (hp_pos : ∀ᵐ y ∂μ, 0 < p y) (hf_pos : ∀ᵐ y ∂μ, 0 < f y)
    (hφ_int : Integrable (fun y ↦ 1 + Real.log (f y / p y) - ⟪τ, score y⟫_ℝ) μ)
    (hvar : ∀ h : Ω → ℝ, Measurable h → (∀ y, |h y| ≤ 1) →
      ∫ y, (1 + Real.log (f y / p y) - ⟪τ, score y⟫_ℝ) * h y ∂μ = 0) :
    ∀ᵐ y ∂μ, f y = p y * Real.exp (⟪τ, score y⟫_ℝ - 1) := by
  let φ : Ω → ℝ := fun y ↦ 1 + Real.log (f y / p y) - ⟪τ, score y⟫_ℝ
  have hφ_mk := hφ_int.aestronglyMeasurable.measurable_mk
  have hφ_ae : φ =ᵐ[μ] hφ_int.aestronglyMeasurable.mk φ :=
    hφ_int.aestronglyMeasurable.ae_eq_mk
  let h : Ω → ℝ := fun y ↦ if 0 ≤ hφ_int.aestronglyMeasurable.mk φ y then 1 else -1
  have hh_meas : Measurable h :=
    Measurable.ite (measurableSet_Ici.preimage hφ_mk) measurable_const measurable_const
  have hh_bnd : ∀ y, |h y| ≤ 1 := fun y ↦ by
    dsimp only [h]; split_ifs <;> norm_num
  have hprod_ae : (fun y ↦ φ y * h y) =ᵐ[μ] fun y ↦ |φ y| := by
    filter_upwards [hφ_ae] with y hy
    dsimp only [h]
    rw [hy]
    split_ifs with hnonneg
    · rw [mul_one, abs_of_nonneg hnonneg]
    · push Not at hnonneg
      rw [mul_neg_one, abs_of_neg hnonneg]
  have habs_zero : ∫ y, |φ y| ∂μ = 0 := by
    rw [← integral_congr_ae hprod_ae]
    exact hvar h hh_meas hh_bnd
  have hae_zero : φ =ᵐ[μ] 0 := by
    have habs_ae : (fun y ↦ |φ y|) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hφ_int.abs).1 habs_zero
    filter_upwards [habs_ae] with y hy
    exact abs_eq_zero.1 hy
  filter_upwards [hp_pos, hf_pos, hae_zero] with y hpy hfy hφ0
  simp only [Pi.zero_apply, φ] at hφ0
  have hlog : Real.log (f y / p y) = ⟪τ, score y⟫_ℝ - 1 := by linarith
  have hdiv : f y / p y = Real.exp (⟪τ, score y⟫_ℝ - 1) := by
    rw [← hlog, Real.exp_log (div_pos hfy hpy)]
  exact ((div_eq_iff hpy.ne').1 hdiv).trans (mul_comm _ _)

end GateauxVariations

/-! ### §2.4 General Proof via Euler–Lagrange -/

section EulerLagrange

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]

/-- General Euler–Lagrange functional derivative theorem (`ET.tex` §2.4, lines 252–254):
for $a(f) = \int H(y, f(y)) \, d\mu(y)$ with partial derivative $h(y, z) = \partial_z H(y, z)$
dominated on a neighborhood of $0$,
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon = 0} a(f + \varepsilon \eta) =
\int h(y, f(y)) \, \eta(y) \, d\mu(y)$. -/
theorem hasDerivAt_integral_comp_add_smul {μ : Measure Ω}
    {H H' : Ω → ℝ → ℝ} {f η bound : Ω → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable (fun y ↦ H y (f y + ε * η y)) μ)
    (hF_int : Integrable (fun y ↦ H y (f y)) μ)
    (hF'_meas : AEStronglyMeasurable (fun y ↦ H' y (f y) * η y) μ)
    (hbound_int : Integrable bound μ)
    (hdiff : ∀ᵐ y ∂μ, ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (H y) (H' y (f y + ε * η y)) (f y + ε * η y) ∧
        ‖H' y (f y + ε * η y) * η y‖ ≤ bound y) :
    HasDerivAt (fun ε : ℝ ↦ ∫ y, H y (f y + ε * η y) ∂μ)
      (∫ y, H' y (f y) * η y ∂μ) 0 := by
  let F : ℝ → Ω → ℝ := fun ε y ↦ H y (f y + ε * η y)
  let F' : ℝ → Ω → ℝ := fun ε y ↦ H' y (f y + ε * η y) * η y
  have hF0_int : Integrable (F 0) μ := by simpa [F] using hF_int
  have hF'0_meas : AEStronglyMeasurable (F' 0) μ := by simpa [F'] using hF'_meas
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) hδ) hF_meas hF0_int hF'0_meas
    (hdiff.mono fun y hy ε hε ↦ (hy ε hε).2) hbound_int
    (by
      filter_upwards [hdiff] with y hy ε hε
      have hlin : HasDerivAt (fun t : ℝ ↦ f y + t * η y) (η y) ε := by
        convert (hasDerivAt_const ε (f y)).add ((hasDerivAt_id ε).mul_const (η y)) using 1
        · ext t; simp
        · ring
      have hcomp := (hy ε hε).1.comp ε hlin
      convert hcomp using 1
      ext t; rfl)
  simpa [F, F'] using hmain.2

/-- Euler–Lagrange integrand $H(y, z) = z \log(z / p(y)) - z \langle \boldsymbol{\tau},
\mathbf{s}(y) \rangle$ (`ET.tex` §2.4, line 257, retaining $-\log p(y)$ and keeping the
constant $\langle \boldsymbol{\tau}, \mathbf{s} \rangle$ outside the integral). -/
noncomputable def etEulerLagrangeIntegrand (p : Ω → ℝ) (score : Ω → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) (y : Ω) (z : ℝ) : ℝ :=
  z * Real.log (z / p y) - z * ⟪τ, score y⟫_ℝ

omit [MeasurableSpace Ω] in
/-- Definitional expansion of `etEulerLagrangeIntegrand`. -/
lemma etEulerLagrangeIntegrand_def (p : Ω → ℝ) (score : Ω → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) (y : Ω) (z : ℝ) :
    etEulerLagrangeIntegrand p score τ y z =
      z * Real.log (z / p y) - z * ⟪τ, score y⟫_ℝ := by
  rfl

omit [MeasurableSpace Ω] in
/-- First $z$-derivative of `etEulerLagrangeIntegrand` for $z > 0$ and $p(y) > 0$:
$\partial_z H(y, z) = 1 + \log(z / p(y)) - \langle \boldsymbol{\tau}, \mathbf{s}(y) \rangle$. -/
theorem hasDerivAt_etEulerLagrangeIntegrand {p : Ω → ℝ} (score : Ω → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) {y : Ω} {z : ℝ} (hp : 0 < p y) (hz : 0 < z) :
    HasDerivAt (etEulerLagrangeIntegrand p score τ y)
      (1 + Real.log (z / p y) - ⟪τ, score y⟫_ℝ) z := by
  have heq : etEulerLagrangeIntegrand p score τ y =
      fun w ↦ w * Real.log (w / p y) - w * ⟪τ, score y⟫_ℝ := rfl
  rw [heq]
  have h1 := hasDerivAt_mul_log_div hp.ne' hz.ne'
  have h2 := (hasDerivAt_id z).mul_const ⟪τ, score y⟫_ℝ
  convert h1.sub h2 using 1
  · ext w; simp
  · ring

omit [MeasurableSpace Ω] in
/-- Second $z$-derivative of `etEulerLagrangeIntegrand` for $z > 0$:
$\partial_z^2 H(y, z) = 1 / z > 0$ (`ET.tex` §2.4, line 258). -/
theorem hasDerivAt_etEulerLagrangeIntegrand_deriv {p : Ω → ℝ}
    (score : Ω → EuclideanSpace ℝ ι) (τ : EuclideanSpace ℝ ι) {y : Ω} {z : ℝ}
    (hp : 0 < p y) (hz : 0 < z) :
    HasDerivAt (fun w : ℝ ↦ 1 + Real.log (w / p y) - ⟪τ, score y⟫_ℝ) z⁻¹ z := by
  have hdiv : HasDerivAt (fun w : ℝ ↦ w / p y) (p y)⁻¹ z := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const (p y)⁻¹
  have hlog : HasDerivAt (fun w : ℝ ↦ Real.log (w / p y)) ((p y)⁻¹ / (z / p y)) z :=
    hdiv.log (div_pos hz hp).ne'
  convert ((hasDerivAt_const z (1 : ℝ)).add hlog).sub
    (hasDerivAt_const z ⟪τ, score y⟫_ℝ) using 1
  field_simp [hz.ne', hp.ne']; ring

/-- Euler–Lagrange functional derivative applied to `etEulerLagrangeIntegrand`
(`ET.tex` §2.4, lines 257–260). -/
theorem hasDerivAt_etEulerLagrange_functional {μ : Measure Ω} [IsFiniteMeasure μ]
    {p f η : Ω → ℝ} {score : Ω → EuclideanSpace ℝ ι} (τ : EuclideanSpace ℝ ι)
    {c M : ℝ} (hc : 0 < c)
    (hp_meas : AEStronglyMeasurable p μ) (hf_meas : AEStronglyMeasurable f μ)
    (hη_meas : AEStronglyMeasurable η μ)
    (hp_pos : ∀ᵐ y ∂μ, 0 < p y) (hf_lower : ∀ᵐ y ∂μ, c ≤ f y)
    (hη_bound : ∀ᵐ y ∂μ, |η y| ≤ M)
    (hfp_int : Integrable (fun y ↦ f y * Real.log (f y / p y)) μ)
    (hlogp_int : Integrable (fun y ↦ Real.log (p y)) μ)
    (hf_score_int : Integrable (fun y ↦ f y • score y) μ)
    (hs_int : Integrable score μ) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ y, etEulerLagrangeIntegrand p score τ y (f y + ε * η y) ∂μ)
      (∫ y, (1 + Real.log (f y / p y) - ⟪τ, score y⟫_ℝ) * η y ∂μ) 0 := by
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let δ : ℝ := c / (2 * M')
  have hδ_pos : 0 < δ := div_pos hc (by positivity)
  let bound : Ω → ℝ := fun y ↦
    M' * (|Real.log (c / 2)| + Real.log 2 + 1 +
      c⁻¹ * |f y * Real.log (f y / p y)| + 2 * |Real.log (p y)| + |⟪τ, score y⟫_ℝ|)
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun y ↦ etEulerLagrangeIntegrand p score τ y (f y + ε * η y)) μ := by
    refine Eventually.of_forall fun ε ↦ ?_
    have hlin : AEStronglyMeasurable (fun y ↦ f y + ε * η y) μ :=
      hf_meas.add (hη_meas.const_mul ε)
    have hdiv : AEStronglyMeasurable (fun y ↦ (f y + ε * η y) / p y) μ :=
      (hlin.aemeasurable.div hp_meas.aemeasurable).aestronglyMeasurable
    have hlog := (Real.measurable_log.comp_aemeasurable hdiv.aemeasurable).aestronglyMeasurable
    have hsc :=
      ((innerSL ℝ τ).continuous.measurable.comp_aemeasurable
        hs_int.1.aemeasurable).aestronglyMeasurable
    exact (hlin.mul hlog).sub (hlin.mul hsc)
  have hF_int : Integrable (fun y ↦ etEulerLagrangeIntegrand p score τ y (f y)) μ := by
    have hfs_real : Integrable (fun y ↦ f y * ⟪τ, score y⟫_ℝ) μ := by
      have hcomm : (fun y ↦ f y * ⟪τ, score y⟫_ℝ) = fun y ↦ ⟪τ, f y • score y⟫_ℝ := by
        ext y; rw [real_inner_smul_right]
      rw [hcomm]
      exact (innerSL ℝ τ).integrable_comp hf_score_int
    exact hfp_int.sub hfs_real
  have hF'_meas : AEStronglyMeasurable
      (fun y ↦ (1 + Real.log (f y / p y) - ⟪τ, score y⟫_ℝ) * η y) μ := by
    have hdiv : AEStronglyMeasurable (fun y ↦ f y / p y) μ :=
      (hf_meas.aemeasurable.div hp_meas.aemeasurable).aestronglyMeasurable
    exact (((aestronglyMeasurable_const (b := (1 : ℝ))).add
      (Real.measurable_log.comp_aemeasurable hdiv.aemeasurable).aestronglyMeasurable).sub
      ((innerSL ℝ τ).continuous.measurable.comp_aemeasurable
        hs_int.1.aemeasurable).aestronglyMeasurable).mul hη_meas
  have hbound_int : Integrable bound μ :=
    ((((integrable_const (|Real.log (c / 2)| + Real.log 2 + 1)).add
      (hfp_int.abs.const_mul c⁻¹)).add (hlogp_int.abs.const_mul 2)).add
      ((innerSL ℝ τ).integrable_comp hs_int).abs).const_mul M'
  refine hasDerivAt_integral_comp_add_smul
    (H' := fun y z ↦ 1 + Real.log (z / p y) - ⟪τ, score y⟫_ℝ)
    hδ_pos hF_meas hF_int hF'_meas hbound_int ?_
  filter_upwards [hp_pos, hf_lower, hη_bound] with y hpy hfy hηy ε hε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
  have hηM' : |η y| ≤ M' := hηy.trans (le_max_left M 1)
  have hεη : |ε * η y| ≤ c / 2 := by
    rw [abs_mul]
    calc |ε| * |η y| ≤ δ * M' := mul_le_mul hε.le hηM' (abs_nonneg _) hδ_pos.le
      _ = c / 2 := by dsimp only [δ]; field_simp [hM'_pos.ne']
  have hpos : 0 < f y + ε * η y := lt_of_lt_of_le (half_pos hc) (by linarith [(abs_le.1 hεη).1])
  have hlog_bnd := abs_log_div_perturbation_le hc hfy hpy hεη
  refine ⟨hasDerivAt_etEulerLagrangeIntegrand score τ hpy hpos, ?_⟩
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  refine mul_le_mul hηM' ?_ (abs_nonneg _) hM'_pos.le
  calc |1 + Real.log ((f y + ε * η y) / p y) - ⟪τ, score y⟫_ℝ|
      ≤ |1 + Real.log ((f y + ε * η y) / p y)| + |⟪τ, score y⟫_ℝ| := abs_sub _ _
    _ ≤ |1| + |Real.log ((f y + ε * η y) / p y)| + |⟪τ, score y⟫_ℝ| :=
        add_le_add_left (abs_add_le _ _) _
    _ ≤ _ := by rw [abs_one]; linarith

omit [MeasurableSpace Ω] in
/-- Pointwise stationarity of `etEulerLagrangeIntegrand` (`ET.tex` §2.4, lines 257–260):
$\partial_z H(y, f(y)) = 0$ if and only if
$f(y) = p(y) \exp(\langle \boldsymbol{\tau}, \mathbf{s}(y) \rangle - 1)$. -/
theorem etEulerLagrange_stationary_iff {p f : Ω → ℝ} (score : Ω → EuclideanSpace ℝ ι)
    (τ : EuclideanSpace ℝ ι) {y : Ω} (hp : 0 < p y) (hf : 0 < f y) :
    1 + Real.log (f y / p y) - ⟪τ, score y⟫_ℝ = 0 ↔
      f y = p y * Real.exp (⟪τ, score y⟫_ℝ - 1) := by
  constructor
  · intro h
    have hlog : Real.log (f y / p y) = ⟪τ, score y⟫_ℝ - 1 := by linarith
    have hdiv : f y / p y = Real.exp (⟪τ, score y⟫_ℝ - 1) := by
      rw [← hlog, Real.exp_log (div_pos hf hp)]
    exact ((div_eq_iff hp.ne').1 hdiv).trans (mul_comm _ _)
  · intro h
    have hdiv : f y / p y = Real.exp (⟪τ, score y⟫_ℝ - 1) :=
      (div_eq_iff hp.ne').2 (h.trans (mul_comm _ _))
    rw [hdiv, Real.log_exp]
    ring

end EulerLagrange

end Papers.arxiv_2207_10013


