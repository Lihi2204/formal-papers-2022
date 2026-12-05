module

public import PaperLib.Analysis.EllipticPDE.OneDimHomogenization
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2212_13531.MultilayerDefs
public import Papers.arxiv_2212_13531.NtkMatrixAndGradientFlow
public import Papers.arxiv_2212_13531.NtkSpectralBounds
public import Papers.arxiv_2212_13531.OneLayerArchitecture
public import Papers.arxiv_2212_13531.OneLayerBlowup1D
public import Papers.arxiv_2212_13531.PinnLossesAndOperator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gangal, Luis Kim, Sean P. Carney,
   "Physics informed neural networks for elliptic equations with oscillatory differential
   operators", arXiv:2212.13531, https://arxiv.org/abs/2212.13531. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Oscillatory Darcy Coefficients and Two-Scale Analytical Benchmarks

This module formalizes the Section 4.1 oscillatory conductivity `darcyCoeff1` and its 1-layer and
multilayer spectral blow-up dichotomies, together with the Section 4.2 / Appendix C supervised
regression loss (`regressionLoss`), two-scale manufactured exact solution (`twoScaleExact`),
multiscale Poisson problem (`twoScalePoissonForcing`), and oscillatory Darcy forcing
(`twoScaleDarcyForcing`, `ellipticOp1D_twoScaleExact_eq`) from Arnav Gangal, Luis Kim, and
Sean P. Carney, *Physics informed neural networks for elliptic equations with oscillatory
differential operators*, `arXiv:2212.13531v2` (2023). All results are proved under standard Lean
axioms.

## Main declarations

- **Section 4.1 oscillatory Darcy conductivity & spectral dichotomies**:
  `Papers.arxiv_2212_13531.darcyCoeff1`, `darcyCoeff1_bounds`, `contDiff_darcyCoeff1`,
  `periodic_darcyCoeff1`, `darcyCoeff1_nonconst`, `deriv_darcyCoeff1`,
  `darcyCoeff1_oneLayer_spectral_blowup`, `darcyCoeff1_ml_spectral_blowup`.
- **Supervised regression & two-scale Poisson benchmark**:
  `regressionLoss`, `regressionLoss_nonneg`, `regressionLoss_eq_zero_iff`, `twoScaleExact`,
  `twoScaleExact_neg_pi`, `twoScaleExact_pi`, `contDiff_twoScaleExact`, `deriv_twoScaleExact`,
  `deriv_deriv_twoScaleExact`, `twoScalePoissonForcing`, `twoScalePoisson_eq`,
  `twoScalePoissonLoss_eq_genPinnLoss`, `twoScalePoissonLoss_eq_zero_at_exact`.
- **Two-scale oscillatory Darcy benchmark (Section 4.2 & Appendix C)**:
  `darcyCoeff2`, `darcyCoeff2_bounds`, `contDiff_darcyCoeff2`, `periodic_darcyCoeff2`,
  `darcyCoeff2_comp_two_pi`, `deriv_darcyCoeff2`, `twoScaleDarcyG`, `twoScaleDarcyH`,
  `twoScaleDarcyForcing`, `twoScaleDarcyH_eq`, `twoScaleDarcyH_pos`, `twoScaleDarcyH_ne_zero`,
  `ellipticOp1D_twoScaleExact_eq`, `twoScaleDarcyLoss_eq_darcyLoss`,
  `twoScaleDarcyLoss_eq_zero_at_exact`.

## Source correspondence

- `numerical_results.tex:57–58`: `darcyCoeff1`, `darcyCoeff1_oneLayer_spectral_blowup`,
  `darcyCoeff1_ml_spectral_blowup`.
- `numerical_results.tex:117–135, 157–162, 200–227` & `forcing_functions.tex:1–16`:
  `regressionLoss`, `twoScaleExact`, `twoScalePoissonForcing`, `twoScalePoisson_eq`,
  `darcyCoeff2`, `twoScaleDarcyG`, `twoScaleDarcyH`, `twoScaleDarcyForcing`,
  `ellipticOp1D_twoScaleExact_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13531

open Filter Topology

/-! ### Oscillatory Darcy Coefficients, Regression Loss, and Two-Scale Benchmarks -/

section ConcreteProblems

/-- Oscillatory `1`-periodic Darcy conductivity `a(y) = (2.1 + 2 sin(2π y))⁻¹`. -/
noncomputable def darcyCoeff1 (y : ℝ) : ℝ :=
  (2.1 + 2 * Real.sin (2 * Real.pi * y))⁻¹

lemma darcyCoeff1_def (y : ℝ) :
    darcyCoeff1 y = (2.1 + 2 * Real.sin (2 * Real.pi * y))⁻¹ := rfl

private lemma denom_osc_pos (z : ℝ) : 0.1 ≤ 2.1 + 2 * Real.sin z ∧ 2.1 + 2 * Real.sin z ≤ 4.1 := by
  have h1 := Real.neg_one_le_sin z
  have h2 := Real.sin_le_one z
  constructor <;> linarith

/-- Uniform positivity and two-sided bounds `10 / 41 ≤ darcyCoeff1 y ≤ 10`. -/
theorem darcyCoeff1_bounds (y : ℝ) :
    (10 : ℝ) / 41 ≤ darcyCoeff1 y ∧ darcyCoeff1 y ≤ 10 := by
  rw [darcyCoeff1_def]
  obtain ⟨hlo, hhi⟩ := denom_osc_pos (2 * Real.pi * y)
  have h10 : (0.1 : ℝ)⁻¹ = 10 := by norm_num
  have h41 : (4.1 : ℝ)⁻¹ = 10 / 41 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [← h41]; exact (inv_anti₀ (by positivity) hhi)
  · rw [← h10]; exact (inv_anti₀ (by norm_num) hlo)

/-- `darcyCoeff1` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_darcyCoeff1 : ContDiff ℝ ⊤ darcyCoeff1 := by
  rw [show darcyCoeff1 = fun y ↦ (2.1 + 2 * Real.sin (2 * Real.pi * y))⁻¹ from rfl]
  refine ContDiff.inv (contDiff_const.add (contDiff_const.mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))) fun y ↦ ?_
  linarith [(denom_osc_pos (2 * Real.pi * y)).1]

/-- `darcyCoeff1` is `1`-periodic. -/
theorem periodic_darcyCoeff1 : Function.Periodic darcyCoeff1 1 := fun y ↦ by
  simp only [darcyCoeff1_def]
  rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- `darcyCoeff1` is non-constant (`darcyCoeff1 0 ≠ darcyCoeff1 (1 / 4)`). -/
theorem darcyCoeff1_nonconst : ∃ y₁ y₂ : ℝ, darcyCoeff1 y₁ ≠ darcyCoeff1 y₂ := by
  refine ⟨0, 1 / 4, ?_⟩
  simp only [darcyCoeff1_def, mul_zero, Real.sin_zero,
    show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  norm_num

/-- Closed-form derivative of `darcyCoeff1`. -/
theorem deriv_darcyCoeff1 (y : ℝ) :
    deriv darcyCoeff1 y =
      -4 * Real.pi * Real.cos (2 * Real.pi * y) /
        (2.1 + 2 * Real.sin (2 * Real.pi * y)) ^ 2 := by
  have hsin : HasDerivAt (fun z ↦ 2.1 + 2 * Real.sin (2 * Real.pi * z))
      (4 * Real.pi * Real.cos (2 * Real.pi * y)) y := by
    have hcomp := (Real.hasDerivAt_sin (2 * Real.pi * y)).comp y
      (by simpa using (hasDerivAt_id y).const_mul (2 * Real.pi))
    exact ((hcomp.const_mul 2).const_add 2.1).congr_deriv (by ring)
  have hne : 2.1 + 2 * Real.sin (2 * Real.pi * y) ≠ 0 := by
    linarith [(denom_osc_pos (2 * Real.pi * y)).1]
  exact ((hsin.inv hne).congr_deriv (by ring)).deriv

/-- Concrete 1-hidden-layer spectral dichotomy on `darcyCoeff1`: for any bounded parameter
family on `[0, T]` with `W^{(0)}_l ≫ ε` and a nonzero collocation point, the `K^ε_uu` eigenvalues
blow up along a sequence `ε_k ↓ 0`, whereas the `K^ε_bb` eigenvalues stay uniformly bounded for
all `ε ∈ (0, ε₀)`. -/
theorem darcyCoeff1_oneLayer_spectral_blowup {d : ℕ} {ι_c ι_b : Type*}
    [Fintype ι_c] [DecidableEq ι_c] [Fintype ι_b] [DecidableEq ι_b]
    (N_b lam : ℝ) (pts_b : ι_b → ℝ) {N_c : ℝ} {sigma : ℝ → ℝ} (pts_c : ι_c → ℝ)
    {th : ℝ → ℝ → OneLayerParam d → ℝ} {eps0 T C t : ℝ}
    (hNc : 0 < N_c) (hσ : ContDiff ℝ 2 sigma) (hσ_pos : ∀ z : ℝ, 0 < deriv sigma z)
    (heps0 : 0 < eps0) (ht : t ∈ Set.Icc 0 T)
    (hbound : ∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T, ∀ p : OneLayerParam d, |th eps τ p| ≤ C)
    {l : Fin d} (hl : IsAsympLargerThanEps (fun eps ↦ oneLayerW0 (th eps t) l))
    {α : ι_c} (hα : pts_c α ≠ 0) :
    (∃ epsSeq : ℕ → ℝ, StrictAnti epsSeq ∧ Tendsto epsSeq atTop (𝓝[>] 0) ∧
      Tendsto (fun k ↦ ∑ i : ι_c,
        (ntkUU_isHermitian N_c
          (fun w m ↦ ellipticOp1D darcyCoeff1 (epsSeq k) (oneLayerRealize sigma w) (pts_c m))
          (th (epsSeq k) t)).eigenvalues i ^ 2) atTop atTop ∧
      Tendsto (fun k ↦
        (ntkUU_isHermitian N_c
          (fun w m ↦ ellipticOp1D darcyCoeff1 (epsSeq k) (oneLayerRealize sigma w) (pts_c m))
          (th (epsSeq k) t)).eigenvalues₀ ⟨0, @Fintype.card_pos _ _ ⟨α⟩⟩) atTop atTop) ∧
    (∃ M_bb : ℝ, 0 ≤ M_bb ∧ ∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T,
      ∀ j : ι_b, |(ntkBB_isHermitian N_b lam
        (fun v m ↦ oneLayerRealize sigma v (pts_b m)) (th eps τ)).eigenvalues j| ≤ M_bb) := by
  refine ⟨oneLayer_ntkUU_eigenvalues_sq_blowup hNc hσ hσ_pos
    (contDiff_darcyCoeff1.of_le le_top) periodic_darcyCoeff1 darcyCoeff1_nonconst
    heps0 ht hbound hl hα, ?_⟩
  obtain ⟨M_bb, hM, hbb⟩ := oneLayer_ntkBB_eigenvalues_bounded N_b lam pts_b
    (hσ.of_le (by norm_num)) hbound
  exact ⟨M_bb, hM, fun eps heps τ hτ j ↦ (hbb eps heps τ hτ).2 j⟩

/-- Concrete multilayer spectral dichotomy on `darcyCoeff1` under consistent per-layer weight signs
and `|W^{(l+1)}_{ij}| ≫ ε^{1/Λ}`: `K^ε_uu` eigenvalues blow up along a sequence `ε_k ↓ 0` while
`K^ε_bb` eigenvalues stay uniformly bounded for `ε ∈ (0, ε₀)`. -/
theorem darcyCoeff1_ml_spectral_blowup {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} {ι_c ι_b : Type*}
    [Fintype ι_c] [DecidableEq ι_c] [Fintype ι_b] [DecidableEq ι_b]
    (hΛ : 1 ≤ Λ) (hd_pos : ∀ l : Fin (Λ + 1), 0 < d l) (hd0 : d 0 = 1)
    {N_c : ℝ} (hNc : 0 < N_c) (N_b lam : ℝ) (pts_b : ι_b → ℝ)
    {sigma : ℝ → ℝ} (hsigma : ContDiff ℝ 2 sigma) (hsigma_pos : ∀ z : ℝ, 0 < deriv sigma z)
    {eps0 T C : ℝ} (heps0 : 0 < eps0) {th : ℝ → ℝ → MultiLayerParam Λ d → ℝ}
    (hbd : ∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T,
      ∀ p : MultiLayerParam Λ d, |th eps τ p| ≤ C)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (pts_c : ι_c → ℝ) (α : ι_c) (hpts : pts_c α ≠ 0)
    (hsign : ∀ᶠ eps in 𝓝[>] 0, ∀ l : Fin Λ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ (i : Fin (d l.succ)) (j : Fin (d l.castSucc)), 0 < s * mlWeight (th eps t) l i j)
    (hdom : ∀ (l : Fin Λ) (i : Fin (d l.succ)) (j : Fin (d l.castSucc)),
      Tendsto (fun eps ↦ |mlWeight (th eps t) l i j| / eps ^ (1 / (Λ : ℝ))) (𝓝[>] 0) atTop) :
    (∃ epsSeq : ℕ → ℝ, StrictAnti epsSeq ∧ Tendsto epsSeq atTop (𝓝[>] 0) ∧
      Tendsto (fun k ↦ ∑ i : ι_c,
        (ntkUU_isHermitian N_c
          (fun w m ↦ ellipticOp1D darcyCoeff1 (epsSeq k) (mlRealize sigma hd0 w) (pts_c m))
          (th (epsSeq k) t)).eigenvalues i ^ 2) atTop atTop ∧
      Tendsto (fun k ↦
        (ntkUU_isHermitian N_c
          (fun w m ↦ ellipticOp1D darcyCoeff1 (epsSeq k) (mlRealize sigma hd0 w) (pts_c m))
          (th (epsSeq k) t)).eigenvalues₀ ⟨0, @Fintype.card_pos _ _ ⟨α⟩⟩) atTop atTop) ∧
    (∃ M_bb : ℝ, 0 ≤ M_bb ∧ ∀ eps ∈ Set.Ioo 0 eps0, ∀ τ ∈ Set.Icc 0 T,
      ∀ j : ι_b, |(ntkBB_isHermitian N_b lam
        (fun v m ↦ mlRealize sigma hd0 v (pts_b m)) (th eps τ)).eigenvalues j| ≤ M_bb) := by
  refine ⟨ml_ntkUU_eigenvalues_sq_blowup hΛ hd_pos hd0 hNc hsigma hsigma_pos
    (contDiff_darcyCoeff1.of_le le_top) periodic_darcyCoeff1 darcyCoeff1_nonconst
    heps0 hbd ht pts_c α hpts hsign hdom, ?_⟩
  obtain ⟨M_bb, hM, hbb⟩ := ml_ntkBB_eigenvalues_bounded hd0 N_b lam pts_b
    (hsigma.of_le (by norm_num)) hbd
  exact ⟨M_bb, hM, fun eps heps τ hτ j ↦ (hbb eps heps τ hτ).2 j⟩

/-- Supervised least-squares regression loss `(1 / N) ∑_i (u_R(x_i; θ) - u^ε(x_i))^2`. -/
noncomputable def regressionLoss {X Θ ι : Type*} [Fintype ι]
    (u : Θ → X → ℝ) (target : X → ℝ) (pts : ι → X) (th : Θ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (u th (pts i) - target (pts i)) ^ 2

lemma regressionLoss_def {X Θ ι : Type*} [Fintype ι]
    (u : Θ → X → ℝ) (target : X → ℝ) (pts : ι → X) (th : Θ) :
    regressionLoss u target pts th =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (u th (pts i) - target (pts i)) ^ 2 := rfl

/-- `regressionLoss` is nonnegative. -/
theorem regressionLoss_nonneg {X Θ ι : Type*} [Fintype ι]
    (u : Θ → X → ℝ) (target : X → ℝ) (pts : ι → X) (th : Θ) :
    0 ≤ regressionLoss u target pts th := by
  rw [regressionLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For a nonempty point set, `regressionLoss` vanishes iff `u th` interpolates `target` at all
sample points. -/
theorem regressionLoss_eq_zero_iff {X Θ ι : Type*} [Fintype ι] [Nonempty ι]
    (u : Θ → X → ℝ) (target : X → ℝ) (pts : ι → X) (th : Θ) :
    regressionLoss u target pts th = 0 ↔ ∀ i : ι, u th (pts i) = target (pts i) := by
  rw [regressionLoss_def, mul_eq_zero]
  have hpos : (Fintype.card ι : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp only [hpos, false_or, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _),
    Finset.mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero]

/-- Two-scale manufactured exact solution
`u^ε(x) = sin(2x) + ε sin(x / ε) - (ε / π) sin(π / ε) x` vanishing at `±π`. -/
noncomputable def twoScaleExact (eps x : ℝ) : ℝ :=
  Real.sin (2 * x) + eps * Real.sin (x / eps) - (eps / Real.pi) * Real.sin (Real.pi / eps) * x

lemma twoScaleExact_def (eps x : ℝ) :
    twoScaleExact eps x =
      Real.sin (2 * x) + eps * Real.sin (x / eps) -
        (eps / Real.pi) * Real.sin (Real.pi / eps) * x := rfl

/-- Homogeneous left Dirichlet condition `u^ε(-π) = 0`. -/
theorem twoScaleExact_neg_pi (eps : ℝ) : twoScaleExact eps (-Real.pi) = 0 := by
  rw [twoScaleExact_def, show 2 * (-Real.pi) = -(2 * Real.pi) by ring, Real.sin_neg,
    Real.sin_two_pi, neg_zero, zero_add, neg_div, Real.sin_neg]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

/-- Homogeneous right Dirichlet condition `u^ε(π) = 0`. -/
theorem twoScaleExact_pi (eps : ℝ) : twoScaleExact eps Real.pi = 0 := by
  rw [twoScaleExact_def, Real.sin_two_pi, zero_add]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

/-- `twoScaleExact eps` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_twoScaleExact (eps : ℝ) : ContDiff ℝ ⊤ (twoScaleExact eps) := by
  rw [show twoScaleExact eps = fun x ↦ Real.sin (2 * x) + eps * Real.sin (x / eps) -
      (eps / Real.pi) * Real.sin (Real.pi / eps) * x from funext (twoScaleExact_def eps)]
  exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const eps)))).sub
    (contDiff_const.mul contDiff_id)

/-- First derivative of `twoScaleExact eps` for `eps ≠ 0`. -/
theorem deriv_twoScaleExact {eps : ℝ} (heps : eps ≠ 0) (x : ℝ) :
    deriv (twoScaleExact eps) x =
      2 * Real.cos (2 * x) + Real.cos (x / eps) - (eps / Real.pi) * Real.sin (Real.pi / eps) := by
  rw [show twoScaleExact eps = fun y ↦ Real.sin (2 * y) + eps * Real.sin (y / eps) -
      (eps / Real.pi) * Real.sin (Real.pi / eps) * y from funext (twoScaleExact_def eps)]
  have h1 : HasDerivAt (fun y ↦ Real.sin (2 * y)) (2 * Real.cos (2 * x)) x :=
    ((Real.hasDerivAt_sin (2 * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y ↦ eps * Real.sin (y / eps)) (Real.cos (x / eps)) x := by
    have hs := (Real.hasDerivAt_sin (x / eps)).comp x ((hasDerivAt_id x).div_const eps)
    refine (hs.const_mul eps).congr_deriv ?_
    field_simp [heps]
  have h3 : HasDerivAt (fun y ↦ (eps / Real.pi) * Real.sin (Real.pi / eps) * y)
      ((eps / Real.pi) * Real.sin (Real.pi / eps)) x := by
    simpa using (hasDerivAt_id x).const_mul ((eps / Real.pi) * Real.sin (Real.pi / eps))
  exact ((h1.add h2).sub h3).deriv

/-- Second derivative of `twoScaleExact eps` for `eps ≠ 0`. -/
theorem deriv_deriv_twoScaleExact {eps : ℝ} (heps : eps ≠ 0) (x : ℝ) :
    deriv (deriv (twoScaleExact eps)) x =
      -4 * Real.sin (2 * x) - (1 / eps) * Real.sin (x / eps) := by
  rw [show deriv (twoScaleExact eps) = fun y ↦
      2 * Real.cos (2 * y) + Real.cos (y / eps) - (eps / Real.pi) * Real.sin (Real.pi / eps) from
    funext (deriv_twoScaleExact heps)]
  have h1 : HasDerivAt (fun y ↦ 2 * Real.cos (2 * y)) (-4 * Real.sin (2 * x)) x :=
    (((Real.hasDerivAt_cos (2 * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ))).const_mul 2).congr_deriv (by ring)
  have hc := (Real.hasDerivAt_cos (x / eps)).comp x ((hasDerivAt_id x).div_const eps)
  have h2 : HasDerivAt (fun y ↦ Real.cos (y / eps)) (-(1 / eps) * Real.sin (x / eps)) x :=
    hc.congr_deriv (by ring)
  exact (((h1.add h2).sub_const _).congr_deriv (by ring)).deriv

/-- Multiscale Poisson forcing `4 sin(2x) + ε⁻¹ sin(x / ε)` associated with `twoScaleExact`. -/
noncomputable def twoScalePoissonForcing (eps x : ℝ) : ℝ :=
  4 * Real.sin (2 * x) + (1 / eps) * Real.sin (x / eps)

lemma twoScalePoissonForcing_def (eps x : ℝ) :
    twoScalePoissonForcing eps x = 4 * Real.sin (2 * x) + (1 / eps) * Real.sin (x / eps) := rfl

/-- `twoScaleExact eps` solves `-u''(x) = 4 sin(2x) + ε⁻¹ sin(x / ε)` for `eps ≠ 0`. -/
theorem twoScalePoisson_eq {eps : ℝ} (heps : eps ≠ 0) (x : ℝ) :
    -deriv (deriv (twoScaleExact eps)) x = twoScalePoissonForcing eps x := by
  rw [deriv_deriv_twoScaleExact heps x, twoScalePoissonForcing_def]; ring

/-- Specialization of `genPinnLoss` to the two-scale Poisson loss with `N_b = 2` and `λ = 2` at
`±π`. -/
theorem twoScalePoissonLoss_eq_genPinnLoss {Θ ι_c : Type*} [Fintype ι_c]
    (u : Θ → ℝ → ℝ) (pts_c : ι_c → ℝ) (eps : ℝ) (th : Θ) :
    genPinnLoss (fun φ x ↦ -deriv (deriv φ) x) u (twoScalePoissonForcing eps) 0
        pts_c ![-Real.pi, Real.pi] 2 th =
      (1 / (Fintype.card ι_c : ℝ)) *
          ∑ i : ι_c, (1 / 2 : ℝ) *
            (deriv (deriv (u th)) (pts_c i) + twoScalePoissonForcing eps (pts_c i)) ^ 2 +
        (1 / 2 : ℝ) * (u th (-Real.pi) ^ 2 + u th Real.pi ^ 2) := by
  rw [genPinnLoss_def]
  simp only [Real.norm_eq_abs, sq_abs, Pi.zero_apply, sub_zero, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin]
  have hsq : ∀ i : ι_c,
      (-deriv (deriv (u th)) (pts_c i) - twoScalePoissonForcing eps (pts_c i)) ^ 2 =
      (deriv (deriv (u th)) (pts_c i) + twoScalePoissonForcing eps (pts_c i)) ^ 2 := fun i ↦ by
    ring
  simp_rw [hsq]; ring

/-- The two-scale Poisson PINN loss (`N_b = 2`, `λ = 2`) vanishes at `twoScaleExact eps`
(`eps ≠ 0`). -/
theorem twoScalePoissonLoss_eq_zero_at_exact {Θ ι_c : Type*} [Fintype ι_c]
    (u : Θ → ℝ → ℝ) (pts_c : ι_c → ℝ) {eps : ℝ} (heps : eps ≠ 0) (th : Θ)
    (hu : u th = twoScaleExact eps) :
    genPinnLoss (fun φ x ↦ -deriv (deriv φ) x) u (twoScalePoissonForcing eps) 0
      pts_c ![-Real.pi, Real.pi] 2 th = 0 := by
  rw [twoScalePoissonLoss_eq_genPinnLoss, hu, twoScaleExact_neg_pi, twoScaleExact_pi]
  have h0 : ∀ i : ι_c, deriv (deriv (twoScaleExact eps)) (pts_c i) +
      twoScalePoissonForcing eps (pts_c i) = 0 := fun i ↦ by
    have h := twoScalePoisson_eq heps (pts_c i)
    linarith
  simp [h0]

/-- Two-scale `2π`-periodic Darcy conductivity `a(y) = (2.1 + 2 sin y)⁻¹`. -/
noncomputable def darcyCoeff2 (y : ℝ) : ℝ := (2.1 + 2 * Real.sin y)⁻¹

lemma darcyCoeff2_def (y : ℝ) : darcyCoeff2 y = (2.1 + 2 * Real.sin y)⁻¹ := rfl

/-- Uniform positivity and two-sided bounds `10 / 41 ≤ darcyCoeff2 y ≤ 10`. -/
theorem darcyCoeff2_bounds (y : ℝ) :
    (10 : ℝ) / 41 ≤ darcyCoeff2 y ∧ darcyCoeff2 y ≤ 10 := by
  rw [darcyCoeff2_def]
  obtain ⟨hlo, hhi⟩ := denom_osc_pos y
  have h10 : (0.1 : ℝ)⁻¹ = 10 := by norm_num
  have h41 : (4.1 : ℝ)⁻¹ = 10 / 41 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [← h41]; exact inv_anti₀ (by positivity) hhi
  · rw [← h10]; exact inv_anti₀ (by norm_num) hlo

/-- `darcyCoeff2` is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_darcyCoeff2 : ContDiff ℝ ⊤ darcyCoeff2 := by
  rw [show darcyCoeff2 = fun y ↦ (2.1 + 2 * Real.sin y)⁻¹ from rfl]
  refine ContDiff.inv (contDiff_const.add (contDiff_const.mul Real.contDiff_sin)) fun y ↦ ?_
  linarith [(denom_osc_pos y).1]

/-- `darcyCoeff2` is `2π`-periodic. -/
theorem periodic_darcyCoeff2 : Function.Periodic darcyCoeff2 (2 * Real.pi) := fun y ↦ by
  simp only [darcyCoeff2_def, Real.sin_add_two_pi]

/-- Rescaling `darcyCoeff2` by `2π` recovers the `1`-periodic coefficient `darcyCoeff1`. -/
theorem darcyCoeff2_comp_two_pi (y : ℝ) : darcyCoeff2 (2 * Real.pi * y) = darcyCoeff1 y := rfl

/-- Closed-form derivative of `darcyCoeff2`. -/
theorem deriv_darcyCoeff2 (y : ℝ) :
    deriv darcyCoeff2 y = -2 * Real.cos y / (2.1 + 2 * Real.sin y) ^ 2 := by
  have hsin : HasDerivAt (fun z ↦ 2.1 + 2 * Real.sin z) (2 * Real.cos y) y :=
    ((Real.hasDerivAt_sin y).const_mul 2).const_add 2.1
  have hne : 2.1 + 2 * Real.sin y ≠ 0 := by linarith [(denom_osc_pos y).1]
  exact ((hsin.inv hne).congr_deriv (by ring)).deriv

/-- Numerator `g^ε(x)` of the exact oscillatory Darcy forcing `twoScaleDarcyForcing`. -/
noncomputable def twoScaleDarcyG (eps x : ℝ) : ℝ :=
  10 * (20 * Real.pi + 168 * Real.pi * eps * Real.cos x * Real.sin x -
    20 * (2 * Real.pi - 4 * Real.pi * Real.cos x ^ 2 + eps * Real.sin (Real.pi / eps)) *
      Real.cos (x / eps) +
    (21 * Real.pi + 160 * Real.pi * eps * Real.cos x * Real.sin x) * Real.sin (x / eps))

/-- Denominator `h^ε(x)` of the exact oscillatory Darcy forcing `twoScaleDarcyForcing`. -/
noncomputable def twoScaleDarcyH (eps x : ℝ) : ℝ :=
  400 * Real.pi * eps * Real.sin (x / eps) ^ 2 +
    840 * Real.pi * eps * Real.sin (x / eps) + 441 * Real.pi * eps

/-- Exact oscillatory Darcy forcing `f^ε(x) = g^ε(x) / h^ε(x)` for `twoScaleExact` and
`darcyCoeff2`. -/
noncomputable def twoScaleDarcyForcing (eps x : ℝ) : ℝ :=
  twoScaleDarcyG eps x / twoScaleDarcyH eps x

lemma twoScaleDarcyG_def (eps x : ℝ) :
    twoScaleDarcyG eps x =
      10 * (20 * Real.pi + 168 * Real.pi * eps * Real.cos x * Real.sin x -
        20 * (2 * Real.pi - 4 * Real.pi * Real.cos x ^ 2 + eps * Real.sin (Real.pi / eps)) *
          Real.cos (x / eps) +
        (21 * Real.pi + 160 * Real.pi * eps * Real.cos x * Real.sin x) * Real.sin (x / eps)) := rfl

lemma twoScaleDarcyH_def (eps x : ℝ) :
    twoScaleDarcyH eps x =
      400 * Real.pi * eps * Real.sin (x / eps) ^ 2 +
        840 * Real.pi * eps * Real.sin (x / eps) + 441 * Real.pi * eps := rfl

lemma twoScaleDarcyForcing_def (eps x : ℝ) :
    twoScaleDarcyForcing eps x = twoScaleDarcyG eps x / twoScaleDarcyH eps x := rfl

/-- Factorization `h^ε(x) = π ε (20 sin(x / ε) + 21)^2`. -/
theorem twoScaleDarcyH_eq (eps x : ℝ) :
    twoScaleDarcyH eps x = Real.pi * eps * (20 * Real.sin (x / eps) + 21) ^ 2 := by
  rw [twoScaleDarcyH_def]; ring

/-- `twoScaleDarcyH eps x > 0` for every `eps > 0`. -/
theorem twoScaleDarcyH_pos {eps : ℝ} (heps : 0 < eps) (x : ℝ) :
    0 < twoScaleDarcyH eps x := by
  rw [twoScaleDarcyH_eq]
  have hge : (1 : ℝ) ≤ 20 * Real.sin (x / eps) + 21 := by linarith [Real.neg_one_le_sin (x / eps)]
  exact mul_pos (mul_pos Real.pi_pos heps) (sq_pos_of_pos (by linarith))

/-- `twoScaleDarcyH eps x ≠ 0` whenever `eps ≠ 0`. -/
theorem twoScaleDarcyH_ne_zero {eps : ℝ} (heps : eps ≠ 0) (x : ℝ) :
    twoScaleDarcyH eps x ≠ 0 := by
  rw [twoScaleDarcyH_eq]
  have hge : (1 : ℝ) ≤ 20 * Real.sin (x / eps) + 21 := by linarith [Real.neg_one_le_sin (x / eps)]
  exact mul_ne_zero (mul_ne_zero Real.pi_ne_zero heps) (pow_ne_zero 2 (by linarith))

/-- Exact PDE verification: `twoScaleExact eps` satisfies the oscillatory Darcy equation
`-d/dx (darcyCoeff2(x / ε) d/dx u^ε(x)) = g^ε(x) / h^ε(x)` for all `eps ≠ 0` and `x : ℝ`. -/
theorem ellipticOp1D_twoScaleExact_eq {eps : ℝ} (heps : eps ≠ 0) (x : ℝ) :
    ellipticOp1D darcyCoeff2 eps (twoScaleExact eps) x = twoScaleDarcyForcing eps x := by
  have ha_diff : DifferentiableAt ℝ darcyCoeff2 (x / eps) :=
    (contDiff_darcyCoeff2.differentiable (by simp)) _
  have hu_diff2 : DifferentiableAt ℝ (deriv (twoScaleExact eps)) x :=
    (((contDiff_twoScaleExact eps).of_le (by norm_num)).differentiable_deriv_two x)
  rw [ellipticOp1D_expanded ha_diff hu_diff2, deriv_darcyCoeff2, deriv_twoScaleExact heps,
    deriv_deriv_twoScaleExact heps, darcyCoeff2_def, twoScaleDarcyForcing_def, twoScaleDarcyG_def,
    twoScaleDarcyH_eq]
  have hD2 : 20 * Real.sin (x / eps) + 21 ≠ 0 := by linarith [Real.neg_one_le_sin (x / eps)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h21 : 2.1 + 2 * Real.sin (x / eps) = (20 * Real.sin (x / eps) + 21) / 10 := by norm_num; ring
  have htrig : Real.sin (x / eps) ^ 2 + Real.cos (x / eps) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (x / eps)
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hpi heps) (pow_ne_zero 2 hD2)), h21,
    Real.sin_two_mul x, Real.cos_two_mul x]
  field_simp [heps, hD2, hpi]
  linear_combination 20 * Real.pi * htrig

/-- Specialization of `darcyLoss` to the two-scale Darcy loss (`N_b = 2`, `λ = 2`) at `±π`. -/
theorem twoScaleDarcyLoss_eq_darcyLoss {Θ ι_c : Type*} [Fintype ι_c]
    (u : Θ → ℝ → ℝ) (pts_c : ι_c → ℝ) (eps : ℝ) (th : Θ) :
    darcyLoss (ellipticOp1D darcyCoeff2 eps) u (twoScaleDarcyForcing eps) 0
        pts_c ![-Real.pi, Real.pi] 2 th =
      (1 / (Fintype.card ι_c : ℝ)) *
          ∑ i : ι_c, (1 / 2 : ℝ) *
            (deriv (TauCeti.PDE.ellipticFlux (fun z ↦ darcyCoeff2 (z / eps)) (deriv (u th)))
                (pts_c i) +
              twoScaleDarcyForcing eps (pts_c i)) ^ 2 +
        (1 / 2 : ℝ) * (u th (-Real.pi) ^ 2 + u th Real.pi ^ 2) := by
  rw [darcyLoss_def]
  simp only [residualPde_apply, residualB_apply, Real.norm_eq_abs, sq_abs, Pi.zero_apply, sub_zero,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin]
  have hsq : ∀ i : ι_c, (ellipticOp1D darcyCoeff2 eps (u th) (pts_c i) -
      twoScaleDarcyForcing eps (pts_c i)) ^ 2 =
      (deriv (TauCeti.PDE.ellipticFlux (fun z ↦ darcyCoeff2 (z / eps)) (deriv (u th))) (pts_c i) +
        twoScaleDarcyForcing eps (pts_c i)) ^ 2 := fun i ↦ by
    rw [ellipticOp1D_def]; ring
  simp_rw [hsq]; ring

/-- The two-scale Darcy PINN loss (`N_b = 2`, `λ = 2`) vanishes at `twoScaleExact eps`
(`eps ≠ 0`). -/
theorem twoScaleDarcyLoss_eq_zero_at_exact {Θ ι_c : Type*} [Fintype ι_c]
    (u : Θ → ℝ → ℝ) (pts_c : ι_c → ℝ) {eps : ℝ} (heps : eps ≠ 0) (th : Θ)
    (hu : u th = twoScaleExact eps) :
    darcyLoss (ellipticOp1D darcyCoeff2 eps) u (twoScaleDarcyForcing eps) 0
      pts_c ![-Real.pi, Real.pi] 2 th = 0 := by
  rw [darcyLoss_def]
  simp [residualPde_apply, residualB_apply, hu, twoScaleExact_neg_pi, twoScaleExact_pi,
    ellipticOp1D_twoScaleExact_eq heps]

end ConcreteProblems

end Papers.arxiv_2212_13531
