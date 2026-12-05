module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17413.HessianInvariants
public import Papers.arxiv_2210_17413.RegularStationaryPhase

import PaperLib.Analysis.PseudodifferentialHyperbolic.AntiWickTaylor
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Multidimensional Quadratic Stationary Phase Expansion

Formalizes the multidimensional stationary phase asymptotic expansion for diagonal and general
nondegenerate symmetric quadratic forms on finite-dimensional real inner product spaces:

1. `diagonalQuadraticStationaryPhase_asymp`: inductive $k$-dimensional diagonal quadratic
   stationary phase expansion with quantitative $|\varphi|_{4k, 2k+2} s^{-k/2 - 1}$ remainder.
2. `quadraticFormStationaryPhase_asymp`: orthonormal eigenbasis diagonalization reducing any
   nondegenerate symmetric Hessian quadratic form on a finite-dimensional real inner product
   space $E$ to the diagonal case, yielding the prefactor
   $(2\pi / s)^{\dim E / 2} |\det \partial^2 \Phi(x)|^{-1/2}
   e^{i \frac{\pi}{4}\mathrm{sgn} \partial^2 \Phi(x)}$.

Used in `MorseStationaryPhase`, Section 4 (`Lemma 4`), and Section 6 of
M. N. Demchenko, *Asymptotic properties of solutions to a certain ultrahyperbolic equation*
(`arXiv:2210.17413`).

## Main declarations

- `diagonalQuadraticStationaryPhase_asymp`: inductive $k$-dimensional diagonal quadratic
  stationary phase bound with $O(s^{-k/2 - 1})$ remainder.
- `quadraticFormStationaryPhase_asymp`: stationary phase expansion for a nondegenerate symmetric
  Hessian quadratic form on any finite-dimensional real inner product space.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 589–595, 647–653, and
  951–981.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Asymptotics Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace SchwartzMap

section MultidimDiagonalQuadratic

private lemma prod_quadPhaseFactor1D_norm {k : ℕ} {c : Fin k → ℝ} (hc : ∀ i, c i ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    ‖∏ i : Fin k, quadPhaseFactor1D s (c i)‖ =
      (∏ i : Fin k, Real.sqrt (2 * Real.pi / |c i|)) * s ^ (-(k : ℝ) / 2) := by
  rw [norm_prod]
  have hterm : ∀ i : Fin k,
      ‖quadPhaseFactor1D s (c i)‖ = Real.sqrt (2 * Real.pi / |c i|) * s ^ (-1 / 2 : ℝ) := by
    intro i
    rw [norm_quadPhaseFactor1D hs (hc i),
      show 2 * Real.pi / (s * |c i|) = (2 * Real.pi / |c i|) * s⁻¹ by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_inv,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hs.le,
      show s ^ (1 / 2 : ℝ) = Real.sqrt s from (Real.sqrt_eq_rpow s).symm]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
  congr 1
  ring

private lemma prod_quadPhaseFactor1D_eq {k : ℕ} {c : Fin k → ℝ} (hc : ∀ i, c i ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    (∏ i : Fin k, quadPhaseFactor1D s (c i)) =
      ((2 * Real.pi / s : ℝ) : ℂ) ^ ((k : ℂ) / 2) *
        ((∏ i : Fin k, |c i| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((Real.pi * (∑ i : Fin k, (realSignInt (c i) : ℝ)) / 4 : ℝ) : ℂ)) := by
  have h2pi_pos : 0 < 2 * Real.pi / s := by positivity
  have hterm : ∀ i : Fin k,
      quadPhaseFactor1D s (c i) =
        (((2 * Real.pi / s) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ((|c i| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.pi * (realSignInt (c i) : ℝ) / 4 : ℝ) : ℂ)) := by
    intro i
    have hci : 0 < |c i| := abs_pos.mpr (hc i)
    rw [quadPhaseFactor1D_def]
    rw [← Complex.ofReal_cpow (by positivity)]
    have hsq : (2 * Real.pi / (s * |c i|)) ^ (1 / 2 : ℝ) =
        (2 * Real.pi / s) ^ (1 / 2 : ℝ) * |c i| ^ (-1 / 2 : ℝ) := by
      rw [show 2 * Real.pi / (s * |c i|) = (2 * Real.pi / s) * |c i|⁻¹ by ring,
        Real.mul_rpow h2pi_pos.le (inv_nonneg.mpr hci.le),
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hci.le,
        Real.inv_rpow hci.le]
    rw [hsq, Complex.ofReal_mul]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : ((((2 * Real.pi / s) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) ^ k =
      ((2 * Real.pi / s : ℝ) : ℂ) ^ ((k : ℂ) / 2) := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul h2pi_pos.le,
      Complex.ofReal_cpow h2pi_pos.le]
    congr 1
    push_cast
    ring
  have hprod_real : (∏ i : Fin k, ((|c i| ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) =
      ((∏ i : Fin k, |c i| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
  have hexp_prod :
      (∏ i : Fin k, Complex.exp (Complex.I * ((Real.pi * (realSignInt (c i) : ℝ) / 4 : ℝ) : ℂ))) =
        Complex.exp (Complex.I *
          ((Real.pi * (∑ i : Fin k, (realSignInt (c i) : ℝ)) / 4 : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ofNat]
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.mul_sum]
  rw [hpow, hprod_real, hexp_prod]

private lemma integrable_quad_tail {k : ℕ} (c : Fin k → ℝ) (s : ℝ) (φ : 𝓢(Fin k → ℝ, ℂ)) :
    Integrable (fun z : Fin k → ℝ ↦
      φ z * Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c i / 2) * z i ^ 2) : ℝ) : ℂ)))
      volume := by
  refine φ.integrable.norm.mono'
    ((φ.continuous.mul (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  have h1 : ‖Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c i / 2) * z i ^ 2) : ℝ) : ℂ))‖ = 1 := by
    rw [show Complex.I * ((s * (∑ i : Fin k, (c i / 2) * z i ^ 2) : ℝ) : ℂ) =
      ((s * (∑ i : Fin k, (c i / 2) * z i ^ 2) : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, h1, mul_one]

/-- Linear embedding placing a scalar in coordinate `0` of `Fin (k + 1) → ℝ`. -/
private def consHeadCLM (k : ℕ) : ℝ →L[ℝ] (Fin (k + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    Fin.cases (ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ 0) i

/-- Linear embedding placing `Fin k → ℝ` in the tail coordinates of `Fin (k + 1) → ℝ`. -/
private def consTailCLM {k : ℕ} : (Fin k → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    Fin.cases 0 (fun j ↦ ContinuousLinearMap.proj j) i

private lemma consHeadCLM_add_consTailCLM {k : ℕ} (u : ℝ) (z : Fin k → ℝ) :
    consHeadCLM k u + consTailCLM z = Fin.cons u z := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp [consHeadCLM, consTailCLM]

private lemma norm_consHeadCLM_le_one {k : ℕ} :
    ‖consHeadCLM k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg u)]
  intro i
  refine Fin.cases ?_ ?_ i <;> simp [consHeadCLM]

private lemma norm_consTailCLM_le_one {k : ℕ} :
    ‖(consTailCLM : (Fin k → ℝ) →L[ℝ] (Fin (k + 1) → ℝ))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg z)]
  intro i
  refine Fin.cases ?_ ?_ i
  · simp [consTailCLM]
  · intro j
    dsimp only [consTailCLM, ContinuousLinearMap.pi_apply, Fin.cases_succ,
      ContinuousLinearMap.proj_apply]
    exact norm_le_pi_norm z j

private lemma iteratedFDeriv_comp_const_add {E₂ F : Type}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₂ → F} (hf : ContDiff ℝ ∞ f) (c : E₂) (m : ℕ) (y : E₂) :
    iteratedFDeriv ℝ m (fun v : E₂ ↦ f (c + v)) y = iteratedFDeriv ℝ m f (c + y) := by
  induction m generalizing F f y with
  | zero => ext; simp
  | succ m ih =>
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
    have hfd_eq : fderiv ℝ (fun v : E₂ ↦ f (c + v)) = fun v : E₂ ↦ fderiv ℝ f (c + v) := by
      funext v
      have hd : DifferentiableAt ℝ f (c + v) :=
        (hf.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableAt (by decide)
      have hc := HasFDerivAt.comp v hd.hasFDerivAt ((hasFDerivAt_id v).const_add c)
      simpa [Function.comp_def] using hc.fderiv
    have hf' : ContDiff ℝ ∞ (fderiv ℝ f) :=
      hf.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
    rw [hfd_eq]
    change (continuousMultilinearCurryRightEquiv' ℝ m E₂ F).symm
        (iteratedFDeriv ℝ m (fun v : E₂ ↦ fderiv ℝ f (c + v)) y) =
      (continuousMultilinearCurryRightEquiv' ℝ m E₂ F).symm
        (iteratedFDeriv ℝ m (fderiv ℝ f) (c + y))
    rw [ih hf' y]

private lemma norm_iteratedFDeriv_iteratedFDeriv {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (m j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ m (iteratedFDeriv ℝ j f) x‖ = ‖iteratedFDeriv ℝ (m + j) f x‖ := by
  induction j generalizing F f m with
  | zero =>
    have h0 := (continuousMultilinearCurryFin0 ℝ E F).symm.norm_iteratedFDeriv_comp_left
      (f := f) (x := x) m
    rw [iteratedFDeriv_zero_eq_comp, add_zero]
    exact h0
  | succ j ih =>
    have hfun : iteratedFDeriv ℝ (j + 1) f =
        (continuousMultilinearCurryRightEquiv' ℝ j E F).symm ∘ iteratedFDeriv ℝ j (fderiv ℝ f) := by
      funext y
      rw [iteratedFDeriv_succ_eq_comp_right]
    have h1 := ((continuousMultilinearCurryRightEquiv' ℝ j E F).symm).norm_iteratedFDeriv_comp_left
      (f := iteratedFDeriv ℝ j (fderiv ℝ f)) (x := x) m
    rw [hfun, h1, ih (fderiv ℝ f) m, norm_iteratedFDeriv_fderiv,
      show m + (j + 1) = (m + j) + 1 by omega]

/-- Iterated Fréchet derivative of `x ↦ f (c + L x)` for a smooth map `f` and continuous linear
map `L`. -/
private lemma iteratedFDeriv_comp_const_add_clm {E₁ E₂ F : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₂ → F} (hf : ContDiff ℝ ∞ f) (c : E₂) (L : E₁ →L[ℝ] E₂) (m : ℕ) (x : E₁) :
    iteratedFDeriv ℝ m (fun y : E₁ ↦ f (c + L y)) x =
      (iteratedFDeriv ℝ m f (c + L x)).compContinuousLinearMap fun _ ↦ L := by
  have hcomp : (fun y : E₁ ↦ f (c + L y)) = ((fun v : E₂ ↦ f (c + v)) ∘ L) := rfl
  have hshift_cd : ContDiff ℝ ∞ (fun v : E₂ ↦ f (c + v)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have h1 := ContinuousLinearMap.iteratedFDeriv_comp_right L
    (hshift_cd.of_le (by simp : (m : WithTop ℕ∞) ≤ ∞)) x (le_refl (m : WithTop ℕ∞))
  rw [hcomp, h1, iteratedFDeriv_comp_const_add hf c m (L x)]

/-- Slice Schwartz function $z \mapsto \varphi(\mathrm{cons}(u, z))$ on $\mathbb{R}^k$. -/
private noncomputable def sliceConsSchwartz {k : ℕ} (φ : 𝓢(Fin (k + 1) → ℝ, ℂ)) (u : ℝ) :
    𝓢(Fin k → ℝ, ℂ) where
  toFun z := φ (Fin.cons u z)
  smooth' := by
    have heq : (fun z : Fin k → ℝ ↦ φ (Fin.cons u z)) =
        fun z ↦ φ (consHeadCLM k u + consTailCLM z) := by
      ext z; rw [consHeadCLM_add_consTailCLM]
    rw [heq]
    exact (φ.smooth (⊤ : ℕ∞)).comp (contDiff_const.add consTailCLM.contDiff)
  decay' p m := by
    have hcons : (fun z : Fin k → ℝ ↦ φ (Fin.cons u z)) =
        fun z ↦ φ (consHeadCLM k u + consTailCLM z) := by
      ext z; rw [consHeadCLM_add_consTailCLM]
    refine ⟨schwartzFunctional m p φ, fun z ↦ ?_⟩
    rw [hcons, iteratedFDeriv_comp_const_add_clm (φ.smooth (⊤ : ℕ∞)) (consHeadCLM k u)
      consTailCLM m z, consHeadCLM_add_consTailCLM]
    have hnorm_le : ‖(iteratedFDeriv ℝ m φ (Fin.cons u z)).compContinuousLinearMap
        fun _ ↦ consTailCLM‖ ≤ ‖iteratedFDeriv ℝ m φ (Fin.cons u z)‖ := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod : (∏ _ : Fin m, ‖consTailCLM (k := k)‖) ≤ 1 := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact (pow_le_pow_left₀ (norm_nonneg _) norm_consTailCLM_le_one m).trans (one_pow m).le
      calc ‖iteratedFDeriv ℝ m φ (Fin.cons u z)‖ * ∏ _ : Fin m, ‖consTailCLM (k := k)‖
          ≤ ‖iteratedFDeriv ℝ m φ (Fin.cons u z)‖ * 1 := by gcongr
        _ = ‖iteratedFDeriv ℝ m φ (Fin.cons u z)‖ := mul_one _
    have hz_le : ‖z‖ ≤ 1 + ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖ := by
      have hz0 : ‖z‖ ≤ ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro j
        simpa using norm_le_pi_norm (Fin.cons u z : Fin (k + 1) → ℝ) j.succ
      linarith
    have hb := norm_iteratedFDeriv_le_schwartzFunctional φ (le_refl m) p
      (Fin.cons u z : Fin (k + 1) → ℝ)
    calc ‖z‖ ^ p * ‖(iteratedFDeriv ℝ m φ (Fin.cons u z)).compContinuousLinearMap
            fun _ ↦ consTailCLM‖
        ≤ (1 + ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖) ^ p *
            ‖iteratedFDeriv ℝ m φ (Fin.cons u z : Fin (k + 1) → ℝ)‖ := by gcongr
      _ ≤ schwartzFunctional m p φ := hb

private lemma schwartzFunctional_sliceConsSchwartz_le {k : ℕ}
    (φ : 𝓢(Fin (k + 1) → ℝ, ℂ)) (m p : ℕ) (u : ℝ) :
    (1 + ‖u‖) ^ 2 * schwartzFunctional m p (sliceConsSchwartz φ u) ≤
      schwartzFunctional m (p + 2) φ := by
  have h1u : 0 ≤ (1 + ‖u‖) ^ (2 : ℕ) := by positivity
  rw [mul_comm]
  change (⨆ (j : Fin (m + 1)) (z : Fin k → ℝ),
      (1 + ‖z‖) ^ p * ‖iteratedFDeriv ℝ j.1 (sliceConsSchwartz φ u) z‖) * (1 + ‖u‖) ^ 2 ≤ _
  have hsup : ∀ j : Fin (m + 1),
      (⨆ z : Fin k → ℝ, (1 + ‖z‖) ^ p * ‖iteratedFDeriv ℝ j.1 (sliceConsSchwartz φ u) z‖) *
        (1 + ‖u‖) ^ 2 ≤ schwartzFunctional m (p + 2) φ := by
    intro j
    rw [Real.iSup_mul_of_nonneg h1u]
    refine ciSup_le fun z ↦ ?_
    have hcons : (sliceConsSchwartz φ u : (Fin k → ℝ) → ℂ) =
        fun w ↦ φ (consHeadCLM k u + consTailCLM w) :=
      funext fun w ↦ by
        change φ (Fin.cons u w) = _
        rw [consHeadCLM_add_consTailCLM]
    have hiter : iteratedFDeriv ℝ j.1 (sliceConsSchwartz φ u) z =
        (iteratedFDeriv ℝ j.1 φ (Fin.cons u z)).compContinuousLinearMap fun _ ↦ consTailCLM := by
      rw [hcons, iteratedFDeriv_comp_const_add_clm (φ.smooth (⊤ : ℕ∞)) (consHeadCLM k u)
        consTailCLM j.1 z, consHeadCLM_add_consTailCLM]
    have hnorm_le : ‖iteratedFDeriv ℝ j.1 (sliceConsSchwartz φ u) z‖ ≤
        ‖iteratedFDeriv ℝ j.1 φ (Fin.cons u z)‖ := by
      rw [hiter]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod : (∏ _ : Fin j.1, ‖consTailCLM (k := k)‖) ≤ 1 := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact (pow_le_pow_left₀ (norm_nonneg _) norm_consTailCLM_le_one j.1).trans
          (one_pow j.1).le
      calc ‖iteratedFDeriv ℝ j.1 φ (Fin.cons u z)‖ * ∏ _ : Fin j.1, ‖consTailCLM (k := k)‖
          ≤ ‖iteratedFDeriv ℝ j.1 φ (Fin.cons u z)‖ * 1 := by gcongr
        _ = ‖iteratedFDeriv ℝ j.1 φ (Fin.cons u z)‖ := mul_one _
    have hu_le : ‖u‖ ≤ ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖ := by
      simpa using norm_le_pi_norm (Fin.cons u z : Fin (k + 1) → ℝ) 0
    have hz_le : ‖z‖ ≤ ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro idx; simpa using norm_le_pi_norm (Fin.cons u z : Fin (k + 1) → ℝ) idx.succ
    have h1x : 1 ≤ 1 + ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖ :=
      by linarith [norm_nonneg (Fin.cons u z : Fin (k + 1) → ℝ)]
    have hb := norm_iteratedFDeriv_le_schwartzFunctional φ (Nat.le_of_lt_succ j.2) (p + 2)
      (Fin.cons u z : Fin (k + 1) → ℝ)
    calc (1 + ‖z‖) ^ p * ‖iteratedFDeriv ℝ j.1 (sliceConsSchwartz φ u) z‖ * (1 + ‖u‖) ^ 2
        ≤ (1 + ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖) ^ p *
            ‖iteratedFDeriv ℝ j.1 φ (Fin.cons u z : Fin (k + 1) → ℝ)‖ *
            (1 + ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖) ^ 2 := by gcongr
      _ = (1 + ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖) ^ (p + 2) *
            ‖iteratedFDeriv ℝ j.1 φ (Fin.cons u z : Fin (k + 1) → ℝ)‖ := by
          rw [mul_right_comm, ← pow_add]
      _ ≤ schwartzFunctional m (p + 2) φ := hb
  by_cases hm : m = 0
  · subst hm
    have h0 : (⨆ (j : Fin 1) (z : Fin k → ℝ),
        (1 + ‖z‖) ^ p * ‖iteratedFDeriv ℝ j.1 (sliceConsSchwartz φ u) z‖) =
        ⨆ z : Fin k → ℝ, (1 + ‖z‖) ^ p * ‖iteratedFDeriv ℝ 0 (sliceConsSchwartz φ u) z‖ :=
      ciSup_unique
    rw [h0]
    exact hsup 0
  · have hne : Nonempty (Fin (m + 1)) := ⟨0⟩
    rw [Real.iSup_mul_of_nonneg h1u]
    exact ciSup_le hsup

private lemma schwartzFunctional_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m₁ m₂ p₁ p₂ : ℕ} (hm : m₁ ≤ m₂) (hp : p₁ ≤ p₂) (F : 𝓢(E, ℂ)) :
    schwartzFunctional m₁ p₁ F ≤ schwartzFunctional m₂ p₂ F := by
  refine ciSup_le fun j ↦ ciSup_le fun x ↦ ?_
  have h1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  calc (1 + ‖x‖) ^ p₁ * ‖iteratedFDeriv ℝ j.1 F x‖
      ≤ (1 + ‖x‖) ^ p₂ * ‖iteratedFDeriv ℝ j.1 F x‖ := by gcongr
    _ ≤ schwartzFunctional m₂ p₂ F :=
        norm_iteratedFDeriv_le_schwartzFunctional F (Nat.le_trans (Nat.le_of_lt_succ j.2) hm) p₂ x

/-- 1D Schwartz slice $u \mapsto \partial_z^j(\varphi(\mathrm{cons}(u, z)))(v)$ for fixed $z, v$. -/
private noncomputable def iteratedFDerivSlice1DSchwartz {k : ℕ} (φ : 𝓢(Fin (k + 1) → ℝ, ℂ))
    (j : ℕ) (z : Fin k → ℝ) (v : Fin j → (Fin k → ℝ)) : 𝓢(ℝ, ℂ) where
  toFun u := iteratedFDeriv ℝ j (fun w : Fin k → ℝ ↦ φ (Fin.cons u w)) z v
  smooth' := by
    have heq : (fun u : ℝ ↦ iteratedFDeriv ℝ j (fun w : Fin k → ℝ ↦ φ (Fin.cons u w)) z v) =
        fun u ↦ iteratedFDeriv ℝ j φ (consTailCLM z + consHeadCLM k u)
          (fun r ↦ consTailCLM (v r)) := by
      ext u
      have hcomp : (fun w : Fin k → ℝ ↦ φ (Fin.cons u w)) =
          fun w ↦ φ (consHeadCLM k u + consTailCLM w) := by
        ext w; rw [consHeadCLM_add_consTailCLM]
      have hcomm : consHeadCLM k u + consTailCLM z = consTailCLM z + consHeadCLM k u :=
        add_comm _ _
      rw [hcomp, iteratedFDeriv_comp_const_add_clm (φ.smooth (⊤ : ℕ∞)) (consHeadCLM k u)
        consTailCLM j z, hcomm]
      rfl
    rw [heq]
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ (Fin (k + 1) → ℝ)) ℂ →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ (Fin (k + 1) → ℝ)) ℂ
        (fun r ↦ consTailCLM (v r))
    exact ev.contDiff.comp (((φ.smooth (⊤ : ℕ∞)).iteratedFDeriv_right
      (by simp : ((j : ℕ∞) + ∞) ≤ ∞)).comp (contDiff_const.add (consHeadCLM k).contDiff))
  decay' p m := by
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ (Fin (k + 1) → ℝ)) ℂ →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ (Fin (k + 1) → ℝ)) ℂ
        (fun r ↦ consTailCLM (v r))
    have heq : (fun u : ℝ ↦ iteratedFDeriv ℝ j (fun w : Fin k → ℝ ↦ φ (Fin.cons u w)) z v) =
        ⇑ev ∘ (fun u ↦ iteratedFDeriv ℝ j φ (consTailCLM z + consHeadCLM k u)) := by
      ext u
      have hcomp : (fun w : Fin k → ℝ ↦ φ (Fin.cons u w)) =
          fun w ↦ φ (consHeadCLM k u + consTailCLM w) := by
        ext w; rw [consHeadCLM_add_consTailCLM]
      have hcomm : consHeadCLM k u + consTailCLM z = consTailCLM z + consHeadCLM k u :=
        add_comm _ _
      rw [hcomp, iteratedFDeriv_comp_const_add_clm (φ.smooth (⊤ : ℕ∞)) (consHeadCLM k u)
        consTailCLM j z, hcomm]
      rfl
    have h_it_cd :
        ContDiff ℝ ∞ (fun w : ℝ ↦ iteratedFDeriv ℝ j φ (consTailCLM z + consHeadCLM k w)) :=
      ((φ.smooth (⊤ : ℕ∞)).iteratedFDeriv_right (by simp : ((j : ℕ∞) + ∞) ≤ ∞)).comp
        (contDiff_const.add (consHeadCLM k).contDiff)
    refine ⟨‖ev‖ * schwartzFunctional (m + j) p φ, fun u ↦ ?_⟩
    have hleft := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (N := m) ev
      (h_it_cd.contDiffAt.of_le (by simp : (m : WithTop ℕ∞) ≤ ∞))
      (le_refl (m : WithTop ℕ∞)) (x := u)
    have hcomm : consTailCLM z + consHeadCLM k u = Fin.cons u z :=
      (add_comm _ _).trans (consHeadCLM_add_consTailCLM u z)
    have hright : iteratedFDeriv ℝ m
        (fun w : ℝ ↦ iteratedFDeriv ℝ j φ (consTailCLM z + consHeadCLM k w)) u =
        (iteratedFDeriv ℝ m (iteratedFDeriv ℝ j φ) (Fin.cons u z)).compContinuousLinearMap
          fun _ ↦ consHeadCLM k := by
      rw [iteratedFDeriv_comp_const_add_clm
        ((φ.smooth (⊤ : ℕ∞)).iteratedFDeriv_right (by simp : ((j : ℕ∞) + ∞) ≤ ∞))
        (consTailCLM z) (consHeadCLM k) m u, hcomm]
    have hprod : (∏ _ : Fin m, ‖consHeadCLM k‖) ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (pow_le_pow_left₀ (norm_nonneg _) norm_consHeadCLM_le_one m).trans (one_pow m).le
    have hnorm1 :
        ‖(iteratedFDeriv ℝ m (iteratedFDeriv ℝ j φ) (Fin.cons u z)).compContinuousLinearMap
          fun _ ↦ consHeadCLM k‖ ≤ ‖iteratedFDeriv ℝ (m + j) φ (Fin.cons u z)‖ := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      calc ‖iteratedFDeriv ℝ m (iteratedFDeriv ℝ j φ) (Fin.cons u z)‖ *
              ∏ _ : Fin m, ‖consHeadCLM k‖
          ≤ ‖iteratedFDeriv ℝ m (iteratedFDeriv ℝ j φ) (Fin.cons u z)‖ * 1 := by gcongr
        _ = ‖iteratedFDeriv ℝ (m + j) φ (Fin.cons u z)‖ := by
            rw [mul_one, norm_iteratedFDeriv_iteratedFDeriv]
    have hu_le : ‖u‖ ≤ ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖ := by
      simpa using norm_le_pi_norm (Fin.cons u z : Fin (k + 1) → ℝ) 0
    have hb := norm_iteratedFDeriv_le_schwartzFunctional φ (le_refl (m + j)) p
      (Fin.cons u z : Fin (k + 1) → ℝ)
    rw [heq]
    calc ‖u‖ ^ p * ‖iteratedFDeriv ℝ m
            (⇑ev ∘ fun w ↦ iteratedFDeriv ℝ j φ (consTailCLM z + consHeadCLM k w)) u‖
        ≤ ‖u‖ ^ p * (‖ev‖ * ‖iteratedFDeriv ℝ m
            (fun w ↦ iteratedFDeriv ℝ j φ (consTailCLM z + consHeadCLM k w)) u‖) := by gcongr
      _ = ‖u‖ ^ p * (‖ev‖ * ‖(iteratedFDeriv ℝ m (iteratedFDeriv ℝ j φ)
            (Fin.cons u z)).compContinuousLinearMap fun _ ↦ consHeadCLM k‖) := by rw [hright]
      _ ≤ ‖u‖ ^ p * (‖ev‖ * ‖iteratedFDeriv ℝ (m + j) φ (Fin.cons u z)‖) := by gcongr
      _ = ‖ev‖ * (‖u‖ ^ p * ‖iteratedFDeriv ℝ (m + j) φ (Fin.cons u z)‖) := by ring
      _ ≤ ‖ev‖ * ((1 + ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖) ^ p *
            ‖iteratedFDeriv ℝ (m + j) φ (Fin.cons u z : Fin (k + 1) → ℝ)‖) := by
          gcongr
          linarith [norm_nonneg (Fin.cons u z : Fin (k + 1) → ℝ)]
      _ ≤ ‖ev‖ * schwartzFunctional (m + j) p φ := by gcongr

private lemma schwartzFunctional_iteratedFDerivSlice1DSchwartz_le {k : ℕ}
    (φ : 𝓢(Fin (k + 1) → ℝ, ℂ)) {j : ℕ} (hj : j ≤ 4 * k) (z : Fin k → ℝ)
    {v : Fin j → (Fin k → ℝ)} (hv : ∀ r : Fin j, ‖v r‖ ≤ 1) :
    (1 + ‖z‖) ^ (2 * k + 2) * schwartzFunctional 4 2 (iteratedFDerivSlice1DSchwartz φ j z v) ≤
      schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ := by
  have h1z : 0 ≤ (1 + ‖z‖) ^ (2 * k + 2 : ℕ) := by positivity
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ (Fin (k + 1) → ℝ)) ℂ →L[ℝ] ℂ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ (Fin (k + 1) → ℝ)) ℂ
      (fun r ↦ consTailCLM (v r))
  have hev_norm : ‖ev‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦ ?_
    rw [one_mul]
    refine (ContinuousMultilinearMap.le_opNorm M _).trans ?_
    have hprod : (∏ r : Fin j, ‖consTailCLM (v r)‖) ≤ 1 := by
      clear hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Fin.prod_univ_succ]
        have h0 : ‖consTailCLM (v 0)‖ ≤ 1 :=
          (consTailCLM.le_opNorm (v 0)).trans
            ((mul_le_mul_of_nonneg_right norm_consTailCLM_le_one (norm_nonneg _)).trans
              (by simpa using hv 0))
        have htail : (∏ i : Fin j, ‖consTailCLM (v i.succ)‖) ≤ 1 :=
          ih (v := fun i : Fin j ↦ v i.succ) (fun i : Fin j ↦ hv i.succ) 0
        exact (mul_le_mul_of_nonneg_right h0 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans
          ((one_mul _).trans_le htail)
    calc ‖M‖ * ∏ r : Fin j, ‖consTailCLM (v r)‖ ≤ ‖M‖ * 1 := by gcongr
      _ = ‖M‖ := mul_one _
  rw [mul_comm]
  change (⨆ (m : Fin 5) (u : ℝ),
      (1 + ‖u‖) ^ 2 * ‖iteratedFDeriv ℝ m.1 (iteratedFDerivSlice1DSchwartz φ j z v) u‖) *
    (1 + ‖z‖) ^ (2 * k + 2) ≤ _
  rw [Real.iSup_mul_of_nonneg h1z]
  refine ciSup_le fun m ↦ ?_
  rw [Real.iSup_mul_of_nonneg h1z]
  refine ciSup_le fun u ↦ ?_
  have heq : (iteratedFDerivSlice1DSchwartz φ j z v : ℝ → ℂ) =
      ⇑ev ∘ (fun w ↦ iteratedFDeriv ℝ j φ (consTailCLM z + consHeadCLM k w)) := by
    ext w
    change (iteratedFDeriv ℝ j (fun y : Fin k → ℝ ↦ φ (Fin.cons w y)) z) v = _
    have hcomp : (fun y : Fin k → ℝ ↦ φ (Fin.cons w y)) =
        fun y ↦ φ (consHeadCLM k w + consTailCLM y) := by
      ext y; rw [consHeadCLM_add_consTailCLM]
    have hcomm : consHeadCLM k w + consTailCLM z = consTailCLM z + consHeadCLM k w :=
      add_comm _ _
    rw [hcomp, iteratedFDeriv_comp_const_add_clm (φ.smooth (⊤ : ℕ∞)) (consHeadCLM k w)
      consTailCLM j z, hcomm]
    rfl
  have h_it_cd :
      ContDiff ℝ ∞ (fun w : ℝ ↦ iteratedFDeriv ℝ j φ (consTailCLM z + consHeadCLM k w)) :=
    ((φ.smooth (⊤ : ℕ∞)).iteratedFDeriv_right (by simp : ((j : ℕ∞) + ∞) ≤ ∞)).comp
      (contDiff_const.add (consHeadCLM k).contDiff)
  have hnorm_m : ‖iteratedFDeriv ℝ m.1 (iteratedFDerivSlice1DSchwartz φ j z v) u‖ ≤
      ‖iteratedFDeriv ℝ (m.1 + j) φ (Fin.cons u z)‖ := by
    have hleft := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (N := m.1) ev
      (h_it_cd.contDiffAt.of_le (by simp : (m.1 : WithTop ℕ∞) ≤ ∞))
      (le_refl (m.1 : WithTop ℕ∞)) (x := u)
    have hcomm : consTailCLM z + consHeadCLM k u = Fin.cons u z :=
      (add_comm _ _).trans (consHeadCLM_add_consTailCLM u z)
    have hright : iteratedFDeriv ℝ m.1
        (fun w : ℝ ↦ iteratedFDeriv ℝ j φ (consTailCLM z + consHeadCLM k w)) u =
        (iteratedFDeriv ℝ m.1 (iteratedFDeriv ℝ j φ) (Fin.cons u z)).compContinuousLinearMap
          fun _ ↦ consHeadCLM k := by
      rw [iteratedFDeriv_comp_const_add_clm
        ((φ.smooth (⊤ : ℕ∞)).iteratedFDeriv_right (by simp : ((j : ℕ∞) + ∞) ≤ ∞))
        (consTailCLM z) (consHeadCLM k) m.1 u, hcomm]
    have hprod0 : (∏ _ : Fin m.1, ‖consHeadCLM k‖) ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (pow_le_pow_left₀ (norm_nonneg _) norm_consHeadCLM_le_one m.1).trans
        (one_pow m.1).le
    rw [heq]
    calc ‖iteratedFDeriv ℝ m.1
            (⇑ev ∘ fun w ↦ iteratedFDeriv ℝ j φ (consTailCLM z + consHeadCLM k w)) u‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ m.1
            (fun w ↦ iteratedFDeriv ℝ j φ (consTailCLM z + consHeadCLM k w)) u‖ := hleft
      _ = ‖ev‖ * ‖(iteratedFDeriv ℝ m.1 (iteratedFDeriv ℝ j φ)
            (Fin.cons u z)).compContinuousLinearMap fun _ ↦ consHeadCLM k‖ := by rw [hright]
      _ ≤ 1 * (‖iteratedFDeriv ℝ m.1 (iteratedFDeriv ℝ j φ) (Fin.cons u z)‖ *
            ∏ _ : Fin m.1, ‖consHeadCLM k‖) := by
          gcongr
          exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ 1 * (‖iteratedFDeriv ℝ m.1 (iteratedFDeriv ℝ j φ) (Fin.cons u z)‖ * 1) := by gcongr
      _ = ‖iteratedFDeriv ℝ (m.1 + j) φ (Fin.cons u z)‖ := by
          rw [one_mul, mul_one, norm_iteratedFDeriv_iteratedFDeriv]
  have hu_le : ‖u‖ ≤ ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖ := by
    simpa using norm_le_pi_norm (Fin.cons u z : Fin (k + 1) → ℝ) 0
  have hz_le : ‖z‖ ≤ ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro idx; simpa using norm_le_pi_norm (Fin.cons u z : Fin (k + 1) → ℝ) idx.succ
  have h1x : 1 ≤ 1 + ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖ :=
    by linarith [norm_nonneg (Fin.cons u z : Fin (k + 1) → ℝ)]
  have hmj : m.1 + j ≤ 4 * (k + 1) := by omega
  have hb := norm_iteratedFDeriv_le_schwartzFunctional φ hmj (2 * (k + 1) + 2)
    (Fin.cons u z : Fin (k + 1) → ℝ)
  calc (1 + ‖u‖) ^ 2 * ‖iteratedFDeriv ℝ m.1 (iteratedFDerivSlice1DSchwartz φ j z v) u‖ *
          (1 + ‖z‖) ^ (2 * k + 2)
      ≤ (1 + ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖) ^ 2 *
          ‖iteratedFDeriv ℝ (m.1 + j) φ (Fin.cons u z : Fin (k + 1) → ℝ)‖ *
          (1 + ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖) ^ (2 * k + 2) := by gcongr
    _ = (1 + ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖) ^ (2 * (k + 1) + 2) *
          ‖iteratedFDeriv ℝ (m.1 + j) φ (Fin.cons u z : Fin (k + 1) → ℝ)‖ := by
        rw [mul_right_comm, ← pow_add]
        congr 2
        omega
    _ ≤ schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ := hb

/-- The 1D stationary-phase remainder in the $0$-th coordinate as a Schwartz function on
$\mathbb{R}^k$. -/
private noncomputable def quadRemainder1DSchwartz {k : ℕ} (c0 s : ℝ)
    (φ : 𝓢(Fin (k + 1) → ℝ, ℂ)) : 𝓢(Fin k → ℝ, ℂ) :=
  let F : ℝ → (Fin k → ℝ) → ℂ := fun u z ↦
    φ (Fin.cons u z) * Complex.exp (Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ))
  have he_norm : ∀ u : ℝ,
      ‖Complex.exp (Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ))‖ = 1 := fun u ↦ by
    rw [show Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ) =
      ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  have hcons_z_cd : ∀ u : ℝ, ContDiff ℝ ∞ (fun w : Fin k → ℝ ↦ (Fin.cons u w : Fin (k + 1) → ℝ)) :=
    fun u ↦ by
      have heq : (fun w : Fin k → ℝ ↦ (Fin.cons u w : Fin (k + 1) → ℝ)) =
          fun w ↦ consHeadCLM k u + consTailCLM w :=
        funext fun w ↦ (consHeadCLM_add_consTailCLM u w).symm
      rw [heq]
      exact contDiff_const.add consTailCLM.contDiff
  have hcons_u_cd : ∀ z : Fin k → ℝ, ContDiff ℝ ∞ (fun u : ℝ ↦ (Fin.cons u z : Fin (k + 1) → ℝ)) :=
    fun z ↦ by
      have heq : (fun u : ℝ ↦ (Fin.cons u z : Fin (k + 1) → ℝ)) =
          fun u ↦ consHeadCLM k u + consTailCLM z :=
        funext fun u ↦ (consHeadCLM_add_consTailCLM u z).symm
      rw [heq]
      exact (consHeadCLM k).contDiff.add contDiff_const
  have hF_cd : ∀ u : ℝ, ContDiff ℝ ∞ (F u) := fun u ↦
    ((φ.smooth (⊤ : ℕ∞)).comp (hcons_z_cd u)).mul contDiff_const
  have hF_iter : ∀ (m : ℕ) (u : ℝ) (z : Fin k → ℝ),
      iteratedFDeriv ℝ m (F u) z =
        Complex.exp (Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ)) •
          iteratedFDeriv ℝ m (fun w : Fin k → ℝ ↦ φ (Fin.cons u w)) z := by
    intro m u z
    let g : (Fin k → ℝ) → ℂ := fun w ↦ φ (Fin.cons u w)
    have hsm : F u = Complex.exp (Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ)) • g := by
      ext w; simp [F, g, Pi.smul_apply, smul_eq_mul, mul_comm]
    change iteratedFDeriv ℝ m (F u) z =
      Complex.exp (Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ)) • iteratedFDeriv ℝ m g z
    rw [hsm, iteratedFDeriv_const_smul_apply (f := g)
      (((φ.smooth (⊤ : ℕ∞)).comp (hcons_z_cd u)).contDiffAt.of_le
        (by simp : (m : WithTop ℕ∞) ≤ ∞))]
  have hF_bound : ∀ (m p : ℕ) (u : ℝ) (z : Fin k → ℝ),
      ‖z‖ ^ p * ‖iteratedFDeriv ℝ m (F u) z‖ ≤
        schwartzFunctional m (p + 2) φ * (1 + ‖u‖) ^ (-2 : ℝ) := by
    intro m p u z
    rw [hF_iter, norm_smul, he_norm, one_mul]
    have hcomp : (fun w : Fin k → ℝ ↦ φ (Fin.cons u w)) =
        fun w ↦ φ (consHeadCLM k u + consTailCLM w) := by
      ext w; rw [consHeadCLM_add_consTailCLM]
    rw [hcomp, iteratedFDeriv_comp_const_add_clm (φ.smooth (⊤ : ℕ∞)) (consHeadCLM k u)
      consTailCLM m z, consHeadCLM_add_consTailCLM]
    have hprod : (∏ _ : Fin m, ‖consTailCLM (k := k)‖) ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (pow_le_pow_left₀ (norm_nonneg _) norm_consTailCLM_le_one m).trans (one_pow m).le
    have hnorm_le : ‖(iteratedFDeriv ℝ m φ (Fin.cons u z)).compContinuousLinearMap
        fun _ ↦ consTailCLM‖ ≤ ‖iteratedFDeriv ℝ m φ (Fin.cons u z)‖ :=
      (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
        ((mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans (mul_one _).le)
    have hu_le : ‖u‖ ≤ ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖ := by
      simpa using norm_le_pi_norm (Fin.cons u z : Fin (k + 1) → ℝ) 0
    have hz_le : ‖z‖ ≤ ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro idx; simpa using norm_le_pi_norm (Fin.cons u z : Fin (k + 1) → ℝ) idx.succ
    have h1x : 1 ≤ 1 + ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖ :=
      by linarith [norm_nonneg (Fin.cons u z : Fin (k + 1) → ℝ)]
    have hb := norm_iteratedFDeriv_le_schwartzFunctional φ (le_refl m) (p + 2)
      (Fin.cons u z : Fin (k + 1) → ℝ)
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    norm_cast
    calc ‖z‖ ^ p * ‖(iteratedFDeriv ℝ m φ (Fin.cons u z)).compContinuousLinearMap
            fun _ ↦ consTailCLM‖ * (1 + ‖u‖) ^ 2
        ≤ (1 + ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖) ^ p *
            ‖iteratedFDeriv ℝ m φ (Fin.cons u z : Fin (k + 1) → ℝ)‖ *
            (1 + ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖) ^ 2 := by
          gcongr
          linarith [norm_nonneg z]
      _ = (1 + ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖) ^ (p + 2) *
            ‖iteratedFDeriv ℝ m φ (Fin.cons u z : Fin (k + 1) → ℝ)‖ := by
          rw [mul_right_comm, ← pow_add]
      _ ≤ schwartzFunctional m (p + 2) φ := hb
  have hint_rpow : Integrable (fun u : ℝ ↦ (1 + ‖u‖) ^ (-2 : ℝ)) volume := by
    simpa only [Real.norm_eq_abs] using integrable_one_add_abs_rpow_neg (by norm_num : (1 : ℝ) < 2)
  have hmeas_it : ∀ (m : ℕ) (z : Fin k → ℝ),
      AEStronglyMeasurable (fun u : ℝ ↦ iteratedFDeriv ℝ m (F u) z) volume := by
    intro m z
    have hcont : Continuous (fun u : ℝ ↦ iteratedFDeriv ℝ m (F u) z) := by
      simp_rw [hF_iter]
      refine Continuous.smul (Complex.continuous_exp.comp (by fun_prop)) ?_
      have heq : (fun u : ℝ ↦ iteratedFDeriv ℝ m (fun w : Fin k → ℝ ↦ φ (Fin.cons u w)) z) =
          fun u ↦ (iteratedFDeriv ℝ m φ (Fin.cons u z)).compContinuousLinearMap
            fun _ ↦ consTailCLM := by
        ext u
        have hcomp : (fun w : Fin k → ℝ ↦ φ (Fin.cons u w)) =
            fun w ↦ φ (consHeadCLM k u + consTailCLM w) := by
          ext w; rw [consHeadCLM_add_consTailCLM]
        rw [hcomp, iteratedFDeriv_comp_const_add_clm (φ.smooth (⊤ : ℕ∞)) (consHeadCLM k u)
          consTailCLM m z, consHeadCLM_add_consTailCLM]
      rw [heq]
      exact (ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ consTailCLM).continuous.comp
        (((φ.smooth (⊤ : ℕ∞)).continuous_iteratedFDeriv (by simp : (m : WithTop ℕ∞) ≤ ∞)).comp
          (hcons_u_cd z).continuous)
    exact hcont.aestronglyMeasurable
  have hI_cd : ContDiff ℝ ∞ (fun z : Fin k → ℝ ↦ ∫ u : ℝ, F u z) :=
    contDiff_infty.mpr fun N : ℕ ↦
      TauCeti.Symbol.contDiff_integral (N := N)
        (ae_of_all _ fun u ↦ (hF_cd u).of_le (by simp))
        (fun m _ z ↦ hmeas_it m z)
        (fun m _ ↦ hint_rpow.const_mul (schwartzFunctional m 2 φ))
        (fun m _ ↦ ae_of_all _ fun u z ↦ by simpa using hF_bound m 0 u z)
  have hI_iter : ∀ (m : ℕ), iteratedFDeriv ℝ m (fun z : Fin k → ℝ ↦ ∫ u : ℝ, F u z) =
      fun z : Fin k → ℝ ↦ ∫ u : ℝ, iteratedFDeriv ℝ m (F u) z := by
    intro m
    exact TauCeti.Symbol.iteratedFDeriv_integral (N := m)
      (ae_of_all _ fun u ↦ (hF_cd u).of_le (by simp))
      (fun j _ z ↦ hmeas_it j z)
      (fun j _ ↦ hint_rpow.const_mul (schwartzFunctional j 2 φ))
      (fun j _ ↦ ae_of_all _ fun u z ↦ by simpa using hF_bound j 0 u z)
      (le_refl m)
  let I_schwartz : 𝓢(Fin k → ℝ, ℂ) :=
    { toFun := fun z ↦ ∫ u : ℝ, F u z
      smooth' := hI_cd
      decay' := fun p m ↦ by
        refine ⟨schwartzFunctional m (p + 2) φ * ∫ u : ℝ, (1 + ‖u‖) ^ (-2 : ℝ), fun z ↦ ?_⟩
        rw [hI_iter m]
        have hdom : Integrable (fun u : ℝ ↦ schwartzFunctional m (p + 2) φ * (1 + ‖u‖) ^ (-2 : ℝ))
            volume := hint_rpow.const_mul _
        calc ‖z‖ ^ p * ‖∫ u : ℝ, iteratedFDeriv ℝ m (F u) z‖
            ≤ ‖z‖ ^ p * ∫ u : ℝ, ‖iteratedFDeriv ℝ m (F u) z‖ := by
              gcongr
              exact norm_integral_le_integral_norm _
          _ = ∫ u : ℝ, ‖z‖ ^ p * ‖iteratedFDeriv ℝ m (F u) z‖ := (integral_const_mul _ _).symm
          _ ≤ ∫ u : ℝ, schwartzFunctional m (p + 2) φ * (1 + ‖u‖) ^ (-2 : ℝ) := by
              refine integral_mono ?_ hdom fun u ↦ hF_bound m p u z
              exact hdom.mono' ((hmeas_it m z).norm.const_mul _)
                (ae_of_all _ fun u ↦ by
                  rw [Real.norm_of_nonneg (by positivity)]
                  exact hF_bound m p u z)
          _ = schwartzFunctional m (p + 2) φ * ∫ u : ℝ, (1 + ‖u‖) ^ (-2 : ℝ) :=
              integral_const_mul _ _ }
  I_schwartz - quadPhaseFactor1D s c0 • sliceConsSchwartz φ 0

private lemma quadRemainder1DSchwartz_apply {k : ℕ} (c0 s : ℝ)
    (φ : 𝓢(Fin (k + 1) → ℝ, ℂ)) (z : Fin k → ℝ) :
    (quadRemainder1DSchwartz c0 s φ) z =
      (∫ u : ℝ, φ (Fin.cons u z) *
        Complex.exp (Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ))) -
      quadPhaseFactor1D s c0 * φ (Fin.cons 0 z) := by
  dsimp only [quadRemainder1DSchwartz, sliceConsSchwartz]
  rfl

private lemma schwartzFunctional_quadRemainder1DSchwartz_le {k : ℕ} {c0 : ℝ} (hc0 : c0 ≠ 0) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (φ : 𝓢(Fin (k + 1) → ℝ, ℂ)) {s : ℝ}, 1 ≤ s →
      schwartzFunctional (4 * k) (2 * k + 2) (quadRemainder1DSchwartz c0 s φ) ≤
        C₁ * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ * s ^ (-3 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁_nn, h1D⟩ := oscillatory1D_quadratic_asymp_bound hc0
  refine ⟨C₁, hC₁_nn, fun φ {s} hs ↦ ?_⟩
  let F : ℝ → (Fin k → ℝ) → ℂ := fun u z ↦
    φ (Fin.cons u z) * Complex.exp (Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ))
  have he_norm : ∀ u : ℝ,
      ‖Complex.exp (Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ))‖ = 1 := fun u ↦ by
    rw [show Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ) =
      ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  have hcons_z_cd : ∀ u : ℝ, ContDiff ℝ ∞ (fun w : Fin k → ℝ ↦ (Fin.cons u w : Fin (k + 1) → ℝ)) :=
    fun u ↦ by
      have heq : (fun w : Fin k → ℝ ↦ (Fin.cons u w : Fin (k + 1) → ℝ)) =
          fun w ↦ consHeadCLM k u + consTailCLM w :=
        funext fun w ↦ (consHeadCLM_add_consTailCLM u w).symm
      rw [heq]
      exact contDiff_const.add consTailCLM.contDiff
  have hcons_u_cd : ∀ z : Fin k → ℝ, ContDiff ℝ ∞ (fun u : ℝ ↦ (Fin.cons u z : Fin (k + 1) → ℝ)) :=
    fun z ↦ by
      have heq : (fun u : ℝ ↦ (Fin.cons u z : Fin (k + 1) → ℝ)) =
          fun u ↦ consHeadCLM k u + consTailCLM z :=
        funext fun u ↦ (consHeadCLM_add_consTailCLM u z).symm
      rw [heq]
      exact (consHeadCLM k).contDiff.add contDiff_const
  have hF_cd : ∀ u : ℝ, ContDiff ℝ ∞ (F u) := fun u ↦
    ((φ.smooth (⊤ : ℕ∞)).comp (hcons_z_cd u)).mul contDiff_const
  have hF_iter : ∀ (m : ℕ) (u : ℝ) (z : Fin k → ℝ),
      iteratedFDeriv ℝ m (F u) z =
        Complex.exp (Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ)) •
          iteratedFDeriv ℝ m (fun w : Fin k → ℝ ↦ φ (Fin.cons u w)) z := by
    intro m u z
    let g : (Fin k → ℝ) → ℂ := fun w ↦ φ (Fin.cons u w)
    have hsm : F u = Complex.exp (Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ)) • g := by
      ext w; simp [F, g, Pi.smul_apply, smul_eq_mul, mul_comm]
    change iteratedFDeriv ℝ m (F u) z =
      Complex.exp (Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ)) • iteratedFDeriv ℝ m g z
    rw [hsm, iteratedFDeriv_const_smul_apply (f := g)
      (((φ.smooth (⊤ : ℕ∞)).comp (hcons_z_cd u)).contDiffAt.of_le
        (by simp : (m : WithTop ℕ∞) ≤ ∞))]
  have hint_rpow : Integrable (fun u : ℝ ↦ (1 + ‖u‖) ^ (-2 : ℝ)) volume := by
    simpa only [Real.norm_eq_abs] using integrable_one_add_abs_rpow_neg (by norm_num : (1 : ℝ) < 2)
  have hF_bound0 : ∀ (m : ℕ) (u : ℝ) (z : Fin k → ℝ),
      ‖iteratedFDeriv ℝ m (F u) z‖ ≤ schwartzFunctional m 2 φ * (1 + ‖u‖) ^ (-2 : ℝ) := by
    intro m u z
    rw [hF_iter, norm_smul, he_norm, one_mul]
    have hcomp : (fun w : Fin k → ℝ ↦ φ (Fin.cons u w)) =
        fun w ↦ φ (consHeadCLM k u + consTailCLM w) := by
      ext w; rw [consHeadCLM_add_consTailCLM]
    rw [hcomp, iteratedFDeriv_comp_const_add_clm (φ.smooth (⊤ : ℕ∞)) (consHeadCLM k u)
      consTailCLM m z, consHeadCLM_add_consTailCLM]
    have hprod : (∏ _ : Fin m, ‖consTailCLM (k := k)‖) ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (pow_le_pow_left₀ (norm_nonneg _) norm_consTailCLM_le_one m).trans (one_pow m).le
    have hnorm_le : ‖(iteratedFDeriv ℝ m φ (Fin.cons u z)).compContinuousLinearMap
        fun _ ↦ consTailCLM‖ ≤ ‖iteratedFDeriv ℝ m φ (Fin.cons u z)‖ :=
      (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
        ((mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans (mul_one _).le)
    have hu_le : ‖u‖ ≤ ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖ := by
      simpa using norm_le_pi_norm (Fin.cons u z : Fin (k + 1) → ℝ) 0
    have hb := norm_iteratedFDeriv_le_schwartzFunctional φ (le_refl m) 2
      (Fin.cons u z : Fin (k + 1) → ℝ)
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    norm_cast
    calc ‖(iteratedFDeriv ℝ m φ (Fin.cons u z)).compContinuousLinearMap
            fun _ ↦ consTailCLM‖ * (1 + ‖u‖) ^ 2
        ≤ (1 + ‖(Fin.cons u z : Fin (k + 1) → ℝ)‖) ^ 2 *
            ‖iteratedFDeriv ℝ m φ (Fin.cons u z : Fin (k + 1) → ℝ)‖ := by
          rw [mul_comm]; gcongr
      _ ≤ schwartzFunctional m 2 φ := hb
  have hmeas_it : ∀ (m : ℕ) (z : Fin k → ℝ),
      AEStronglyMeasurable (fun u : ℝ ↦ iteratedFDeriv ℝ m (F u) z) volume := by
    intro m z
    have hcont : Continuous (fun u : ℝ ↦ iteratedFDeriv ℝ m (F u) z) := by
      simp_rw [hF_iter]
      refine Continuous.smul (Complex.continuous_exp.comp (by fun_prop)) ?_
      have heq : (fun u : ℝ ↦ iteratedFDeriv ℝ m (fun w : Fin k → ℝ ↦ φ (Fin.cons u w)) z) =
          fun u ↦ (iteratedFDeriv ℝ m φ (Fin.cons u z)).compContinuousLinearMap
            fun _ ↦ consTailCLM := by
        ext u
        have hcomp : (fun w : Fin k → ℝ ↦ φ (Fin.cons u w)) =
            fun w ↦ φ (consHeadCLM k u + consTailCLM w) := by
          ext w; rw [consHeadCLM_add_consTailCLM]
        rw [hcomp, iteratedFDeriv_comp_const_add_clm (φ.smooth (⊤ : ℕ∞)) (consHeadCLM k u)
          consTailCLM m z, consHeadCLM_add_consTailCLM]
      rw [heq]
      exact (ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ consTailCLM).continuous.comp
        (((φ.smooth (⊤ : ℕ∞)).continuous_iteratedFDeriv (by simp : (m : WithTop ℕ∞) ≤ ∞)).comp
          (hcons_u_cd z).continuous)
    exact hcont.aestronglyMeasurable
  refine ciSup_le fun jf ↦ ciSup_le fun z ↦ ?_
  have hmult_le : ‖iteratedFDeriv ℝ jf.1 (quadRemainder1DSchwartz c0 s φ) z‖ ≤
      (C₁ * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ * s ^ (-3 / 2 : ℝ)) *
        ((1 + ‖z‖) ^ (2 * k + 2 : ℕ))⁻¹ := by
    have hcoeff_nn : 0 ≤ (C₁ * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ *
        s ^ (-3 / 2 : ℝ)) * ((1 + ‖z‖) ^ (2 * k + 2 : ℕ))⁻¹ :=
      mul_nonneg (mul_nonneg (mul_nonneg hC₁_nn (schwartzFunctional_nonneg _ _ _))
        (Real.rpow_nonneg (by linarith) _)) (inv_nonneg.mpr (by positivity))
    refine ContinuousMultilinearMap.opNorm_le_bound hcoeff_nn fun v ↦ ?_
    by_cases hv0 : ∃ r : Fin jf.1, v r = 0
    · obtain ⟨r, hr⟩ := hv0
      rw [ContinuousMultilinearMap.map_coord_zero _ r hr, norm_zero]
      exact mul_nonneg hcoeff_nn (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    · push Not at hv0
      let Mv : ℝ := ∏ r : Fin jf.1, ‖v r‖
      have hMv_pos : 0 < Mv := Finset.prod_pos fun r _ ↦ norm_pos_iff.mpr (hv0 r)
      let w : Fin jf.1 → (Fin k → ℝ) := fun r ↦ ‖v r‖⁻¹ • v r
      have hw_le : ∀ r : Fin jf.1, ‖w r‖ ≤ 1 := fun r ↦ by
        simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv0 r))]
      have hv_eq : v = fun r : Fin jf.1 ↦ ‖v r‖ • w r := by
        ext r i
        simp only [w, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hv0 r)), one_mul]
      have hrem_apply : iteratedFDeriv ℝ jf.1 (quadRemainder1DSchwartz c0 s φ) z w =
          (∫ u : ℝ, (iteratedFDerivSlice1DSchwartz φ jf.1 z w) u *
            Complex.exp (Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ))) -
          quadPhaseFactor1D s c0 * (iteratedFDerivSlice1DSchwartz φ jf.1 z w) 0 := by
        have hsplit : (quadRemainder1DSchwartz c0 s φ : (Fin k → ℝ) → ℂ) =
            (fun y : Fin k → ℝ ↦ ∫ u : ℝ, F u y) -
              ⇑(quadPhaseFactor1D s c0 • sliceConsSchwartz φ 0) := by
          ext y
          rw [Pi.sub_apply, smul_apply, smul_eq_mul, quadRemainder1DSchwartz_apply]
          dsimp only [F, sliceConsSchwartz]
          rfl
        have hI_cd : ContDiff ℝ ∞ (fun y : Fin k → ℝ ↦ ∫ u : ℝ, F u y) :=
          contDiff_infty.mpr fun N : ℕ ↦
            TauCeti.Symbol.contDiff_integral (N := N)
              (ae_of_all _ fun u ↦ (hF_cd u).of_le (by simp))
              (fun m _ y ↦ hmeas_it m y)
              (fun m _ ↦ hint_rpow.const_mul (schwartzFunctional m 2 φ))
              (fun m _ ↦ ae_of_all _ fun u y ↦ hF_bound0 m u y)
        have hI_iter : iteratedFDeriv ℝ jf.1 (fun y : Fin k → ℝ ↦ ∫ u : ℝ, F u y) =
            fun y : Fin k → ℝ ↦ ∫ u : ℝ, iteratedFDeriv ℝ jf.1 (F u) y :=
          TauCeti.Symbol.iteratedFDeriv_integral (N := jf.1)
            (ae_of_all _ fun u ↦ (hF_cd u).of_le (by simp))
            (fun m _ y ↦ hmeas_it m y)
            (fun m _ ↦ hint_rpow.const_mul (schwartzFunctional m 2 φ))
            (fun m _ ↦ ae_of_all _ fun u y ↦ hF_bound0 m u y)
            (le_refl jf.1)
        rw [hsplit, iteratedFDeriv_sub_apply (hI_cd.contDiffAt.of_le (by simp))
          (((quadPhaseFactor1D s c0 • sliceConsSchwartz φ 0).smooth (⊤ : ℕ∞)).contDiffAt.of_le
            (by simp))]
        change (iteratedFDeriv ℝ jf.1 (fun y : Fin k → ℝ ↦ ∫ u : ℝ, F u y) z -
          iteratedFDeriv ℝ jf.1
            (quadPhaseFactor1D s c0 • ⇑(sliceConsSchwartz φ 0)) z) w = _
        rw [iteratedFDeriv_const_smul_apply (f := ⇑(sliceConsSchwartz φ 0))
            (((sliceConsSchwartz φ 0).smooth (⊤ : ℕ∞)).contDiffAt.of_le (by simp)),
          hI_iter]
        simp only [sub_apply, smul_apply, smul_eq_mul]
        have hev_int : (∫ u : ℝ, iteratedFDeriv ℝ jf.1 (F u) z) w =
            ∫ u : ℝ, (iteratedFDeriv ℝ jf.1 (F u) z) w := by
          let ev_w : ContinuousMultilinearMap ℝ (fun _ : Fin jf.1 ↦ (Fin k → ℝ)) ℂ →L[ℝ] ℂ :=
            ContinuousMultilinearMap.apply ℝ (fun _ : Fin jf.1 ↦ (Fin k → ℝ)) ℂ w
          exact (ev_w.integral_comp_comm
            ((hint_rpow.const_mul (schwartzFunctional jf.1 2 φ)).mono' (hmeas_it jf.1 z)
              (ae_of_all _ fun u ↦ hF_bound0 jf.1 u z))).symm
        rw [hev_int]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [hF_iter]
        simp only [smul_apply, smul_eq_mul, mul_comm]
        rfl
      have h1D_w := h1D (iteratedFDerivSlice1DSchwartz φ jf.1 z w) hs
      have hslice_le := schwartzFunctional_iteratedFDerivSlice1DSchwartz_le φ
        (Nat.le_of_lt_succ jf.2) z hw_le
      have h1z_pos : (0 : ℝ) < (1 + ‖z‖) ^ (2 * k + 2 : ℕ) := by positivity
      have hw_norm_bound : ‖iteratedFDeriv ℝ jf.1 (quadRemainder1DSchwartz c0 s φ) z w‖ ≤
          (C₁ * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ * s ^ (-3 / 2 : ℝ)) *
            ((1 + ‖z‖) ^ (2 * k + 2 : ℕ))⁻¹ := by
        rw [le_mul_inv_iff₀ h1z_pos, mul_comm _ ((1 + ‖z‖) ^ (2 * k + 2 : ℕ)), hrem_apply]
        calc (1 + ‖z‖) ^ (2 * k + 2) *
                ‖(∫ u : ℝ, (iteratedFDerivSlice1DSchwartz φ jf.1 z w) u *
                  Complex.exp (Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ))) -
                quadPhaseFactor1D s c0 * (iteratedFDerivSlice1DSchwartz φ jf.1 z w) 0‖
            ≤ (1 + ‖z‖) ^ (2 * k + 2) *
                (C₁ * schwartzFunctional 4 2 (iteratedFDerivSlice1DSchwartz φ jf.1 z w) *
                  s ^ (-3 / 2 : ℝ)) := by gcongr
          _ = C₁ * ((1 + ‖z‖) ^ (2 * k + 2) *
                schwartzFunctional 4 2 (iteratedFDerivSlice1DSchwartz φ jf.1 z w)) *
                s ^ (-3 / 2 : ℝ) := by ring
          _ ≤ C₁ * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ * s ^ (-3 / 2 : ℝ) := by
              gcongr
      conv_lhs => rw [hv_eq]
      rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_of_nonneg hMv_pos.le]
      calc Mv * ‖iteratedFDeriv ℝ jf.1 (quadRemainder1DSchwartz c0 s φ) z w‖
          ≤ Mv * ((C₁ * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ *
              s ^ (-3 / 2 : ℝ)) * ((1 + ‖z‖) ^ (2 * k + 2 : ℕ))⁻¹) := by gcongr
        _ = (C₁ * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ * s ^ (-3 / 2 : ℝ)) *
              ((1 + ‖z‖) ^ (2 * k + 2 : ℕ))⁻¹ * Mv := by ring
  have h1z_pos : (0 : ℝ) < (1 + ‖z‖) ^ (2 * k + 2 : ℕ) := by positivity
  rw [mul_comm, ← le_mul_inv_iff₀ h1z_pos]
  exact hmult_le

/-- Inductive $k$-dimensional diagonal quadratic stationary phase expansion:
$$
\left|\int_{\mathbb{R}^k} \varphi(z) e^{i s \sum_{j=1}^k \frac{c_j}{2} z_j^2}\,dz -
  \left(\prod_{j=1}^k \left(\frac{2\pi}{s|c_j|}\right)^{1/2}
    e^{i\frac{\pi}{4}\mathrm{sgn}(c_j)}\right) \varphi(0)\right|
\le C\, |\varphi|_{4k, 2k+2}\, s^{-k/2 - 1}.
$$ -/
theorem diagonalQuadraticStationaryPhase_asymp :
    ∀ {k : ℕ} {c : Fin k → ℝ}, (∀ i, c i ≠ 0) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : 𝓢(Fin k → ℝ, ℂ)) {s : ℝ}, 1 ≤ s →
        ‖(∫ z : Fin k → ℝ, φ z *
            Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c i / 2) * z i ^ 2) : ℝ) : ℂ))) -
          (∏ i : Fin k, quadPhaseFactor1D s (c i)) * φ 0‖ ≤
        C * schwartzFunctional (4 * k) (2 * k + 2) φ * s ^ (-(k : ℝ) / 2 - 1)
  | 0, c, _ => by
    refine ⟨0, le_refl 0, fun φ {s} hs ↦ ?_⟩
    rw [MeasureTheory.integral_unique]
    have hvol : (volume : Measure (Fin 0 → ℝ)).real univ = 1 := by
      rw [Measure.real, MeasureTheory.volume_pi, Measure.pi_univ]
      simp
    simp only [hvol, one_smul, Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty,
      mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, one_mul]
    rw [sub_eq_zero.mpr (congrArg φ (Subsingleton.elim _ _)), norm_zero]
    exact mul_nonneg (mul_nonneg (le_refl 0) (schwartzFunctional_nonneg _ _ _))
      (Real.rpow_nonneg (by linarith) _)
  | k + 1, c, hc => by
    let c0 : ℝ := c 0
    let c' : Fin k → ℝ := Fin.tail c
    obtain ⟨Ck, hCk_nn, ih⟩ := diagonalQuadraticStationaryPhase_asymp (fun i ↦ hc i.succ)
    obtain ⟨C₁, hC₁_nn, hrem1⟩ := schwartzFunctional_quadRemainder1DSchwartz_le (k := k) (hc 0)
    let A0 : ℝ := Real.sqrt (2 * Real.pi / |c0|)
    let Ak : ℝ := ∏ i : Fin k, Real.sqrt (2 * Real.pi / |c' i|)
    let C_tot : ℝ := A0 * Ck + (Ak + Ck) * C₁
    have hC_nn : 0 ≤ C_tot := by
      have hA0 : 0 ≤ A0 := Real.sqrt_nonneg _
      have hAk : 0 ≤ Ak := Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
      dsimp only [C_tot]
      positivity
    refine ⟨C_tot, hC_nn, fun φ {s} hs ↦ ?_⟩
    have hs_pos : 0 < s := by linarith
    have hs_inv_le : s ^ (-1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num)
    let F_full : (Fin (k + 1) → ℝ) → ℂ := fun x ↦
      φ x * Complex.exp (Complex.I * ((s * (∑ i : Fin (k + 1), (c i / 2) * x i ^ 2) : ℝ) : ℂ))
    have hint_full : Integrable F_full volume := integrable_quad_tail c s φ
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have hfubini : (∫ x : Fin (k + 1) → ℝ, F_full x) =
        ∫ z : Fin k → ℝ,
          (∫ u : ℝ, φ (Fin.cons u z) *
            Complex.exp (Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ)) := by
      rw [← hmp.symm.integral_comp' F_full]
      have hprod_int : Integrable (fun p : ℝ × (Fin k → ℝ) ↦
          F_full ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm p))
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (hmp.symm.integrable_comp_emb
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm.measurableEmbedding).mpr
          hint_full
      rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hprod_int,
        MeasureTheory.integral_integral_swap hprod_int]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      have hinner : (fun u : ℝ ↦
          F_full ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm (u, z))) =
          fun u : ℝ ↦
            (φ (Fin.cons u z) * Complex.exp (Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ))) *
              Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ)) := by
        ext u
        have hcons : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm (u, z) =
            Fin.cons u z := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp
        rw [hcons]
        dsimp only [F_full, c0, c']
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp_rw [Fin.cons_succ, Fin.tail]
        rw [mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]
        ring
      rw [hinner, integral_mul_const]
    let ψ₀ : 𝓢(Fin k → ℝ, ℂ) := sliceConsSchwartz φ 0
    let R₁ : 𝓢(Fin k → ℝ, ℂ) := quadRemainder1DSchwartz c0 s φ
    have hdecomp_int : (∫ x : Fin (k + 1) → ℝ, F_full x) =
        quadPhaseFactor1D s c0 *
          (∫ z : Fin k → ℝ, ψ₀ z *
            Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))) +
        (∫ z : Fin k → ℝ, R₁ z *
          Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))) := by
      rw [hfubini]
      have hpt : ∀ z : Fin k → ℝ,
          (∫ u : ℝ, φ (Fin.cons u z) *
            Complex.exp (Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ)) =
          quadPhaseFactor1D s c0 * (ψ₀ z *
            Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))) +
          R₁ z *
            Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ)) := by
        intro z
        have hR1z : R₁ z = (∫ u : ℝ, φ (Fin.cons u z) *
            Complex.exp (Complex.I * ((s * (c0 / 2 * u ^ 2) : ℝ) : ℂ))) -
            quadPhaseFactor1D s c0 * ψ₀ z := by
          dsimp only [R₁, ψ₀]
          rw [quadRemainder1DSchwartz_apply]
          dsimp only [sliceConsSchwartz]
          rfl
        rw [hR1z]
        ring
      simp_rw [hpt]
      rw [integral_add ((integrable_quad_tail c' s ψ₀).const_mul _) (integrable_quad_tail c' s R₁),
        integral_const_mul]
    have hprod_split : (∏ i : Fin (k + 1), quadPhaseFactor1D s (c i)) * φ 0 =
        quadPhaseFactor1D s c0 * ((∏ i : Fin k, quadPhaseFactor1D s (c' i)) * ψ₀ 0) := by
      rw [Fin.prod_univ_succ]
      have harg : (Fin.cons (0 : ℝ) (0 : Fin k → ℝ)) = (0 : Fin (k + 1) → ℝ) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      have h0 : ψ₀ 0 = φ 0 := by
        change φ (Fin.cons (0 : ℝ) (0 : Fin k → ℝ)) = φ 0
        rw [harg]
      rw [h0]
      dsimp only [c0, c', Fin.tail]
      ring
    have hP0_norm : ‖quadPhaseFactor1D s c0‖ = A0 * s ^ (-1 / 2 : ℝ) := by
      rw [norm_quadPhaseFactor1D hs_pos (hc 0),
        show 2 * Real.pi / (s * |c0|) = (2 * Real.pi / |c0|) * s⁻¹ by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_inv,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hs_pos.le,
        show s ^ (1 / 2 : ℝ) = Real.sqrt s from (Real.sqrt_eq_rpow s).symm]
    have hPk_norm : ‖∏ i : Fin k, quadPhaseFactor1D s (c' i)‖ = Ak * s ^ (-(k : ℝ) / 2) :=
      prod_quadPhaseFactor1D_norm (fun i ↦ hc i.succ) hs_pos
    have hψ₀_semi : schwartzFunctional (4 * k) (2 * k + 2) ψ₀ ≤
        schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ := by
      have h1 := schwartzFunctional_sliceConsSchwartz_le φ (4 * k) (2 * k + 2) 0
      simp only [norm_zero, add_zero, one_pow, one_mul] at h1
      exact h1.trans (schwartzFunctional_mono (by omega) (by omega) φ)
    have hterm1 : ‖quadPhaseFactor1D s c0 *
        ((∫ z : Fin k → ℝ, ψ₀ z *
          Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))) -
          (∏ i : Fin k, quadPhaseFactor1D s (c' i)) * ψ₀ 0)‖ ≤
        A0 * Ck * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ *
          s ^ (-((k + 1 : ℕ) : ℝ) / 2 - 1) := by
      rw [norm_mul, hP0_norm]
      have hih : ‖(∫ z : Fin k → ℝ, ψ₀ z *
          Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))) -
          (∏ i : Fin k, quadPhaseFactor1D s (c' i)) * ψ₀ 0‖ ≤
          Ck * schwartzFunctional (4 * k) (2 * k + 2) ψ₀ * s ^ (-(k : ℝ) / 2 - 1) := ih ψ₀ hs
      have hexp : s ^ (-1 / 2 : ℝ) * s ^ (-(k : ℝ) / 2 - 1) =
          s ^ (-((k + 1 : ℕ) : ℝ) / 2 - 1) := by
        rw [← Real.rpow_add hs_pos]
        congr 1
        push_cast
        ring
      calc A0 * s ^ (-1 / 2 : ℝ) *
              ‖(∫ z : Fin k → ℝ, ψ₀ z *
                Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))) -
                (∏ i : Fin k, quadPhaseFactor1D s (c' i)) * ψ₀ 0‖
          ≤ A0 * s ^ (-1 / 2 : ℝ) *
              (Ck * schwartzFunctional (4 * k) (2 * k + 2) ψ₀ * s ^ (-(k : ℝ) / 2 - 1)) := by
            gcongr
        _ ≤ A0 * s ^ (-1 / 2 : ℝ) *
              (Ck * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ *
                s ^ (-(k : ℝ) / 2 - 1)) := by
            gcongr
        _ = A0 * Ck * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ *
              (s ^ (-1 / 2 : ℝ) * s ^ (-(k : ℝ) / 2 - 1)) := by ring
        _ = A0 * Ck * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ *
              s ^ (-((k + 1 : ℕ) : ℝ) / 2 - 1) := by rw [hexp]
    have hterm2 : ‖∫ z : Fin k → ℝ, R₁ z *
        Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))‖ ≤
        (Ak + Ck) * C₁ * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ *
          s ^ (-((k + 1 : ℕ) : ℝ) / 2 - 1) := by
      have hih : ‖(∫ z : Fin k → ℝ, R₁ z *
          Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))) -
          (∏ i : Fin k, quadPhaseFactor1D s (c' i)) * R₁ 0‖ ≤
          Ck * schwartzFunctional (4 * k) (2 * k + 2) R₁ * s ^ (-(k : ℝ) / 2 - 1) := ih R₁ hs
      have hR10 : ‖R₁ 0‖ ≤ schwartzFunctional (4 * k) (2 * k + 2) R₁ := by
        simpa using norm_apply_le_schwartzFunctional R₁ (4 * k) (2 * k + 2) 0
      have hsplit2 : (∫ z : Fin k → ℝ, R₁ z *
          Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))) =
          ((∫ z : Fin k → ℝ, R₁ z *
            Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))) -
            (∏ i : Fin k, quadPhaseFactor1D s (c' i)) * R₁ 0) +
          (∏ i : Fin k, quadPhaseFactor1D s (c' i)) * R₁ 0 := by ring
      have hexp : s ^ (-(k : ℝ) / 2) * s ^ (-3 / 2 : ℝ) =
          s ^ (-((k + 1 : ℕ) : ℝ) / 2 - 1) := by
        rw [← Real.rpow_add hs_pos]
        congr 1
        push_cast
        ring
      have hrem1_s := hrem1 φ hs
      rw [hsplit2]
      calc ‖((∫ z : Fin k → ℝ, R₁ z *
              Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))) -
              (∏ i : Fin k, quadPhaseFactor1D s (c' i)) * R₁ 0) +
            (∏ i : Fin k, quadPhaseFactor1D s (c' i)) * R₁ 0‖
          ≤ ‖(∫ z : Fin k → ℝ, R₁ z *
              Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))) -
              (∏ i : Fin k, quadPhaseFactor1D s (c' i)) * R₁ 0‖ +
            ‖∏ i : Fin k, quadPhaseFactor1D s (c' i)‖ * ‖R₁ 0‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul _ _).le)
        _ ≤ Ck * schwartzFunctional (4 * k) (2 * k + 2) R₁ * s ^ (-(k : ℝ) / 2 - 1) +
              Ak * s ^ (-(k : ℝ) / 2) * schwartzFunctional (4 * k) (2 * k + 2) R₁ := by
            rw [hPk_norm]
            gcongr
        _ = (Ck * s ^ (-1 : ℝ) + Ak) * schwartzFunctional (4 * k) (2 * k + 2) R₁ *
              s ^ (-(k : ℝ) / 2) := by
            have hsp : s ^ (-(k : ℝ) / 2 - 1) = s ^ (-1 : ℝ) * s ^ (-(k : ℝ) / 2) := by
              rw [← Real.rpow_add hs_pos]; congr 1; ring
            rw [hsp]; ring
        _ ≤ (Ck * 1 + Ak) *
              (C₁ * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ * s ^ (-3 / 2 : ℝ)) *
              s ^ (-(k : ℝ) / 2) := by
            have hnn1 : 0 ≤ schwartzFunctional (4 * k) (2 * k + 2) R₁ :=
              schwartzFunctional_nonneg _ _ _
            have hnn2 : 0 ≤ Ck * 1 + Ak := by
              have hAk : 0 ≤ Ak := Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
              positivity
            gcongr
        _ = (Ak + Ck) * C₁ * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ *
              (s ^ (-(k : ℝ) / 2) * s ^ (-3 / 2 : ℝ)) := by ring
        _ = (Ak + Ck) * C₁ * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ *
              s ^ (-((k + 1 : ℕ) : ℝ) / 2 - 1) := by rw [hexp]
    rw [hdecomp_int, hprod_split]
    have hsplit_all : (quadPhaseFactor1D s c0 *
          (∫ z : Fin k → ℝ, ψ₀ z *
            Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))) +
        (∫ z : Fin k → ℝ, R₁ z *
          Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ)))) -
        quadPhaseFactor1D s c0 * ((∏ i : Fin k, quadPhaseFactor1D s (c' i)) * ψ₀ 0) =
        quadPhaseFactor1D s c0 *
          ((∫ z : Fin k → ℝ, ψ₀ z *
            Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))) -
            (∏ i : Fin k, quadPhaseFactor1D s (c' i)) * ψ₀ 0) +
        (∫ z : Fin k → ℝ, R₁ z *
          Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))) := by
      ring
    rw [hsplit_all]
    calc ‖quadPhaseFactor1D s c0 *
            ((∫ z : Fin k → ℝ, ψ₀ z *
              Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))) -
              (∏ i : Fin k, quadPhaseFactor1D s (c' i)) * ψ₀ 0) +
          (∫ z : Fin k → ℝ, R₁ z *
            Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ)))‖
        ≤ ‖quadPhaseFactor1D s c0 *
            ((∫ z : Fin k → ℝ, ψ₀ z *
              Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))) -
              (∏ i : Fin k, quadPhaseFactor1D s (c' i)) * ψ₀ 0)‖ +
          ‖∫ z : Fin k → ℝ, R₁ z *
            Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c' i / 2) * z i ^ 2) : ℝ) : ℂ))‖ :=
          norm_add_le _ _
      _ ≤ A0 * Ck * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ *
            s ^ (-((k + 1 : ℕ) : ℝ) / 2 - 1) +
          (Ak + Ck) * C₁ * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ *
            s ^ (-((k + 1 : ℕ) : ℝ) / 2 - 1) := add_le_add hterm1 hterm2
      _ = C_tot * schwartzFunctional (4 * (k + 1)) (2 * (k + 1) + 2) φ *
            s ^ (-((k + 1 : ℕ) : ℝ) / 2 - 1) := by dsimp only [C_tot]; ring

end MultidimDiagonalQuadratic

section MultidimQuadraticForm

/-- Pullback of a Schwartz function along a continuous linear equivalence. -/
private noncomputable def compCLESchwartz {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (e : E₁ ≃L[ℝ] E₂) (φ : 𝓢(E₂, ℂ)) : 𝓢(E₁, ℂ) where
  toFun y := φ (e y)
  smooth' := (φ.smooth (⊤ : ℕ∞)).comp e.toContinuousLinearMap.contDiff
  decay' p m := by
    let C_e : ℝ := (1 + ‖(e.symm : E₂ →L[ℝ] E₁)‖) ^ p * (1 + ‖(e : E₁ →L[ℝ] E₂)‖) ^ m
    refine ⟨C_e * schwartzFunctional m p φ, fun y ↦ ?_⟩
    have hit := ContinuousLinearMap.iteratedFDeriv_comp_right (e : E₁ →L[ℝ] E₂)
      ((φ.smooth (⊤ : ℕ∞)).of_le (le_refl (∞ : WithTop ℕ∞))) y (i := m)
      (by simp : (m : WithTop ℕ∞) ≤ ∞)
    change ‖y‖ ^ p * ‖iteratedFDeriv ℝ m ((φ : E₂ → ℂ) ∘ (e : E₁ →L[ℝ] E₂)) y‖ ≤ _
    rw [hit]
    have hprod : (∏ _ : Fin m, ‖(e : E₁ →L[ℝ] E₂)‖) ≤ (1 + ‖(e : E₁ →L[ℝ] E₂)‖) ^ m := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) m
    have hy_le : ‖y‖ ≤ (1 + ‖(e.symm : E₂ →L[ℝ] E₁)‖) * (1 + ‖e y‖) := by
      have h1 : ‖y‖ = ‖(e.symm : E₂ →L[ℝ] E₁) (e y)‖ := by simp
      rw [h1]
      calc ‖(e.symm : E₂ →L[ℝ] E₁) (e y)‖
          ≤ ‖(e.symm : E₂ →L[ℝ] E₁)‖ * ‖e y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (1 + ‖(e.symm : E₂ →L[ℝ] E₁)‖) * (1 + ‖e y‖) := by
            have := norm_nonneg (e y)
            have := norm_nonneg (e.symm : E₂ →L[ℝ] E₁)
            nlinarith
    have hb := norm_iteratedFDeriv_le_schwartzFunctional φ (le_refl m) p (e y)
    calc ‖y‖ ^ p * ‖(iteratedFDeriv ℝ m φ (e y)).compContinuousLinearMap
            fun _ ↦ (e : E₁ →L[ℝ] E₂)‖
        ≤ ((1 + ‖(e.symm : E₂ →L[ℝ] E₁)‖) * (1 + ‖e y‖)) ^ p *
            (‖iteratedFDeriv ℝ m φ (e y)‖ * ∏ _ : Fin m, ‖(e : E₁ →L[ℝ] E₂)‖) := by
          gcongr
          exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ ((1 + ‖(e.symm : E₂ →L[ℝ] E₁)‖) ^ p * (1 + ‖e y‖) ^ p) *
            (‖iteratedFDeriv ℝ m φ (e y)‖ * (1 + ‖(e : E₁ →L[ℝ] E₂)‖) ^ m) := by
          rw [mul_pow]; gcongr
      _ = C_e * ((1 + ‖e y‖) ^ p * ‖iteratedFDeriv ℝ m φ (e y)‖) := by
          dsimp only [C_e]; ring
      _ ≤ C_e * schwartzFunctional m p φ := by gcongr

private lemma schwartzFunctional_compCLESchwartz_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (e : E₁ ≃L[ℝ] E₂) (m p : ℕ) (φ : 𝓢(E₂, ℂ)) :
    schwartzFunctional m p (compCLESchwartz e φ) ≤
      (1 + ‖(e.symm : E₂ →L[ℝ] E₁)‖) ^ p * (1 + ‖(e : E₁ →L[ℝ] E₂)‖) ^ m *
        schwartzFunctional m p φ := by
  let C_e : ℝ := (1 + ‖(e.symm : E₂ →L[ℝ] E₁)‖) ^ p * (1 + ‖(e : E₁ →L[ℝ] E₂)‖) ^ m
  refine ciSup_le fun j ↦ ciSup_le fun y ↦ ?_
  have hit := ContinuousLinearMap.iteratedFDeriv_comp_right (e : E₁ →L[ℝ] E₂)
    ((φ.smooth (⊤ : ℕ∞)).of_le (le_refl (∞ : WithTop ℕ∞))) y (i := j.1)
    (by simp : (j.1 : WithTop ℕ∞) ≤ ∞)
  change (1 + ‖y‖) ^ p *
    ‖iteratedFDeriv ℝ j.1 ((φ : E₂ → ℂ) ∘ (e : E₁ →L[ℝ] E₂)) y‖ ≤ _
  rw [hit]
  have hj : j.1 ≤ m := Nat.le_of_lt_succ j.2
  have h1e : 1 ≤ 1 + ‖(e : E₁ →L[ℝ] E₂)‖ := by linarith [norm_nonneg (e : E₁ →L[ℝ] E₂)]
  have hprod : (∏ _ : Fin j.1, ‖(e : E₁ →L[ℝ] E₂)‖) ≤ (1 + ‖(e : E₁ →L[ℝ] E₂)‖) ^ m := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith) j.1).trans (pow_le_pow_right₀ h1e hj)
  have h1y : 1 + ‖y‖ ≤ (1 + ‖(e.symm : E₂ →L[ℝ] E₁)‖) * (1 + ‖e y‖) := by
    have h1 : ‖y‖ = ‖(e.symm : E₂ →L[ℝ] E₁) (e y)‖ := by simp
    rw [h1]
    have h2 : ‖(e.symm : E₂ →L[ℝ] E₁) (e y)‖ ≤ ‖(e.symm : E₂ →L[ℝ] E₁)‖ * ‖e y‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have := norm_nonneg (e y)
    have := norm_nonneg (e.symm : E₂ →L[ℝ] E₁)
    nlinarith
  have hb := norm_iteratedFDeriv_le_schwartzFunctional φ hj p (e y)
  calc (1 + ‖y‖) ^ p * ‖(iteratedFDeriv ℝ j.1 φ (e y)).compContinuousLinearMap
          fun _ ↦ (e : E₁ →L[ℝ] E₂)‖
      ≤ ((1 + ‖(e.symm : E₂ →L[ℝ] E₁)‖) * (1 + ‖e y‖)) ^ p *
          (‖iteratedFDeriv ℝ j.1 φ (e y)‖ * ∏ _ : Fin j.1, ‖(e : E₁ →L[ℝ] E₂)‖) := by
        gcongr
        exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ((1 + ‖(e.symm : E₂ →L[ℝ] E₁)‖) ^ p * (1 + ‖e y‖) ^ p) *
          (‖iteratedFDeriv ℝ j.1 φ (e y)‖ * (1 + ‖(e : E₁ →L[ℝ] E₂)‖) ^ m) := by
        rw [mul_pow]; gcongr
    _ = C_e * ((1 + ‖e y‖) ^ p * ‖iteratedFDeriv ℝ j.1 φ (e y)‖) := by dsimp only [C_e]; ring
    _ ≤ C_e * schwartzFunctional m p φ := by gcongr

/-- Stationary phase expansion for a nondegenerate symmetric Hessian quadratic form
$x \mapsto \frac{1}{2} \partial^2 g(a)(x, x)$ on a finite-dimensional real inner product space $E$:
$$
\left|\int_E \varphi(x) e^{i s \frac{1}{2}\partial^2 g(a)(x, x)}\,dx -
  \left(\frac{2\pi}{s}\right)^{\dim E / 2} |\det \partial^2 g(a)|^{-1/2}
    e^{i\frac{\pi}{4}\mathrm{sgn} \partial^2 g(a)} \varphi(0)\right|
\le C\, |\varphi|_{4\dim E, 2\dim E + 2}\, s^{-\dim E / 2 - 1}.
$$ -/
theorem quadraticFormStationaryPhase_asymp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} {a : E} (hg : ContDiffAt ℝ 2 g a)
    (hnondeg : (fderiv ℝ (fderiv ℝ g) a).IsInvertible) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : 𝓢(E, ℂ)) {s : ℝ}, 1 ≤ s →
      ‖(∫ x : E, φ x *
          Complex.exp (Complex.I * ((s * ((2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ g) a x x) : ℝ) : ℂ))) -
        ((2 * Real.pi / s : ℝ) : ℂ) ^ ((Module.finrank ℝ E : ℂ) / 2) *
          ((|hessianDet g a| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.pi * (hessianSignature g a : ℝ) / 4 : ℝ) : ℂ)) *
          φ 0‖ ≤
      C * schwartzFunctional (4 * Module.finrank ℝ E) (2 * Module.finrank ℝ E + 2) φ *
        s ^ (-(Module.finrank ℝ E : ℝ) / 2 - 1) := by
  classical
  set k := Module.finrank ℝ E
  let hT := hessianOp_isSymmetric hg
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ E = k)
  let c : Fin k → ℝ := hT.eigenvalues (rfl : Module.finrank ℝ E = k)
  have hc_ne : ∀ i : Fin k, c i ≠ 0 := eigenvalues_ne_zero_of_isInvertible hg hnondeg
  obtain ⟨C_diag, hC_diag_nn, hdiag⟩ := diagonalQuadraticStationaryPhase_asymp hc_ne
  let e : (Fin k → ℝ) ≃L[ℝ] E :=
    ((WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toContinuousLinearEquiv).trans
      b.repr.symm.toContinuousLinearEquiv
  have hmp : MeasurePreserving e volume volume :=
    ((b.measurePreserving_repr_symm).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).symm).congr
      e.continuous.measurable (ae_of_all _ fun _ ↦ rfl)
  let C_e : ℝ := (1 + ‖(e.symm : E →L[ℝ] (Fin k → ℝ))‖) ^ (2 * k + 2) *
    (1 + ‖(e : (Fin k → ℝ) →L[ℝ] E)‖) ^ (4 * k)
  refine ⟨C_diag * C_e, by positivity, fun φ {s} hs ↦ ?_⟩
  have hs_pos : 0 < s := by linarith
  have hquad_diag : ∀ z : Fin k → ℝ,
      (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ g) a (e z) (e z) = ∑ i : Fin k, (c i / 2) * z i ^ 2 := by
    intro z
    have hez : e z = ∑ j : Fin k, z j • b j := by
      calc e z = b.repr.symm (WithLp.toLp 2 z) := rfl
        _ = ∑ j : Fin k, b.repr (b.repr.symm (WithLp.toLp 2 z)) j • b j := (b.sum_repr _).symm
        _ = ∑ j : Fin k, z j • b j := by simp
    have heig : ∀ j : Fin k, (hessianOp g a).toLinearMap (b j) = c j • b j := fun j ↦
      hT.apply_eigenvectorBasis rfl j
    rw [hez, ← TauCeti.inner_hessianOperator_left,
      show TauCeti.hessianOperator g a (∑ j : Fin k, z j • b j) =
        (hessianOp g a).toLinearMap (∑ j : Fin k, z j • b j) from rfl,
      map_sum]
    simp_rw [map_smul, heig, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]
    congr 1 with i
    ring
  have hint_eq : (∫ x : E, φ x *
      Complex.exp (Complex.I * ((s * ((2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ g) a x x) : ℝ) : ℂ))) =
      ∫ z : Fin k → ℝ, (compCLESchwartz e φ) z *
        Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c i / 2) * z i ^ 2) : ℝ) : ℂ)) := by
    rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding (fun x : E ↦ φ x *
      Complex.exp (Complex.I * ((s * ((2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ g) a x x) : ℝ) : ℂ)))]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [Function.comp_apply, compCLESchwartz]
    rw [hquad_diag z]
    rfl
  have hdet_eq : |hessianDet g a| ^ (-1 / 2 : ℝ) = ∏ i : Fin k, |c i| ^ (-1 / 2 : ℝ) := by
    rw [hessianDet_eq_prod_eigenvalues hg, Finset.abs_prod]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _), ih]
  have hsig_eq : (hessianSignature g a : ℝ) = ∑ i : Fin k, (realSignInt (c i) : ℝ) := by
    have hsig_int : hessianSignature g a =
        ((Finset.univ.filter fun i : Fin k ↦ 0 < c i).card : ℤ) -
          ((Finset.univ.filter fun i : Fin k ↦ c i < 0).card : ℤ) :=
      hessianSignature_eq_of_isSymmetric hT
    rw [hsig_int]
    push_cast
    have hsplit_sum : (∑ i : Fin k, (realSignInt (c i) : ℝ)) =
        (∑ i ∈ Finset.univ.filter fun i : Fin k ↦ 0 < c i, (realSignInt (c i) : ℝ)) +
        (∑ i ∈ Finset.univ.filter fun i : Fin k ↦ ¬ 0 < c i, (realSignInt (c i) : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    rw [hsplit_sum, sub_eq_add_neg]
    congr 1
    · have hpos : ∀ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < c i),
          (realSignInt (c i) : ℝ) = 1 := fun i hi ↦ by
        simp [realSignInt_def, (Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hpos, Finset.sum_const, nsmul_eq_mul, mul_one]
    · have hfilter_eq : (Finset.univ.filter fun i : Fin k ↦ ¬ 0 < c i) =
          (Finset.univ.filter fun i : Fin k ↦ c i < 0) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        exact ⟨fun hle ↦ lt_of_le_of_ne hle (hc_ne i), le_of_lt⟩
      rw [hfilter_eq]
      have hneg : ∀ i ∈ Finset.univ.filter (fun i : Fin k ↦ c i < 0),
          (realSignInt (c i) : ℝ) = -1 := fun i hi ↦ by
        have hlt := (Finset.mem_filter.mp hi).2
        simp [realSignInt_def, not_lt.mpr hlt.le, hlt]
      rw [Finset.sum_congr rfl hneg, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hpref_eq : ((2 * Real.pi / s : ℝ) : ℂ) ^ ((k : ℂ) / 2) *
      ((|hessianDet g a| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((Real.pi * (hessianSignature g a : ℝ) / 4 : ℝ) : ℂ)) *
      φ 0 =
      (∏ i : Fin k, quadPhaseFactor1D s (c i)) * (compCLESchwartz e φ) 0 := by
    rw [prod_quadPhaseFactor1D_eq hc_ne hs_pos, hdet_eq, hsig_eq]
    have he0 : (compCLESchwartz e φ) 0 = φ 0 := by
      change φ (e 0) = φ 0
      rw [map_zero]
    rw [he0]
  rw [hint_eq, hpref_eq]
  calc ‖(∫ z : Fin k → ℝ, (compCLESchwartz e φ) z *
          Complex.exp (Complex.I * ((s * (∑ i : Fin k, (c i / 2) * z i ^ 2) : ℝ) : ℂ))) -
        (∏ i : Fin k, quadPhaseFactor1D s (c i)) * (compCLESchwartz e φ) 0‖
      ≤ C_diag * schwartzFunctional (4 * k) (2 * k + 2) (compCLESchwartz e φ) *
          s ^ (-(k : ℝ) / 2 - 1) := hdiag (compCLESchwartz e φ) hs
    _ ≤ C_diag * (C_e * schwartzFunctional (4 * k) (2 * k + 2) φ) *
          s ^ (-(k : ℝ) / 2 - 1) := by
        gcongr
        exact schwartzFunctional_compCLESchwartz_le e (4 * k) (2 * k + 2) φ
    _ = C_diag * C_e * schwartzFunctional (4 * k) (2 * k + 2) φ * s ^ (-(k : ℝ) / 2 - 1) := by ring

end MultidimQuadraticForm

end Papers.arxiv_2210_17413
