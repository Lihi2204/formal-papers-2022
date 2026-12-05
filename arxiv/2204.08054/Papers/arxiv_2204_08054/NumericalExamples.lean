module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana Aragon, Julian Fernandez Bonder,
   Diana Rubio, "Effective numerical computation of $p(x)-$Laplace equations in 2D",
   arXiv:2204.08054v1, https://arxiv.org/abs/2204.08054. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.InfinityEigenvalue
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Variational
public import PaperLib.Analysis.VariableLebesgue.Sobolev
public import Mathlib.LinearAlgebra.Trace

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakToViscosity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Numerical Experiments and Analytical PDE Benchmarks (Section 5)

Formalization of Section 5 (Examples 1–5) of Adriana Aragón, Julián Fernández Bonder, and Diana
Rubio, *Effective numerical computation of $p(x)$-Laplace equations in 2D* (`arXiv:2204.08054v1`),
on `TauCeti` and `PaperLib` Sobolev, variational, and variable-exponent carriers, under
standard Lean axioms:

* **Example 1 (`ex1Domain`, `ex1Sol`)**: On $(0, 1)^2$ ($p > 2$, benchmark $p = 20$), radial
  `ex1Sol p` is classically and weakly $p$-harmonic.
* **Example 2 (`ex2Domain`, `ex2Const`, `ex2Sol`)**: On $(-1/\sqrt{2}, 1/\sqrt{2})^2$ ($p > 1$,
  benchmark $p = 1.1$), `ex2Sol p` has $C^\infty$ flux $-\frac{1}{2}x$, solves $-\Delta_p u = 1$
  off $0$, and solves weak torsion in $\mathscr{D}'$ and $W^{1,p}$.
* **Example 3 (`ex3Domain`, `ex3Exp`, `ex3ExpGlobal`, `ex3Sol`)**: On $(-1, 1)^2$ with
  `ex3ExpGlobal ∈ MemP`, `ex3Sol` has flux $\frac{e}{\sqrt{2}}(1, 1)$ and is $p(x)$-harmonic.
* **Example 4 (`ex4Domain`, `ex4TorsionDual`)**: On $(-1, 1)^2 \subset B(0, 2)$, unique
  existence, energy minimization, and non-vanishing for $-\Delta_p u = 1$ in $W_0^{1,p}$ ($p =
  1.15, 4, 50$).
* **Example 5 (`ex5Domain`, `ex5Exp`, `IsEx5WeakTorsionSol`, `ex5Energy`)**: On $(-2, 2) \times
  (-1, 1)$ with $p \in \{1.2, 4\} \in \mathscr{P}(\mathbb{R}^2)$, equivalence to strict
  minimization of `ex5Energy`, uniqueness, and non-vanishing.

## Source correspondence & errata
* Section 5 (`aragon-bonder-rubio.tex`, lines 383–526): Examples 1–5. Errata: None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2204_08054

/-! ### Common Euclidean plane and weak-divergence helpers -/

section Helpers

/-- Open planar rectangle `(a, b) × (c, d)` in `EuclideanSpace ℝ (Fin 2)`. -/
def rectDomain (a b c d : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d},
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))⟩
/-- Definitional unfolding of `rectDomain`. -/
theorem rectDomain_def (a b c d : ℝ) : (rectDomain a b c d : Set (EuclideanSpace ℝ (Fin 2))) =
    {x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d} := rfl
/-- Membership characterization for `rectDomain`. -/
@[simp, grind =] theorem mem_rectDomain_iff {a b c d : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rectDomain a b c d ↔ x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d := Iff.rfl

private lemma norm_sq_eq_coord_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_rpow_eq_coord_rpow (x : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    ‖x‖ ^ α = (x 0 ^ 2 + x 1 ^ 2) ^ (α / 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul (by positivity)]; congr 1; ring

private lemma toDual_smul_eq (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (c • v) = c • innerSL ℝ v := by
  ext w; simp [InnerProductSpace.toDual_apply_apply]

private lemma trace_smul_id_r2 (c : ℝ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) ((c • ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 2 * c := by
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
    (c • (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) = 2 * c
  rw [map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul, Nat.cast_ofNat,
    mul_comm]

private lemma setIntegral_inner_gradient_testFunction_eq_neg_mul_trace
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffOn ℝ 1 F Ω) {c : ℝ}
    (htr : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ F x) = c) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in Ω, ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
      (-c) * ∫ x in Ω, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
  have hF_weak : HasWeakFDerivOn volume Ω F (fderiv ℝ F) :=
    hasWeakFDerivOn_of_differentiableOn ((hF.continuousOn_fderiv_of_isOpen Ω.isOpen
      le_rfl).locallyIntegrableOn Ω.isOpen.measurableSet) fun x hx ↦
      (hF.differentiableOn one_ne_zero x hx).differentiableAt (Ω.isOpen.mem_nhds hx)
  have hL : ∫ x in Ω, ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
      ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x, F x⟫_ℝ := by
    rw [TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient φ F φ.tsupport_subset]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  have hR_set : ∫ x in Ω, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x =
      ∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)
  have hR_tr : -∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x • LinearMap.trace ℝ
      (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ F x) =
      (-c) * ∫ x, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    · dsimp only [Pi.neg_apply]; rw [htr x hx, smul_eq_mul]; ring
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)]
  rw [hL, hF_weak.integral_inner_gradient_eq_neg_integral_smul_trace φ, hR_tr, ← hR_set]

private lemma trace_fderiv_pLaplaceVec_comp_gradient_of_grad_ne_zero {p : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiffAt ℝ 2 φ x) (hgrad : ∇ φ x ≠ 0) : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (fderiv ℝ (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ φ y)) x) =
      TauCeti.PDE.classicalPLaplacian p φ x := by
  set g := ∇ φ x
  have hpv : HasFDerivAt (TauCeti.PDE.pLaplaceVec p) (TauCeti.PDE.pLaplaceVecDeriv p g) g := by
    rw [show TauCeti.PDE.pLaplaceVec p = (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (p - 2)) •
      (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) from
      funext fun y ↦ by rw [TauCeti.PDE.pLaplaceVec_def]; rfl]
    refine ((TauCeti.hasFDerivAt_norm_rpow_of_ne (p - 2) hgrad).smul
      (hasFDerivAt_id g)).congr_fderiv ?_
    ext v; simp only [TauCeti.PDE.pLaplaceVecDeriv_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_eq_mul, id_eq]; rw [show p - 2 - 2 = p - 4 by ring]
  have hcomp : HasFDerivAt (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ φ y))
      ((TauCeti.PDE.pLaplaceVecDeriv p g).comp (TauCeti.hessianOperator φ x)) x :=
    hpv.comp x hφ.hasFDerivAt_gradient
  set H := TauCeti.hessianOperator φ x
  have hlin : ((TauCeti.PDE.pLaplaceVecDeriv p g).comp H :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      ‖g‖ ^ (p - 2) • (H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
        ((p - 2) * ‖g‖ ^ (p - 4)) •
          (((innerSL ℝ g).comp H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ).smulRight g) := by
    ext v; simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      TauCeti.PDE.pLaplaceVecDeriv_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  rw [hcomp.fderiv, hlin, map_add, map_smul, map_smul, LinearMap.trace_smulRight,
    TauCeti.PDE.classicalPLaplacian_eq_trace_add, TauCeti.PDE.infinityLaplacian_def]
  simp only [smul_eq_mul, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, real_inner_comm g (H g), g, H]

private lemma rect_center_bump_integral_pos (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆ Ω) :
    ∃ φ : 𝓓(Ω, ℝ), 0 < ∫ x in Ω, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : 𝓓(Ω, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, by rw [b.tsupport_eq]; exact hball⟩
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    ball_subset_closedBall.trans <|
      (closedBall_subset_closedBall (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)).trans hball
  have hmono : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x ≤
      ∫ x in Ω, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := setIntegral_mono_set
    (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn
    (Eventually.of_forall fun _ ↦ b.nonneg) hsub.eventuallySubset
  have hball_eq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4),
        (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x =
      (volume (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4))).toReal := by
    rw [setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
        simpa [φ] using b.one_of_mem_closedBall (ball_subset_closedBall hx),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  exact ⟨φ, (ENNReal.toReal_pos (isOpen_ball.measure_pos volume
    (nonempty_ball.mpr (by norm_num))).ne' measure_ball_lt_top.ne).trans_le (hball_eq ▸ hmono)⟩

private lemma closedBall_half_subset_rect {a b c d : ℝ} (ha : a < -(1 / 2)) (hb : 1 / 2 < b)
    (hc : c < -(1 / 2)) (hd : 1 / 2 < d) : closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆
      (rectDomain a b c d : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦ by
  have hx0 := abs_le.mp ((PiLp.norm_apply_le x 0).trans (mem_closedBall_zero_iff.mp hx))
  have hx1 := abs_le.mp ((PiLp.norm_apply_le x 1).trans (mem_closedBall_zero_iff.mp hx))
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end Helpers

/-! ### Example 1: Degenerate planar $p$-harmonic solution ($p > 2$) -/

section Example1

/-- The open unit square domain $\Omega = (0, 1) \times (0, 1) \subset \mathbb{R}^2$. -/
def ex1Domain : Opens (EuclideanSpace ℝ (Fin 2)) := rectDomain 0 1 0 1
/-- Definitional unfolding of `ex1Domain`. -/
theorem ex1Domain_def :
    (ex1Domain : Set (EuclideanSpace ℝ (Fin 2))) = {x | x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1} := rfl
/-- Membership characterization for `ex1Domain`. -/
@[simp, grind =] theorem mem_ex1Domain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex1Domain ↔ x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1 := Iff.rfl
/-- The origin does not belong to `ex1Domain`. -/
theorem zero_notMem_ex1Domain :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ (ex1Domain : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun h ↦ lt_irrefl (0 : ℝ) h.1.1
/-- Every point of `ex1Domain` is nonzero. -/
theorem ne_zero_of_mem_ex1Domain {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (ex1Domain : Set (EuclideanSpace ℝ (Fin 2)))) : x ≠ 0 := by
  rintro rfl; exact zero_notMem_ex1Domain hx

/-- Exact radial solution $u(x) = \|x\|^{(p - 2) / (p - 1)}$ of $-\Delta_p u = 0$. -/
def ex1Sol (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x‖ ^ ((p - 2) / (p - 1))
/-- Definitional unfolding of `ex1Sol`. -/
theorem ex1Sol_def (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Sol p x = ‖x‖ ^ ((p - 2) / (p - 1)) := rfl

/-- Coordinate expression `ex1Sol p x = (x₀^2 + x₁^2)^((p - 2)/(2p - 2))`. -/
theorem ex1Sol_eq_coords (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Sol p x = (x 0 ^ 2 + x 1 ^ 2) ^ ((p - 2) / (2 * p - 2)) := by
  rw [ex1Sol_def, norm_rpow_eq_coord_rpow, show (2 * p - 2 : ℝ) = (p - 1) * 2 by ring,
    div_mul_eq_div_div]

/-- Proportionality between `ex1Sol p` and `radialFundamentalProfile 2 p` ($p \ne 1, 2$). -/
theorem ex1Sol_eq_smul_radialFundamentalProfile {p : ℝ} (hp1 : p ≠ 1) (hp2 : p ≠ 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Sol p x = (-((p - 2) / (p - 1))) * TauCeti.PDE.radialFundamentalProfile 2 p x := by
  rw [ex1Sol_def, TauCeti.PDE.radialFundamentalProfile_def, Nat.cast_ofNat, ← mul_assoc,
    show (-((p - 2) / (p - 1))) * ((p - 1) / ((2 : ℝ) - p)) = 1 by
      field_simp [sub_ne_zero.mpr hp1, sub_ne_zero.mpr hp2.symm]; ring, one_mul]

/-- Smoothness (`C^∞`) of `ex1Sol p` away from `0`. -/
theorem contDiffAt_ex1Sol (p : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ContDiffAt ℝ (∞ : ℕ∞ω) (ex1Sol p) x :=
  (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)

/-- Fréchet derivative of `ex1Sol p` away from `0`. -/
theorem hasFDerivAt_ex1Sol (p : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) : HasFDerivAt
    (ex1Sol p) ((((p - 2) / (p - 1)) * ‖x‖ ^ ((p - 2) / (p - 1) - 2)) • innerSL ℝ x) x :=
  TauCeti.hasFDerivAt_norm_rpow_of_ne ((p - 2) / (p - 1)) hx

/-- Exact classical gradient of `ex1Sol p` away from `0`. -/
theorem gradient_ex1Sol (p : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ∇ (ex1Sol p) x = (((p - 2) / (p - 1)) * ‖x‖ ^ ((p - 2) / (p - 1) - 2)) • x := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  rw [toDual_smul_eq]; exact hasFDerivAt_ex1Sol p hx

/-- Exact $p$-Laplace flux of `ex1Sol p` away from `0` for $p > 2$. -/
theorem pLaplaceVec_gradient_ex1Sol {p : ℝ} (hp : 2 < p) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) : TauCeti.PDE.pLaplaceVec p (∇ (ex1Sol p) x) =
      ((p - 2) / (p - 1)) ^ (p - 1) • (‖x‖ ^ (-2 : ℝ) • x) := by
  have hp1 : 1 < p := by linarith
  have hpos_x : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [gradient_ex1Sol p hx, TauCeti.PDE.pLaplaceVec_smul_of_nonneg hp1 (by positivity) x,
    TauCeti.PDE.pLaplaceVec_def, smul_smul, smul_smul]; congr 1
  rw [Real.mul_rpow (div_nonneg (sub_pos.mpr hp).le (sub_pos.mpr hp1).le)
      (Real.rpow_nonneg hpos_x.le _), ← Real.rpow_mul hpos_x.le, mul_assoc, ← Real.rpow_add hpos_x]
  congr 2; field_simp [(sub_pos.mpr hp1).ne']; ring

private lemma trace_fderiv_inv_norm_sq_smul {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (-2 : ℝ) • y) x) = 0 := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (-2 : ℝ) • y)
      (((-2 : ℝ) * ‖x‖ ^ (-4 : ℝ)) • (innerSL ℝ x).smulRight x +
        ‖x‖ ^ (-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := by
    refine ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-2 : ℝ) hx).smul
      (hasFDerivAt_id x)).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, id_eq, smul_eq_mul, smul_smul]
    rw [show (-2 : ℝ) - 2 = -4 by norm_num, add_comm]
  rw [hd.fderiv]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (((-2 : ℝ) * ‖x‖ ^ (-4 : ℝ)) •
    ((innerSL ℝ x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ).smulRight x) +
    ‖x‖ ^ (-2 : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _)) = 0
  rw [map_add, map_smul, map_smul, LinearMap.trace_smulRight, LinearMap.trace_id,
    finrank_euclideanSpace_fin, smul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  change (-2 : ℝ) * ‖x‖ ^ (-4 : ℝ) * (innerSL ℝ x) x + ‖x‖ ^ (-2 : ℝ) * 2 = 0
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hpow : ‖x‖ ^ (-4 : ℝ) * ‖x‖ ^ 2 = ‖x‖ ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add (norm_pos_iff.mpr hx)]; congr 1; norm_num
  linear_combination (-2 : ℝ) * hpow

/-- Classical divergence of the $p$-Laplace flux of `ex1Sol p` vanishes off `0` ($p > 2$). -/
theorem trace_fderiv_pLaplaceVec_gradient_ex1Sol {p : ℝ} (hp : 2 < p) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (fderiv ℝ (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ (ex1Sol p) y)) x) = 0 := by
  set c : ℝ := ((p - 2) / (p - 1)) ^ (p - 1)
  have hloc : (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ (ex1Sol p) y)) =ᶠ[𝓝 x]
      fun y ↦ c • (‖y‖ ^ (-2 : ℝ) • y) :=
    (eventually_ne_nhds hx).mono fun _ hy ↦ pLaplaceVec_gradient_ex1Sol hp hy
  have hbase : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (-2 : ℝ) • y)
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (-2 : ℝ) • y) x) x :=
    (((TauCeti.hasFDerivAt_norm_rpow_of_ne (-2 : ℝ) hx).smul
      (hasFDerivAt_id x)).differentiableAt).hasFDerivAt
  have hsm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c • (‖y‖ ^ (-2 : ℝ) • y))
      (c • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (-2 : ℝ) • y) x) x :=
    hbase.const_smul c
  rw [hloc.fderiv_eq, hsm.fderiv]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (c • (fderiv ℝ
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (-2 : ℝ) • y) x : _ →ₗ[ℝ] _)) = 0
  rw [map_smul, trace_fderiv_inv_norm_sq_smul hx, smul_zero]

/-- Classical $p$-harmonicity `classicalPLaplacian p (ex1Sol p) x = 0` off `0` ($p > 2$). -/
theorem classicalPLaplacian_ex1Sol_eq_zero {p : ℝ} (hp : 2 < p) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) : TauCeti.PDE.classicalPLaplacian p (ex1Sol p) x = 0 := by
  have hgrad_ne : ∇ (ex1Sol p) x ≠ 0 := by
    rw [gradient_ex1Sol p hx]; exact smul_ne_zero (mul_pos (div_pos (sub_pos.mpr hp)
      (sub_pos.mpr (by linarith))) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _)).ne' hx
  rw [← trace_fderiv_pLaplaceVec_comp_gradient_of_grad_ne_zero ((contDiffAt_ex1Sol p hx).of_le
    (by simp)) hgrad_ne]; exact trace_fderiv_pLaplaceVec_gradient_ex1Sol hp hx

/-- Classical divergence of the $p$-Laplace flux of `ex1Sol p` vanishes on `ex1Domain`. -/
theorem trace_fderiv_pLaplaceVec_gradient_ex1Sol_on_domain {p : ℝ} (hp : 2 < p)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (ex1Domain : Set (EuclideanSpace ℝ (Fin 2)))) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (fderiv ℝ (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ (ex1Sol p) y)) x) = 0 :=
  trace_fderiv_pLaplaceVec_gradient_ex1Sol hp (ne_zero_of_mem_ex1Domain hx)

/-- Weak $p$-harmonicity of `ex1Sol p` on `ex1Domain` for $p > 2$ against $\mathscr{D}(\Omega)$.
-/
theorem weak_pHarmonic_ex1Sol {p : ℝ} (hp : 2 < p) (φ : 𝓓(ex1Domain, ℝ)) :
    ∫ x in ex1Domain, ⟪TauCeti.PDE.pLaplaceVec p (∇ (ex1Sol p) x),
        ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = 0 := by
  have hF_c1 : ContDiffOn ℝ 1 (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ (ex1Sol p) y)) ex1Domain :=
    ContDiffOn.congr (fun y hy ↦ by
      have hy0 := ne_zero_of_mem_ex1Domain hy
      exact ((((contDiffAt_norm ℝ hy0).rpow_const_of_ne (norm_ne_zero_iff.mpr hy0)).smul
        contDiffAt_id).const_smul (((p - 2) / (p - 1)) ^ (p - 1))).contDiffWithinAt)
      fun y hy ↦ pLaplaceVec_gradient_ex1Sol hp (ne_zero_of_mem_ex1Domain hy)
  simpa using setIntegral_inner_gradient_testFunction_eq_neg_mul_trace hF_c1
    (fun _ hx ↦ trace_fderiv_pLaplaceVec_gradient_ex1Sol_on_domain hp hx) φ
/-- Classical $p$-harmonicity of `ex1Sol 20` on `ex1Domain` for $p = 20$. -/
theorem classical_pHarmonic_ex1Sol_twenty {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (ex1Domain : Set (EuclideanSpace ℝ (Fin 2)))) : LinearMap.trace ℝ
      (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ (fun y ↦ TauCeti.PDE.pLaplaceVec 20 (∇ (ex1Sol 20) y))
        x) = 0 ∧ TauCeti.PDE.classicalPLaplacian 20 (ex1Sol 20) x = 0 :=
  ⟨trace_fderiv_pLaplaceVec_gradient_ex1Sol_on_domain (by norm_num) hx,
    classicalPLaplacian_ex1Sol_eq_zero (by norm_num) (ne_zero_of_mem_ex1Domain hx)⟩
/-- Weak $p$-harmonicity of `ex1Sol 20` on `ex1Domain` for $p = 20$. -/
theorem weak_pHarmonic_ex1Sol_twenty (φ : 𝓓(ex1Domain, ℝ)) :
    ∫ x in ex1Domain, ⟪TauCeti.PDE.pLaplaceVec 20 (∇ (ex1Sol 20) x),
        ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = 0 := weak_pHarmonic_ex1Sol (by norm_num) φ

end Example1

/-! ### Example 2: Torsion problem with exact solution ($1 < p$, benchmark $p = 1.1$) -/

section Example2

/-- The open square domain $\Omega = (-1/\sqrt{2}, 1/\sqrt{2})^2 \subset \mathbb{R}^2$. -/
def ex2Domain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  rectDomain (-(1 / Real.sqrt 2)) (1 / Real.sqrt 2) (-(1 / Real.sqrt 2)) (1 / Real.sqrt 2)
/-- Definitional unfolding of `ex2Domain`. -/
theorem ex2Domain_def : (ex2Domain : Set (EuclideanSpace ℝ (Fin 2))) =
    {x | x 0 ∈ Ioo (-(1 / Real.sqrt 2)) (1 / Real.sqrt 2) ∧
         x 1 ∈ Ioo (-(1 / Real.sqrt 2)) (1 / Real.sqrt 2)} := rfl
/-- Membership characterization for `ex2Domain`. -/
@[simp, grind =] theorem mem_ex2Domain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex2Domain ↔
      x 0 ∈ Ioo (-(1 / Real.sqrt 2)) (1 / Real.sqrt 2) ∧
        x 1 ∈ Ioo (-(1 / Real.sqrt 2)) (1 / Real.sqrt 2) := Iff.rfl
/-- The origin lies in `ex2Domain`. -/
theorem zero_mem_ex2Domain :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ (ex2Domain : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h : 0 < 1 / Real.sqrt 2 := one_div_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  exact ⟨⟨neg_lt_zero.mpr h, h⟩, ⟨neg_lt_zero.mpr h, h⟩⟩

/-- `ex2Domain` is contained in `Metric.ball 0 1`. -/
theorem ex2Domain_subset_ball_one :
    (ex2Domain : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ball 0 1 := fun x hx ↦ by
  have hsq : ∀ t : ℝ, t ∈ Ioo (-(1 / Real.sqrt 2)) (1 / Real.sqrt 2) → t ^ 2 < 1 / 2 :=
    fun t ht ↦ by
      have h := pow_lt_pow_left₀ (abs_lt.mpr ht) (abs_nonneg t) two_ne_zero
      rwa [sq_abs, div_pow, one_pow, Real.sq_sqrt zero_le_two] at h
  exact mem_ball_zero_iff.mpr ((sq_lt_sq₀ (norm_nonneg x) zero_le_one).mp
    (by rw [norm_sq_eq_coord_sq]; linarith [hsq _ hx.1, hsq _ hx.2]))

/-- `ex2Domain` has finite Lebesgue measure. -/
theorem ex2Domain_measure_lt_top : volume (ex2Domain : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
  (measure_mono ex2Domain_subset_ball_one).trans_lt measure_ball_lt_top

/-- Exact torsion prefactor $c_p = \frac{p - 1}{p} 2^{-1/(p - 1)}$. -/
def ex2Const (p : ℝ) : ℝ := ((p - 1) / p) * (2 : ℝ) ^ (-(1 / (p - 1)))
/-- Definitional unfolding of `ex2Const`. -/
theorem ex2Const_def (p : ℝ) : ex2Const p = ((p - 1) / p) * (2 : ℝ) ^ (-(1 / (p - 1))) := rfl
/-- Positivity of `ex2Const p` for $p > 1$. -/
theorem ex2Const_pos {p : ℝ} (hp : 1 < p) : 0 < ex2Const p :=
  mul_pos (div_pos (sub_pos.mpr hp) (zero_lt_one.trans hp)) (Real.rpow_pos_of_pos zero_lt_two _)

/-- Exact torsion solution $u(x) = c_p (1 - \|x\|^{p/(p - 1)})$ of $-\Delta_p u = 1$. -/
def ex2Sol (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ex2Const p * (1 - ‖x‖ ^ (p / (p - 1)))
/-- Definitional unfolding of `ex2Sol`. -/
theorem ex2Sol_def (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex2Sol p x = ex2Const p * (1 - ‖x‖ ^ (p / (p - 1))) := rfl

/-- Coordinate expression `ex2Sol p x = ex2Const p * (1 - (x₀^2 + x₁^2)^(p/(2p - 2)))`. -/
theorem ex2Sol_eq_coords (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex2Sol p x = ex2Const p * (1 - (x 0 ^ 2 + x 1 ^ 2) ^ (p / (2 * p - 2))) := by
  rw [ex2Sol_def, norm_rpow_eq_coord_rpow, show (2 * p - 2 : ℝ) = (p - 1) * 2 by ring,
    div_mul_eq_div_div]

/-- Strict positivity of `ex2Sol p` on `ex2Domain` for $p > 1$. -/
theorem ex2Sol_pos_on_domain {p : ℝ} (hp : 1 < p) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (ex2Domain : Set (EuclideanSpace ℝ (Fin 2)))) : 0 < ex2Sol p x :=
  mul_pos (ex2Const_pos hp) (sub_pos.mpr (Real.rpow_lt_one (norm_nonneg x)
    (mem_ball_zero_iff.mp (ex2Domain_subset_ball_one hx))
    (div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp))))

/-- Global Fréchet differentiability of `ex2Sol p` everywhere on $\mathbb{R}^2$ ($p > 1$). -/
theorem hasFDerivAt_ex2Sol {p : ℝ} (hp : 1 < p) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (ex2Sol p)
      ((-(2 : ℝ) ^ (-(1 / (p - 1))) * ‖x‖ ^ (p / (p - 1) - 2)) • innerSL ℝ x) x := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hd_sub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖y‖ ^ (p / (p - 1)))
      (-(((p / (p - 1)) * ‖x‖ ^ (p / (p - 1) - 2)) • innerSL ℝ x)) x := by
    simpa only [zero_sub] using (hasFDerivAt_const (1 : ℝ) x).fun_sub
      (hasFDerivAt_norm_rpow x ((one_lt_div hp1).mpr (by linarith)))
  refine (hd_sub.const_mul (ex2Const p)).congr_fderiv ?_
  rw [smul_neg, ← neg_smul, smul_smul]; congr 1
  rw [ex2Const_def]; field_simp [hp1.ne', (zero_lt_one.trans hp).ne']

/-- Global $C^1$ regularity of `ex2Sol p` on $\mathbb{R}^2$ for $p > 1$. -/
theorem contDiff_one_ex2Sol {p : ℝ} (hp : 1 < p) : ContDiff ℝ 1 (ex2Sol p) := contDiff_const.mul
  (contDiff_const.sub (contDiff_norm_rpow ((one_lt_div (sub_pos.mpr hp)).mpr (by linarith))))

/-- Smoothness (`C^∞`) of `ex2Sol p` away from `0`. -/
theorem contDiffAt_ex2Sol_of_ne (p : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ContDiffAt ℝ (∞ : ℕ∞ω) (ex2Sol p) x := contDiffAt_const.mul
  (contDiffAt_const.sub ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)))

/-- Exact gradient of `ex2Sol p` everywhere on $\mathbb{R}^2$ ($p > 1$). -/
theorem gradient_ex2Sol {p : ℝ} (hp : 1 < p) (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (ex2Sol p) x = (-(2 : ℝ) ^ (-(1 / (p - 1))) * ‖x‖ ^ (p / (p - 1) - 2)) • x := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  rw [toDual_smul_eq]; exact hasFDerivAt_ex2Sol hp x

/-- Global flux identity $J_p(\nabla u(x)) = -\frac{1}{2} x$ on $\mathbb{R}^2$ ($p > 1$). -/
theorem pLaplaceVec_gradient_ex2Sol {p : ℝ} (hp : 1 < p) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pLaplaceVec p (∇ (ex2Sol p) x) = (-(1 / 2 : ℝ)) • x := by
  rw [gradient_ex2Sol hp x]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hpos_x : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set c : ℝ := (2 : ℝ) ^ (-(1 / (p - 1))) * ‖x‖ ^ (p / (p - 1) - 2)
    rw [neg_mul, neg_smul, TauCeti.PDE.pLaplaceVec_neg, TauCeti.PDE.pLaplaceVec_smul_of_nonneg hp
      (by positivity : 0 ≤ c) x, TauCeti.PDE.pLaplaceVec_def, smul_smul, ← neg_smul]; congr 1
    have h2 : ((2 : ℝ) ^ (-(1 / (p - 1)))) ^ (p - 1) = 1 / 2 := by
      rw [← Real.rpow_mul zero_le_two, show -(1 / (p - 1)) * (p - 1) = -1 by
        field_simp [hp1.ne'], Real.rpow_neg_one, one_div]
    have hxpow : (‖x‖ ^ (p / (p - 1) - 2)) ^ (p - 1) * ‖x‖ ^ (p - 2) = 1 := by
      rw [← Real.rpow_mul hpos_x.le, ← Real.rpow_add hpos_x, show (p / (p - 1) - 2) * (p - 1) +
        (p - 2) = 0 by field_simp [hp1.ne']; ring, Real.rpow_zero]
    rw [show c = (2 : ℝ) ^ (-(1 / (p - 1))) * ‖x‖ ^ (p / (p - 1) - 2) from rfl, Real.mul_rpow
      (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hpos_x.le _), mul_assoc, hxpow, h2,
      mul_one]

/-- The $p$-Laplace flux of `ex2Sol p` is globally $C^\infty$ on $\mathbb{R}^2$ ($p > 1$). -/
theorem contDiff_pLaplaceVec_gradient_ex2Sol {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun x ↦ TauCeti.PDE.pLaplaceVec p (∇ (ex2Sol p) x)) := by
  rw [show (fun x ↦ TauCeti.PDE.pLaplaceVec p (∇ (ex2Sol p) x)) = fun x : EuclideanSpace ℝ (Fin 2)
    ↦ (-(1 / 2 : ℝ)) • x from funext (pLaplaceVec_gradient_ex2Sol hp)]
  exact contDiff_id.const_smul (-(1 / 2 : ℝ))

/-- Everywhere on $\mathbb{R}^2$, $-\mathrm{div}(J_p(\nabla u))(x) = 1$ ($p > 1$). -/
theorem neg_trace_fderiv_pLaplaceVec_gradient_ex2Sol {p : ℝ} (hp : 1 < p)
    (x : EuclideanSpace ℝ (Fin 2)) : -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (fderiv ℝ (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ (ex2Sol p) y)) x) = 1 := by
  have heq : (fun y ↦ TauCeti.PDE.pLaplaceVec p (∇ (ex2Sol p) y)) = fun y : EuclideanSpace ℝ (Fin 2)
    ↦ (-(1 / 2 : ℝ)) • y := funext (pLaplaceVec_gradient_ex2Sol hp)
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (-(1 / 2 : ℝ)) • y)
      ((-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
    (hasFDerivAt_id x).const_smul (-(1 / 2 : ℝ))
  rw [heq, hd.fderiv, trace_smul_id_r2]; norm_num

/-- Away from `0`, $-\Delta_p u(x) = 1$ holds classically for `ex2Sol p` ($p > 1$). -/
theorem neg_classicalPLaplacian_ex2Sol {p : ℝ} (hp : 1 < p) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) : -TauCeti.PDE.classicalPLaplacian p (ex2Sol p) x = 1 := by
  have hgrad_ne : ∇ (ex2Sol p) x ≠ 0 := by
    rw [gradient_ex2Sol hp x]
    exact smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Real.rpow_pos_of_pos zero_lt_two _).ne')
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _).ne') hx
  rw [← trace_fderiv_pLaplaceVec_comp_gradient_of_grad_ne_zero ((contDiffAt_ex2Sol_of_ne p hx).of_le
    (by simp)) hgrad_ne]; exact neg_trace_fderiv_pLaplaceVec_gradient_ex2Sol hp x

/-- Weak torsion identity for `ex2Sol p` on `ex2Domain` against $\mathscr{D}(\mathrm{ex2Domain})$.
-/
theorem weak_torsion_ex2Sol {p : ℝ} (hp : 1 < p) (φ : 𝓓(ex2Domain, ℝ)) :
    ∫ x in ex2Domain, ⟪TauCeti.PDE.pLaplaceVec p (∇ (ex2Sol p) x),
        ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
      ∫ x in ex2Domain, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := by
  simpa using setIntegral_inner_gradient_testFunction_eq_neg_mul_trace
    ((contDiff_pLaplaceVec_gradient_ex2Sol hp).of_le (by simp)).contDiffOn
    (fun x _ ↦ neg_eq_iff_eq_neg.mp (neg_trace_fderiv_pLaplaceVec_gradient_ex2Sol hp x)) φ

/-- Weak Sobolev torsion realization for `1 < p < ∞`: `ex2Sol p.toReal` lies in
$W^{1,p}(\mathrm{ex2Domain})$ and satisfies the weak torsion identity against $W_0^{1,p}$. -/
theorem exists_w1p_ex2Sol_weak_torsion {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ (⊤ : ℝ≥0∞)) : ∃ u : W1p volume ex2Domain p,
      W1p.value u =ᵐ[volume.restrict ex2Domain] ex2Sol p.toReal ∧
      W1p.gradient u =ᵐ[volume.restrict ex2Domain] ∇ (ex2Sol p.toReal) ∧
      ∀ w : W1p0 volume ex2Domain p, TauCeti.PDE.pLaplacePairing u (w : W1p volume ex2Domain p) =
        ∫ x in ex2Domain, W1p.value (w : W1p volume ex2Domain p) x := by
  have hp_real : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  obtain ⟨u, hval, hgrad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := ex2Domain) (p := p) isOpen_univ
    (contDiff_one_ex2Sol hp_real).contDiffOn (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (ex2Domain_subset_ball_one.trans ball_subset_closedBall) (subset_univ _)
  refine ⟨u, hval, hgrad, fun w ↦ ?_⟩
  let _ : IsFiniteMeasure (volume.restrict (ex2Domain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.mpr ex2Domain_measure_lt_top.ne
  let q := ENNReal.conjExponent p
  let _ : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  let Ψ : W1p volume ex2Domain p →L[ℝ] ℝ := TauCeti.PDE.pLaplacePairingL hp1 hp_top u -
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (ex2Domain : Set
      (EuclideanSpace ℝ (Fin 2)))) q p (Lp.const q (volume.restrict (ex2Domain :
        Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ))).comp W1p.valueL
  have hΨ : ∀ v : W1p volume ex2Domain p, Ψ v = TauCeti.PDE.pLaplacePairing u v -
      ∫ x in ex2Domain, W1p.value v x := fun v ↦ by
    simp only [Ψ, sub_apply, TauCeti.PDE.pLaplacePairingL_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.lpPairing_eq_integral, W1p.valueL_apply]
    congr 1; refine integral_congr_ae ((Lp.coeFn_const q _ (1 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Function.const_apply, ContinuousLinearMap.mul_apply', one_mul]
  have htest : ∀ φ : 𝓓(ex2Domain, ℝ), Ψ (W1p.ofTestFunctionₗ volume ex2Domain p φ) = 0 :=
    fun φ ↦ by
      have hL : TauCeti.PDE.pLaplacePairing u (W1p.ofTestFunctionₗ volume ex2Domain p φ) =
          ∫ x in ex2Domain, ⟪TauCeti.PDE.pLaplaceVec p.toReal (∇ (ex2Sol p.toReal) x),
            ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ := by
        rw [TauCeti.PDE.pLaplacePairing_def, W1p.gradient_ofTestFunctionₗ]
        refine integral_congr_ae ?_
        filter_upwards [hgrad, gradientTestFunctionLp_apply_ae p φ] with x hx1 hx2; rw [hx1, hx2]
      rw [hΨ, hL, integral_congr_ae (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := p) φ),
        weak_torsion_ex2Sol hp_real φ, sub_self]
  exact eq_of_sub_eq_zero ((hΨ _).symm.trans
    (w1p0Submodule_subset_of_isClosed (ContinuousLinearMap.isClosed_ker Ψ) htest w.2))
/-- Classical torsion benchmark for $p = 1.1 = 11/10$. -/
theorem classical_torsion_ex2Sol_elevenTenths :
    (∀ x : EuclideanSpace ℝ (Fin 2), -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (fderiv ℝ (fun y ↦ TauCeti.PDE.pLaplaceVec (11 / 10) (∇ (ex2Sol (11 / 10)) y)) x) = 1) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
      -TauCeti.PDE.classicalPLaplacian (11 / 10) (ex2Sol (11 / 10)) x = 1) :=
  ⟨fun x ↦ neg_trace_fderiv_pLaplaceVec_gradient_ex2Sol (by norm_num) x,
   fun _ hx ↦ neg_classicalPLaplacian_ex2Sol (by norm_num) hx⟩
/-- Weak torsion benchmark on `ex2Domain` for $p = 1.1 = 11/10$. -/
theorem weak_torsion_ex2Sol_elevenTenths (φ : 𝓓(ex2Domain, ℝ)) :
    ∫ x in ex2Domain, ⟪TauCeti.PDE.pLaplaceVec (11 / 10) (∇ (ex2Sol (11 / 10)) x),
        ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
      ∫ x in ex2Domain, (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x := weak_torsion_ex2Sol (by norm_num) φ

end Example2

/-! ### Example 3: Smooth variable-exponent $p(x)$-harmonic solution -/

section Example3

open MeasureTheory.VariableLebesgue

/-- The open square domain $\Omega = (-1, 1) \times (-1, 1) \subset \mathbb{R}^2$. -/
def ex3Domain : Opens (EuclideanSpace ℝ (Fin 2)) := rectDomain (-1) 1 (-1) 1
/-- Definitional unfolding of `ex3Domain`. -/
theorem ex3Domain_def : (ex3Domain : Set (EuclideanSpace ℝ (Fin 2))) =
    {x | x 0 ∈ Ioo (-1) 1 ∧ x 1 ∈ Ioo (-1) 1} := rfl
/-- Membership characterization for `ex3Domain`. -/
@[simp, grind =] theorem mem_ex3Domain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex3Domain ↔ x 0 ∈ Ioo (-1) 1 ∧ x 1 ∈ Ioo (-1) 1 := Iff.rfl

/-- Variable exponent $p(x, y) = 1 + \left(\frac{x + y}{2} + 2\right)^{-1}$. -/
def ex3Exp (x : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 + ((x 0 + x 1) / 2 + 2)⁻¹
/-- Definitional unfolding of `ex3Exp`. -/
theorem ex3Exp_def (x : EuclideanSpace ℝ (Fin 2)) : ex3Exp x = 1 + ((x 0 + x 1) / 2 + 2)⁻¹ := rfl

/-- On `ex3Domain`, `ex3Exp` satisfies $4/3 < p(x) < 2$. -/
theorem ex3Exp_bounds_on_domain {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (ex3Domain : Set (EuclideanSpace ℝ (Fin 2)))) : 4 / 3 < ex3Exp x ∧ ex3Exp x < 2 := by
  have ht_lo : 1 < (x 0 + x 1) / 2 + 2 := by linarith [hx.1.1, hx.2.1]
  have hinv_lo : 1 / 3 < ((x 0 + x 1) / 2 + 2)⁻¹ := by
    rw [one_div]; exact inv_strictAnti₀ (by linarith) (by linarith [hx.1.2, hx.2.2])
  rw [ex3Exp_def]; exact ⟨by linarith, by linarith [inv_lt_one_of_one_lt₀ ht_lo]⟩

/-- Globally bounded clamped extension of `ex3Exp` in $\mathscr{P}(\mathbb{R}^2)$. -/
def ex3ExpGlobal (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + (max (-1) (min 1 ((x 0 + x 1) / 2)) + 2)⁻¹
/-- Definitional unfolding of `ex3ExpGlobal`. -/
theorem ex3ExpGlobal_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex3ExpGlobal x = 1 + (max (-1) (min 1 ((x 0 + x 1) / 2)) + 2)⁻¹ := rfl

/-- `ex3ExpGlobal` agrees with `ex3Exp` everywhere on `ex3Domain`. -/
theorem ex3ExpGlobal_eq_on_domain {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (ex3Domain : Set (EuclideanSpace ℝ (Fin 2)))) : ex3ExpGlobal x = ex3Exp x := by
  rw [ex3ExpGlobal_def, ex3Exp_def, min_eq_right (by linarith [hx.1.2, hx.2.2]),
    max_eq_right (by linarith [hx.1.1, hx.2.1])]

/-- Global uniform bounds $4/3 \le \mathrm{ex3ExpGlobal}(x) \le 2$ on $\mathbb{R}^2$. -/
theorem ex3ExpGlobal_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    4 / 3 ≤ ex3ExpGlobal x ∧ ex3ExpGlobal x ≤ 2 := by
  have ht_lo : 1 ≤ max (-1 : ℝ) (min 1 ((x 0 + x 1) / 2)) + 2 := by
    linarith [le_max_left (-1 : ℝ) (min 1 ((x 0 + x 1) / 2))]
  have hinv_lo : 1 / 3 ≤ (max (-1 : ℝ) (min 1 ((x 0 + x 1) / 2)) + 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by linarith)
      (by linarith [max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 ((x 0 + x 1) / 2))])
  rw [ex3ExpGlobal_def]; exact ⟨by linarith, by linarith [inv_le_one_of_one_le₀ ht_lo]⟩

/-- Membership of `ex3ExpGlobal` in $\mathscr{P}(\mathbb{R}^2)$. -/
theorem ex3ExpGlobal_memP : MemP ex3ExpGlobal := by
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      max (-1 : ℝ) (min 1 ((x 0 + x 1) / 2)) + 2) := (continuous_const.max (continuous_const.min
    ((((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).add
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).div_const 2)))).add continuous_const
  refine ⟨(continuous_const.add (hc.inv₀ fun x ↦ by
      linarith [le_max_left (-1 : ℝ) (min 1 ((x 0 + x 1) / 2))])).measurable,
    ?_, ⟨2, by rintro _ ⟨x, rfl⟩; exact (ex3ExpGlobal_bounds x).2⟩⟩
  rw [expInfUniv_eq_sInf_range]; exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4 / 3)
    (le_csInf (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact (ex3ExpGlobal_bounds x).1))

/-- Global infimum `expInfUniv ex3ExpGlobal = 4 / 3`. -/
theorem expInfUniv_ex3ExpGlobal : expInfUniv ex3ExpGlobal = 4 / 3 := by
  rw [expInfUniv_eq_sInf_range]; exact le_antisymm
    (csInf_le ⟨4 / 3, by rintro _ ⟨x, rfl⟩; exact (ex3ExpGlobal_bounds x).1⟩ ⟨!₂[1, 1], by
      rw [ex3ExpGlobal_def]; change 1 + (max (-1) (min 1 ((1 + 1) / 2)) + 2)⁻¹ = 4 / 3; norm_num⟩)
    (le_csInf (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact (ex3ExpGlobal_bounds x).1))

/-- Global supremum `expSupUniv ex3ExpGlobal = 2`. -/
theorem expSupUniv_ex3ExpGlobal : expSupUniv ex3ExpGlobal = 2 := by
  rw [expSupUniv_eq_sSup_range]; exact le_antisymm
    (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact (ex3ExpGlobal_bounds x).2))
    (le_csSup ⟨2, by rintro _ ⟨x, rfl⟩; exact (ex3ExpGlobal_bounds x).2⟩ ⟨!₂[-1, -1], by
      rw [ex3ExpGlobal_def]; change 1 + (max (-1) (min 1 (((-1 : ℝ) + -1) / 2)) + 2)⁻¹ = 2
      norm_num⟩)

/-- Exact $p(x)$-harmonic solution $u(x, y) = \sqrt{2} e^2 (e^{(x + y)/2} - 1)$. -/
def ex3Sol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt 2 * Real.exp 2 * (Real.exp ((x 0 + x 1) / 2) - 1)
/-- Definitional unfolding of `ex3Sol`. -/
theorem ex3Sol_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex3Sol x = Real.sqrt 2 * Real.exp 2 * (Real.exp ((x 0 + x 1) / 2) - 1) := rfl

private lemma inner_one_one (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪(!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ = x 0 + x 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp
private lemma norm_vec2_one_one : ‖(!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt (‖(1 : ℝ)‖ ^ 2 + ‖(1 : ℝ)‖ ^ 2) = Real.sqrt 2; norm_num

/-- Global smoothness (`C^∞`) of `ex3Sol` on $\mathbb{R}^2$. -/
theorem contDiff_ex3Sol : ContDiff ℝ (∞ : ℕ∞ω) ex3Sol := by
  rw [show ex3Sol = fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt 2 * Real.exp 2 *
    (Real.exp ((1 / 2 : ℝ) * innerSL ℝ (!₂[(1 : ℝ), 1]) x) - 1) by
    ext x; rw [ex3Sol_def, innerSL_apply_apply, inner_one_one]; ring_nf]
  exact contDiff_const.mul
    (((contDiff_const.mul (innerSL ℝ (!₂[(1 : ℝ), 1])).contDiff).exp).sub contDiff_const)

/-- Exact Fréchet derivative of `ex3Sol` everywhere on $\mathbb{R}^2$. -/
theorem hasFDerivAt_ex3Sol (x : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt ex3Sol
    (((Real.exp 2 * Real.exp ((x 0 + x 1) / 2)) / Real.sqrt 2) • innerSL ℝ (!₂[(1 : ℝ), 1])) x := by
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 + y 1) / 2)
      ((1 / 2 : ℝ) • innerSL ℝ (!₂[(1 : ℝ), 1])) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 + y 1) / 2) =
      ((1 / 2 : ℝ) • innerSL ℝ (!₂[(1 : ℝ), 1]) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) from by
      ext y; simp [inner_one_one, div_eq_inv_mul]]; exact ContinuousLinearMap.hasFDerivAt _
  refine (((hlin.exp).sub_const 1).const_mul (Real.sqrt 2 * Real.exp 2)).congr_fderiv ?_
  rw [smul_smul, smul_smul]; congr 1
  have hsq : Real.sqrt 2 * (1 / 2) = (Real.sqrt 2)⁻¹ := by
    field_simp; rw [Real.sq_sqrt zero_le_two]
  calc Real.sqrt 2 * Real.exp 2 * Real.exp ((x 0 + x 1) / 2) * (1 / 2)
      = Real.exp 2 * Real.exp ((x 0 + x 1) / 2) * (Real.sqrt 2 * (1 / 2)) := by ring
    _ = Real.exp 2 * Real.exp ((x 0 + x 1) / 2) * (Real.sqrt 2)⁻¹ := by rw [hsq]
    _ = (Real.exp 2 * Real.exp ((x 0 + x 1) / 2)) / Real.sqrt 2 := (div_eq_mul_inv _ _).symm

/-- Exact gradient of `ex3Sol` everywhere on $\mathbb{R}^2$. -/
theorem gradient_ex3Sol (x : EuclideanSpace ℝ (Fin 2)) : ∇ ex3Sol x =
    ((Real.exp 2 * Real.exp ((x 0 + x 1) / 2)) / Real.sqrt 2) • !₂[(1 : ℝ), 1] := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  rw [toDual_smul_eq]; exact hasFDerivAt_ex3Sol x

/-- Exact gradient norm $\|\nabla \mathrm{ex3Sol}(x)\| = \exp((x_0 + x_1)/2 + 2)$. -/
theorem norm_gradient_ex3Sol (x : EuclideanSpace ℝ (Fin 2)) :
    ‖∇ ex3Sol x‖ = Real.exp ((x 0 + x 1) / 2 + 2) := by
  rw [gradient_ex3Sol, norm_smul, Real.norm_of_nonneg (by positivity), norm_vec2_one_one,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne', ← Real.exp_add, add_comm 2]

/-- Exact constant $p(x)$-Laplace flux $\frac{e}{\sqrt{2}}(1, 1)$ off $(x_0+x_1)/2 + 2 = 0$. -/
theorem pLaplaceVec_gradient_ex3Sol {x : EuclideanSpace ℝ (Fin 2)} (hx : (x 0 + x 1) / 2 + 2 ≠ 0) :
    TauCeti.PDE.pLaplaceVec (ex3Exp x) (∇ ex3Sol x) =
      (Real.exp 1 / Real.sqrt 2) • !₂[(1 : ℝ), 1] := by
  set t : ℝ := (x 0 + x 1) / 2 + 2
  rw [TauCeti.PDE.pLaplaceVec_def, norm_gradient_ex3Sol, gradient_ex3Sol, smul_smul]; congr 1
  have hmul : (Real.exp t) ^ (ex3Exp x - 2) * Real.exp t = (Real.exp t) ^ (ex3Exp x - 1) := by
    rw [← Real.rpow_add_one (Real.exp_pos t).ne']; congr 1; ring
  have hval : (Real.exp t) ^ (ex3Exp x - 1) = Real.exp 1 := by
    rw [ex3Exp_def, show (1 + t⁻¹) - 1 = t⁻¹ by ring, Real.rpow_def_of_pos (Real.exp_pos t),
      Real.log_exp, mul_inv_cancel₀ hx]
  calc (Real.exp t) ^ (ex3Exp x - 2) * ((Real.exp 2 * Real.exp ((x 0 + x 1) / 2)) / Real.sqrt 2)
      = ((Real.exp t) ^ (ex3Exp x - 2) * Real.exp t) / Real.sqrt 2 := by
        rw [← Real.exp_add, add_comm 2]; ring
    _ = Real.exp 1 / Real.sqrt 2 := by rw [hmul, hval]

/-- On `ex3Domain`, the $p(x)$-Laplace flux of `ex3Sol` is constant $\frac{e}{\sqrt{2}}(1, 1)$. -/
theorem pLaplaceVec_gradient_ex3Sol_on_domain {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (ex3Domain : Set (EuclideanSpace ℝ (Fin 2)))) : TauCeti.PDE.pLaplaceVec
      (ex3Exp x) (∇ ex3Sol x) = (Real.exp 1 / Real.sqrt 2) • !₂[(1 : ℝ), 1] :=
  pLaplaceVec_gradient_ex3Sol (by linarith [hx.1.1, hx.2.1])

/-- Classical divergence of $J_{p(\cdot)}(\nabla \mathrm{ex3Sol})$ vanishes on `ex3Domain`. -/
theorem trace_fderiv_pLaplaceVec_gradient_ex3Sol_on_domain {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (ex3Domain : Set (EuclideanSpace ℝ (Fin 2)))) : LinearMap.trace ℝ
      (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ (fun y ↦ TauCeti.PDE.pLaplaceVec (ex3Exp y)
      (∇ ex3Sol y)) x) = 0 := by
  have hloc : (fun y ↦ TauCeti.PDE.pLaplaceVec (ex3Exp y) (∇ ex3Sol y)) =ᶠ[𝓝 x]
      fun _ ↦ (Real.exp 1 / Real.sqrt 2) • !₂[(1 : ℝ), 1] := by
    filter_upwards [ex3Domain.isOpen.mem_nhds hx] with y hy
    exact pLaplaceVec_gradient_ex3Sol_on_domain hy
  rw [hloc.fderiv_eq, fderiv_const_apply]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (0 : _ →ₗ[ℝ] _) = 0; exact map_zero _

/-- Weak $p(x)$-harmonicity of `ex3Sol` on `ex3Domain` against $\mathscr{D}(\mathrm{ex3Domain})$.
-/
theorem weak_pxHarmonic_ex3Sol (φ : 𝓓(ex3Domain, ℝ)) :
    ∫ x in ex3Domain, ⟪TauCeti.PDE.pLaplaceVec (ex3Exp x) (∇ ex3Sol x),
        ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = 0 := by
  simpa using setIntegral_inner_gradient_testFunction_eq_neg_mul_trace
    (contDiffOn_const.congr fun _ hy ↦ pLaplaceVec_gradient_ex3Sol_on_domain hy)
    (fun _ hx ↦ trace_fderiv_pLaplaceVec_gradient_ex3Sol_on_domain hx) φ
/-- Weak $p(x)$-harmonicity of `ex3Sol` on `ex3Domain` using `ex3ExpGlobal`. -/
theorem weak_pxHarmonic_ex3Sol_global (φ : 𝓓(ex3Domain, ℝ)) :
    ∫ x in ex3Domain, ⟪TauCeti.PDE.pLaplaceVec (ex3ExpGlobal x) (∇ ex3Sol x),
        ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = 0 := by
  have hcon : EqOn (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (ex3ExpGlobal x) (∇ ex3Sol x),
        ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (ex3Exp x)
        (∇ ex3Sol x), ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ) ex3Domain := fun x hx ↦ by
    dsimp only; rw [ex3ExpGlobal_eq_on_domain hx]
  rw [setIntegral_congr_fun ex3Domain.isOpen.measurableSet hcon, weak_pxHarmonic_ex3Sol φ]

end Example3

/-! ### Example 4: Homogeneous Dirichlet torsion problem ($1 < p < \infty$) -/

section Example4

/-- The open square domain $\Omega = (-1, 1)^2 \subset \mathbb{R}^2$. -/
def ex4Domain : Opens (EuclideanSpace ℝ (Fin 2)) := ex3Domain
/-- Definitional unfolding of `ex4Domain`. -/
theorem ex4Domain_def : ex4Domain = ex3Domain := rfl
/-- Membership characterization for `ex4Domain`. -/
@[simp, grind =] theorem mem_ex4Domain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex4Domain ↔ x 0 ∈ Ioo (-1) 1 ∧ x 1 ∈ Ioo (-1) 1 := Iff.rfl
/-- `ex4Domain` is contained in `Metric.ball 0 2`. -/
theorem ex4Domain_subset_ball_two :
    (ex4Domain : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ball 0 2 := fun x hx ↦ by
  have hsq : ∀ t : ℝ, t ∈ Ioo (-1 : ℝ) 1 → t ^ 2 < 1 := fun t ht ↦ by
    simpa [sq_abs] using pow_lt_pow_left₀ (abs_lt.mpr ht) (abs_nonneg t) two_ne_zero
  exact mem_ball_zero_iff.mpr ((sq_lt_sq₀ (norm_nonneg x) zero_le_two).mp
    (by rw [norm_sq_eq_coord_sq]; linarith [hsq _ hx.1, hsq _ hx.2]))
/-- `ex4Domain` has finite Lebesgue measure. -/
theorem ex4Domain_measure_lt_top : volume (ex4Domain : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
  (measure_mono ex4Domain_subset_ball_two).trans_lt measure_ball_lt_top
/-- `ex4Domain` supports the $p$-Poincaré inequality with constant `4` ($1 \le p \le \infty$). -/
theorem ex4_supportsPPoincare (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TauCeti.PDE.SupportsPPoincare volume ex4Domain p 4 := by
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using TauCeti.PDE.supportsPPoincare_of_subset_ball
    (Ω := ex4Domain) (p := p) zero_le_two ex4Domain_subset_ball_two

/-- Continuous linear functional on $W_0^{1,p}(\mathrm{ex4Domain})$ representing $f = 1$. -/
def ex4TorsionDual (p : ℝ≥0∞) [Fact (1 ≤ p)] : StrongDual ℝ (W1p0 volume ex4Domain p) :=
  let _ : IsFiniteMeasure (volume.restrict (ex4Domain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.mpr ex4Domain_measure_lt_top.ne
  let q := ENNReal.conjExponent p
  let _ : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (ex4Domain :
    Set (EuclideanSpace ℝ (Fin 2)))) q p (Lp.const q (volume.restrict (ex4Domain :
      Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ))).comp
    (W1p.valueL.comp (w1p0Submodule volume ex4Domain p).subtypeL)
/-- Definitional unfolding of `ex4TorsionDual`. -/
theorem ex4TorsionDual_def (p : ℝ≥0∞) [Fact (1 ≤ p)] : ex4TorsionDual p =
    let _ : IsFiniteMeasure (volume.restrict (ex4Domain : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict.mpr ex4Domain_measure_lt_top.ne
    let q := ENNReal.conjExponent p
    let _ : q.HolderConjugate p := ENNReal.HolderConjugate.symm
    let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (ex4Domain :
      Set (EuclideanSpace ℝ (Fin 2)))) q p (Lp.const q (volume.restrict (ex4Domain :
        Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ))).comp
      (W1p.valueL.comp (w1p0Submodule volume ex4Domain p).subtypeL) := rfl
/-- Evaluation formula `ex4TorsionDual p w = ∫ x in ex4Domain, W1p.value w x`. -/
@[simp, grind =] theorem ex4TorsionDual_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : W1p0 volume ex4Domain p) :
    ex4TorsionDual p w = ∫ x in ex4Domain, W1p.value (w : W1p volume ex4Domain p) x := by
  let _ : IsFiniteMeasure (volume.restrict (ex4Domain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.mpr ex4Domain_measure_lt_top.ne
  let q := ENNReal.conjExponent p; dsimp only [ex4TorsionDual]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.lpPairing_eq_integral, Submodule.subtypeL_apply, W1p.valueL_apply]
  refine integral_congr_ae ((Lp.coeFn_const q _ (1 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only; rw [hx, Function.const_apply, ContinuousLinearMap.mul_apply', one_mul]

/-- Unique weak homogeneous Dirichlet solution to $-\Delta_p u = 1$ on `ex4Domain`. -/
theorem existsUnique_ex4_torsionSol {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ (⊤ : ℝ≥0∞)) : ∃! u : W1p volume ex4Domain p,
      TauCeti.PDE.IsWeakPLaplaceDirichletSol 0 (ex4TorsionDual p) u :=
  TauCeti.PDE.existsUnique_isWeakPLaplaceDirichletSol_of_subset_ball hp1 hp_top zero_le_two
    ex4Domain_subset_ball_two 0 (ex4TorsionDual p)

/-- Unique solvability of the Example 4 torsion problem in $W_0^{1,p}(\mathrm{ex4Domain})$. -/
theorem existsUnique_ex4_torsionSol_w1p0 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ (⊤ : ℝ≥0∞)) : ∃! u : W1p0 volume ex4Domain p, ∀ w : W1p0 volume ex4Domain p,
      TauCeti.PDE.pLaplacePairing (u : W1p volume ex4Domain p) (w : W1p volume ex4Domain p) =
        ∫ x in ex4Domain, W1p.value (w : W1p volume ex4Domain p) x := by
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_ex4_torsionSol hp1 hp_top
  exact ⟨⟨u, by simpa using hu.sub_mem⟩, fun w ↦ by simpa using hu.pairing_eq w, fun v hv ↦
    Subtype.ext (hu_uniq (v : W1p volume ex4Domain p)
      (TauCeti.PDE.isWeakPLaplaceDirichletSol_iff.mpr ⟨by simp, fun w ↦ by simpa using hv w⟩))⟩

/-- Variational energy-minimization characterization for Example 4 in $W_0^{1,p}$. -/
theorem existsUnique_ex4_torsionSol_min {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ (⊤ : ℝ≥0∞)) : ∃! u : W1p volume ex4Domain p,
      u ∈ w1p0Submodule volume ex4Domain p ∧ IsMinOn (TauCeti.PDE.pDirichletAction
        (0 : W1p volume ex4Domain p) (ex4TorsionDual p)) (w1p0Submodule volume ex4Domain p) u := by
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_ex4_torsionSol hp1 hp_top
  have hset : {v : W1p volume ex4Domain p | v - 0 ∈ w1p0Submodule volume ex4Domain p} =
      (w1p0Submodule volume ex4Domain p : Set (W1p volume ex4Domain p)) := by ext v; simp
  have hmin := (TauCeti.PDE.isWeakPLaplaceDirichletSol_iff_isMinOn hp1 hp_top).mp hu
  rw [sub_zero, hset] at hmin; exact ⟨u, hmin, fun v hv ↦ hu_uniq v
    ((TauCeti.PDE.isWeakPLaplaceDirichletSol_iff_isMinOn hp1 hp_top).mpr
      (by simpa [hset] using hv))⟩

/-- Non-degeneracy: the unique Example 4 torsion solution is nonzero in $W^{1,p}$. -/
theorem ne_zero_of_isWeakPLaplaceDirichletSol_ex4 {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : W1p volume ex4Domain p} (hu : TauCeti.PDE.IsWeakPLaplaceDirichletSol 0
      (ex4TorsionDual p) u) : u ≠ 0 := by
  obtain ⟨φ, hφ_pos⟩ := rect_center_bump_integral_pos ex4Domain
    (closedBall_half_subset_rect (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  intro hu0; have hpair := hu.pairing_eq ⟨W1p.ofTestFunctionₗ volume ex4Domain p φ,
    W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  rw [hu0, TauCeti.PDE.pLaplacePairing_zero_left, ex4TorsionDual_apply,
    integral_congr_ae (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := p) φ)] at hpair
  linarith

/-- The benchmark exponent $p = 1.15 = 23 / 20$ in `ℝ≥0∞`. -/
def ex4P115 : ℝ≥0∞ := 23 / 20
/-- Definitional unfolding of `ex4P115`. -/
theorem ex4P115_def : ex4P115 = 23 / 20 := rfl
/-- Real value `ex4P115.toReal = 1.15`. -/
theorem ex4P115_toReal : ex4P115.toReal = 1.15 := by
  rw [ex4P115_def, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]; norm_num
/-- `Fact (1 ≤ ex4P115)` instance. -/
instance instFactOneLeEx4P115 : Fact (1 ≤ ex4P115) := ⟨by rw [ex4P115_def,
  ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]; norm_num⟩
/-- The benchmark exponent $p = 4$ in `ℝ≥0∞`. -/
def ex4P4 : ℝ≥0∞ := 4
/-- Definitional unfolding of `ex4P4`. -/
theorem ex4P4_def : ex4P4 = 4 := rfl
/-- `Fact (1 ≤ ex4P4)` instance. -/
instance instFactOneLeEx4P4 : Fact (1 ≤ ex4P4) := ⟨by rw [ex4P4_def]; norm_num⟩
/-- The benchmark exponent $p = 50$ in `ℝ≥0∞`. -/
def ex4P50 : ℝ≥0∞ := 50
/-- Definitional unfolding of `ex4P50`. -/
theorem ex4P50_def : ex4P50 = 50 := rfl
/-- `Fact (1 ≤ ex4P50)` instance. -/
instance instFactOneLeEx4P50 : Fact (1 ≤ ex4P50) := ⟨by rw [ex4P50_def]; norm_num⟩

/-- Unique weak Dirichlet torsion solution on `ex4Domain` for $p = 1.15$. -/
theorem existsUnique_ex4_torsionSol_p115 : ∃! u : W1p volume ex4Domain ex4P115,
    TauCeti.PDE.IsWeakPLaplaceDirichletSol 0 (ex4TorsionDual ex4P115) u :=
  existsUnique_ex4_torsionSol (by rw [ex4P115_def, ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num))
    (Or.inl ENNReal.ofNat_ne_top)]; norm_num)
    (by rw [ex4P115_def]; exact ENNReal.div_ne_top ENNReal.ofNat_ne_top (by norm_num))
/-- Unique weak Dirichlet torsion solution on `ex4Domain` for $p = 4$. -/
theorem existsUnique_ex4_torsionSol_p4 : ∃! u : W1p volume ex4Domain ex4P4,
    TauCeti.PDE.IsWeakPLaplaceDirichletSol 0 (ex4TorsionDual ex4P4) u :=
  existsUnique_ex4_torsionSol (by rw [ex4P4_def]; norm_num) (by rw [ex4P4_def]; norm_num)
/-- Unique weak Dirichlet torsion solution on `ex4Domain` for $p = 50$. -/
theorem existsUnique_ex4_torsionSol_p50 : ∃! u : W1p volume ex4Domain ex4P50,
    TauCeti.PDE.IsWeakPLaplaceDirichletSol 0 (ex4TorsionDual ex4P50) u :=
  existsUnique_ex4_torsionSol (by rw [ex4P50_def]; norm_num) (by rw [ex4P50_def]; norm_num)

end Example4

/-! ### Example 5: Discontinuous variable-exponent torsion problem -/

section Example5

open MeasureTheory.VariableLebesgue

/-- The open rectangular domain $\Omega = (-2, 2) \times (-1, 1) \subset \mathbb{R}^2$. -/
def ex5Domain : Opens (EuclideanSpace ℝ (Fin 2)) := rectDomain (-2) 2 (-1) 1
/-- Definitional unfolding of `ex5Domain`. -/
theorem ex5Domain_def : (ex5Domain : Set (EuclideanSpace ℝ (Fin 2))) =
    {x | x 0 ∈ Ioo (-2) 2 ∧ x 1 ∈ Ioo (-1) 1} := rfl
/-- Membership characterization for `ex5Domain`. -/
@[simp, grind =] theorem mem_ex5Domain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex5Domain ↔ x 0 ∈ Ioo (-2) 2 ∧ x 1 ∈ Ioo (-1) 1 := Iff.rfl

/-- Exact Lebesgue measure of `ex5Domain`: `volume (ex5Domain : Set _) = 8`. -/
theorem ex5Domain_measure_eq : volume (ex5Domain : Set (EuclideanSpace ℝ (Fin 2))) = 8 := by
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    ex5Domain.isOpen.measurableSet.nullMeasurableSet]
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
        (ex5Domain : Set (EuclideanSpace ℝ (Fin 2))) =
      Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Ioo (-2 : ℝ) 2 else Ioo (-1 : ℝ) 1 := by
    ext x; simp only [Set.mem_preimage, SetLike.mem_coe, mem_ex5Domain_iff, Set.mem_pi,
      Set.mem_univ, forall_true_left, Fin.forall_fin_two]; simp
  rw [hpre, MeasureTheory.volume_pi_pi, Fin.prod_univ_two]; simp [Real.volume_Ioo]; norm_num
/-- `ex5Domain` has finite Lebesgue measure. -/
theorem ex5Domain_measure_lt_top : volume (ex5Domain : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ := by
  rw [ex5Domain_measure_eq]; exact ENNReal.ofNat_lt_top

/-- Discontinuous exponent $p(x, y) = 1.2$ for $x \le 0$ and $4$ for $x > 0$. -/
def ex5Exp (x : EuclideanSpace ℝ (Fin 2)) : ℝ := if x 0 ≤ 0 then 6 / 5 else 4
/-- Definitional unfolding of `ex5Exp`. -/
theorem ex5Exp_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex5Exp x = if x 0 ≤ 0 then 6 / 5 else 4 := rfl
/-- Borel measurability of `ex5Exp`. -/
theorem ex5Exp_measurable : Measurable ex5Exp := Measurable.ite
  (isClosed_Iic.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).measurableSet
  measurable_const measurable_const
/-- Exact range `Set.range ex5Exp = {6 / 5, 4}`. -/
theorem ex5Exp_range : Set.range ex5Exp = {6 / 5, 4} := by
  ext r; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, ex5Exp_def]; split_ifs <;> simp, fun h ↦ ?_⟩
  rcases h with rfl | rfl
  · exact ⟨0, by simp [ex5Exp_def]⟩
  · exact ⟨!₂[1, 0], by rw [ex5Exp_def]; change (if (1 : ℝ) ≤ 0 then 6 / 5 else 4) = 4; norm_num⟩
/-- Global infimum `expInfUniv ex5Exp = 6 / 5`. -/
theorem expInfUniv_ex5Exp : expInfUniv ex5Exp = 6 / 5 := by
  rw [expInfUniv_eq_sInf_range, ex5Exp_range, csInf_pair]; norm_num
/-- Global supremum `expSupUniv ex5Exp = 4`. -/
theorem expSupUniv_ex5Exp : expSupUniv ex5Exp = 4 := by
  rw [expSupUniv_eq_sSup_range, ex5Exp_range, csSup_pair]; norm_num
/-- Membership of `ex5Exp` in $\mathscr{P}(\mathbb{R}^2)$. -/
theorem ex5Exp_memP : MemP ex5Exp := ⟨ex5Exp_measurable, by rw [expInfUniv_ex5Exp]; norm_num,
  ⟨4, by rw [ex5Exp_range]; rintro r (rfl | rfl) <;> norm_num⟩⟩
/-- `Fact (MemP1 ex5Exp)` instance for `W1px0 ex5Exp`. -/
instance instFactMemP1Ex5Exp : Fact (MemP1 ex5Exp) := ⟨ex5Exp_memP.memP1⟩

/-- Weak formulation of $-\Delta_{p(\cdot)} u = 1$ in $W_0^{1,p(\cdot)}(\mathrm{ex5Domain})$. -/
def IsEx5WeakTorsionSol (u : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top) : Prop :=
  ∀ v : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top, ∫ x in ex5Domain,
      ⟪TauCeti.PDE.pLaplaceVec (ex5Exp x) (W1px0.gradient u x), W1px0.gradient v x⟫_ℝ =
    ∫ x in ex5Domain, W1px0.value v x
/-- Definitional unfolding of `IsEx5WeakTorsionSol`. -/
theorem isEx5WeakTorsionSol_def (u : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top) :
    IsEx5WeakTorsionSol u ↔ ∀ v : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top,
      ∫ x in ex5Domain, ⟪TauCeti.PDE.pLaplaceVec (ex5Exp x) (W1px0.gradient u x),
          W1px0.gradient v x⟫_ℝ = ∫ x in ex5Domain, W1px0.value v x := Iff.rfl
/-- Equivalence characterizing `IsEx5WeakTorsionSol u`. -/
@[grind =] theorem isEx5WeakTorsionSol_iff
    {u : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top} : IsEx5WeakTorsionSol u ↔
      ∀ v : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top, ∫ x in ex5Domain,
        ⟪TauCeti.PDE.pLaplaceVec (ex5Exp x) (W1px0.gradient u x), W1px0.gradient v x⟫_ℝ =
          ∫ x in ex5Domain, W1px0.value v x := Iff.rfl

/-- Variable-exponent torsion energy $I(v) = \mathcal{E}_{p(\cdot)}(v) - \int_\Omega v$. -/
def ex5Energy (v : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top) : ℝ :=
  varEnergy ex5Exp ex5Domain (W1px0.gradient v) - ∫ x in ex5Domain, W1px0.value v x
/-- Definitional unfolding of `ex5Energy`. -/
theorem ex5Energy_def (v : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top) : ex5Energy v =
    varEnergy ex5Exp ex5Domain (W1px0.gradient v) - ∫ x in ex5Domain, W1px0.value v x := rfl
/-- Integrability of `W1px0.value v` on `ex5Domain`. -/
theorem integrable_ex5_value (v : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top) :
    Integrable (W1px0.value v) (volume.restrict ex5Domain) :=
  MeasureTheory.L1.integrable_coeFn (TauCeti.W1p.value v.1.1)
/-- Integrability of the variable-exponent $p(\cdot)$-Laplace pairing integrand on `ex5Domain`. -/
theorem integrable_ex5_pairing (u v : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top) : Integrable
    (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (ex5Exp x) (W1px0.gradient u x), W1px0.gradient v x⟫_ℝ)
    (volume.restrict ex5Domain) := integrable_inner_pLaplaceVec_of_memVarLpVec ex5Exp_memP
  (W1px0.memVarLpVec_gradient u) (W1px0.memVarLpVec_gradient v)

private lemma w1px0_gradient_sub_ae (u v : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top) :
    W1px0.gradient (u - v) =ᵐ[volume.restrict ex5Domain] W1px0.gradient u - W1px0.gradient v := by
  change (TauCeti.W1p.gradient (u.1.1 - v.1.1) : _ → _) =ᵐ[volume.restrict ex5Domain] _
  rw [TauCeti.W1p.gradient_sub]; exact Lp.coeFn_sub _ _

/-- Variational equivalence: `u` solves `IsEx5WeakTorsionSol` iff `u` minimizes `ex5Energy`. -/
theorem isEx5WeakTorsionSol_iff_isMinOn {u : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top} :
    IsEx5WeakTorsionSol u ↔ ∀ v : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top,
      ex5Energy u ≤ ex5Energy v := by
  constructor
  · intro hu v
    have hconv := varEnergy_convex_ineq ex5Exp_memP
      (W1px0.memVarLpVec_gradient u) (W1px0.memVarLpVec_gradient v)
    have hpair_ae : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (ex5Exp x) (W1px0.gradient u x),
          W1px0.gradient v x - W1px0.gradient u x⟫_ℝ) =ᵐ[volume.restrict ex5Domain] fun x ↦
        ⟪TauCeti.PDE.pLaplaceVec (ex5Exp x) (W1px0.gradient u x), W1px0.gradient (v - u) x⟫_ℝ :=
      (w1px0_gradient_sub_ae v u).mono fun x hx ↦ by dsimp only; rw [hx, Pi.sub_apply]
    have hval_ae : W1px0.value (v - u) =ᵐ[volume.restrict ex5Domain]
        W1px0.value v - W1px0.value u := TauCeti.W1p.value_sub_ae v.1.1 u.1.1
    have hval_sub : ∫ x in ex5Domain, W1px0.value (v - u) x = (∫ x in ex5Domain,
        W1px0.value v x) - ∫ x in ex5Domain, W1px0.value u x := by
      rw [integral_congr_ae hval_ae]
      exact integral_sub (integrable_ex5_value v) (integrable_ex5_value u)
    rw [integral_congr_ae hpair_ae, hu (v - u), hval_sub] at hconv
    rw [ex5Energy_def, ex5Energy_def]; linarith
  · intro hmin w
    have hline : (fun t : ℝ ↦ ex5Energy (u + t • w)) = fun t : ℝ ↦
        varEnergy ex5Exp ex5Domain (fun x ↦ W1px0.gradient u x + t • W1px0.gradient w x) -
          ((∫ x in ex5Domain, W1px0.value u x) + t * ∫ x in ex5Domain, W1px0.value w x) := by
      funext t; rw [ex5Energy_def]
      have ha : W1px0.gradient (u + t • w) =ᵐ[volume.restrict ex5Domain]
          W1px0.gradient u + W1px0.gradient (t • w) := by
        change (TauCeti.W1p.gradient (u.1.1 + (t • w).1.1) : _ → _) =ᵐ[_] _
        rw [TauCeti.W1p.gradient_add]; exact Lp.coeFn_add _ _
      have hs : W1px0.gradient (t • w) =ᵐ[volume.restrict ex5Domain] t • W1px0.gradient w := by
        change (TauCeti.W1p.gradient (t • w.1.1) : _ → _) =ᵐ[_] _
        rw [← TauCeti.W1p.gradientL_apply (t • w.1.1), map_smul, TauCeti.W1p.gradientL_apply]
        exact Lp.coeFn_smul t _
      have hg_add : W1px0.gradient (u + t • w) =ᵐ[volume.restrict ex5Domain]
          fun x ↦ W1px0.gradient u x + t • W1px0.gradient w x :=
        ha.trans (EventuallyEq.add EventuallyEq.rfl hs)
      have hv_ae : W1px0.value (u + t • w) =ᵐ[volume.restrict ex5Domain]
          fun x ↦ W1px0.value u x + t * W1px0.value w x := (TauCeti.W1p.value_add_ae u.1.1
        (t • w).1.1).trans (EventuallyEq.add EventuallyEq.rfl (TauCeti.W1p.value_smul_ae t w.1.1))
      have hvar_eq : varEnergy ex5Exp ex5Domain (W1px0.gradient (u + t • w)) = varEnergy ex5Exp
          ex5Domain (fun x ↦ W1px0.gradient u x + t • W1px0.gradient w x) := by
        rw [varEnergy_def, varEnergy_def]
        exact integral_congr_ae (hg_add.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [hvar_eq, integral_congr_ae hv_ae, integral_add (integrable_ex5_value u)
        ((integrable_ex5_value w).const_mul t), integral_const_mul]
    have hd : HasDerivAt (fun t : ℝ ↦ ex5Energy (u + t • w)) ((∫ x in ex5Domain,
        ⟪TauCeti.PDE.pLaplaceVec (ex5Exp x) (W1px0.gradient u x), W1px0.gradient w x⟫_ℝ) -
        ∫ x in ex5Domain, W1px0.value w x) 0 := by
      rw [hline]; exact (hasDerivAt_varEnergy_line ex5Exp_memP (W1px0.memVarLpVec_gradient u)
        (W1px0.memVarLpVec_gradient w)).sub (by simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const
        (∫ x in ex5Domain, W1px0.value w x)).const_add (∫ x in ex5Domain, W1px0.value u x))
    have hlocmin : IsLocalMin (fun t : ℝ ↦ ex5Energy (u + t • w)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by simpa using hmin (u + t • w)
    linarith [hlocmin.hasDerivAt_eq_zero hd]

/-- Uniqueness of solutions to `IsEx5WeakTorsionSol`. -/
theorem IsEx5WeakTorsionSol.eq {u₁ u₂ : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top}
    (h₁ : IsEx5WeakTorsionSol u₁) (h₂ : IsEx5WeakTorsionSol u₂) : u₁ = u₂ := by
  have hint1 := integrable_ex5_pairing u₁ (u₁ - u₂)
  have hint2 := integrable_ex5_pairing u₂ (u₁ - u₂)
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (ex5Exp x)
    (W1px0.gradient u₁ x) - TauCeti.PDE.pLaplaceVec (ex5Exp x) (W1px0.gradient u₂ x),
    W1px0.gradient u₁ x - W1px0.gradient u₂ x⟫_ℝ
  have hφ_ae : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec (ex5Exp x) (W1px0.gradient u₁ x),
      W1px0.gradient (u₁ - u₂) x⟫_ℝ - ⟪TauCeti.PDE.pLaplaceVec (ex5Exp x) (W1px0.gradient u₂ x),
      W1px0.gradient (u₁ - u₂) x⟫_ℝ) =ᵐ[volume.restrict ex5Domain] φ :=
    (w1px0_gradient_sub_ae u₁ u₂).mono fun x hx ↦ by dsimp only [φ]; rw [hx, Pi.sub_apply,
      inner_sub_left]
  have hint_zero : ∫ x in ex5Domain, φ x = 0 := by
    rw [← integral_congr_ae hφ_ae, integral_sub hint1 hint2,
      (h₁ (u₁ - u₂)).trans (h₂ (u₁ - u₂)).symm, sub_self]
  have hgrad_ae : W1px0.gradient u₁ =ᵐ[volume.restrict ex5Domain] W1px0.gradient u₂ :=
    ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦
      TauCeti.PDE.inner_pLaplaceVec_sub_nonneg (ex5Exp_memP.one_lt x) _ _)
      ((hint1.sub hint2).congr hφ_ae)).mp hint_zero).mono fun x hx ↦
      (TauCeti.PDE.inner_pLaplaceVec_sub_eq_zero_iff (ex5Exp_memP.one_lt x)).mp hx
  have hgrad_zero : TauCeti.W1p.gradient (u₁ - u₂).1.1 = 0 := by
    apply Lp.ext; filter_upwards [w1px0_gradient_sub_ae u₁ u₂, hgrad_ae,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 1
        (volume.restrict (ex5Domain : Set (EuclideanSpace ℝ (Fin 2))))] with x hx1 hx2 hx3
    change W1px0.gradient (u₁ - u₂) x = _; rw [hx1, Pi.sub_apply, hx2, sub_self, hx3, Pi.zero_apply]
  have hw1p0 : (u₁ - u₂).1.1 ∈ TauCeti.w1p0Submodule volume ex5Domain 1 := by
    have hmem := w1px0Submodule_subset_of_isClosed ((TauCeti.w1p0Submodule volume ex5Domain
      1).isClosed.preimage (W1px.toW1p1L ex5Domain_measure_lt_top).continuous) (fun φ ↦ by
      change W1px.toW1p1L ex5Domain_measure_lt_top (W1px.ofTestFunctionₗ ex5Exp ex5Domain
        ex5Domain_measure_lt_top φ) ∈ TauCeti.w1p0Submodule volume ex5Domain 1
      rw [W1px.toW1p1L_ofTestFunctionₗ]; exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
      (u₁ - u₂).2
    simpa [W1px.toW1p1L_apply] using hmem
  have hval_norm : ‖TauCeti.W1p.value (u₁ - u₂).1.1‖ = 0 := by
    have hle := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab
      (fun _ hx ↦ ⟨(mem_ex5Domain_iff.mp hx).1.1.le, (mem_ex5Domain_iff.mp hx).1.2.le⟩) hw1p0
    rw [hgrad_zero, norm_zero, mul_zero] at hle; exact le_antisymm hle (norm_nonneg _)
  have hval_eq : TauCeti.W1p.value (u₁ - u₂).1.1 =
      TauCeti.W1p.value (0 : TauCeti.W1p volume ex5Domain 1) := by
    rw [norm_eq_zero.mp hval_norm, ← TauCeti.W1p.valueL_apply, map_zero]
  exact sub_eq_zero.mp (W1px0.ext (W1px.ext_value hval_eq))
/-- Strict energy minimization for `IsEx5WeakTorsionSol`: `v ≠ u → ex5Energy u < ex5Energy v`. -/
theorem ex5Energy_lt_of_ne {u v : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top}
    (hu : IsEx5WeakTorsionSol u) (hne : v ≠ u) : ex5Energy u < ex5Energy v := by
  by_contra hle; exact hne (IsEx5WeakTorsionSol.eq (isEx5WeakTorsionSol_iff_isMinOn.mpr
    fun w ↦ (le_of_not_gt hle).trans (isEx5WeakTorsionSol_iff_isMinOn.mp hu w)) hu)
/-- Non-degeneracy: `0` is not a solution of `IsEx5WeakTorsionSol`. -/
theorem not_isEx5WeakTorsionSol_zero :
    ¬ IsEx5WeakTorsionSol (0 : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top) := by
  intro h0
  obtain ⟨φ, hφ_pos⟩ := rect_center_bump_integral_pos ex5Domain
    (closedBall_half_subset_rect (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hpair := h0 (W1px0.ofTestFunctionₗ ex5Exp ex5Domain ex5Domain_measure_lt_top φ)
  have hgrad0 : W1px0.gradient (0 : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top) =ᵐ[
      volume.restrict (ex5Domain : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
    change (TauCeti.W1p.gradient (0 : TauCeti.W1p volume ex5Domain 1) : _ → _) =ᵐ[_] 0
    rw [← TauCeti.W1p.gradientL_apply, map_zero]
    exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 1
      (volume.restrict (ex5Domain : Set (EuclideanSpace ℝ (Fin 2))))
  have hlhs0 : ∫ x in ex5Domain, ⟪TauCeti.PDE.pLaplaceVec (ex5Exp x) (W1px0.gradient
      (0 : W1px0 ex5Exp ex5Domain ex5Domain_measure_lt_top) x), W1px0.gradient
      (W1px0.ofTestFunctionₗ ex5Exp ex5Domain ex5Domain_measure_lt_top φ) x⟫_ℝ = 0 :=
    integral_eq_zero_of_ae (hgrad0.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx ⊢; rw [hx, TauCeti.PDE.pLaplaceVec_zero, inner_zero_left])
  rw [hlhs0, integral_congr_ae (W1px0.value_ofTestFunctionₗ_ae φ)] at hpair; linarith

end Example5

end Papers.arxiv_2204_08054
