module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loc H. Nguyen, Huong T. Vu, "Reconstructing
   a space-dependent source term via the quasi-reversibility method", arXiv:2210.09112,
   https://arxiv.org/abs/2210.09112, DOI: https://doi.org/10.1090/conm/784/15755. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Trace
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Global Carleman Estimate for the Euclidean Laplacian on $W_0^{2,2}(\Omega)$

Formalization of the global Carleman inequality for the Euclidean Laplacian on $W_0^{2,2}(\Omega)$
on bounded open domains $\Omega \subset \mathbb{R}^d$, used to establish the $H^1(\Omega)^N$
coercivity bound in `Papers.arxiv_2210_09112.CarlemanCoercivity` and Section 4 of
Loc H. Nguyen and Huong T. T. Vu,
*Reconstructing a space-dependent source term via the quasi-reversibility method*
(arXiv:2210.09112), proved purely under standard Lean axioms.

## Main declarations

* **Carleman weight phase and domain slab bounds**:
  * `Papers.arxiv_2210_09112.carlemanDir`: first standard unit coordinate direction
    $e_0 \in \mathbb{R}^d$ ($d \ge 1$).
  * `Papers.arxiv_2210_09112.carlemanPhase`, `Papers.arxiv_2210_09112.carlemanWeightDeriv`:
    strictly convex exponential-quadratic Carleman phase
    $\phi_\lambda(x) = \lambda((x_0 - x_{\min}) + (x_0 - x_{\min})^2)$ and its axial derivative
    $\psi_\lambda(x) = \lambda(1 + 2(x_0 - x_{\min}))$.
  * `Papers.arxiv_2210_09112.exists_slab_bounds_of_isBounded`: axial slab bounds
    $x_{\min} \le x_0 \le x_{\min} + R$ on any bounded domain $\Omega \subset \mathbb{R}^d$.
* **Smooth compactly supported Carleman identity and inequality**:
  * `Papers.arxiv_2210_09112.carlemanConj`, `Papers.arxiv_2210_09112.carlemanSymmOp`,
    `Papers.arxiv_2210_09112.carlemanAntiOp`: Carleman conjugation $v = e^{\phi_\lambda}\varphi$
    and symmetric/antisymmetric decomposition $e^{\phi_\lambda}\Delta\varphi = S v + A v$.
  * `Papers.arxiv_2210_09112.two_mul_integral_carlemanSymmOp_mul_carlemanAntiOp`: exact
    integration-by-parts identity
    $2 \int (Sv)(Av)\,dx = 8\lambda \int (\partial_0 v)^2\,dx
    + 8\lambda \int \psi_\lambda^2 v^2\,dx$.
  * `Papers.arxiv_2210_09112.carleman_estimate_testFunction`: weighted Carleman inequality on
    $\mathcal{D}(\Omega, \mathbb{R})$.
* **Closure extension to $W_0^{2,2}(\Omega)$**:
  * `Papers.arxiv_2210_09112.carleman_estimate_wkp0`: extension of the weighted Carleman
    inequality to `TauCeti.Wkp0 volume Ω 2 2`.

## Source correspondence

Corresponds to `LocNguyenR1.tex` (Section 4, lines 564–668).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian Topology

namespace Papers.arxiv_2210_09112

/-! ### Section 1: Axial Slab Bounds and Carleman Weight Phase -/

section CarlemanWeight

/-- First standard unit basis vector $e_0 \in \mathbb{R}^d$ for $d \ge 1$. -/
def carlemanDir (d : ℕ) (hd : 0 < d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, hd⟩ 1

/-- Definitional unfolding of `carlemanDir`. -/
theorem carlemanDir_def (d : ℕ) (hd : 0 < d) :
    carlemanDir d hd = EuclideanSpace.single ⟨0, hd⟩ 1 := by rfl

/-- The first standard unit direction has Euclidean norm `1`. -/
@[simp]
theorem norm_carlemanDir (d : ℕ) (hd : 0 < d) : ‖carlemanDir d hd‖ = 1 := by
  simp [carlemanDir]

/-- Inner product with `carlemanDir` on the right extracts the `0`-th coordinate. -/
@[simp]
theorem inner_carlemanDir_right {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, carlemanDir d hd⟫_ℝ = x ⟨0, hd⟩ := by
  simp [carlemanDir, EuclideanSpace.inner_single_right]

/-- Inner product with `carlemanDir` on the left extracts the `0`-th coordinate. -/
@[simp]
theorem inner_carlemanDir_left {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪carlemanDir d hd, x⟫_ℝ = x ⟨0, hd⟩ := by
  rw [real_inner_comm, inner_carlemanDir_right]

/-- Strictly convex quadratic Carleman weight exponent
$\phi_\lambda(x) = \lambda ((x_0 - x_{\min}) + (x_0 - x_{\min})^2)$. -/
def carlemanPhase {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam * ((x ⟨0, hd⟩ - xmin) + (x ⟨0, hd⟩ - xmin) ^ 2)

/-- Function-level unfolding of `carlemanPhase`. -/
theorem carlemanPhase_def {d : ℕ} (hd : 0 < d) (xmin lam : ℝ) :
    carlemanPhase hd xmin lam =
      fun x ↦ lam * ((x ⟨0, hd⟩ - xmin) + (x ⟨0, hd⟩ - xmin) ^ 2) := by rfl

/-- Pointwise evaluation of `carlemanPhase`. -/
@[grind =]
theorem carlemanPhase_apply {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    carlemanPhase hd xmin lam x = lam * ((x ⟨0, hd⟩ - xmin) + (x ⟨0, hd⟩ - xmin) ^ 2) := by rfl

/-- Axial derivative $\psi_\lambda(x) = \partial_0 \phi_\lambda(x)
= \lambda (1 + 2(x_0 - x_{\min}))$ of the Carleman phase. -/
def carlemanWeightDeriv {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  lam * (1 + 2 * (x ⟨0, hd⟩ - xmin))

/-- Function-level unfolding of `carlemanWeightDeriv`. -/
theorem carlemanWeightDeriv_def {d : ℕ} (hd : 0 < d) (xmin lam : ℝ) :
    carlemanWeightDeriv hd xmin lam =
      fun x ↦ lam * (1 + 2 * (x ⟨0, hd⟩ - xmin)) := by rfl

/-- Pointwise evaluation of `carlemanWeightDeriv`. -/
@[grind =]
theorem carlemanWeightDeriv_apply {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    carlemanWeightDeriv hd xmin lam x = lam * (1 + 2 * (x ⟨0, hd⟩ - xmin)) := by rfl

/-- Nonnegativity of `carlemanPhase` in the slab $x_{\min} \le x_0$ for $\lambda \ge 0$. -/
theorem carlemanPhase_nonneg {d : ℕ} (hd : 0 < d) {xmin lam : ℝ} (hlam : 0 ≤ lam)
    {x : EuclideanSpace ℝ (Fin d)} (hx : xmin ≤ x ⟨0, hd⟩) :
    0 ≤ carlemanPhase hd xmin lam x := by
  rw [carlemanPhase_apply]; have hs : 0 ≤ x ⟨0, hd⟩ - xmin := sub_nonneg.mpr hx; positivity

/-- Upper bound on `carlemanPhase` in the slab $x_{\min} \le x_0 \le x_{\min} + R$
for $\lambda \ge 0$. -/
theorem carlemanPhase_le {d : ℕ} (hd : 0 < d) {xmin R lam : ℝ} (hlam : 0 ≤ lam)
    {x : EuclideanSpace ℝ (Fin d)} (hx1 : xmin ≤ x ⟨0, hd⟩) (hx2 : x ⟨0, hd⟩ ≤ xmin + R) :
    carlemanPhase hd xmin lam x ≤ lam * (R + R ^ 2) := by
  rw [carlemanPhase_apply]; have hs0 : 0 ≤ x ⟨0, hd⟩ - xmin := sub_nonneg.mpr hx1
  have hsR : x ⟨0, hd⟩ - xmin ≤ R := by linarith
  exact mul_le_mul_of_nonneg_left (by nlinarith) hlam

/-- Lower bound $\lambda \le \psi_\lambda(x)$ in the slab $x_{\min} \le x_0$ for $\lambda \ge 0$. -/
theorem le_carlemanWeightDeriv {d : ℕ} (hd : 0 < d) {xmin lam : ℝ} (hlam : 0 ≤ lam)
    {x : EuclideanSpace ℝ (Fin d)} (hx : xmin ≤ x ⟨0, hd⟩) :
    lam ≤ carlemanWeightDeriv hd xmin lam x := by
  rw [carlemanWeightDeriv_apply]; have hs : 0 ≤ x ⟨0, hd⟩ - xmin := sub_nonneg.mpr hx; nlinarith

/-- Upper bound $\psi_\lambda(x) \le \lambda (1 + 2R)$ in the slab $x_0 \le x_{\min} + R$
for $\lambda \ge 0$. -/
theorem carlemanWeightDeriv_le {d : ℕ} (hd : 0 < d) {xmin R lam : ℝ} (hlam : 0 ≤ lam)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ⟨0, hd⟩ ≤ xmin + R) :
    carlemanWeightDeriv hd xmin lam x ≤ lam * (1 + 2 * R) := by
  rw [carlemanWeightDeriv_apply]
  have hs : x ⟨0, hd⟩ - xmin ≤ R := by linarith
  nlinarith

private theorem contDiff_coord0 {d : ℕ} (hd : 0 < d) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hd⟩
  exact L.contDiff

/-- Smoothness of `carlemanPhase`. -/
theorem contDiff_carlemanPhase {d : ℕ} (hd : 0 < d) (xmin lam : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (carlemanPhase hd xmin lam) := by
  have hcoord := contDiff_coord0 hd (n := n); unfold carlemanPhase
  exact contDiff_const.mul ((hcoord.sub contDiff_const).add ((hcoord.sub contDiff_const).pow 2))

/-- Smoothness of `carlemanWeightDeriv`. -/
theorem contDiff_carlemanWeightDeriv {d : ℕ} (hd : 0 < d) (xmin lam : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (carlemanWeightDeriv hd xmin lam) := by
  have hcoord := contDiff_coord0 hd (n := n); unfold carlemanWeightDeriv
  exact contDiff_const.mul (contDiff_const.add (contDiff_const.mul (hcoord.sub contDiff_const)))

/-- Fréchet derivative of `carlemanPhase` at `x` applied to `w`. -/
theorem fderiv_carlemanPhase_apply {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (carlemanPhase hd xmin lam) x w = carlemanWeightDeriv hd xmin lam x * w ⟨0, hd⟩ := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hd⟩
  have hL : ∀ y : EuclideanSpace ℝ (Fin d), L y = y ⟨0, hd⟩ := fun _ ↦ rfl
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y ⟨0, hd⟩ - xmin) L x := by
    simpa [hL] using (L.hasFDerivAt (x := x)).sub_const xmin
  have hd2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y ⟨0, hd⟩ - xmin) ^ 2)
      ((2 • (x ⟨0, hd⟩ - xmin) ^ (2 - 1)) • L) x := hd1.pow 2
  have hφ : HasFDerivAt (carlemanPhase hd xmin lam)
      (lam • (L + (2 • (x ⟨0, hd⟩ - xmin) ^ (2 - 1)) • L)) x :=
    (hd1.add hd2).const_smul lam
  rw [hφ.fderiv]; simp [hL, carlemanWeightDeriv_apply]; ring

/-- Euclidean gradient of `carlemanPhase`. -/
theorem gradient_carlemanPhase {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (carlemanPhase hd xmin lam) x = carlemanWeightDeriv hd xmin lam x • carlemanDir d hd := by
  apply ext_inner_right ℝ; intro w
  rw [inner_gradient_left, fderiv_carlemanPhase_apply, inner_smul_left,
    RCLike.conj_to_real, inner_carlemanDir_left]

/-- Fréchet derivative of `carlemanWeightDeriv` at `x` applied to `w`. -/
theorem fderiv_carlemanWeightDeriv_apply {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (x w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (carlemanWeightDeriv hd xmin lam) x w = 2 * lam * w ⟨0, hd⟩ := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hd⟩
  have hL : ∀ y : EuclideanSpace ℝ (Fin d), L y = y ⟨0, hd⟩ := fun _ ↦ rfl
  have h1 := (((L.hasFDerivAt (x := x)).sub_const xmin).const_smul (2 : ℝ)).const_add (1 : ℝ)
  have heq : carlemanWeightDeriv hd xmin lam =ᶠ[𝓝 x]
      ((fun _ ↦ lam) * fun y ↦ 1 + ((2 : ℝ) • fun z ↦ L z - xmin) y) :=
    Filter.EventuallyEq.of_eq (funext fun y ↦ by simp [carlemanWeightDeriv, hL])
  have hψ := ((hasFDerivAt_const (c := lam) (x := x)).mul h1).congr_of_eventuallyEq heq
  rw [hψ.fderiv]; simp [hL]; ring

/-- Euclidean Laplacian of `carlemanPhase` equals `2 * lam` everywhere. -/
theorem laplacian_carlemanPhase {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (carlemanPhase hd xmin lam) x = 2 * lam := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (carlemanPhase hd xmin lam)) x :=
    ((contDiff_carlemanPhase hd xmin lam (n := 2)).fderiv_right (by norm_num)).differentiable
      one_ne_zero x
  rw [laplacian_eq_sum_fderiv_fderiv_apply b hdiff]
  have hterm : ∀ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ (carlemanPhase hd xmin lam) y (b i)) x (b i) =
        if i = ⟨0, hd⟩ then 2 * lam else 0 := by
    intro i
    have hfun : (fun y ↦ fderiv ℝ (carlemanPhase hd xmin lam) y (b i)) =
        fun y ↦ carlemanWeightDeriv hd xmin lam y * (b i) ⟨0, hd⟩ :=
      funext fun y ↦ fderiv_carlemanPhase_apply hd xmin lam y (b i)
    rw [hfun]
    have hdψ := ((contDiff_carlemanWeightDeriv hd xmin lam (n := 1)).differentiable
      one_ne_zero x).hasFDerivAt
    have hconst : fderiv ℝ (fun y ↦ carlemanWeightDeriv hd xmin lam y * (b i) ⟨0, hd⟩) x (b i) =
        fderiv ℝ (carlemanWeightDeriv hd xmin lam) x (b i) * (b i) ⟨0, hd⟩ := by
      simpa [smul_eq_mul, mul_comm] using
        congrArg (fun L ↦ L (b i)) (hdψ.mul_const ((b i) ⟨0, hd⟩)).fderiv
    rw [hconst, fderiv_carlemanWeightDeriv_apply]
    by_cases hi : i = ⟨0, hd⟩
    · subst hi; simp [b]
    · simp [b, hi]
  simp_rw [hterm]
  simp

/-- Any bounded subset of $\mathbb{R}^d$ ($d \ge 1$) lies in an axial slab
$x_{\min} \le x_0 \le x_{\min} + R$ with $R > 0$. -/
theorem exists_slab_bounds_of_isBounded {d : ℕ} (hd : 0 < d)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : IsBounded s) :
    ∃ xmin R : ℝ, 0 < R ∧ ∀ x ∈ s, xmin ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ xmin + R := by
  obtain ⟨C, hC⟩ := hs.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let M : ℝ := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨-M, 2 * M, by positivity, fun x hx ↦ ?_⟩
  have hx' := hC hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx'
  have h0 : |x ⟨0, hd⟩| ≤ M :=
    (PiLp.norm_apply_le x ⟨0, hd⟩).trans (hx'.trans (le_max_left _ _))
  obtain ⟨hlo, hhi⟩ := abs_le.mp h0
  exact ⟨hlo, by linarith⟩

end CarlemanWeight

/-! ### Section 2: Smooth Compactly Supported Carleman Conjugation and Integration by Parts -/

section SmoothCarleman

private theorem hasCompactSupport_sq {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ f x ^ 2) :=
  hf.mono' fun _ hx ↦ subset_tsupport f fun hfx ↦ hx (by simp [hfx])

private theorem hasCompactSupport_const_mul {E : Type*} [TopologicalSpace E] (c : ℝ) {f : E → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ c * f x) :=
  hf.mono' fun _ hx ↦ subset_tsupport f fun hfx ↦ hx (by simp [hfx])

private theorem hasCompactSupport_fun_mul {E : Type*} [TopologicalSpace E] {f g : E → ℝ}
    (hf : HasCompactSupport f) (_hg : HasCompactSupport g) :
    HasCompactSupport (fun x ↦ f x * g x) :=
  hf.mono' fun _ hx ↦ subset_tsupport f fun hfx ↦ hx (by simp [hfx])

/-- Carleman conjugation $v(x) = e^{\phi_\lambda(x)} \varphi(x)$. -/
def carlemanConj {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (carlemanPhase hd xmin lam x) * φ x

/-- Function-level unfolding of `carlemanConj`. -/
theorem carlemanConj_def {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    carlemanConj hd xmin lam φ =
      fun x ↦ Real.exp (carlemanPhase hd xmin lam x) * φ x := by rfl

/-- Pointwise evaluation of `carlemanConj`. -/
@[grind =]
theorem carlemanConj_apply {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    carlemanConj hd xmin lam φ x = Real.exp (carlemanPhase hd xmin lam x) * φ x := by rfl

/-- Smoothness of `carlemanConj`. -/
theorem contDiff_carlemanConj {d : ℕ} (hd : 0 < d) (xmin lam : ℝ) {n : WithTop ℕ∞}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (carlemanConj hd xmin lam φ) :=
  (Real.contDiff_exp.comp (contDiff_carlemanPhase hd xmin lam)).mul hφ

/-- Compact support of `carlemanConj`. -/
theorem hasCompactSupport_carlemanConj {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (carlemanConj hd xmin lam φ) :=
  hφ.mul_left

/-- Topological support inclusion for `carlemanConj`. -/
theorem tsupport_carlemanConj_subset {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (carlemanConj hd xmin lam φ) ⊆ tsupport φ :=
  tsupport_mul_subset_right (f := fun x ↦ Real.exp (carlemanPhase hd xmin lam x)) (g := φ)

/-- Symmetric part $S v = \Delta v + \psi_\lambda^2 v$ of the Carleman-conjugated Laplacian. -/
def carlemanSymmOp {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Δ v x + (carlemanWeightDeriv hd xmin lam x) ^ 2 * v x

/-- Function-level unfolding of `carlemanSymmOp`. -/
theorem carlemanSymmOp_def {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    carlemanSymmOp hd xmin lam v =
      fun x ↦ Δ v x + (carlemanWeightDeriv hd xmin lam x) ^ 2 * v x := by rfl

/-- Pointwise evaluation of `carlemanSymmOp`. -/
@[grind =]
theorem carlemanSymmOp_apply {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    carlemanSymmOp hd xmin lam v x = Δ v x + (carlemanWeightDeriv hd xmin lam x) ^ 2 * v x := by rfl

/-- Antisymmetric part $A v = -2 \psi_\lambda \partial_0 v - 2 \lambda v$ of the
Carleman-conjugated Laplacian. -/
def carlemanAntiOp {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -2 * carlemanWeightDeriv hd xmin lam x * fderiv ℝ v x (carlemanDir d hd) - 2 * lam * v x

/-- Function-level unfolding of `carlemanAntiOp`. -/
theorem carlemanAntiOp_def {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    carlemanAntiOp hd xmin lam v =
      fun x ↦ -2 * carlemanWeightDeriv hd xmin lam x * fderiv ℝ v x (carlemanDir d hd) -
        2 * lam * v x := by rfl

/-- Pointwise evaluation of `carlemanAntiOp`. -/
@[grind =]
theorem carlemanAntiOp_apply {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    carlemanAntiOp hd xmin lam v x =
      -2 * carlemanWeightDeriv hd xmin lam x * fderiv ℝ v x (carlemanDir d hd) -
        2 * lam * v x := by rfl

/-- Explicit constant $C_0(R) = 3 + 5(1 + 2R)^2$ in the smooth Carleman inequality. -/
def carlemanTestConst (R : ℝ) : ℝ := 3 + 5 * (1 + 2 * R) ^ 2

/-- Positivity of `carlemanTestConst`. -/
theorem carlemanTestConst_pos (R : ℝ) : 0 < carlemanTestConst R := by
  unfold carlemanTestConst; positivity

/-- Gradient identity relating $v = e^{\phi_\lambda}\varphi$ and $\varphi$. -/
theorem gradient_carlemanConj {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) :
    ∇ (carlemanConj hd xmin lam φ) x =
      Real.exp (carlemanPhase hd xmin lam x) •
        (∇ φ x + carlemanWeightDeriv hd xmin lam x • φ x • carlemanDir d hd) := by
  have hφ_phase : DifferentiableAt ℝ (carlemanPhase hd xmin lam) x :=
    (contDiff_carlemanPhase hd xmin lam (n := 1)).differentiable one_ne_zero x
  have hexp : DifferentiableAt ℝ (fun y ↦ Real.exp (carlemanPhase hd xmin lam y)) x :=
    Real.differentiable_exp.differentiableAt.comp x hφ_phase
  apply ext_inner_right ℝ; intro w
  rw [inner_gradient_left]
  have hmul_fd : fderiv ℝ (carlemanConj hd xmin lam φ) x =
      Real.exp (carlemanPhase hd xmin lam x) • fderiv ℝ φ x +
        φ x • fderiv ℝ (fun y ↦ Real.exp (carlemanPhase hd xmin lam y)) x :=
    (hexp.hasFDerivAt.mul hφ.hasFDerivAt).fderiv
  have hexp_fd : fderiv ℝ (fun y ↦ Real.exp (carlemanPhase hd xmin lam y)) x =
      Real.exp (carlemanPhase hd xmin lam x) • fderiv ℝ (carlemanPhase hd xmin lam) x :=
    ((Real.hasDerivAt_exp (carlemanPhase hd xmin lam x)).comp_hasFDerivAt x
      hφ_phase.hasFDerivAt).fderiv
  have hf : fderiv ℝ (carlemanConj hd xmin lam φ) x w =
      Real.exp (carlemanPhase hd xmin lam x) * fderiv ℝ φ x w +
        (Real.exp (carlemanPhase hd xmin lam x) * fderiv ℝ (carlemanPhase hd xmin lam) x w) *
          φ x := by
    rw [hmul_fd, hexp_fd]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  rw [hf, fderiv_carlemanPhase_apply, inner_smul_left, RCLike.conj_to_real, inner_add_left,
    inner_gradient_left, inner_smul_left, RCLike.conj_to_real, inner_smul_left,
    RCLike.conj_to_real, inner_carlemanDir_left]
  ring

/-- Conjugate Laplacian identity $e^{\phi_\lambda} \Delta \varphi = S v + A v$ for
$v = e^{\phi_\lambda} \varphi$. -/
theorem carlemanConj_laplacian_eq {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp (carlemanPhase hd xmin lam x) * Δ φ x =
      carlemanSymmOp hd xmin lam (carlemanConj hd xmin lam φ) x +
        carlemanAntiOp hd xmin lam (carlemanConj hd xmin lam φ) x := by
  set v := carlemanConj hd xmin lam φ
  set w := fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (carlemanPhase hd xmin lam y)
  have hw_cd : ContDiff ℝ 2 w := Real.contDiff_exp.comp (contDiff_carlemanPhase hd xmin lam)
  have hΔv : Δ v x = w x * Δ φ x + 2 * ⟪∇ w x, ∇ φ x⟫_ℝ + φ x * Δ w x :=
    hw_cd.contDiffAt.laplacian_fun_mul hφ.contDiffAt
  have hΔw : Δ w x =
      Real.exp (carlemanPhase hd xmin lam x) *
        ((carlemanWeightDeriv hd xmin lam x) ^ 2 + 2 * lam) := by
    have hcomp : w = Real.exp ∘ carlemanPhase hd xmin lam := rfl
    rw [hcomp, (Real.contDiff_exp.contDiffAt).laplacian_comp
      (contDiff_carlemanPhase hd xmin lam (n := 2)).contDiffAt,
      Real.deriv_exp, Real.deriv_exp, gradient_carlemanPhase, laplacian_carlemanPhase,
      norm_smul, norm_carlemanDir, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hgradw : ∇ w x =
      (Real.exp (carlemanPhase hd xmin lam x) * carlemanWeightDeriv hd xmin lam x) •
        carlemanDir d hd := by
    have hφ_phase := ((contDiff_carlemanPhase hd xmin lam (n := 1)).differentiable
      one_ne_zero x).hasFDerivAt
    apply ext_inner_right ℝ; intro u; rw [inner_gradient_left]
    have hfd_w : fderiv ℝ w x =
        Real.exp (carlemanPhase hd xmin lam x) • fderiv ℝ (carlemanPhase hd xmin lam) x :=
      ((Real.hasDerivAt_exp (carlemanPhase hd xmin lam x)).comp_hasFDerivAt x
        hφ_phase).fderiv
    have hfd : fderiv ℝ w x u =
        Real.exp (carlemanPhase hd xmin lam x) * fderiv ℝ (carlemanPhase hd xmin lam) x u := by
      rw [hfd_w]; simp [smul_eq_mul]
    rw [hfd, fderiv_carlemanPhase_apply, inner_smul_left, RCLike.conj_to_real,
      inner_carlemanDir_left]; ring
  have hinner : ⟪∇ w x, ∇ φ x⟫_ℝ =
      Real.exp (carlemanPhase hd xmin lam x) * carlemanWeightDeriv hd xmin lam x *
        fderiv ℝ φ x (carlemanDir d hd) := by
    rw [hgradw, inner_smul_left, RCLike.conj_to_real, inner_carlemanDir_left,
      ← inner_carlemanDir_right, inner_gradient_left]
  have hdv0 : fderiv ℝ v x (carlemanDir d hd) =
      Real.exp (carlemanPhase hd xmin lam x) * fderiv ℝ φ x (carlemanDir d hd) +
        carlemanWeightDeriv hd xmin lam x * v x := by
    have hgradv := congrArg (fun z ↦ ⟪z, carlemanDir d hd⟫_ℝ)
      (gradient_carlemanConj hd xmin lam (hφ.differentiable (by norm_num) x))
    rw [inner_gradient_left, inner_smul_left, RCLike.conj_to_real, inner_add_left,
      inner_gradient_left, inner_smul_left, RCLike.conj_to_real, inner_smul_left,
      RCLike.conj_to_real, inner_carlemanDir_left] at hgradv
    have h0 : (carlemanDir d hd) ⟨0, hd⟩ = 1 := by simp [carlemanDir]
    rw [h0, mul_one, mul_add, ← mul_assoc, mul_right_comm (Real.exp _),
      mul_comm (Real.exp _ * φ x)] at hgradv
    dsimp only [v, carlemanConj_apply]; exact hgradv
  rw [carlemanSymmOp_apply, carlemanAntiOp_apply]
  simp only [v, w, carlemanConj_apply] at hΔv hΔw hinner hdv0 ⊢
  rw [hΔv, hΔw, hinner, hdv0]; ring

/-- Green's identity $\int v \Delta v = -\int \|\nabla v\|^2$ for compactly supported $C^2$
functions on $\mathbb{R}^d$. -/
theorem integral_mul_laplacian_eq_neg_integral_norm_gradient_sq {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) :
    ∫ x, v x * Δ v x = -∫ x, ‖∇ v x‖ ^ 2 := by
  have hgreen := integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    hv (hv.of_le one_le_two) hvc
  simp_rw [real_inner_self_eq_norm_sq] at hgreen; linarith

/-- Integration by parts for $\int \psi_\lambda^3 v \partial_0 v$. -/
theorem integral_carlemanWeightDeriv_cube_mul_deriv_eq {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) :
    ∫ x, (carlemanWeightDeriv hd xmin lam x) ^ 3 * v x * fderiv ℝ v x (carlemanDir d hd) =
      -3 * lam * ∫ x, (carlemanWeightDeriv hd xmin lam x) ^ 2 * v x ^ 2 := by
  let ψ := carlemanWeightDeriv hd xmin lam
  let e₀ := carlemanDir d hd
  have hψ : ContDiff ℝ 1 ψ := contDiff_carlemanWeightDeriv hd xmin lam
  have hsq_deriv (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun y ↦ v y ^ 2) x e₀ = 2 * v x * fderiv ℝ v x e₀ := by
    simpa [pow_one] using congrArg (fun L ↦ L e₀)
      ((hv.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv
  have hcube_deriv (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun y ↦ ψ y ^ 3) x e₀ = 3 * ψ x ^ 2 * (2 * lam) := by
    have h := congrArg (fun L ↦ L e₀) ((hψ.differentiable one_ne_zero x).hasFDerivAt.pow 3).fderiv
    simp only [Nat.add_one_sub_one, smul_apply, smul_eq_mul] at h
    rw [h, fderiv_carlemanWeightDeriv_apply]; simp [e₀, carlemanDir]
  have h1 : Integrable (fun x ↦ ψ x ^ 3 * fderiv ℝ (fun y ↦ v y ^ 2) x e₀) volume := by
    simp_rw [hsq_deriv]
    exact ((hψ.continuous.pow 3).mul ((continuous_const.mul hv.continuous).mul
      ((hv.continuous_fderiv one_ne_zero).clm_apply
        continuous_const))).integrable_of_hasCompactSupport
          ((hasCompactSupport_fun_mul (hasCompactSupport_const_mul 2 hvc)
            (hvc.fderiv_apply (𝕜 := ℝ) e₀)).mul_left)
  have h2 : Integrable (fun x ↦ fderiv ℝ (fun y ↦ ψ y ^ 3) x e₀ * v x ^ 2) volume := by
    simp_rw [hcube_deriv]
    exact ((continuous_const.mul (hψ.continuous.pow 2) |>.mul continuous_const).mul
      (hv.continuous.pow 2)).integrable_of_hasCompactSupport ((hasCompactSupport_sq hvc).mul_left)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun x ↦ ψ x ^ 3) (g := fun x ↦ v x ^ 2) (v := e₀) h2 h1
    (((hψ.continuous.pow 3).mul (hv.continuous.pow 2)).integrable_of_hasCompactSupport
      ((hasCompactSupport_sq hvc).mul_left))
    (fun x _ ↦ ((hψ.pow 3).differentiable one_ne_zero x))
    (fun x _ ↦ ((hv.pow 2).differentiable one_ne_zero x))
  simp_rw [hsq_deriv, hcube_deriv] at hibp
  have hlhs : ∫ x, ψ x ^ 3 * (2 * v x * fderiv ℝ v x e₀) =
      2 * ∫ x, ψ x ^ 3 * v x * fderiv ℝ v x e₀ := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hrhs : ∫ x, 3 * ψ x ^ 2 * (2 * lam) * v x ^ 2 = 6 * lam * ∫ x, ψ x ^ 2 * v x ^ 2 := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  linarith

/-- Integration by parts for $\int \psi_\lambda (\partial_0 v) \Delta v$. -/
theorem integral_carlemanWeightDeriv_mul_deriv_mul_laplacian_eq {d : ℕ} (hd : 0 < d)
    (xmin lam : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 3 v)
    (hvc : HasCompactSupport v) :
    ∫ x, carlemanWeightDeriv hd xmin lam x * fderiv ℝ v x (carlemanDir d hd) * Δ v x =
      -2 * lam * (∫ x, (fderiv ℝ v x (carlemanDir d hd)) ^ 2) + lam * ∫ x, ‖∇ v x‖ ^ 2 := by
  let ψ := carlemanWeightDeriv hd xmin lam
  let e₀ := carlemanDir d hd
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hψ : ContDiff ℝ 2 ψ := contDiff_carlemanWeightDeriv hd xmin lam
  have hv1 : ContDiff ℝ 2 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hd0 : ContDiff ℝ 2 (fun y ↦ fderiv ℝ v y e₀) := hv1.clm_apply contDiff_const
  have hdi (i : Fin d) : ContDiff ℝ 2 (fun y ↦ fderiv ℝ v y (b i)) := hv1.clm_apply contDiff_const
  have hΔ (x : EuclideanSpace ℝ (Fin d)) :
      Δ v x = ∑ i : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x (b i) :=
    laplacian_eq_sum_fderiv_fderiv_apply b (hv1.differentiable (by norm_num) x)
  have hcs_v0 := hvc.fderiv_apply (𝕜 := ℝ) e₀
  have hcs_vi (i : Fin d) := hvc.fderiv_apply (𝕜 := ℝ) (b i)
  have hint_term (i : Fin d) :
      Integrable (fun x ↦ ψ x * fderiv ℝ v x e₀ * fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x (b i))
        volume :=
    ((hψ.continuous.mul hd0.continuous).mul
      (((hdi i).continuous_fderiv (by norm_num)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
          (hasCompactSupport_fun_mul hcs_v0.mul_left ((hcs_vi i).fderiv_apply (𝕜 := ℝ) (b i)))
  have hstep (i : Fin d) :
      ∫ x, ψ x * fderiv ℝ v x e₀ * fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x (b i) =
        -(2 * lam * ((b i) ⟨0, hd⟩)) * (∫ x, fderiv ℝ v x e₀ * fderiv ℝ v x (b i)) +
          lam * ∫ x, (fderiv ℝ v x (b i)) ^ 2 := by
    have hibp1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun y ↦ ψ y * fderiv ℝ v y e₀) (g := fun y ↦ fderiv ℝ v y (b i)) (v := b i)
      ((((hψ.mul hd0).continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
        (hdi i).continuous |>.integrable_of_hasCompactSupport
          (hasCompactSupport_fun_mul ((hcs_v0.mul_left).fderiv_apply (𝕜 := ℝ) (b i)) (hcs_vi i)))
      (hint_term i)
      ((hψ.continuous.mul hd0.continuous).mul
        (hdi i).continuous |>.integrable_of_hasCompactSupport
          (hasCompactSupport_fun_mul hcs_v0.mul_left (hcs_vi i)))
      (fun x _ ↦ (hψ.mul hd0).differentiable (by norm_num) x)
      (fun x _ ↦ (hdi i).differentiable (by norm_num) x)
    have hprod (x : EuclideanSpace ℝ (Fin d)) :
        fderiv ℝ (fun y ↦ ψ y * fderiv ℝ v y e₀) x (b i) * fderiv ℝ v x (b i) =
          (2 * lam * ((b i) ⟨0, hd⟩)) * (fderiv ℝ v x e₀ * fderiv ℝ v x (b i)) +
            ψ x * (fderiv ℝ (fun y ↦ fderiv ℝ v y e₀) x (b i) * fderiv ℝ v x (b i)) := by
      have hfd_prod : fderiv ℝ (fun y ↦ ψ y * fderiv ℝ v y e₀) x =
          ψ x • fderiv ℝ (fun y ↦ fderiv ℝ v y e₀) x + (fderiv ℝ v x e₀) • fderiv ℝ ψ x :=
        ((hψ.differentiable (by norm_num) x).hasFDerivAt.mul
          (hd0.differentiable (by norm_num) x).hasFDerivAt).fderiv
      rw [hfd_prod]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [fderiv_carlemanWeightDeriv_apply]; ring
    have hsymm (x : EuclideanSpace ℝ (Fin d)) :
        fderiv ℝ (fun y ↦ fderiv ℝ v y e₀) x (b i) =
          fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x e₀ := by
      rw [fderiv_clm_apply (hv1.differentiable (by norm_num) x) (differentiableAt_const _),
        fderiv_clm_apply (hv1.differentiable (by norm_num) x) (differentiableAt_const _)]
      simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply]
      exact (hv.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (b i) e₀
    have hsq_deriv (x : EuclideanSpace ℝ (Fin d)) :
        fderiv ℝ (fun y ↦ (fderiv ℝ v y (b i)) ^ 2) x e₀ =
          2 * fderiv ℝ v x (b i) * fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x e₀ := by
      simpa [pow_one] using congrArg (fun L ↦ L e₀)
        (((hdi i).differentiable (by norm_num) x).hasFDerivAt.pow 2).fderiv
    have ha2 : Integrable (fun x ↦ ψ x * fderiv ℝ (fun y ↦ (fderiv ℝ v y (b i)) ^ 2) x e₀)
        volume := by
      simp_rw [hsq_deriv]
      exact (hψ.continuous.mul ((continuous_const.mul (hdi i).continuous).mul
        (((hdi i).continuous_fderiv (by norm_num)).clm_apply
          continuous_const))).integrable_of_hasCompactSupport
            ((hasCompactSupport_fun_mul (hasCompactSupport_const_mul 2 (hcs_vi i))
              ((hcs_vi i).fderiv_apply (𝕜 := ℝ) e₀)).mul_left)
    have hb2 : Integrable (fun x ↦ fderiv ℝ ψ x e₀ * (fderiv ℝ v x (b i)) ^ 2) volume :=
      (((hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
        ((hdi i).continuous.pow 2)).integrable_of_hasCompactSupport
          ((hasCompactSupport_sq (hcs_vi i)).mul_left)
    have hab2 : Integrable (fun x ↦ ψ x * (fderiv ℝ v x (b i)) ^ 2) volume :=
      (hψ.continuous.mul ((hdi i).continuous.pow 2)).integrable_of_hasCompactSupport
        ((hasCompactSupport_sq (hcs_vi i)).mul_left)
    have hibp2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := ψ) (g := fun y ↦ (fderiv ℝ v y (b i)) ^ 2) (v := e₀) hb2 ha2 hab2
      (fun x _ ↦ hψ.differentiable (by norm_num) x)
      (fun x _ ↦ ((hdi i).pow 2).differentiable (by norm_num) x)
    simp_rw [hsq_deriv] at hibp2
    have hibp2_lhs :
        ∫ x, ψ x * (2 * fderiv ℝ v x (b i) * fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x e₀) =
          2 * ∫ x, ψ x * (fderiv ℝ (fun y ↦ fderiv ℝ v y e₀) x (b i) * fderiv ℝ v x (b i)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [hsymm x]; ring
    have hibp2_rhs :
        ∫ x, fderiv ℝ ψ x e₀ * (fderiv ℝ v x (b i)) ^ 2 =
          2 * lam * ∫ x, (fderiv ℝ v x (b i)) ^ 2 := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [fderiv_carlemanWeightDeriv_apply]; simp [e₀, carlemanDir]
    have hb_split :
        ∫ x, fderiv ℝ (fun y ↦ ψ y * fderiv ℝ v y e₀) x (b i) * fderiv ℝ v x (b i) =
          (2 * lam * ((b i) ⟨0, hd⟩)) * (∫ x, fderiv ℝ v x e₀ * fderiv ℝ v x (b i)) +
            ∫ x, ψ x * (fderiv ℝ (fun y ↦ fderiv ℝ v y e₀) x (b i) * fderiv ℝ v x (b i)) := by
      simp_rw [hprod]
      have ht1 : Integrable
          (fun x ↦ (2 * lam * ((b i) ⟨0, hd⟩)) * (fderiv ℝ v x e₀ * fderiv ℝ v x (b i)))
          volume :=
        (continuous_const.mul
          (hd0.continuous.mul (hdi i).continuous)).integrable_of_hasCompactSupport
            ((hasCompactSupport_fun_mul hcs_v0 (hcs_vi i)).mul_left)
      have ht2 : Integrable
          (fun x ↦ ψ x * (fderiv ℝ (fun y ↦ fderiv ℝ v y e₀) x (b i) * fderiv ℝ v x (b i)))
          volume :=
        (hψ.continuous.mul (((hd0.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
          (hdi i).continuous)).integrable_of_hasCompactSupport
          ((hasCompactSupport_fun_mul (hcs_v0.fderiv_apply (𝕜 := ℝ) (b i)) (hcs_vi i)).mul_left)
      rw [integral_add ht1 ht2, integral_const_mul]
    linarith
  have hsum_lhs :
      ∫ x, ψ x * fderiv ℝ v x e₀ * Δ v x =
        ∑ i : Fin d,
          ∫ x, ψ x * fderiv ℝ v x e₀ * fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) x (b i) := by
    simp_rw [hΔ, Finset.mul_sum]; exact integral_finsetSum _ fun i _ ↦ hint_term i
  have hsum_b0 :
      (∑ i : Fin d, -(2 * lam * ((b i) ⟨0, hd⟩)) * ∫ x, fderiv ℝ v x e₀ * fderiv ℝ v x (b i)) =
        -2 * lam * ∫ x, (fderiv ℝ v x e₀) ^ 2 := by
    have hterm_b0 : ∀ i : Fin d,
        -(2 * lam * ((b i) ⟨0, hd⟩)) * ∫ x, fderiv ℝ v x e₀ * fderiv ℝ v x (b i) =
          if i = ⟨0, hd⟩ then -2 * lam * ∫ x, (fderiv ℝ v x e₀) ^ 2 else 0 := by
      intro i; by_cases hi : i = ⟨0, hd⟩
      · subst hi; simp [b, e₀, carlemanDir, sq]
      · simp [b, hi]
    simp_rw [hterm_b0]
    simp
  have hsum_grad :
      (∑ i : Fin d, lam * ∫ x, (fderiv ℝ v x (b i)) ^ 2) = lam * ∫ x, ‖∇ v x‖ ^ 2 := by
    rw [← Finset.mul_sum,
      ← integral_finsetSum Finset.univ (f := fun i x ↦ (fderiv ℝ v x (b i)) ^ 2) fun i _ ↦
        ((hdi i).continuous.pow 2).integrable_of_hasCompactSupport
          (hasCompactSupport_sq (hcs_vi i))]
    congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← b.sum_sq_inner_left (∇ v x)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← inner_gradient_left]
  rw [hsum_lhs]; simp_rw [hstep, Finset.sum_add_distrib]; rw [hsum_b0, hsum_grad]

/-- Exact Carleman cross-term identity
$2 \int (Sv)(Av)\,dx = 8\lambda \int (\partial_0 v)^2\,dx + 8\lambda \int \psi_\lambda^2 v^2\,dx$
for compactly supported $C^3$ functions on $\mathbb{R}^d$. -/
theorem two_mul_integral_carlemanSymmOp_mul_carlemanAntiOp {d : ℕ} (hd : 0 < d) (xmin lam : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : ContDiff ℝ 3 v) (hvc : HasCompactSupport v) :
    2 * ∫ x, carlemanSymmOp hd xmin lam v x * carlemanAntiOp hd xmin lam v x =
      8 * lam * (∫ x, (fderiv ℝ v x (carlemanDir d hd)) ^ 2) +
        8 * lam * ∫ x, (carlemanWeightDeriv hd xmin lam x) ^ 2 * v x ^ 2 := by
  let ψ := carlemanWeightDeriv hd xmin lam
  let e₀ := carlemanDir d hd
  have hψ : ContDiff ℝ 2 ψ := contDiff_carlemanWeightDeriv hd xmin lam
  have hd0 : ContDiff ℝ 2 (fun y ↦ fderiv ℝ v y e₀) :=
    (hv.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hΔv : ContDiff ℝ 1 (Δ v) := hv.laplacian (by norm_num)
  have hcs_v0 := hvc.fderiv_apply (𝕜 := ℝ) e₀
  have h1 : Integrable (fun x ↦ (-4) * (ψ x * fderiv ℝ v x e₀ * Δ v x)) volume :=
    (((hψ.continuous.mul hd0.continuous).mul hΔv.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_fun_mul hcs_v0.mul_left hvc.laplacian)).const_mul (-4)
  have h2 : Integrable (fun x ↦ (-4 * lam) * (v x * Δ v x)) volume :=
    ((hv.continuous.mul hΔv.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_fun_mul hvc hvc.laplacian)).const_mul _
  have h3 : Integrable (fun x ↦ (-4) * (ψ x ^ 3 * v x * fderiv ℝ v x e₀)) volume :=
    ((((hψ.continuous.pow 3).mul hv.continuous).mul
      hd0.continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_fun_mul hvc.mul_left hcs_v0)).const_mul (-4)
  have h4 : Integrable (fun x ↦ (-4 * lam) * (ψ x ^ 2 * v x ^ 2)) volume :=
    (((hψ.continuous.pow 2).mul (hv.continuous.pow 2)).integrable_of_hasCompactSupport
      ((hasCompactSupport_sq hvc).mul_left)).const_mul _
  have hexpand : ∀ x,
      2 * (carlemanSymmOp hd xmin lam v x * carlemanAntiOp hd xmin lam v x) =
        (-4) * (ψ x * fderiv ℝ v x e₀ * Δ v x) +
          ((-4 * lam) * (v x * Δ v x) +
            ((-4) * (ψ x ^ 3 * v x * fderiv ℝ v x e₀) + (-4 * lam) * (ψ x ^ 2 * v x ^ 2))) := by
    intro x; rw [carlemanSymmOp_apply, carlemanAntiOp_apply]; dsimp only [ψ, e₀]; ring
  have hint34 :
      (∫ x, (-4) * (ψ x ^ 3 * v x * fderiv ℝ v x e₀) + (-4 * lam) * (ψ x ^ 2 * v x ^ 2)) =
      (∫ x, (-4) * (ψ x ^ 3 * v x * fderiv ℝ v x e₀)) +
        (∫ x, (-4 * lam) * (ψ x ^ 2 * v x ^ 2)) :=
    integral_add h3 h4
  have hint234 :
      (∫ x, (-4 * lam) * (v x * Δ v x) +
        ((-4) * (ψ x ^ 3 * v x * fderiv ℝ v x e₀) + (-4 * lam) * (ψ x ^ 2 * v x ^ 2))) =
      (∫ x, (-4 * lam) * (v x * Δ v x)) +
        ((∫ x, (-4) * (ψ x ^ 3 * v x * fderiv ℝ v x e₀)) +
          (∫ x, (-4 * lam) * (ψ x ^ 2 * v x ^ 2))) :=
    (integral_add h2 (h3.add h4)).trans (congrArg _ hint34)
  have hint_eq :
      (∫ x, (-4) * (ψ x * fderiv ℝ v x e₀ * Δ v x) +
        ((-4 * lam) * (v x * Δ v x) +
          ((-4) * (ψ x ^ 3 * v x * fderiv ℝ v x e₀) + (-4 * lam) * (ψ x ^ 2 * v x ^ 2)))) =
      (∫ x, (-4) * (ψ x * fderiv ℝ v x e₀ * Δ v x)) +
        ((∫ x, (-4 * lam) * (v x * Δ v x)) +
          ((∫ x, (-4) * (ψ x ^ 3 * v x * fderiv ℝ v x e₀)) +
            (∫ x, (-4 * lam) * (ψ x ^ 2 * v x ^ 2)))) :=
    (integral_add h1 (h2.add (h3.add h4))).trans (congrArg _ hint234)
  rw [← integral_const_mul]; simp_rw [hexpand]
  rw [hint_eq,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_carlemanWeightDeriv_mul_deriv_mul_laplacian_eq hd xmin lam hv hvc,
    integral_mul_laplacian_eq_neg_integral_norm_gradient_sq (hv.of_le (by norm_num)) hvc,
    integral_carlemanWeightDeriv_cube_mul_deriv_eq hd xmin lam (hv.of_le (by norm_num)) hvc]
  ring

/-- Global weighted Carleman inequality on smooth compactly supported test functions
$\varphi \in \mathcal{D}(\Omega, \mathbb{R})$ for any $\lambda \ge 1$. -/
theorem carleman_estimate_testFunction {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {xmin R lam : ℝ} (hR : 0 ≤ R) (hlam : 1 ≤ lam)
    (hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), xmin ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ xmin + R)
    (φ : 𝓓(Ω, ℝ)) :
    lam ^ 3 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Real.exp (2 * carlemanPhase hd xmin lam x) * ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) +
      lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Real.exp (2 * carlemanPhase hd xmin lam x) *
          ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 ≤
      carlemanTestConst R * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Real.exp (2 * carlemanPhase hd xmin lam x) *
          (Δ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
  let ψ := carlemanWeightDeriv hd xmin lam
  let e₀ := carlemanDir d hd
  let v := carlemanConj hd xmin lam (φ : EuclideanSpace ℝ (Fin d) → ℝ)
  have hv_cd : ContDiff ℝ ∞ v := contDiff_carlemanConj hd xmin lam φ.contDiff
  have hvc : HasCompactSupport v := hasCompactSupport_carlemanConj hd xmin lam φ.hasCompactSupport
  have hcs_v0 := hvc.fderiv_apply (𝕜 := ℝ) e₀
  have hcs_S : HasCompactSupport (carlemanSymmOp hd xmin lam v) := hvc.laplacian.add hvc.mul_left
  have hcs_A : HasCompactSupport (carlemanAntiOp hd xmin lam v) :=
    (hcs_v0.mul_left).sub (hasCompactSupport_const_mul (2 * lam) hvc)
  have hψ_cont : Continuous ψ := (contDiff_carlemanWeightDeriv hd xmin lam (n := 1)).continuous
  have hv0_cont : Continuous (fun x ↦ fderiv ℝ v x e₀) :=
    (hv_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hS_cont : Continuous (carlemanSymmOp hd xmin lam v) :=
    (hv_cd.of_le (by norm_num)).continuous_laplacian.add ((hψ_cont.pow 2).mul hv_cd.continuous)
  have hA_cont : Continuous (carlemanAntiOp hd xmin lam v) :=
    ((continuous_const.mul hψ_cont).mul hv0_cont).sub (continuous_const.mul hv_cd.continuous)
  have hint_v2 : Integrable (fun x ↦ v x ^ 2) volume :=
    (hv_cd.continuous.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hvc)
  have hint_v02 : Integrable (fun x ↦ fderiv ℝ v x e₀ ^ 2) volume :=
    (hv0_cont.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hcs_v0)
  have hgrad_cont : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 1 f → Continuous (∇ f) :=
    fun hf ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)
  have hgrad_cs :
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, HasCompactSupport f → HasCompactSupport (∇ f) :=
    fun hcs ↦ (hcs.fderiv (𝕜 := ℝ)).comp_left (map_zero _)
  have hint_gradv2 : Integrable (fun x ↦ ‖∇ v x‖ ^ 2) volume :=
    ((hgrad_cont (hv_cd.of_le (by norm_num))).norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq (hgrad_cs hvc).norm)
  have hint_ψ2v2 : Integrable (fun x ↦ ψ x ^ 2 * v x ^ 2) volume :=
    ((hψ_cont.pow 2).mul (hv_cd.continuous.pow 2)).integrable_of_hasCompactSupport
      ((hasCompactSupport_sq hvc).mul_left)
  have hint_S2 : Integrable (fun x ↦ carlemanSymmOp hd xmin lam v x ^ 2) volume :=
    (hS_cont.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hcs_S)
  have hint_A2 : Integrable (fun x ↦ carlemanAntiOp hd xmin lam v x ^ 2) volume :=
    (hA_cont.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hcs_A)
  have hint_SA :
      Integrable (fun x ↦ carlemanSymmOp hd xmin lam v x * carlemanAntiOp hd xmin lam v x) volume :=
    (hS_cont.mul hA_cont).integrable_of_hasCompactSupport (hasCompactSupport_fun_mul hcs_S hcs_A)
  have hint_Sv : Integrable (fun x ↦ carlemanSymmOp hd xmin lam v x * v x) volume :=
    (hS_cont.mul hv_cd.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_fun_mul hcs_S hvc)
  have hint_SA_sq :
      Integrable (fun x ↦ (carlemanSymmOp hd xmin lam v x + carlemanAntiOp hd xmin lam v x) ^ 2)
        volume :=
    ((hS_cont.add hA_cont).pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq (hcs_S.add hcs_A))
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam
  have hK : (1 : ℝ) ≤ (1 + 2 * R) ^ 2 := by nlinarith
  have hψ_bound : ∀ x, lam ^ 2 * v x ^ 2 ≤ ψ x ^ 2 * v x ^ 2 ∧
      ψ x ^ 2 * v x ^ 2 ≤ lam ^ 2 * (1 + 2 * R) ^ 2 * v x ^ 2 := by
    intro x; by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
    · obtain ⟨hx1, hx2⟩ := hslab x hx
      have hlo := le_carlemanWeightDeriv hd hlam0 hx1
      have hhi := carlemanWeightDeriv_le hd hlam0 hx2
      exact ⟨mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _),
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)⟩
    · have hφ0 : (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)
      simp [v, carlemanConj_apply, hφ0]
  have hψ_v0_bound : ∀ x, ψ x ^ 2 * (fderiv ℝ v x e₀) ^ 2 ≤
      lam ^ 2 * (1 + 2 * R) ^ 2 * (fderiv ℝ v x e₀) ^ 2 := by
    intro x; by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
    · obtain ⟨hx1, hx2⟩ := hslab x hx
      have hlo := hlam0.trans (le_carlemanWeightDeriv hd hlam0 hx1)
      have hhi := carlemanWeightDeriv_le hd hlam0 hx2
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    · have hv0 : fderiv ℝ v x e₀ = 0 := by
        rw [fderiv_of_notMem_tsupport ℝ fun hmem ↦
          hx (φ.tsupport_subset (tsupport_carlemanConj_subset hd xmin lam _ hmem)),
          zero_apply]
      simp [hv0]
  have hcross : (8 * lam * ∫ x, (fderiv ℝ v x e₀) ^ 2) + 8 * lam ^ 3 * ∫ x, v x ^ 2 ≤
      ∫ x, (carlemanSymmOp hd xmin lam v x + carlemanAntiOp hd xmin lam v x) ^ 2 := by
    have hid := two_mul_integral_carlemanSymmOp_mul_carlemanAntiOp hd xmin lam
      (hv_cd.of_le (by simp)) hvc
    have hlow : lam ^ 3 * ∫ x, v x ^ 2 ≤ lam * ∫ x, ψ x ^ 2 * v x ^ 2 := by
      calc lam ^ 3 * ∫ x, v x ^ 2 = lam * (lam ^ 2 * ∫ x, v x ^ 2) := by ring
        _ = lam * ∫ x, lam ^ 2 * v x ^ 2 := by rw [integral_const_mul]
        _ ≤ lam * ∫ x, ψ x ^ 2 * v x ^ 2 :=
            mul_le_mul_of_nonneg_left (integral_mono (hint_v2.const_mul _) hint_ψ2v2
              fun x ↦ (hψ_bound x).1) hlam0
    have hsq : 2 * ∫ x, carlemanSymmOp hd xmin lam v x * carlemanAntiOp hd xmin lam v x ≤
        ∫ x, (carlemanSymmOp hd xmin lam v x + carlemanAntiOp hd xmin lam v x) ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono (hint_SA.const_mul 2) hint_SA_sq fun x ↦ ?_
      nlinarith [sq_nonneg (carlemanSymmOp hd xmin lam v x - carlemanAntiOp hd xmin lam v x)]
    linarith
  have hA_bound : ∫ x, (carlemanAntiOp hd xmin lam v x) ^ 2 ≤
      (8 * lam ^ 2 * (1 + 2 * R) ^ 2 * ∫ x, (fderiv ℝ v x e₀) ^ 2) +
        8 * lam ^ 2 * ∫ x, v x ^ 2 := by
    calc ∫ x, (carlemanAntiOp hd xmin lam v x) ^ 2
        ≤ ∫ x, (8 * lam ^ 2 * (1 + 2 * R) ^ 2 * (fderiv ℝ v x e₀) ^ 2 + 8 * lam ^ 2 * v x ^ 2) := by
          refine integral_mono hint_A2 ((hint_v02.const_mul _).add (hint_v2.const_mul _)) fun x ↦ ?_
          rw [carlemanAntiOp_apply]
          have hp : (-2 * ψ x * fderiv ℝ v x e₀ - 2 * lam * v x) ^ 2 ≤
              8 * (ψ x ^ 2 * (fderiv ℝ v x e₀) ^ 2) + 8 * lam ^ 2 * v x ^ 2 := by
            nlinarith [sq_nonneg (ψ x * fderiv ℝ v x e₀ - lam * v x)]
          linarith [hψ_v0_bound x]
      _ = _ := by
          rw [integral_add (hint_v02.const_mul _) (hint_v2.const_mul _),
            integral_const_mul, integral_const_mul]
  have hS_bound : ∫ x, (carlemanSymmOp hd xmin lam v x) ^ 2 ≤
      (2 * ∫ x, (carlemanSymmOp hd xmin lam v x + carlemanAntiOp hd xmin lam v x) ^ 2) +
        2 * ∫ x, (carlemanAntiOp hd xmin lam v x) ^ 2 := by
    calc ∫ x, (carlemanSymmOp hd xmin lam v x) ^ 2
        ≤ ∫ x, (2 * (carlemanSymmOp hd xmin lam v x + carlemanAntiOp hd xmin lam v x) ^ 2 +
            2 * (carlemanAntiOp hd xmin lam v x) ^ 2) := by
          refine integral_mono hint_S2
            ((hint_SA_sq.const_mul 2).add (hint_A2.const_mul 2)) fun x ↦ ?_
          nlinarith
            [sq_nonneg (carlemanSymmOp hd xmin lam v x + 2 * carlemanAntiOp hd xmin lam v x)]
      _ = _ := by
          rw [integral_add (hint_SA_sq.const_mul 2) (hint_A2.const_mul 2),
            integral_const_mul, integral_const_mul]
  have hne : lam ≠ 0 := by linarith
  have hSA_nonneg :
      0 ≤ ∫ x, (carlemanSymmOp hd xmin lam v x + carlemanAntiOp hd xmin lam v x) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hv0_nonneg : 0 ≤ ∫ x, (fderiv ℝ v x e₀) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hv2_nonneg : 0 ≤ ∫ x, v x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hlam_le_cube : lam ≤ lam ^ 3 := by nlinarith
  have hgradv_bound : lam * ∫ x, ‖∇ v x‖ ^ 2 ≤
      (1 + 2 * (1 + 2 * R) ^ 2) *
        ∫ x, (carlemanSymmOp hd xmin lam v x + carlemanAntiOp hd xmin lam v x) ^ 2 := by
    have hsplit : ∫ x, ‖∇ v x‖ ^ 2 =
        (∫ x, ψ x ^ 2 * v x ^ 2) - ∫ x, carlemanSymmOp hd xmin lam v x * v x := by
      have hint_vΔ : Integrable (fun x ↦ v x * Δ v x) volume :=
        (hv_cd.continuous.mul
          (hv_cd.of_le (by norm_num)).continuous_laplacian).integrable_of_hasCompactSupport
            (hasCompactSupport_fun_mul hvc hvc.laplacian)
      have hpt : ∀ x, carlemanSymmOp hd xmin lam v x * v x = v x * Δ v x + ψ x ^ 2 * v x ^ 2 := by
        intro x; rw [carlemanSymmOp_apply]; dsimp only [ψ]; ring
      simp_rw [hpt]
      rw [integral_add hint_vΔ hint_ψ2v2,
        integral_mul_laplacian_eq_neg_integral_norm_gradient_sq (hv_cd.of_le (by norm_num)) hvc]
      ring
    have hSv_amgm : -∫ x, carlemanSymmOp hd xmin lam v x * v x ≤
        ((1 / (2 * lam ^ 2)) * ∫ x, (carlemanSymmOp hd xmin lam v x) ^ 2) +
          (lam ^ 2 / 2) * ∫ x, v x ^ 2 := by
      calc -∫ x, carlemanSymmOp hd xmin lam v x * v x
          ≤ ∫ x, ((1 / (2 * lam ^ 2)) * (carlemanSymmOp hd xmin lam v x) ^ 2 +
              (lam ^ 2 / 2) * v x ^ 2) := by
            rw [← integral_neg]
            refine integral_mono hint_Sv.neg
              ((hint_S2.const_mul _).add (hint_v2.const_mul _)) fun x ↦ ?_
            have hsq : 0 ≤ (carlemanSymmOp hd xmin lam v x / lam + lam * v x) ^ 2 := sq_nonneg _
            field_simp [hne] at hsq ⊢; nlinarith
        _ = _ := by
            rw [integral_add (hint_S2.const_mul _) (hint_v2.const_mul _),
              integral_const_mul, integral_const_mul]
    have hψ2_int : ∫ x, ψ x ^ 2 * v x ^ 2 ≤ lam ^ 2 * (1 + 2 * R) ^ 2 * ∫ x, v x ^ 2 := by
      rw [← integral_const_mul]
      exact integral_mono hint_ψ2v2 (hint_v2.const_mul _) fun x ↦ (hψ_bound x).2
    have hinv_le : 1 / lam ≤ 1 := by rw [div_le_one (by linarith)]; exact hlam
    have hmul : lam * (((1 / (2 * lam ^ 2)) * ∫ x, (carlemanSymmOp hd xmin lam v x) ^ 2) +
        (lam ^ 2 / 2) * ∫ x, v x ^ 2) =
        ((1 / (2 * lam)) * ∫ x, (carlemanSymmOp hd xmin lam v x) ^ 2) +
          (1 / 2) * (lam ^ 3 * ∫ x, v x ^ 2) := by field_simp [hne]
    calc lam * ∫ x, ‖∇ v x‖ ^ 2
        = lam * ((∫ x, ψ x ^ 2 * v x ^ 2) - ∫ x, carlemanSymmOp hd xmin lam v x * v x) := by
          rw [hsplit]
      _ ≤ lam * ((lam ^ 2 * (1 + 2 * R) ^ 2 * ∫ x, v x ^ 2) +
            (((1 / (2 * lam ^ 2)) * ∫ x, (carlemanSymmOp hd xmin lam v x) ^ 2) +
              (lam ^ 2 / 2) * ∫ x, v x ^ 2)) := by
          rw [sub_eq_add_neg]
          exact mul_le_mul_of_nonneg_left (add_le_add hψ2_int hSv_amgm) hlam0
      _ = ((1 + 2 * R) ^ 2 * (lam ^ 3 * ∫ x, v x ^ 2)) + ((1 / 2) * (lam ^ 3 * ∫ x, v x ^ 2)) +
            (1 / (2 * lam)) * ∫ x, (carlemanSymmOp hd xmin lam v x) ^ 2 := by
          rw [mul_add, hmul]; ring
      _ ≤ ((1 + 2 * R) ^ 2 * (lam ^ 3 * ∫ x, v x ^ 2)) + ((1 / 2) * (lam ^ 3 * ∫ x, v x ^ 2)) +
            (1 / (2 * lam)) *
              ((2 * ∫ x, (carlemanSymmOp hd xmin lam v x + carlemanAntiOp hd xmin lam v x) ^ 2) +
                2 * ((8 * lam ^ 2 * (1 + 2 * R) ^ 2 * ∫ x, (fderiv ℝ v x e₀) ^ 2) +
                  8 * lam ^ 2 * ∫ x, v x ^ 2)) := by
          gcongr
          calc ∫ x, (carlemanSymmOp hd xmin lam v x) ^ 2
              ≤ (2 * ∫ x, (carlemanSymmOp hd xmin lam v x + carlemanAntiOp hd xmin lam v x) ^ 2) +
                  2 * ∫ x, (carlemanAntiOp hd xmin lam v x) ^ 2 := hS_bound
            _ ≤ _ := by gcongr
      _ = ((1 / lam) * ∫ x, (carlemanSymmOp hd xmin lam v x + carlemanAntiOp hd xmin lam v x) ^ 2) +
            ((1 + 2 * R) ^ 2 * (8 * lam * ∫ x, (fderiv ℝ v x e₀) ^ 2)) +
            (((1 + 2 * R) ^ 2 + 1 / 2) * (lam ^ 3 * ∫ x, v x ^ 2)) +
            8 * (lam * ∫ x, v x ^ 2) := by field_simp [hne]; ring
      _ ≤ (1 * ∫ x, (carlemanSymmOp hd xmin lam v x + carlemanAntiOp hd xmin lam v x) ^ 2) +
            2 * (1 + 2 * R) ^ 2 *
              ((8 * lam * ∫ x, (fderiv ℝ v x e₀) ^ 2) + 8 * lam ^ 3 * ∫ x, v x ^ 2) := by
          let K : ℝ := (1 + 2 * R) ^ 2
          let I_SA : ℝ :=
            ∫ x, (carlemanSymmOp hd xmin lam v x + carlemanAntiOp hd xmin lam v x) ^ 2
          let I_v0 : ℝ := 8 * lam * ∫ x, (fderiv ℝ v x e₀) ^ 2
          let I_v2 : ℝ := lam ^ 3 * ∫ x, v x ^ 2
          let I_v2_low : ℝ := lam * ∫ x, v x ^ 2
          have h1 : (1 / lam) * I_SA ≤ 1 * I_SA := mul_le_mul_of_nonneg_right hinv_le hSA_nonneg
          have h2 : I_v2_low ≤ I_v2 := mul_le_mul_of_nonneg_right hlam_le_cube hv2_nonneg
          have h3 : 0 ≤ I_v0 := mul_nonneg (by positivity) hv0_nonneg
          have h4 : 0 ≤ I_v2 := mul_nonneg (by positivity) hv2_nonneg
          have hK' : 1 ≤ K := hK
          have hgoal : ((1 / lam) * I_SA) + (K * I_v0) + ((K + 1 / 2) * I_v2) + 8 * I_v2_low ≤
              (1 * I_SA) + 2 * K * (I_v0 + 8 * I_v2) := by nlinarith
          dsimp only [K, I_SA, I_v0, I_v2, I_v2_low] at hgoal
          linarith
      _ ≤ _ := by
          let K : ℝ := (1 + 2 * R) ^ 2
          let I_SA : ℝ :=
            ∫ x, (carlemanSymmOp hd xmin lam v x + carlemanAntiOp hd xmin lam v x) ^ 2
          let I_rhs : ℝ :=
            (8 * lam * ∫ x, (fderiv ℝ v x e₀) ^ 2) + 8 * lam ^ 3 * ∫ x, v x ^ 2
          have hK' : 1 ≤ K := hK
          have hcross' : I_rhs ≤ I_SA := hcross
          have hgoal : (1 * I_SA) + 2 * K * I_rhs ≤ (1 + 2 * K) * I_SA := by nlinarith
          dsimp only [K, I_SA, I_rhs] at hgoal
          exact hgoal
  have hgradφ_bound :
      lam * ∫ x, Real.exp (2 * carlemanPhase hd xmin lam x) *
          ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 ≤
        (2 * (lam * ∫ x, ‖∇ v x‖ ^ 2)) + 2 * (1 + 2 * R) ^ 2 * (lam ^ 3 * ∫ x, v x ^ 2) := by
    have hint_φ : Integrable
        (fun x ↦ Real.exp (2 * carlemanPhase hd xmin lam x) *
          ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) volume :=
      (((Real.contDiff_exp.comp (contDiff_const.mul
        (contDiff_carlemanPhase hd xmin lam (n := 1)))).continuous).mul
        ((hgrad_cont (φ.contDiff.of_le (by norm_num))).norm.pow
          2)).integrable_of_hasCompactSupport
        ((hasCompactSupport_sq (hgrad_cs φ.hasCompactSupport).norm).mul_left)
    have hpt_grad : ∀ x,
        Real.exp (2 * carlemanPhase hd xmin lam x) *
            ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 ≤
          2 * ‖∇ v x‖ ^ 2 + 2 * (ψ x ^ 2 * v x ^ 2) := by
      intro x
      have hg := gradient_carlemanConj hd xmin lam (φ.contDiff.differentiable (by simp) x)
      have hdiff_vec : Real.exp (carlemanPhase hd xmin lam x) •
          ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = ∇ v x - (ψ x * v x) • e₀ := by
        dsimp only [v, ψ, e₀]
        rw [hg, carlemanConj_apply, smul_add, smul_smul, smul_smul,
          mul_right_comm (Real.exp (carlemanPhase hd xmin lam x)),
          mul_comm (carlemanWeightDeriv hd xmin lam x)]
        abel
      have hnorm_eq :
          Real.exp (2 * carlemanPhase hd xmin lam x) *
              ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 =
            ‖Real.exp (carlemanPhase hd xmin lam x) •
              ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul]
        ring_nf
      rw [hnorm_eq, hdiff_vec]
      have hsub : ‖∇ v x - (ψ x * v x) • e₀‖ ≤ ‖∇ v x‖ + ‖(ψ x * v x) • e₀‖ := norm_sub_le _ _
      have hterm2 : ‖(ψ x * v x) • e₀‖ ^ 2 = ψ x ^ 2 * v x ^ 2 := by
        rw [norm_smul, norm_carlemanDir, mul_one, Real.norm_eq_abs, sq_abs]; ring
      have hnonneg : 0 ≤ ‖∇ v x - (ψ x * v x) • e₀‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖∇ v x‖ - ‖(ψ x * v x) • e₀‖)]
    calc lam * ∫ x, Real.exp (2 * carlemanPhase hd xmin lam x) *
            ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2
        ≤ lam * ∫ x, (2 * ‖∇ v x‖ ^ 2 + 2 * (ψ x ^ 2 * v x ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (integral_mono hint_φ ((hint_gradv2.const_mul 2).add (hint_ψ2v2.const_mul 2)) hpt_grad)
            hlam0
      _ = (2 * (lam * ∫ x, ‖∇ v x‖ ^ 2)) + 2 * (lam * ∫ x, ψ x ^ 2 * v x ^ 2) := by
          rw [integral_add (hint_gradv2.const_mul 2) (hint_ψ2v2.const_mul 2),
            integral_const_mul, integral_const_mul]; ring
      _ ≤ (2 * (lam * ∫ x, ‖∇ v x‖ ^ 2)) +
            2 * (lam * (lam ^ 2 * (1 + 2 * R) ^ 2 * ∫ x, v x ^ 2)) := by
          gcongr
          rw [← integral_const_mul]
          exact integral_mono hint_ψ2v2 (hint_v2.const_mul _) fun x ↦ (hψ_bound x).2
      _ = _ := by ring
  have hv2_eq : ∀ x,
      Real.exp (2 * carlemanPhase hd xmin lam x) * ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 =
        v x ^ 2 := by
    intro x; simp only [v, carlemanConj_apply, mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hΔ_eq : ∀ x,
      Real.exp (2 * carlemanPhase hd xmin lam x) *
          (Δ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 =
        (carlemanSymmOp hd xmin lam v x + carlemanAntiOp hd xmin lam v x) ^ 2 := by
    intro x
    have hsq := congrArg (fun t ↦ t ^ 2)
      (carlemanConj_laplacian_eq hd xmin lam (φ.contDiff.of_le (by norm_num)) x)
    rw [mul_pow, ← Real.exp_nat_mul] at hsq
    simpa [v, mul_comm (2 : ℝ)] using hsq
  have hset1 :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Real.exp (2 * carlemanPhase hd xmin lam x) * ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 =
        ∫ x, v x ^ 2 := by
    simp_rw [hv2_eq]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx (φ.tsupport_subset (tsupport_carlemanConj_subset hd xmin lam _ hmem))
      simp [hv0]
  have hset2 :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Real.exp (2 * carlemanPhase hd xmin lam x) *
            ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 =
        ∫ x, Real.exp (2 * carlemanPhase hd xmin lam x) *
          ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hfd0 : fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
        fderiv_of_notMem_tsupport ℝ fun hmem ↦ hx (φ.tsupport_subset hmem)
      have hg0 : ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
        apply ext_inner_right ℝ; intro w
        rw [inner_gradient_left, hfd0]; simp
      simp [hg0]
  have hset3 :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Real.exp (2 * carlemanPhase hd xmin lam x) *
            (Δ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 =
        ∫ x, (carlemanSymmOp hd xmin lam v x + carlemanAntiOp hd xmin lam v x) ^ 2 := by
    simp_rw [hΔ_eq]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hφ0 : Δ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦
          hx (φ.tsupport_subset (tsupport_laplacian_subset _ hmem))
      have h0 := hΔ_eq x; rw [hφ0] at h0; simpa using h0.symm
  rw [hset1, hset2, hset3]; unfold carlemanTestConst
  let K : ℝ := (1 + 2 * R) ^ 2
  let I_SA : ℝ := ∫ x, (carlemanSymmOp hd xmin lam v x + carlemanAntiOp hd xmin lam v x) ^ 2
  let I_v0 : ℝ := 8 * lam * ∫ x, (fderiv ℝ v x e₀) ^ 2
  let I_v2 : ℝ := lam ^ 3 * ∫ x, v x ^ 2
  let I_gv : ℝ := lam * ∫ x, ‖∇ v x‖ ^ 2
  let I_gφ : ℝ := lam * ∫ x, Real.exp (2 * carlemanPhase hd xmin lam x) *
    ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2
  have hK' : 1 ≤ K := hK
  have hC0 : 0 ≤ I_v2 := mul_nonneg (by positivity) hv2_nonneg
  have hB0 : 0 ≤ I_v0 := mul_nonneg (by positivity) hv0_nonneg
  have hcross' : I_v0 + 8 * I_v2 ≤ I_SA := by
    dsimp only [I_v0, I_v2, I_SA]; linarith [hcross]
  have hgradv_bound' : I_gv ≤ (1 + 2 * K) * I_SA := hgradv_bound
  have hgradφ_bound' : I_gφ ≤ 2 * I_gv + 2 * K * I_v2 := hgradφ_bound
  have hgoal : I_v2 + I_gφ ≤ (3 + 5 * K) * I_SA := by nlinarith
  dsimp only [K, I_v2, I_gφ, I_SA] at hgoal
  exact hgoal

end SmoothCarleman

/-! ### Section 3: Density Extension to $W_0^{2,2}(\Omega)$ -/

section Wkp0Extension

private theorem continuous_weighted_l2_integral {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {xmin R lam : ℝ} (hlam : 0 ≤ lam)
    (hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), xmin ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ xmin + R)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (fun g : Lp F 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Real.exp (2 * carlemanPhase hd xmin lam x) * ‖g x‖ ^ 2) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let η : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (carlemanPhase hd xmin lam x)
  let Cη : ℝ := Real.exp (lam * (R + R ^ 2))
  have hη_cont : Continuous η :=
    (Real.contDiff_exp.comp (contDiff_carlemanPhase hd xmin lam (n := 1))).continuous
  have hη_bdd : ∀ᵐ x ∂μ, η x ≤ Cη := by
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    refine ae_of_all _ fun x hx ↦ ?_
    obtain ⟨hx1, hx2⟩ := hslab x hx
    exact Real.exp_le_exp.mpr (carlemanPhase_le hd hlam hx1 hx2)
  let fmul (g : Lp F 2 μ) : EuclideanSpace ℝ (Fin d) → F := fun x ↦ η x • g x
  have hmul_mem (g : Lp F 2 μ) : MemLp (fmul g) 2 μ := by
    have hmeas : AEStronglyMeasurable (fmul g) μ :=
      hη_cont.aestronglyMeasurable.smul (Lp.memLp g).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    have hg_sq :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).1 (Lp.memLp g)
    refine (hg_sq.const_mul (Cη ^ 2)).mono' (hmeas.norm.pow 2) ?_
    filter_upwards [hη_bdd] with x hx
    dsimp only [fmul]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, mul_pow,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hx 2) (sq_nonneg _)
  let toLpMul (g : Lp F 2 μ) : Lp F 2 μ := (hmul_mem g).toLp (fmul g)
  let M : Lp F 2 μ →L[ℝ] Lp F 2 μ :=
    LinearMap.mkContinuous
      { toFun := toLpMul
        map_add' := fun g₁ g₂ ↦ by
          apply Lp.ext
          have h12 : ∀ᵐ x ∂μ, (toLpMul (g₁ + g₂)) x = fmul (g₁ + g₂) x :=
            MemLp.coeFn_toLp (hmul_mem (g₁ + g₂))
          have h1 : ∀ᵐ x ∂μ, (toLpMul g₁) x = fmul g₁ x := MemLp.coeFn_toLp (hmul_mem g₁)
          have h2 : ∀ᵐ x ∂μ, (toLpMul g₂) x = fmul g₂ x := MemLp.coeFn_toLp (hmul_mem g₂)
          filter_upwards [h12, h1, h2, Lp.coeFn_add g₁ g₂,
            Lp.coeFn_add (toLpMul g₁) (toLpMul g₂)] with x h12x h1x h2x ha1 ha2
          rw [ha2, Pi.add_apply, h12x, h1x, h2x]
          dsimp only [fmul]; rw [ha1, Pi.add_apply, smul_add]
        map_smul' := fun c g ↦ by
          apply Lp.ext
          have hcg : ∀ᵐ x ∂μ, (toLpMul (c • g)) x = fmul (c • g) x :=
            MemLp.coeFn_toLp (hmul_mem (c • g))
          have hg : ∀ᵐ x ∂μ, (toLpMul g) x = fmul g x := MemLp.coeFn_toLp (hmul_mem g)
          filter_upwards [hcg, hg, Lp.coeFn_smul c g, Lp.coeFn_smul c (toLpMul g)]
            with x hcgx hgx hs1 hs2
          simp only [RingHom.id_apply]
          rw [hs2, Pi.smul_apply, hcgx, hgx]
          dsimp only [fmul]; rw [hs1, Pi.smul_apply, smul_comm] }
      Cη
      fun g ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        refine le_of_sq_le_sq ?_ (mul_nonneg (Real.exp_pos _).le (norm_nonneg g))
        rw [mul_pow, ← Lp.integral_norm_sq_eq_norm_sq (toLpMul g),
          ← Lp.integral_norm_sq_eq_norm_sq g, ← integral_const_mul]
        have hi_lhs : Integrable (fun x ↦ ‖(toLpMul g) x‖ ^ 2) μ :=
          (memLp_two_iff_integrable_sq_norm
            (Lp.memLp (toLpMul g)).aestronglyMeasurable).1 (Lp.memLp (toLpMul g))
        have hi_rhs : Integrable (fun x ↦ Cη ^ 2 * ‖g x‖ ^ 2) μ :=
          ((memLp_two_iff_integrable_sq_norm
            (Lp.memLp g).aestronglyMeasurable).1 (Lp.memLp g)).const_mul _
        refine integral_mono_ae hi_lhs hi_rhs ?_
        have hg_coe : ∀ᵐ x ∂μ, (toLpMul g) x = fmul g x := MemLp.coeFn_toLp (hmul_mem g)
        filter_upwards [hg_coe, hη_bdd] with x hcoe hx
        rw [hcoe]; dsimp only [fmul]
        rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hx 2) (sq_nonneg _)
  have hnorm_sq : ∀ g : Lp F 2 μ,
      ‖M g‖ ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Real.exp (2 * carlemanPhase hd xmin lam x) * ‖g x‖ ^ 2 := by
    intro g
    rw [← Lp.integral_norm_sq_eq_norm_sq (M g)]
    refine integral_congr_ae ?_
    have hg_coe : ∀ᵐ x ∂μ, (toLpMul g) x = fmul g x := MemLp.coeFn_toLp (hmul_mem g)
    filter_upwards [hg_coe] with x hx
    change ‖(toLpMul g) x‖ ^ 2 = _
    rw [hx]; dsimp only [fmul]
    rw [norm_smul, mul_pow]
    dsimp only [η]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    ring_nf
  exact ((continuous_norm.pow 2).comp M.continuous).congr fun g ↦ hnorm_sq g

/-- Global weighted Carleman inequality on $W_0^{2,2}(\Omega)$ for any $\lambda \ge 1$. -/
theorem carleman_estimate_wkp0 {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {xmin R lam : ℝ} (hR : 0 ≤ R) (hlam : 1 ≤ lam)
    (hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), xmin ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ xmin + R)
    (u : TauCeti.Wkp0 volume Ω 2 2) :
    lam ^ 3 * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Real.exp (2 * carlemanPhase hd xmin lam x) *
          (TauCeti.Wkp.value 2 (u : TauCeti.Wkp volume Ω 2 2) x) ^ 2) +
      lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Real.exp (2 * carlemanPhase hd xmin lam x) *
          ‖TauCeti.Wkp.iteratedGradient 0
            (TauCeti.Wkp.lowerOrder 1 (u : TauCeti.Wkp volume Ω 2 2)) x‖ ^ 2 ≤
      carlemanTestConst R * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Real.exp (2 * carlemanPhase hd xmin lam x) *
          (wkpWeakLaplacian (u : TauCeti.Wkp volume Ω 2 2) x) ^ 2 := by
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam
  let Q0 := continuous_weighted_l2_integral hd Ω hlam0 hslab ℝ
  let Q1 := continuous_weighted_l2_integral hd Ω hlam0 hslab
    (IteratedGradient (EuclideanSpace ℝ (Fin d)) 0)
  have hL : Continuous (fun w : TauCeti.Wkp volume Ω 2 2 ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Real.exp (2 * carlemanPhase hd xmin lam x) * (wkpWeakLaplacian w x) ^ 2) :=
    (Q0.comp (wkpWeakLaplacianL Ω 2).continuous).congr fun w ↦ by
      dsimp only [Function.comp_apply]
      rw [wkpWeakLaplacianL_apply]
      simp [Real.norm_eq_abs, sq_abs]
  have hV : Continuous (fun w : TauCeti.Wkp volume Ω 2 2 ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Real.exp (2 * carlemanPhase hd xmin lam x) * (TauCeti.Wkp.value 2 w x) ^ 2) :=
    (Q0.comp (TauCeti.Wkp.valueL 2).continuous).congr fun w ↦ by
      dsimp only [Function.comp_apply]
      rw [TauCeti.Wkp.valueL_apply]
      simp [Real.norm_eq_abs, sq_abs]
  have hG : Continuous (fun w : TauCeti.Wkp volume Ω 2 2 ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Real.exp (2 * carlemanPhase hd xmin lam x) *
          ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w) x‖ ^ 2) :=
    (Q1.comp ((TauCeti.Wkp.iteratedGradientL 0).comp
      (TauCeti.Wkp.lowerOrderL 1)).continuous).congr fun w ↦ by
        dsimp only [Function.comp_apply]
        rw [ContinuousLinearMap.comp_apply, TauCeti.Wkp.lowerOrderL_apply,
          TauCeti.Wkp.iteratedGradientL_apply]
  let lhsFn : TauCeti.Wkp volume Ω 2 2 → ℝ :=
    (fun w ↦ lam ^ 3 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Real.exp (2 * carlemanPhase hd xmin lam x) * (TauCeti.Wkp.value 2 w x) ^ 2) +
    (fun w ↦ lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Real.exp (2 * carlemanPhase hd xmin lam x) *
        ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w) x‖ ^ 2)
  let rhsFn : TauCeti.Wkp volume Ω 2 2 → ℝ :=
    fun w ↦ carlemanTestConst R * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Real.exp (2 * carlemanPhase hd xmin lam x) * (wkpWeakLaplacian w x) ^ 2
  have hclosed : IsClosed {w : TauCeti.Wkp volume Ω 2 2 | lhsFn w ≤ rhsFn w} :=
    isClosed_le ((hV.const_mul (lam ^ 3)).add (hG.const_mul lam))
      (hL.const_mul (carlemanTestConst R))
  refine wkp0Submodule_subset_of_isClosed 2 hclosed (fun φ ↦ ?_) u.2
  rw [Set.mem_ofPred_eq]; dsimp only [lhsFn, rhsFn]
  rw [Pi.add_apply]
  let wφ := TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φ
  have hv_eq :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Real.exp (2 * carlemanPhase hd xmin lam x) * (TauCeti.Wkp.value 2 wφ x) ^ 2) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Real.exp (2 * carlemanPhase hd xmin lam x) *
            ((φ : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x hx
    rw [TauCeti.Wkp.value_ofTestFunctionₗ, hx]
  have hg_eq :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Real.exp (2 * carlemanPhase hd xmin lam x) *
            ‖TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 wφ) x‖ ^ 2) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Real.exp (2 * carlemanPhase hd xmin lam x) *
            ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [iteratedGradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 0 φ]
      with x hx
    rw [TauCeti.Wkp.lowerOrder_ofTestFunctionₗ 1 φ, TauCeti.Wkp.iteratedGradient_ofTestFunctionₗ,
      hx, iteratedGradientTestFunction_zero]
  have hΔ_eq :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Real.exp (2 * carlemanPhase hd xmin lam x) * (wkpWeakLaplacian wφ x) ^ 2) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Real.exp (2 * carlemanPhase hd xmin lam x) *
            (Δ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [wkpWeakLaplacian_apply_ae wφ,
      TauCeti.Wkp.trace_iteratedGradient_ofTestFunctionₗ_ae_eq (mu := volume) (Omega := Ω)
        (p := 2) φ] with x h1 h2
    rw [h1, h2]
  rw [hv_eq, hg_eq, hΔ_eq]
  exact carleman_estimate_testFunction hd Ω hR hlam hslab φ

end Wkp0Extension

end Papers.arxiv_2210_09112

end
