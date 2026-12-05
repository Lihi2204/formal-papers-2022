module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. E. Barnes, A. N. W. Hone, M.
   Senthilvelan, S. Stalin, "Similarity reductions of peakon equations: integrable cubic
   equations", arXiv:2205.14767 (v1), https://arxiv.org/abs/2205.14767v1, DOI:
   https://doi.org/10.1088/1751-8121/ac9653. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2205_14767.MCHTravellingWaves
public import Papers.arxiv_2205_14767.RealEllipticLattice
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.IntermediateValue
/-!
# Real-Slice Travelling-Wave Solutions and Example 2.3 of the mCH Equation

This module formalizes the real-slice branch-cut-free coordinate `mchTravRealCoordZ`, real
spacetime travelling-wave PDE bridge (`travellingWaveAnsatz`), real-slice local-inverse Theorem 2.2
(`mchTrav_localInverse_solves_mch`), global smooth bounded periodic Theorem 2.2
(`mchTrav_global_periodic_solves_mch`), and unconditional existence for Example 2.3 ($g_2 = 4$,
$g_3 = -1$, $W = 1$) from Section 2.2 of L. E. Barnes, A. N. W. Hone, M. Senthilvelan, and S.
Stalin (`arXiv:2205.14767v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_14767.mchTravRealCoordZ`,
  `Papers.arxiv_2205_14767.mchTravRealCoordZ_eq_re_coordZ`,
  `Papers.arxiv_2205_14767.hasDerivAt_mchTravRealCoordZ`,
  `Papers.arxiv_2205_14767.contDiffAt_mchTravRealCoordZ`,
  `Papers.arxiv_2205_14767.contDiffAt_mchTravProfileU_re`.
* `Papers.arxiv_2205_14767.travellingWaveAnsatz`,
  `Papers.arxiv_2205_14767.mchMomentumResidual_travellingWaveAnsatz`,
  `Papers.arxiv_2205_14767.isMCHMomentumSolOn_travellingWaveAnsatz_of_firstIntegral`,
  `Papers.arxiv_2205_14767.isMCHExpandedSolOn_travellingWaveAnsatz_of_firstIntegral`,
  `Papers.arxiv_2205_14767.mchTrav_localInverse_solves_mch`,
  `Papers.arxiv_2205_14767.mchTrav_global_periodic_solves_mch`.
* `Papers.arxiv_2205_14767.mchTravExample_derivWeierstrassP_sq`,
  `Papers.arxiv_2205_14767.mchTravExample_deriv_derivWeierstrassP`,
  `Papers.arxiv_2205_14767.mchTravExample_velocityC`,
  `Papers.arxiv_2205_14767.mchTravExample23_vtilde_pos`,
  `Papers.arxiv_2205_14767.mchTravExample23_profileU_nonconst`,
  `Papers.arxiv_2205_14767.mchTravExample23_exists_global_periodic_solution`.

## Source correspondence

* `cubicpeakonreduction.tex`: Section 2.2, Theorem 2.2 and Example 2.3 (`\label{mchtravplot}`,
  lines 622–890).

## Formalization Notes

None.
-/
public noncomputable section
open Complex Filter PeriodPair Set Topology
namespace Papers.arxiv_2205_14767
open scoped ContDiff
private lemma eventually_notMem_lattice_add_sub (L : PeriodPair) {W Z : ℂ} (hZ : Z ∉ L.lattice)
  (hadd : Z + W ∉ L.lattice) (hsub : Z - W ∉ L.lattice) : ∀ᶠ u in 𝓝 Z, u ∉ L.lattice ∧ u + W ∉
  L.lattice ∧ u - W ∉ L.lattice := by
  have hopen := L.isClosed_lattice.isOpen_compl
  have h1 : ∀ᶠ u in 𝓝 Z, u ∉ L.lattice := hopen.mem_nhds hZ
  have h2 : ∀ᶠ u in 𝓝 Z, u + W ∉ L.lattice := (continuous_id.add
    continuous_const).continuousAt.eventually (hopen.mem_nhds hadd)
  have h3 : ∀ᶠ u in 𝓝 Z, u - W ∉ L.lattice := (continuous_id.sub
    continuous_const).continuousAt.eventually (hopen.mem_nhds hsub)
  filter_upwards [h1, h2, h3] with u hu1 hu2 hu3 using ⟨hu1, hu2, hu3⟩
/-- Branch-cut-free real parametric spatial coordinate $z_{\mathbb{R}}(s) =
\log|\exp(z(s + Z_0))|$ along $Z = s + Z_0$ ($s \in \mathbb{R}$), avoiding the principal
complex logarithm branch cut. -/
@[expose] def mchTravRealCoordZ (L : PeriodPair) (W c₀ Z₀ : ℂ) (s : ℝ) : ℝ :=
  Real.log ‖mchTravExpZ L W c₀ ((s : ℂ) + Z₀)‖
@[simp, grind =]
theorem mchTravRealCoordZ_def (L : PeriodPair) (W c₀ Z₀ : ℂ) (s : ℝ) :
    mchTravRealCoordZ L W c₀ Z₀ s = Real.log ‖mchTravExpZ L W c₀ ((s : ℂ) + Z₀)‖ := rfl
/-- Away from $\Lambda_L$ and $\Lambda_L - W$, `mchTravExpZ L W c₀ Z` equals
`Complex.exp (mchTravCoordZ L W c₀ Z)` by `Complex.exp_log`. -/
theorem mchTravExpZ_eq_exp_coordZ (L : PeriodPair) (c₀ : ℂ) {W Z : ℂ} (hZ : Z ∉ L.lattice)
    (hadd : Z + W ∉ L.lattice) :
    mchTravExpZ L W c₀ Z = Complex.exp (mchTravCoordZ L W c₀ Z) := by
  have hσZ := weierstrassSigma_ne_zero_of_notMem_lattice L hZ
  have hσadd := weierstrassSigma_ne_zero_of_notMem_lattice L hadd
  rw [mchTravCoordZ_def, add_assoc, Complex.exp_add, sub_eq_add_neg, Complex.exp_add,
    Complex.exp_neg]
  have he1 : Complex.exp (2 * Complex.log (L.weierstrassSigma Z)) = L.weierstrassSigma Z ^ 2 := by
    rw [two_mul, Complex.exp_add, Complex.exp_log hσZ, sq]
  have he2 : Complex.exp (2 * Complex.log (L.weierstrassSigma (Z + W))) =
      L.weierstrassSigma (Z + W) ^ 2 := by
    rw [two_mul, Complex.exp_add, Complex.exp_log hσadd, sq]
  rw [he1, he2, mchTravExpZ_def, div_pow, div_eq_mul_inv]
/-- Along $Z = s + Z_0$ away from $\Lambda_L$ and $\Lambda_L - W$, `mchTravRealCoordZ` agrees
with $\mathrm{Re}\,\mathrm{mchTravCoordZ}(L, W, c_0, s + Z_0)$. -/
theorem mchTravRealCoordZ_eq_re_coordZ (L : PeriodPair) (W c₀ Z₀ : ℂ) {s : ℝ}
    (hZ : (s : ℂ) + Z₀ ∉ L.lattice) (hadd : (s : ℂ) + Z₀ + W ∉ L.lattice) :
    mchTravRealCoordZ L W c₀ Z₀ s = (mchTravCoordZ L W c₀ ((s : ℂ) + Z₀)).re := by
  rw [mchTravRealCoordZ_def, mchTravExpZ_eq_exp_coordZ L c₀ hZ hadd, Complex.norm_exp,
    Real.log_exp]
/-- Derivative of `mchTravRealCoordZ` along $Z = s + Z_0$:
$\frac{\mathrm{d}}{\mathrm{d}s} z_{\mathbb{R}}(s) = 2\,\mathrm{Re}\,\tilde{v}(s + Z_0)$. -/
theorem hasDerivAt_mchTravRealCoordZ (L : PeriodPair) (W c₀ Z₀ : ℂ) {s : ℝ}
    (hZ : (s : ℂ) + Z₀ ∉ L.lattice) (hW : W ∉ L.lattice)
    (hadd : (s : ℂ) + Z₀ + W ∉ L.lattice) (hsub : (s : ℂ) + Z₀ - W ∉ L.lattice) :
    HasDerivAt (mchTravRealCoordZ L W c₀ Z₀) (2 * (mchTravVtilde L W ((s : ℂ) + Z₀)).re) s := by
  have h := hasDerivAt_real_log_norm_comp_add (E := mchTravExpZ L W c₀)
    (g := fun u ↦ 2 * mchTravVtilde L W u) (mchTravExpZ_ne_zero L c₀ hZ hadd)
    (hasDerivAt_mchTravExpZ L c₀ hZ hW hadd hsub)
  exact h.congr_deriv (by simp)
/-- Smoothness (`ContDiffAt ℝ ∞`) of `mchTravRealCoordZ` away from lattice poles. -/
theorem contDiffAt_mchTravRealCoordZ (L : PeriodPair) (W c₀ Z₀ : ℂ) {s : ℝ}
    (hZ : (s : ℂ) + Z₀ ∉ L.lattice) (hW : W ∉ L.lattice)
    (hadd : (s : ℂ) + Z₀ + W ∉ L.lattice) (hsub : (s : ℂ) + Z₀ - W ∉ L.lattice) :
    ContDiffAt ℝ ∞ (mchTravRealCoordZ L W c₀ Z₀) s := by
  refine contDiffAt_real_log_norm_comp_add (mchTravExpZ_ne_zero L c₀ hZ hadd) ?_
  filter_upwards [eventually_notMem_lattice_add_sub L hZ hadd hsub] with u ⟨hu, huadd, husub⟩
  exact (hasDerivAt_mchTravExpZ L c₀ hu hW huadd husub).differentiableAt
/-- Smoothness (`ContDiffAt ℝ ∞`) of the real-part slice $s \mapsto \mathrm{Re}\,U(s + Z_0)$ away
from lattice poles. -/
theorem contDiffAt_mchTravProfileU_re (L : PeriodPair) (W Z₀ : ℂ) {s : ℝ}
    (hZ : (s : ℂ) + Z₀ ∉ L.lattice) (hW : W ∉ L.lattice)
    (hadd : (s : ℂ) + Z₀ + W ∉ L.lattice) (hsub : (s : ℂ) + Z₀ - W ∉ L.lattice) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ (mchTravProfileU L W ((t : ℂ) + Z₀)).re) s := by
  have hdiff : ∀ᶠ u in 𝓝 ((s : ℂ) + Z₀), DifferentiableAt ℂ (mchTravProfileU L W) u := by
    filter_upwards [eventually_notMem_lattice_add_sub L hZ hadd hsub] with u ⟨hu, huadd, husub⟩
    exact (hasDerivAt_mchTravProfileU L hu hW huadd husub).differentiableAt
  obtain ⟨V, hV_sub, hV_open, hzV⟩ := _root_.eventually_nhds_iff.mp hdiff
  have hU_an : AnalyticAt ℂ (mchTravProfileU L W) ((s : ℂ) + Z₀) :=
    (DifferentiableOn.analyticOnNhd (fun z hz ↦ (hV_sub z hz).differentiableWithinAt)
      hV_open) _ hzV
  have hU_cd : ContDiffAt ℝ ∞ (mchTravProfileU L W) ((s : ℂ) + Z₀) :=
    (hU_an.contDiffAt :
      ContDiffAt ℂ ∞ (mchTravProfileU L W) ((s : ℂ) + Z₀)).restrict_scalars ℝ
  exact Complex.reCLM.contDiff.contDiffAt.comp s
    (hU_cd.comp s (Complex.ofRealCLM.contDiff.add contDiff_const).contDiffAt)
/-- For Example 2.3's Weierstrass invariants $L.g_2 = 4$ and $L.g_3 = -1$, away from $\Lambda_L$ the
elliptic curve relation reads $\wp'_L(W)^2 = 4\wp_L(W)^3 - 4\wp_L(W) + 1$. -/
theorem mchTravExample_derivWeierstrassP_sq (L : PeriodPair) {W : ℂ} (hW : W ∉ L.lattice) (hg₂ :
  L.g₂ = 4) (hg₃ : L.g₃ = -1) : ℘'[L] W ^ 2 = 4 * ℘[L] W ^ 3 - 4 * ℘[L] W + 1 := by
  have h := L.derivWeierstrassP_sq W hW; rw [hg₂, hg₃] at h; linear_combination h
/-- For Example 2.3's invariant $L.g_2 = 4$, away from $\Lambda_L$ the second derivative satisfies
$\wp''_L(W) = 6\wp_L(W)^2 - 2$. -/
theorem mchTravExample_deriv_derivWeierstrassP (L : PeriodPair) {W : ℂ} (hW : W ∉ L.lattice) (hg₂ :
  L.g₂ = 4) : deriv ℘'[L] W = 6 * ℘[L] W ^ 2 - 2 := by
  rw [L.deriv_derivWeierstrassP hW, hg₂]; norm_num
/-- Explicit rational formula in $\wp_L(W)$ for the Example 2.3 mCH wave velocity ($L.g_2 = 4$,
$L.g_3 = -1$, e.g. at $W = 1$ when $1 \notin \Lambda_L$ and $\wp'_L(1) \neq 0$): $c =
\frac{2(6\wp_L(W)^2 - 2)}{4\wp_L(W)^3 - 4\wp_L(W) + 1}$ with nonzero denominator. -/
theorem mchTravExample_velocityC (L : PeriodPair) {W : ℂ} (hW : W ∉ L.lattice) (hW' : ℘'[L] W ≠ 0)
  (hg₂ : L.g₂ = 4) (hg₃ : L.g₃ = -1) : 4 * ℘[L] W ^ 3 - 4 * ℘[L] W + 1 ≠ 0 ∧ mchTravVelocityC L W =
  2 * (6 * ℘[L] W ^ 2 - 2) / (4 * ℘[L] W ^ 3 - 4 * ℘[L] W + 1) := by
  have hsq := mchTravExample_derivWeierstrassP_sq L hW hg₂ hg₃
  have h'' := mchTravExample_deriv_derivWeierstrassP L hW hg₂
  refine ⟨?_, ?_⟩
  · rw [← hsq]; exact pow_ne_zero 2 hW'
  · rw [mchTravVelocityC_def, hsq, h'']
/-! ### End-to-End Real Spacetime PDE Travelling-Wave Solutions -/
/-- Real spacetime travelling-wave ansatz $u(x, t) = U(x - c t)$ with wave speed $c \in \mathbb{R}$
and profile $U : \mathbb{R} \to \mathbb{R}$ (equation (2.22) / (3.16)). -/
@[expose] def travellingWaveAnsatz (c : ℝ) (U : ℝ → ℝ) (x t : ℝ) : ℝ := U (x - c * t)
@[simp, grind =]
theorem travellingWaveAnsatz_def (c : ℝ) (U : ℝ → ℝ) (x t : ℝ) : travellingWaveAnsatz c U x t = U (x
  - c * t) := rfl
/-- Spatial first derivative of `travellingWaveAnsatz c U`: $\partial_x(U(x - c t)) = U'(x - c t)$.
-/
theorem deriv_travellingWaveAnsatz_x (c : ℝ) (U : ℝ → ℝ) (x t : ℝ) : deriv (fun y ↦
  travellingWaveAnsatz c U y t) x = deriv U (x - c * t) := deriv_comp_sub_const U (c * t) x
/-- Spatial second derivative of `travellingWaveAnsatz c U`: $\partial_{xx}(U(x - c t)) = U''(x - c
t)$. -/
theorem deriv_deriv_travellingWaveAnsatz_x (c : ℝ) (U : ℝ → ℝ) (x t : ℝ) : deriv (deriv fun y ↦
  travellingWaveAnsatz c U y t) x = deriv (deriv U) (x - c * t) := by
  have h1 : (deriv fun y ↦ travellingWaveAnsatz c U y t) = fun y ↦ deriv U (y - c * t) := by
    ext y; exact deriv_travellingWaveAnsatz_x c U y t
  rw [h1]; exact deriv_comp_sub_const (deriv U) (c * t) x
/-- Spatial third derivative of `travellingWaveAnsatz c U`: $\partial_{xxx}(U(x - c t)) = U'''(x - c
t)$. -/
theorem deriv_deriv_deriv_travellingWaveAnsatz_x (c : ℝ) (U : ℝ → ℝ) (x t : ℝ) : deriv (deriv (deriv
  fun y ↦ travellingWaveAnsatz c U y t)) x = deriv (deriv (deriv U)) (x - c * t) := by
  have h2 : (deriv (deriv fun y ↦ travellingWaveAnsatz c U y t)) = fun y ↦ deriv (deriv U) (y - c *
    t) := by
    ext y; exact deriv_deriv_travellingWaveAnsatz_x c U y t
  rw [h2]; exact deriv_comp_sub_const (deriv (deriv U)) (c * t) x
/-- Helmholtz momentum of `travellingWaveAnsatz c U`: $m(x, t) = M(x - c t)$ where $M(z) = U(z) -
U''(z)$. -/
theorem spacetimeMomentum_travellingWaveAnsatz (c : ℝ) (U : ℝ → ℝ) (x t : ℝ) : spacetimeMomentum
  (travellingWaveAnsatz c U) x t = helmholtzMomentum U (x - c * t) := by
  rw [spacetimeMomentum_def, travellingWaveAnsatz_def, deriv_deriv_travellingWaveAnsatz_x,
    helmholtzMomentum_def]
/-- Spatial derivative of the Helmholtz momentum of `travellingWaveAnsatz c U`: $\partial_x m(x, t)
= M'(x - c t)$. -/
theorem deriv_spacetimeMomentum_travellingWaveAnsatz_x (c : ℝ) (U : ℝ → ℝ) (x t : ℝ) : deriv (fun y
  ↦ spacetimeMomentum (travellingWaveAnsatz c U) y t) x = deriv (helmholtzMomentum U) (x - c * t) :=
  by
  have hm : (fun y ↦ spacetimeMomentum (travellingWaveAnsatz c U) y t) = fun y ↦ helmholtzMomentum U
    (y - c * t) := by
    ext y; exact spacetimeMomentum_travellingWaveAnsatz c U y t
  rw [hm]; exact deriv_comp_sub_const (helmholtzMomentum U) (c * t) x
/-- mCH flux factor of `travellingWaveAnsatz c U`: $u(x, t)^2 - u_x(x, t)^2 = U(x - c t)^2 - U'(x -
c t)^2$. -/
theorem mchFluxFactor_travellingWaveAnsatz (c : ℝ) (U : ℝ → ℝ) (x t : ℝ) : mchFluxFactor
  (travellingWaveAnsatz c U) x t = U (x - c * t) ^ 2 - deriv U (x - c * t) ^ 2 := by
  rw [mchFluxFactor_def, travellingWaveAnsatz_def, deriv_travellingWaveAnsatz_x]
/-- Time derivative of $s \mapsto G(x - c s)$ at $t$ when $G$ is differentiable at $x - c t$. -/
theorem deriv_comp_travellingWaveCoord_t (c : ℝ) {G : ℝ → ℝ} {x t : ℝ} (hG : DifferentiableAt ℝ G (x
  - c * t)) : deriv (fun s ↦ G (x - c * s)) t = -c * deriv G (x - c * t) := by
  have hg : HasDerivAt (fun s ↦ x - c * s) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub x
  exact ((hG.hasDerivAt.comp t hg).congr_deriv (by ring)).deriv
/-- Extracting differentiability of $U$, $U'$, $U''$, and `helmholtzMomentum U` at $z \in S$ from
`IsOpen S` and `ContDiffOn ℝ 3 U S`. -/
theorem differentiableAt_iterated_of_contDiffOn_three {S : Set ℝ} {U : ℝ → ℝ} {z : ℝ} (hS : IsOpen
  S) (hU : ContDiffOn ℝ 3 U S) (hz : z ∈ S) : DifferentiableAt ℝ U z ∧ DifferentiableAt ℝ (deriv U)
  z ∧ DifferentiableAt ℝ (deriv (deriv U)) z ∧ DifferentiableAt ℝ (helmholtzMomentum U) z := by
  have hU1 : ContDiffOn ℝ 2 (deriv U) S := hU.deriv_of_isOpen hS (by decide)
  have hU2 : ContDiffOn ℝ 1 (deriv (deriv U)) S := hU1.deriv_of_isOpen hS (by decide)
  have hd0 : DifferentiableAt ℝ U z :=
    (hU.contDiffAt (hS.mem_nhds hz)).differentiableAt (by decide)
  have hd1 : DifferentiableAt ℝ (deriv U) z :=
    (hU1.contDiffAt (hS.mem_nhds hz)).differentiableAt (by decide)
  have hd2 : DifferentiableAt ℝ (deriv (deriv U)) z :=
    (hU2.contDiffAt (hS.mem_nhds hz)).differentiableAt (by decide)
  have hm_eq : helmholtzMomentum U = fun y ↦ U y - deriv (deriv U) y := by
    ext y; exact helmholtzMomentum_def U y
  refine ⟨hd0, hd1, hd2, ?_⟩
  rw [hm_eq]; exact hd0.sub hd2
/-- Time derivative of the Helmholtz momentum of `travellingWaveAnsatz c U`: $\partial_t m(x, t) =
-c\,M'(x - c t)$. -/
theorem deriv_spacetimeMomentum_travellingWaveAnsatz_t {S : Set ℝ} {c : ℝ} {U : ℝ → ℝ} {x t : ℝ} (hS
  : IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hz : x - c * t ∈ S) : deriv (fun s ↦ spacetimeMomentum
  (travellingWaveAnsatz c U) x s) t = -c * deriv (helmholtzMomentum U) (x - c * t) := by
  have hm : (fun s ↦ spacetimeMomentum (travellingWaveAnsatz c U) x s) = fun s ↦ helmholtzMomentum U
    (x - c * s) := by
    ext s; exact spacetimeMomentum_travellingWaveAnsatz c U x s
  rw [hm]; exact deriv_comp_travellingWaveCoord_t c
    (differentiableAt_iterated_of_contDiffOn_three hS hU hz).2.2.2
/-- Exact reduction of `mchMomentumResidual (travellingWaveAnsatz c U) x t` to the mCH
travelling-wave ODE at $z = x - c t$. -/
theorem mchMomentumResidual_travellingWaveAnsatz {S : Set ℝ} {c : ℝ} {U : ℝ → ℝ} {x t : ℝ} (hS :
  IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hz : x - c * t ∈ S) : mchMomentumResidual
  (travellingWaveAnsatz c U) x t = -c * deriv (fun y ↦ U y - deriv (deriv U) y) (x - c * t) + deriv
  (fun y ↦ (U y - deriv (deriv U) y) * (U y ^ 2 - deriv U y ^ 2)) (x - c * t) := by
  have hm_eq : helmholtzMomentum U = fun y ↦ U y - deriv (deriv U) y := by
    ext y; exact helmholtzMomentum_def U y
  have hflux : (fun y ↦ spacetimeMomentum (travellingWaveAnsatz c U) y t * mchFluxFactor
    (travellingWaveAnsatz c U) y t) = fun y ↦ ((U (y - c * t) - deriv (deriv U) (y - c * t)) * (U (y
    - c * t) ^ 2 - deriv U (y - c * t) ^ 2)) := by
    ext y; rw [spacetimeMomentum_travellingWaveAnsatz, mchFluxFactor_travellingWaveAnsatz,
      helmholtzMomentum_def]
  rw [mchMomentumResidual_def, deriv_spacetimeMomentum_travellingWaveAnsatz_t hS hU hz, hm_eq,
    hflux]
  rw [deriv_comp_sub_const
    (fun y ↦ (U y - deriv (deriv U) y) * (U y ^ 2 - deriv U y ^ 2)) (c * t) x]
/-- Any $C^3$ solution $U : \mathbb{R} \to \mathbb{R}$ of the mCH first-integral conservation law
$(U(z) - U''(z))(U(z)^2 - U'(z)^2 - c) = k$ on an open set $S \subseteq \mathbb{R}$ satisfies the
mCH travelling-wave ODE on $S$. -/
theorem mchTravRealODE_of_firstIntegral {S : Set ℝ} {c k : ℝ} {U : ℝ → ℝ} (hS : IsOpen S) (hU :
  ContDiffOn ℝ 3 U S) (hfirst : ∀ z ∈ S, (U z - deriv (deriv U) z) * (U z ^ 2 - deriv U z ^ 2 - c) =
  k) : ∀ z ∈ S, -c * deriv (fun y ↦ U y - deriv (deriv U) y) z + deriv (fun y ↦ (U y - deriv (deriv
  U) y) * (U y ^ 2 - deriv U y ^ 2)) z = 0 := by
  intro z hz; obtain ⟨hd0, hd1, hd2, _⟩ := differentiableAt_iterated_of_contDiffOn_three hS hU hz
  have hM : DifferentiableAt ℝ (fun y ↦ U y - deriv (deriv U) y) z := hd0.sub hd2
  have hF : DifferentiableAt ℝ (fun y ↦ U y ^ 2 - deriv U y ^ 2) z := (hd0.pow 2).sub (hd1.pow 2)
  have hMF : DifferentiableAt ℝ (fun y ↦ (U y - deriv (deriv U) y) * (U y ^ 2 - deriv U y ^ 2)) z :=
    hM.mul hF
  have hcongr : (fun y ↦ (U y - deriv (deriv U) y) * (U y ^ 2 - deriv U y ^ 2 - c)) =ᶠ[𝓝 z] fun _ ↦
    k := by
    filter_upwards [hS.mem_nhds hz] with y hy using hfirst y hy
  have hd_zero : deriv (fun y ↦ (U y - deriv (deriv U) y) * (U y ^ 2 - deriv U y ^ 2 - c)) z = 0 :=
    ((hasDerivAt_const z k).congr_of_eventuallyEq hcongr).deriv
  have hsplit : (fun y ↦ (U y - deriv (deriv U) y) * (U y ^ 2 - deriv U y ^ 2 - c)) = fun y ↦ -c *
    (U y - deriv (deriv U) y) + (U y - deriv (deriv U) y) * (U y ^ 2 - deriv U y ^ 2) := by
    ext y; ring
  rw [hsplit] at hd_zero
  have hd_sum : deriv (fun y ↦ -c * (U y - deriv (deriv U) y) + (U y - deriv (deriv U) y) * (U y ^ 2
    - deriv U y ^ 2)) z = -c * deriv (fun y ↦ U y - deriv (deriv U) y) z + deriv (fun y ↦ (U y -
    deriv (deriv U) y) * (U y ^ 2 - deriv U y ^ 2)) z := ((hM.hasDerivAt.const_mul (-c)).add
    hMF.hasDerivAt).deriv
  rw [← hd_sum, hd_zero]
/-- Spacetime differentiability certificate for `travellingWaveAnsatz c U` when $U$ is $C^3$ on an
open set $S$ and $x - c t \in S$. -/
theorem differentiableAt_travellingWaveAnsatz_jet {S : Set ℝ} {c : ℝ} {U : ℝ → ℝ} {x t : ℝ} (hS :
  IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hz : x - c * t ∈ S) : DifferentiableAt ℝ (fun s ↦
  travellingWaveAnsatz c U x s) t ∧ DifferentiableAt ℝ (fun s ↦ deriv (deriv fun y ↦
  travellingWaveAnsatz c U y s) x) t ∧ DifferentiableAt ℝ (fun y ↦ travellingWaveAnsatz c U y t) x ∧
  DifferentiableAt ℝ (deriv fun y ↦ travellingWaveAnsatz c U y t) x ∧ DifferentiableAt ℝ (deriv
  (deriv fun y ↦ travellingWaveAnsatz c U y t)) x := by
  obtain ⟨hd0, hd1, hd2, _⟩ := differentiableAt_iterated_of_contDiffOn_three hS hU hz
  have hg : DifferentiableAt ℝ (fun s ↦ x - c * s) t := ((differentiableAt_id.const_mul c).const_sub
    x)
  have hx0 : DifferentiableAt ℝ (fun y ↦ travellingWaveAnsatz c U y t) x := hd0.comp x
    (differentiableAt_id.sub_const (c * t))
  have h1_eq : (deriv fun y ↦ travellingWaveAnsatz c U y t) = fun y ↦ deriv U (y - c * t) := by
    ext y; exact deriv_travellingWaveAnsatz_x c U y t
  have h2_eq : (deriv (deriv fun y ↦ travellingWaveAnsatz c U y t)) = fun y ↦ deriv (deriv U) (y - c
    * t) := by
    ext y; exact deriv_deriv_travellingWaveAnsatz_x c U y t
  have ht2_eq : (fun s ↦ deriv (deriv fun y ↦ travellingWaveAnsatz c U y s) x) = fun s ↦ deriv
    (deriv U) (x - c * s) := by
    ext s; exact deriv_deriv_travellingWaveAnsatz_x c U x s
  refine ⟨hd0.comp t hg, ?_, hx0, ?_, ?_⟩
  · rw [ht2_eq]; exact hd2.comp t hg
  · rw [h1_eq]; exact hd1.comp x (differentiableAt_id.sub_const (c * t))
  · rw [h2_eq]; exact hd2.comp x (differentiableAt_id.sub_const (c * t))
/-- A $C^3$ profile $U$ solving the mCH travelling-wave ODE on an open set $S$ produces a pointwise
solution of `mchMomentumResidual (travellingWaveAnsatz c U) x t = 0` whenever $x - c t \in S$. -/
theorem mchMomentumResidual_travellingWaveAnsatz_eq_zero_of_ode {S : Set ℝ} {c : ℝ} {U : ℝ → ℝ} {x t
  : ℝ} (hS : IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hz : x - c * t ∈ S) (hode : -c * deriv (fun y ↦ U
  y - deriv (deriv U) y) (x - c * t) + deriv (fun y ↦ (U y - deriv (deriv U) y) * (U y ^ 2 - deriv U
  y ^ 2)) (x - c * t) = 0) : mchMomentumResidual (travellingWaveAnsatz c U) x t = 0 := by
  rw [mchMomentumResidual_travellingWaveAnsatz hS hU hz, hode]
/-- A $C^3$ profile $U$ solving the mCH travelling-wave ODE on an open set $S$ produces a pointwise
solution of the expanded cubic mCH PDE `mchExpandedResidual (travellingWaveAnsatz c U) x t = 0`. -/
theorem mchExpandedResidual_travellingWaveAnsatz_eq_zero_of_ode {S : Set ℝ} {c : ℝ} {U : ℝ → ℝ} {x t
  : ℝ} (hS : IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hz : x - c * t ∈ S) (hode : -c * deriv (fun y ↦ U
  y - deriv (deriv U) y) (x - c * t) + deriv (fun y ↦ (U y - deriv (deriv U) y) * (U y ^ 2 - deriv U
  y ^ 2)) (x - c * t) = 0) : mchExpandedResidual (travellingWaveAnsatz c U) x t = 0 := by
  obtain ⟨ht0, ht2, hx0, hx1, hx2⟩ := differentiableAt_travellingWaveAnsatz_jet hS hU hz
  rw [mchExpandedResidual_eq_mchMomentumResidual _ x t ht0 ht2 hx0 hx1 hx2]
  exact mchMomentumResidual_travellingWaveAnsatz_eq_zero_of_ode hS hU hz hode
/-- Any $C^3$ solution $U$ of the first-integral equation $(U(z) - U''(z))(U(z)^2 - U'(z)^2 - c) =
k$ on an open set $S$ yields `mchMomentumResidual (travellingWaveAnsatz c U) x t = 0` for $x - c t
\in S$. -/
theorem mchMomentumResidual_travellingWaveAnsatz_eq_zero_of_firstIntegral {S : Set ℝ} {c k : ℝ} {U :
  ℝ → ℝ} {x t : ℝ} (hS : IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hfirst : ∀ z ∈ S, (U z - deriv (deriv
  U) z) * (U z ^ 2 - deriv U z ^ 2 - c) = k) (hz : x - c * t ∈ S) : mchMomentumResidual
  (travellingWaveAnsatz c U) x t = 0 := mchMomentumResidual_travellingWaveAnsatz_eq_zero_of_ode hS
  hU hz (mchTravRealODE_of_firstIntegral hS hU hfirst (x - c * t) hz)
/-- Any $C^3$ solution $U$ of the first-integral equation $(U(z) - U''(z))(U(z)^2 - U'(z)^2 - c) =
k$ on an open set $S$ yields `mchExpandedResidual (travellingWaveAnsatz c U) x t = 0` for $x - c t
\in S$. -/
theorem mchExpandedResidual_travellingWaveAnsatz_eq_zero_of_firstIntegral {S : Set ℝ} {c k : ℝ} {U :
  ℝ → ℝ} {x t : ℝ} (hS : IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hfirst : ∀ z ∈ S, (U z - deriv (deriv
  U) z) * (U z ^ 2 - deriv U z ^ 2 - c) = k) (hz : x - c * t ∈ S) : mchExpandedResidual
  (travellingWaveAnsatz c U) x t = 0 := mchExpandedResidual_travellingWaveAnsatz_eq_zero_of_ode hS
  hU hz (mchTravRealODE_of_firstIntegral hS hU hfirst (x - c * t) hz)
/-- Domain-level mCH momentum solution theorem: if $U$ is $C^3$ on open $S$ and solves the first
integral $(U - U'')(U^2 - U'^2 - c) = k$, then `travellingWaveAnsatz c U` satisfies
`IsMCHMomentumSolOn` on $\{(x, t) \mid x - c t \in S\}$. -/
theorem isMCHMomentumSolOn_travellingWaveAnsatz_of_firstIntegral {S : Set ℝ} {c k : ℝ} {U : ℝ → ℝ}
  (hS : IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hfirst : ∀ z ∈ S, (U z - deriv (deriv U) z) * (U z ^ 2
  - deriv U z ^ 2 - c) = k) : IsMCHMomentumSolOn (travellingWaveAnsatz c U) {p | p.1 - c * p.2 ∈ S}
  := by
  intro p hp
  exact mchMomentumResidual_travellingWaveAnsatz_eq_zero_of_firstIntegral hS hU hfirst hp
/-- Domain-level mCH expanded-PDE solution theorem: if $U$ is $C^3$ on open $S$ and solves the first
integral $(U - U'')(U^2 - U'^2 - c) = k$, then `travellingWaveAnsatz c U` satisfies
`IsMCHExpandedSolOn` on $\{(x, t) \mid x - c t \in S\}$. -/
theorem isMCHExpandedSolOn_travellingWaveAnsatz_of_firstIntegral {S : Set ℝ} {c k : ℝ} {U : ℝ → ℝ}
  (hS : IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hfirst : ∀ z ∈ S, (U z - deriv (deriv U) z) * (U z ^ 2
  - deriv U z ^ 2 - c) = k) : IsMCHExpandedSolOn (travellingWaveAnsatz c U) {p | p.1 - c * p.2 ∈ S}
  := by
  rw [isMCHExpandedSolOn_iff_isMCHMomentumSolOn _ _
    (fun p hp ↦ (differentiableAt_travellingWaveAnsatz_jet hS hU hp).1)
    (fun p hp ↦ (differentiableAt_travellingWaveAnsatz_jet hS hU hp).2.1)
    (fun p hp ↦ (differentiableAt_travellingWaveAnsatz_jet hS hU hp).2.2.1)
    (fun p hp ↦ (differentiableAt_travellingWaveAnsatz_jet hS hU hp).2.2.2.1)
    (fun p hp ↦ (differentiableAt_travellingWaveAnsatz_jet hS hU hp).2.2.2.2)]
  exact isMCHMomentumSolOn_travellingWaveAnsatz_of_firstIntegral hS hU hfirst
private lemma mchTrav_realSlice_firstIntegral (L : PeriodPair) {W Z₀ : ℂ} {I S : Set ℝ}
    {ζ U : ℝ → ℝ}
    (hI : IsOpen I) (hS : IsOpen S) (hU : ContDiffOn ℝ 3 U S) (hsurj : SurjOn ζ I S)
    (hW : W ∉ L.lattice) (hW' : ℘'[L] W ≠ 0) (hc_im : (mchTravVelocityC L W).im = 0)
    (hct_im : (mchTravCtilde L W).im = 0)
    (hlocus : ∀ s ∈ I, ((s : ℂ) + Z₀) ∉ L.lattice ∧ ((s : ℂ) + Z₀) + W ∉ L.lattice ∧
      ((s : ℂ) + Z₀) - W ∉ L.lattice)
    (hv_ne : ∀ s ∈ I, mchTravVtilde L W ((s : ℂ) + Z₀) ≠ 0)
    (hv_im : ∀ s ∈ I, (mchTravVtilde L W ((s : ℂ) + Z₀)).im = 0)
    (hζ_deriv : ∀ s ∈ I, HasDerivAt ζ (2 * (mchTravVtilde L W ((s : ℂ) + Z₀)).re) s)
    (hU_param : ∀ s ∈ I, Complex.ofReal (U (ζ s)) = mchTravProfileU L W ((s : ℂ) + Z₀)) :
    ∀ z ∈ S, (U z - deriv (deriv U) z) *
      (U z ^ 2 - deriv U z ^ 2 - (mchTravVelocityC L W).re) = -8 * (mchTravCtilde L W).re := by
  intro z hz; obtain ⟨s, hs, hζs⟩ := hsurj hz
  let Uz : ℂ → ℂ := fun u ↦ deriv (mchTravProfileU L W) u / (2 * mchTravVtilde L W u)
  have hv_cast : ∀ r ∈ I, Complex.ofReal (2 * (mchTravVtilde L W ((r : ℂ) + Z₀)).re) =
      2 * mchTravVtilde L W ((r : ℂ) + Z₀) := fun r hr ↦ by
    have hre_eq : Complex.ofReal (mchTravVtilde L W ((r : ℂ) + Z₀)).re =
        mchTravVtilde L W ((r : ℂ) + Z₀) := Complex.ext rfl (hv_im r hr).symm
    push_cast; rw [hre_eq]
  have hchain : ∀ {g : ℝ → ℝ} {G : ℂ → ℂ} {r : ℝ}, r ∈ I →
      HasDerivAt g (deriv g (ζ r)) (ζ r) →
      HasDerivAt G (deriv G ((r : ℂ) + Z₀)) ((r : ℂ) + Z₀) →
      ((fun t : ℝ ↦ Complex.ofReal (g (ζ t))) =ᶠ[𝓝 r] fun t : ℝ ↦ G ((t : ℂ) + Z₀)) →
      Complex.ofReal (deriv g (ζ r)) =
        deriv G ((r : ℂ) + Z₀) / (2 * mchTravVtilde L W ((r : ℂ) + Z₀)) := by
    intro g G r hr hdg hdG hev
    have hlhs : HasDerivAt (fun t : ℝ ↦ Complex.ofReal (g (ζ t)))
        (Complex.ofReal (deriv g (ζ r)) * (2 * mchTravVtilde L W ((r : ℂ) + Z₀))) r := by
      refine (hdg.comp r (hζ_deriv r hr)).ofReal_comp.congr_deriv ?_
      rw [Complex.ofReal_mul, hv_cast r hr]
    have hrhs : HasDerivAt (fun t : ℝ ↦ G ((t : ℂ) + Z₀)) (deriv G ((r : ℂ) + Z₀)) r :=
      (hdG.comp_add_const (r : ℂ) Z₀).comp_ofReal
    exact eq_div_of_mul_eq (mul_ne_zero two_ne_zero (hv_ne r hr))
      (hlhs.unique (hrhs.congr_of_eventuallyEq hev))
  have hU'_eq : ∀ r ∈ I, ζ r ∈ S → Complex.ofReal (deriv U (ζ r)) = Uz ((r : ℂ) + Z₀) := by
    intro r hr hζr
    have hdU_c := hasDerivAt_mchTravProfileU L (hlocus r hr).1 hW (hlocus r hr).2.1
      (hlocus r hr).2.2
    exact hchain hr (differentiableAt_iterated_of_contDiffOn_three hS hU hζr).1.hasDerivAt
      (hdU_c.congr_deriv hdU_c.deriv.symm)
      (by filter_upwards [hI.mem_nhds hr] with t ht using hU_param t ht)
  have hUz_ev : Uz =ᶠ[𝓝 ((s : ℂ) + Z₀)]
      fun w ↦ -2 * mchTravCtilde L W * deriv (mchTravVtilde L W) w := by
    have hv_cont : ContinuousAt (mchTravVtilde L W) ((s : ℂ) + Z₀) :=
      (hasDerivAt_mchTravVtilde L (hlocus s hs).1 hW (hlocus s hs).2.1
        (hlocus s hs).2.2).continuousAt
    filter_upwards [eventually_notMem_lattice_add_sub L (hlocus s hs).1 (hlocus s hs).2.1
      (hlocus s hs).2.2, hv_cont.eventually_ne (hv_ne s hs)] with w ⟨hw, hwadd, hwsub⟩ hvw
    dsimp only [Uz]; rw [(hasDerivAt_mchTravProfileU L hw hW hwadd hwsub).deriv]
    field_simp [hvw]; ring
  have hdUz_c : HasDerivAt Uz (deriv Uz ((s : ℂ) + Z₀)) ((s : ℂ) + Z₀) := by
    have hd := ((hasDerivAt_deriv_mchTravVtilde L (hlocus s hs).1 hW (hlocus s hs).2.1
      (hlocus s hs).2.2).const_mul (-2 * mchTravCtilde L W)).congr_of_eventuallyEq hUz_ev
    exact hd.congr_deriv hd.deriv.symm
  have hU''_eq : Complex.ofReal (deriv (deriv U) z) =
      deriv Uz ((s : ℂ) + Z₀) / (2 * mchTravVtilde L W ((s : ℂ) + Z₀)) := by
    rw [← hζs]
    refine hchain hs
      (differentiableAt_iterated_of_contDiffOn_three hS hU (hζs ▸ hz)).2.1.hasDerivAt hdUz_c ?_
    filter_upwards [hI.mem_nhds hs,
      (hζ_deriv s hs).continuousAt.eventually (hS.mem_nhds (hζs ▸ hz))] with t ht hζt
    exact hU'_eq t ht hζt
  have hparam : (mchTravProfileU L W ((s : ℂ) + Z₀) ^ 2 - Uz ((s : ℂ) + Z₀) ^ 2 -
      mchTravVelocityC L W) * (mchTravProfileU L W ((s : ℂ) + Z₀) -
      deriv Uz ((s : ℂ) + Z₀) / (2 * mchTravVtilde L W ((s : ℂ) + Z₀))) +
      8 * mchTravCtilde L W = 0 :=
    (mchTrav_parametric_solution L (hlocus s hs).1 hW (hlocus s hs).2.1 (hlocus s hs).2.2 hW'
      (hv_ne s hs)).2.2.2
  rw [← hU_param s hs, ← hU'_eq s hs (hζs ▸ hz), hζs, ← hU''_eq,
    (Complex.ext rfl hc_im : mchTravVelocityC L W = Complex.ofReal (mchTravVelocityC L W).re),
    (Complex.ext rfl hct_im : mchTravCtilde L W = Complex.ofReal (mchTravCtilde L W).re)]
    at hparam
  have hre : (U z ^ 2 - deriv U z ^ 2 - (mchTravVelocityC L W).re) * (U z - deriv (deriv U) z) +
      8 * (mchTravCtilde L W).re = 0 := by exact_mod_cast hparam
  linear_combination hre
/-- **Local-inverse real-slice Theorem 2.2**: near any regular real point $s_0$ along $Z = s +
Z_0$ where $c$, $\tilde{c}$, $\tilde{v}(s + Z_0)$, and $U(s + Z_0)$ are real and
$\mathrm{Re}\,\tilde{v}(s_0 + Z_0) \neq 0$, inverting the branch-cut-free coordinate
$z_{\mathbb{R}}(s) = \mathrm{mchTravRealCoordZ}(L, W, c_0, Z_0, s)$ via
`ContDiffAt.to_localInverse` produces a smooth ($C^\infty$) real profile $U$ on an open
neighborhood $V \ni z_{\mathbb{R}}(s_0)$ solving the first-integral ODE and both
`IsMCHMomentumSolOn` and `IsMCHExpandedSolOn`. -/
theorem mchTrav_localInverse_solves_mch (L : PeriodPair) (W c₀ Z₀ : ℂ) (s₀ : ℝ)
    (hW : W ∉ L.lattice) (hW' : ℘'[L] W ≠ 0) (hc_im : (mchTravVelocityC L W).im = 0)
    (hct_im : (mchTravCtilde L W).im = 0)
    (hlocus : ∀ᶠ s : ℝ in 𝓝 s₀, ((s : ℂ) + Z₀) ∉ L.lattice ∧
      ((s : ℂ) + Z₀) + W ∉ L.lattice ∧ ((s : ℂ) + Z₀) - W ∉ L.lattice)
    (hv_im : ∀ᶠ s : ℝ in 𝓝 s₀, (mchTravVtilde L W ((s : ℂ) + Z₀)).im = 0)
    (hU_im : ∀ᶠ s : ℝ in 𝓝 s₀, (mchTravProfileU L W ((s : ℂ) + Z₀)).im = 0)
    (hv_re : (mchTravVtilde L W ((s₀ : ℂ) + Z₀)).re ≠ 0) :
    ∃ (U : ℝ → ℝ) (V : Set ℝ),
      IsOpen V ∧ mchTravRealCoordZ L W c₀ Z₀ s₀ ∈ V ∧ ContDiffOn ℝ ∞ U V ∧
      (∀ᶠ s : ℝ in 𝓝 s₀, U (mchTravRealCoordZ L W c₀ Z₀ s) =
        (mchTravProfileU L W ((s : ℂ) + Z₀)).re) ∧
      (∀ z ∈ V, (U z - deriv (deriv U) z) *
        (U z ^ 2 - deriv U z ^ 2 - (mchTravVelocityC L W).re) = -8 * (mchTravCtilde L W).re) ∧
      IsMCHMomentumSolOn (travellingWaveAnsatz (mchTravVelocityC L W).re U)
        {p | p.1 - (mchTravVelocityC L W).re * p.2 ∈ V} ∧
      IsMCHExpandedSolOn (travellingWaveAnsatz (mchTravVelocityC L W).re U)
        {p | p.1 - (mchTravVelocityC L W).re * p.2 ∈ V} := by
  let ζ : ℝ → ℝ := mchTravRealCoordZ L W c₀ Z₀
  have hs₀_loc := hlocus.self_of_nhds
  have hζ_sm : ContDiffAt ℝ ∞ ζ s₀ :=
    contDiffAt_mchTravRealCoordZ L W c₀ Z₀ hs₀_loc.1 hW hs₀_loc.2.1 hs₀_loc.2.2
  have hζ_d0 : HasDerivAt ζ (2 * (mchTravVtilde L W ((s₀ : ℂ) + Z₀)).re) s₀ :=
    hasDerivAt_mchTravRealCoordZ L W c₀ Z₀ hs₀_loc.1 hW hs₀_loc.2.1 hs₀_loc.2.2
  have hd0_ne : 2 * (mchTravVtilde L W ((s₀ : ℂ) + Z₀)).re ≠ 0 := mul_ne_zero two_ne_zero hv_re
  have hf' := hζ_d0.hasFDerivAt_equiv hd0_ne
  have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hζ_sm.toOpenPartialHomeomorph ζ hf' hn0
  let ζ_inv : ℝ → ℝ := hζ_sm.localInverse hf' hn0
  have hvt : ContinuousAt (mchTravVtilde L W) ((s₀ : ℂ) + Z₀) :=
    (hasDerivAt_mchTravVtilde L hs₀_loc.1 hW hs₀_loc.2.1 hs₀_loc.2.2).continuousAt
  have hv_cont : ContinuousAt (fun s : ℝ ↦ (mchTravVtilde L W ((s : ℂ) + Z₀)).re) s₀ :=
    Complex.continuous_re.continuousAt.comp_of_eq
      (hvt.comp_of_eq (Complex.continuous_ofReal.continuousAt.add continuousAt_const) rfl) rfl
  have hall : ∀ᶠ s in 𝓝 s₀, s ∈ e.source ∧
      (((s : ℂ) + Z₀) ∉ L.lattice ∧ ((s : ℂ) + Z₀) + W ∉ L.lattice ∧
        ((s : ℂ) + Z₀) - W ∉ L.lattice) ∧
      (mchTravVtilde L W ((s : ℂ) + Z₀)).im = 0 ∧
      (mchTravProfileU L W ((s : ℂ) + Z₀)).im = 0 ∧
      (mchTravVtilde L W ((s : ℂ) + Z₀)).re ≠ 0 :=
    Filter.Eventually.and
      (e.open_source.mem_nhds (hζ_sm.mem_toOpenPartialHomeomorph_source hf' hn0))
      (hlocus.and (hv_im.and (hU_im.and (hv_cont.eventually_ne hv_re))))
  obtain ⟨I, hI_sub, hI_open, hs₀_I⟩ := _root_.eventually_nhds_iff.mp hall
  let V : Set ℝ := e.target ∩ ζ_inv ⁻¹' I
  have hV_open : IsOpen V := e.isOpen_inter_preimage_symm hI_open
  have hs₀_V : ζ s₀ ∈ V := ⟨hζ_sm.image_mem_toOpenPartialHomeomorph_target hf' hn0, by
    change hζ_sm.localInverse hf' hn0 (ζ s₀) ∈ I
    rw [hζ_sm.localInverse_apply_image hf' hn0]
    exact hs₀_I⟩
  let U : ℝ → ℝ := fun z ↦ (mchTravProfileU L W ((ζ_inv z : ℂ) + Z₀)).re
  have hζ_inv_cd : ∀ z ∈ V, ContDiffAt ℝ ∞ ζ_inv z := fun z hz ↦ by
    rcases eq_or_ne z (ζ s₀) with rfl | _
    · exact hζ_sm.to_localInverse hf' hn0
    · obtain ⟨-, hs_loc, -, -, hs_vre⟩ := hI_sub (ζ_inv z) hz.2
      exact e.contDiffAt_symm_deriv (mul_ne_zero two_ne_zero hs_vre) hz.1
        (hasDerivAt_mchTravRealCoordZ L W c₀ Z₀ hs_loc.1 hW hs_loc.2.1 hs_loc.2.2)
        (contDiffAt_mchTravRealCoordZ L W c₀ Z₀ hs_loc.1 hW hs_loc.2.1 hs_loc.2.2)
  have hU_cd : ContDiffOn ℝ ∞ U V := fun z hz ↦ by
    obtain ⟨-, hs_loc, -, -, -⟩ := hI_sub (ζ_inv z) hz.2
    exact ((contDiffAt_mchTravProfileU_re L W Z₀ hs_loc.1 hW hs_loc.2.1 hs_loc.2.2).comp z
      (hζ_inv_cd z hz)).contDiffWithinAt
  have hU_ζ : ∀ s ∈ I, U (ζ s) = (mchTravProfileU L W ((s : ℂ) + Z₀)).re := fun s hs ↦ by
    have hleft : ζ_inv (ζ s) = s := e.left_inv (hI_sub s hs).1
    dsimp only [U]; rw [hleft]
  have hU_ev : ∀ᶠ s in 𝓝 s₀, U (ζ s) = (mchTravProfileU L W ((s : ℂ) + Z₀)).re :=
    Filter.eventually_of_mem (hI_open.mem_nhds hs₀_I) hU_ζ
  have hfirst : ∀ z ∈ V, (U z - deriv (deriv U) z) *
      (U z ^ 2 - deriv U z ^ 2 - (mchTravVelocityC L W).re) = -8 * (mchTravCtilde L W).re := by
    refine mchTrav_realSlice_firstIntegral L hI_open hV_open (hU_cd.of_le (by simp))
      (fun z hz ↦ ⟨ζ_inv z, hz.2, e.right_inv hz.1⟩) hW hW' hc_im hct_im
      (fun s hs ↦ (hI_sub s hs).2.1)
      (fun s hs h0 ↦ (hI_sub s hs).2.2.2.2 (by rw [h0, Complex.zero_re]))
      (fun s hs ↦ (hI_sub s hs).2.2.1)
      (fun s hs ↦ by
        obtain ⟨-, hs_loc, -, -, -⟩ := hI_sub s hs
        exact hasDerivAt_mchTravRealCoordZ L W c₀ Z₀ hs_loc.1 hW hs_loc.2.1 hs_loc.2.2)
      (fun s hs ↦ by
        change Complex.ofReal (U (ζ s)) = mchTravProfileU L W ((s : ℂ) + Z₀)
        rw [hU_ζ s hs]
        exact Complex.ext rfl (hI_sub s hs).2.2.2.1.symm)
  exact ⟨U, V, hV_open, hs₀_V, hU_cd, hU_ev, hfirst,
    isMCHMomentumSolOn_travellingWaveAnsatz_of_firstIntegral hV_open (hU_cd.of_le (by simp))
      hfirst,
    isMCHExpandedSolOn_travellingWaveAnsatz_of_firstIntegral hV_open (hU_cd.of_le (by simp))
      hfirst⟩
private lemma complex_eq_ofReal_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext rfl hz
private lemma isRectangularBasis_mchTrav_im_zero {L : PeriodPair} (hL : IsRectangularBasis L)
    {W : ℝ} (hW : (W : ℂ) ∉ L.lattice) :
    (mchTravVelocityC L (W : ℂ)).im = 0 ∧ (mchTravCtilde L (W : ℂ)).im = 0 ∧
      (mchTravKtilde L (W : ℂ)).im = 0 := by
  have hP := complex_eq_ofReal_of_im_eq_zero (weierstrassP_real_im hL.g₂_im hL.g₃_im W)
  have hD := complex_eq_ofReal_of_im_eq_zero (derivWeierstrassP_real_im hL.g₂_im hL.g₃_im W)
  have hg₂ := complex_eq_ofReal_of_im_eq_zero hL.g₂_im
  have hDD : (deriv ℘'[L] (W : ℂ)).im = 0 := by
    rw [L.deriv_derivWeierstrassP hW, hP, hg₂]; norm_cast
  have hDDc := complex_eq_ofReal_of_im_eq_zero hDD
  refine ⟨?_, ?_, ?_⟩
  · rw [mchTravVelocityC_def, hDDc, hD]; norm_cast
  · rw [mchTravCtilde_def, hD]; norm_cast
  · have hct : (mchTravCtilde L (W : ℂ)).im = 0 := by rw [mchTravCtilde_def, hD]; norm_cast
    rw [mchTravKtilde_def, complex_eq_ofReal_of_im_eq_zero hct, hP]; norm_cast
private lemma isRectangularBasis_mchTrav_slice_im_zero {L : PeriodPair}
    (hL : IsRectangularBasis L) {W : ℝ} (hW : (W : ℂ) ∉ L.lattice) (s : ℝ) :
    (mchTravVtilde L (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).im = 0 ∧
      (mchTravProfileU L (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).im = 0 := by
  have hPW := complex_eq_ofReal_of_im_eq_zero (weierstrassP_real_im hL.g₂_im hL.g₃_im W)
  have hDW := complex_eq_ofReal_of_im_eq_zero (derivWeierstrassP_real_im hL.g₂_im hL.g₃_im W)
  have hPs := complex_eq_ofReal_of_im_eq_zero (hL.weierstrassP_add_halfPeriod₃_im s)
  have hDs := complex_eq_ofReal_of_im_eq_zero (hL.derivWeierstrassP_add_halfPeriod₃_im s)
  obtain ⟨-, hct, hkt⟩ := isRectangularBasis_mchTrav_im_zero hL hW
  have hv : (mchTravVtilde L (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).im = 0 := by
    rw [mchTravVtilde_def, hDs, hDW, hPs, hPW]; norm_cast
  refine ⟨hv, ?_⟩
  rw [mchTravProfileU_def, complex_eq_ofReal_of_im_eq_zero hv,
    complex_eq_ofReal_of_im_eq_zero hct, complex_eq_ofReal_of_im_eq_zero hkt]
  norm_cast
/-- **Global smooth bounded periodic Theorem 2.2 on `ℝ + L.halfPeriod₃`**: for any canonical
rectangular lattice `L`, real shift parameter `W : ℝ` with `(W : ℂ) ∉ L.lattice` and
`℘'[L] (W : ℂ) ≠ 0`, and positive real hodograph velocity along `s + L.halfPeriod₃`, the
branch-cut-free coordinate `mchTravRealCoordZ L W c₀ L.halfPeriod₃` is a global $C^\infty$
diffeomorphism $\mathbb{R} \xrightarrow{\sim} \mathbb{R}$, yielding a global $C^\infty$
bounded $T$-periodic mCH travelling-wave solution on all of $\mathbb{R} \times \mathbb{R}$ with
exact period $T = \mathrm{Re}\big(4(\omega_1 \zeta_L(W) - W \zeta_L(\omega_1))\big) > 0$. -/
theorem mchTrav_global_periodic_solves_mch (L : PeriodPair) (hL : IsRectangularBasis L)
    (W : ℝ) (c₀ : ℂ) (hW : (W : ℂ) ∉ L.lattice) (hW' : ℘'[L] (W : ℂ) ≠ 0)
    (hv_pos : ∀ s : ℝ, 0 < (mchTravVtilde L (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).re) :
    ∃ (U : ℝ → ℝ) (T B : ℝ),
      (mchTravVelocityC L (W : ℂ)).im = 0 ∧ (mchTravCtilde L (W : ℂ)).im = 0 ∧
      0 < T ∧
      T = (4 * (L.halfPeriod₁ * L.weierstrassZeta (W : ℂ) -
        (W : ℂ) * L.weierstrassZeta L.halfPeriod₁)).re ∧
      ContDiff ℝ ∞ U ∧ Function.Periodic U T ∧ (∀ z : ℝ, |U z| ≤ B) ∧
      (∀ s : ℝ, U (mchTravRealCoordZ L (W : ℂ) c₀ L.halfPeriod₃ s) =
        (mchTravProfileU L (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).re) ∧
      (∀ z : ℝ, (U z - deriv (deriv U) z) *
        (U z ^ 2 - deriv U z ^ 2 - (mchTravVelocityC L (W : ℂ)).re) =
        -8 * (mchTravCtilde L (W : ℂ)).re) ∧
      IsMCHMomentumSolOn (travellingWaveAnsatz (mchTravVelocityC L (W : ℂ)).re U) Set.univ ∧
      IsMCHExpandedSolOn (travellingWaveAnsatz (mchTravVelocityC L (W : ℂ)).re U) Set.univ := by
  obtain ⟨hc_im, hct_im, -⟩ := isRectangularBasis_mchTrav_im_zero hL hW
  have hloc : ∀ s : ℝ, ((s : ℂ) + L.halfPeriod₃) ∉ L.lattice ∧
      ((s : ℂ) + L.halfPeriod₃) + (W : ℂ) ∉ L.lattice ∧
      ((s : ℂ) + L.halfPeriod₃) - (W : ℂ) ∉ L.lattice := fun s ↦ by
    refine ⟨hL.add_halfPeriod₃_notMem_lattice s, ?_, ?_⟩
    · simpa [add_assoc, add_comm (L.halfPeriod₃), add_left_comm] using
        hL.add_halfPeriod₃_notMem_lattice (s + W)
    · have heq : ((s : ℂ) + L.halfPeriod₃) - (W : ℂ) = ((s - W : ℝ) : ℂ) + L.halfPeriod₃ := by
        push_cast; ring
      rw [heq]; exact hL.add_halfPeriod₃_notMem_lattice (s - W)
  let ζ : ℝ → ℝ := mchTravRealCoordZ L (W : ℂ) c₀ L.halfPeriod₃
  have hζ_deriv : ∀ s : ℝ,
      HasDerivAt ζ (2 * (mchTravVtilde L (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).re) s := fun s ↦
    hasDerivAt_mchTravRealCoordZ L (W : ℂ) c₀ L.halfPeriod₃
      (hloc s).1 hW (hloc s).2.1 (hloc s).2.2
  have hζ_sm : ∀ s : ℝ, ContDiffAt ℝ ∞ ζ s := fun s ↦
    contDiffAt_mchTravRealCoordZ L (W : ℂ) c₀ L.halfPeriod₃
      (hloc s).1 hW (hloc s).2.1 (hloc s).2.2
  have hζ_strict : StrictMono ζ := strictMono_of_deriv_pos fun s ↦ by
    rw [(hζ_deriv s).deriv]; exact mul_pos two_pos (hv_pos s)
  let w : ℂ := 4 * (L.halfPeriod₁ * L.weierstrassZeta (W : ℂ) -
    (W : ℂ) * L.weierstrassZeta L.halfPeriod₁)
  let T : ℝ := w.re
  have hζ_shift : ∀ s : ℝ, ζ (s + L.ω₁.re) = ζ s + T := fun s ↦ by
    have harg : ((s + L.ω₁.re : ℝ) : ℂ) + L.halfPeriod₃ = ((s : ℂ) + L.halfPeriod₃) + L.ω₁ := by
      push_cast; rw [← hL.ω₁_eq_ofReal]; ring
    have hexp : mchTravExpZ L (W : ℂ) c₀ (((s + L.ω₁.re : ℝ) : ℂ) + L.halfPeriod₃) =
        Complex.exp w * mchTravExpZ L (W : ℂ) c₀ ((s : ℂ) + L.halfPeriod₃) := by
      rw [harg, mchTravExpZ_add_period₁, mchTravCoordZ_period_shift]
    have hE_ne : ‖mchTravExpZ L (W : ℂ) c₀ ((s : ℂ) + L.halfPeriod₃)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (mchTravExpZ_ne_zero L c₀ (hloc s).1 (hloc s).2.1)
    dsimp only [ζ, mchTravRealCoordZ]
    rw [hexp, norm_mul, Complex.norm_exp, Real.log_mul (Real.exp_pos T).ne' hE_ne, Real.log_exp]
    ring
  have hT_pos : 0 < T := by
    have hlt := hζ_strict (by linarith [hL.ω₁_re_pos] : (0 : ℝ) < 0 + L.ω₁.re)
    rw [hζ_shift 0] at hlt; linarith
  have hζ_nshift : ∀ s : ℝ, ∀ n : ℕ, ζ (s + (n : ℝ) * L.ω₁.re) = ζ s + (n : ℝ) * T := by
    intro s n; induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, hζ_shift, ih]; ring
  have hζ_zshift : ∀ s : ℝ, ∀ n : ℤ, ζ (s + (n : ℝ) * L.ω₁.re) = ζ s + (n : ℝ) * T := by
    intro s n; rcases n with n | n
    · simpa using hζ_nshift s n
    · have h := hζ_nshift (s - ((n + 1 : ℕ) : ℝ) * L.ω₁.re) (n + 1)
      have heq : s - ((n + 1 : ℕ) : ℝ) * L.ω₁.re + ((n + 1 : ℕ) : ℝ) * L.ω₁.re = s := by ring
      rw [heq] at h
      have hneg : s + ((Int.negSucc n : ℤ) : ℝ) * L.ω₁.re =
          s - ((n + 1 : ℕ) : ℝ) * L.ω₁.re := by
        rw [Int.cast_negSucc]; push_cast; ring
      rw [hneg, Int.cast_negSucc]; push_cast at h ⊢; linarith
  have hζ_surj : Function.Surjective ζ := fun y ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt ((|y - ζ 0| + 1) / T)
    have hnT : |y - ζ 0| < (n : ℝ) * T := by
      have h1 := (div_lt_iff₀ hT_pos).mp hn; linarith
    have hy_mem : y ∈ Set.Icc (ζ (-(n : ℤ) * L.ω₁.re)) (ζ ((n : ℤ) * L.ω₁.re)) := by
      have hl := hζ_zshift 0 (-n : ℤ)
      have hr := hζ_zshift 0 (n : ℤ)
      simp only [zero_add, Int.cast_neg, Int.cast_natCast] at hl hr
      simp only [Int.cast_natCast]
      rw [hl, hr]; constructor <;> linarith [(abs_lt.mp hnT).1, (abs_lt.mp hnT).2]
    have hle : (-(n : ℤ) : ℝ) * L.ω₁.re ≤ ((n : ℤ) : ℝ) * L.ω₁.re := by
      push_cast; nlinarith [hL.ω₁_re_pos.le, (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    have hcont : Continuous ζ :=
      continuous_iff_continuousAt.mpr fun s ↦ (hζ_deriv s).continuousAt
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc hle hcont.continuousOn hy_mem
    exact ⟨s, hs⟩
  let e : ℝ ≃ ℝ := Equiv.ofBijective ζ ⟨hζ_strict.injective, hζ_surj⟩
  let ζ_inv : ℝ → ℝ := e.symm
  have hζ_inv_cd : ContDiff ℝ ∞ ζ_inv := by
    rw [contDiff_iff_contDiffAt]; intro z₀
    let s₀ := ζ_inv z₀
    have hz₀ : ζ s₀ = z₀ := e.apply_symm_apply z₀
    have hd_ne : 2 * (mchTravVtilde L (W : ℂ) ((s₀ : ℂ) + L.halfPeriod₃)).re ≠ 0 :=
      (mul_pos two_pos (hv_pos s₀)).ne'
    have hf' := (hζ_deriv s₀).hasFDerivAt_equiv hd_ne
    have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    let g := (hζ_sm s₀).localInverse hf' hn0
    have hg_sm : ContDiffAt ℝ ∞ g (ζ s₀) := (hζ_sm s₀).to_localInverse hf' hn0
    have hstrict := (hζ_sm s₀).hasStrictFDerivAt hf' hn0
    have hev : g =ᶠ[𝓝 (ζ s₀)] ζ_inv := by
      filter_upwards [hstrict.eventually_right_inverse] with z hz
      calc g z = ζ_inv (ζ (g z)) := (e.symm_apply_apply (g z)).symm
        _ = ζ_inv z := congrArg ζ_inv hz
    rw [← hz₀]; exact hg_sm.congr_of_eventuallyEq hev.symm
  let U : ℝ → ℝ := fun z ↦ (mchTravProfileU L (W : ℂ) ((ζ_inv z : ℂ) + L.halfPeriod₃)).re
  have hU_cd : ContDiff ℝ ∞ U := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact (contDiffAt_mchTravProfileU_re L (W : ℂ) L.halfPeriod₃ (hloc (ζ_inv z)).1 hW
      (hloc (ζ_inv z)).2.1 (hloc (ζ_inv z)).2.2).comp z hζ_inv_cd.contDiffAt
  have hU_per : Function.Periodic U T := fun z ↦ by
    have hζ_per : ζ (ζ_inv z + L.ω₁.re) = z + T := by
      rw [hζ_shift (ζ_inv z)]; exact congrArg (· + T) (e.apply_symm_apply z)
    have hinv_per : ζ_inv (z + T) = ζ_inv z + L.ω₁.re :=
      e.symm_apply_eq.mpr hζ_per.symm
    have harg : ((ζ_inv z + L.ω₁.re : ℝ) : ℂ) + L.halfPeriod₃ =
        ((ζ_inv z : ℂ) + L.halfPeriod₃) + (⟨L.ω₁, L.ω₁_mem_lattice⟩ : L.lattice) := by
      push_cast; rw [← hL.ω₁_eq_ofReal]; ring
    dsimp only [U]
    rw [hinv_per, harg, mchTravProfileU_add_coe]
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hU_cd.continuous.continuousOn
  have hU_bdd : ∀ z : ℝ, |U z| ≤ B := fun z ↦ by
    let k : ℤ := ⌊z / T⌋
    let y : ℝ := z - (k : ℝ) * T
    have hy0 : 0 ≤ y := by
      have h1 := (mul_le_mul_of_nonneg_right (Int.floor_le (z / T)) hT_pos.le).trans_eq
        (div_mul_cancel₀ z hT_pos.ne')
      dsimp only [y, k]; linarith
    have hyT : y ≤ T := by
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (z / T)) hT_pos
      rw [div_mul_cancel₀ z hT_pos.ne', add_mul, one_mul] at h2
      dsimp only [y, k]; linarith
    have hUy : U z = U y := (hU_per.sub_int_mul_eq k).symm
    rw [hUy]; exact hB y ⟨hy0, hyT⟩
  have hU_param_re : ∀ s : ℝ, U (ζ s) =
      (mchTravProfileU L (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).re := fun s ↦ by
    change (mchTravProfileU L (W : ℂ) ((e.symm (e s) : ℂ) + L.halfPeriod₃)).re =
      (mchTravProfileU L (W : ℂ) ((s : ℂ) + L.halfPeriod₃)).re
    rw [e.symm_apply_apply s]
  have hfirst : ∀ z ∈ Set.univ, (U z - deriv (deriv U) z) *
      (U z ^ 2 - deriv U z ^ 2 - (mchTravVelocityC L (W : ℂ)).re) =
      -8 * (mchTravCtilde L (W : ℂ)).re := by
    refine mchTrav_realSlice_firstIntegral L isOpen_univ isOpen_univ
      (hU_cd.contDiffOn.of_le (by simp))
      (fun z _ ↦ ⟨ζ_inv z, trivial, e.apply_symm_apply z⟩) hW hW' hc_im hct_im
      (fun s _ ↦ hloc s)
      (fun s _ h0 ↦ (hv_pos s).ne' (by rw [h0, Complex.zero_re]))
      (fun s _ ↦ (isRectangularBasis_mchTrav_slice_im_zero hL hW s).1)
      (fun s _ ↦ hζ_deriv s)
      (fun s _ ↦ by
        change Complex.ofReal (U (ζ s)) = mchTravProfileU L (W : ℂ) ((s : ℂ) + L.halfPeriod₃)
        rw [hU_param_re s]
        exact Complex.ext rfl (isRectangularBasis_mchTrav_slice_im_zero hL hW s).2.symm)
  have hmom := isMCHMomentumSolOn_travellingWaveAnsatz_of_firstIntegral isOpen_univ
    (hU_cd.contDiffOn.of_le (by simp)) hfirst
  have hexp := isMCHExpandedSolOn_travellingWaveAnsatz_of_firstIntegral isOpen_univ
    (hU_cd.contDiffOn.of_le (by simp)) hfirst
  exact ⟨U, T, B, hc_im, hct_im, hT_pos, rfl, hU_cd, hU_per, hU_bdd, hU_param_re,
    fun z ↦ hfirst z trivial, by simpa using hmom, by simpa using hexp⟩
/-- **Example 2.3 hodograph positivity**: for $L = \mathrm{exampleCubicLattice}$ ($g_2 = 4, g_3 =
-1$) and $W = 1$, $\mathrm{Re}\,\tilde{v}(s + \omega_3) > 0$ for all $s \in \mathbb{R}$, so
$z_{\mathbb{R}}'(s) = 2\tilde{v}(s + \omega_3) > 0$ globally. -/
theorem mchTravExample23_vtilde_pos (s : ℝ) :
    0 < (mchTravVtilde exampleCubicLattice 1 ((s : ℂ) + exampleCubicLattice.halfPeriod₃)).re := by
  let L := exampleCubicLattice
  obtain ⟨-, -, hP1_gt, hP1_im, hD1_neg, hD1_im, -⟩ := exampleCubicLattice_halfPeriod₁_gt_one
  obtain ⟨-, hPs_im, hDs_im, -, hPs_lt, -, -, hD_sq_lt⟩ :=
    exampleCubicLattice_add_halfPeriod₃_bounds s
  let Ps := (℘[L] ((s : ℂ) + L.halfPeriod₃)).re
  let P1 := (℘[L] 1).re
  let Ds := (℘'[L] ((s : ℂ) + L.halfPeriod₃)).re
  let D1 := (℘'[L] 1).re
  have hv_re : (mchTravVtilde L 1 ((s : ℂ) + L.halfPeriod₃)).re =
      -1 / 2 * ((Ds - D1) / (Ps - P1)) := by
    rw [mchTravVtilde_def, complex_eq_ofReal_of_im_eq_zero hDs_im,
      complex_eq_ofReal_of_im_eq_zero hD1_im, complex_eq_ofReal_of_im_eq_zero hPs_im,
      complex_eq_ofReal_of_im_eq_zero hP1_im]
    norm_cast
  have hden_neg : Ps - P1 < 0 := by dsimp only [Ps, P1]; linarith
  have hnum_pos : 0 < Ds - D1 := by
    have hlt : D1 < Ds := by by_contra! hle; nlinarith
    linarith
  rw [hv_re]
  exact mul_pos_of_neg_of_neg (by norm_num) (div_neg_of_pos_of_neg hnum_pos hden_neg)
/-- **Example 2.3 non-constancy**: for $L = \mathrm{exampleCubicLattice}$ and $W = 1$,
$\mathrm{mchTravProfileU}(L, 1, \omega_3) \neq \mathrm{mchTravProfileU}(L, 1, \omega_1 + \omega_3)$
since $\wp_L(\omega_3) = e_3 \neq e_2 = \wp_L(\omega_1 + \omega_3)$. -/
theorem mchTravExample23_profileU_nonconst :
    mchTravProfileU exampleCubicLattice 1 (0 + exampleCubicLattice.halfPeriod₃) ≠
      mchTravProfileU exampleCubicLattice 1
        ((exampleCubicLattice.halfPeriod₁.re : ℂ) + exampleCubicLattice.halfPeriod₃) := by
  let L := exampleCubicLattice
  have hL := exampleCubicLattice_isRectangularBasis
  obtain ⟨-, -, hP1_gt, hP1_im, hD1_neg, hD1_im, -⟩ := exampleCubicLattice_halfPeriod₁_gt_one
  obtain ⟨-, he₂_lt0, he₃_gt0, he₃_lt, -, -, he₁_im, he₂_im, he₃_im⟩ := exampleCubicLattice_roots
  have hD1_ne : ℘'[L] 1 ≠ 0 := mt (congrArg Complex.re) hD1_neg.ne
  have hct_ne : mchTravCtilde L 1 ≠ 0 := by
    rw [mchTravCtilde_def]; exact div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero hD1_ne)
  have harg1 : (exampleCubicLattice.halfPeriod₁.re : ℂ) + L.halfPeriod₃ =
      L.halfPeriod₂ + (⟨L.ω₁, L.ω₁_mem_lattice⟩ : L.lattice) := by
    rw [← hL.halfPeriod₁_eq_ofReal, L.halfPeriod₁_def, L.halfPeriod₂_def, L.halfPeriod₃_def]
    ring
  have hden0 : L.e₃ - ℘[L] 1 ≠ 0 := mt (congrArg Complex.re) (by
    rw [Complex.sub_re, Complex.zero_re]; linarith)
  have hden1 : L.e₂ - ℘[L] 1 ≠ 0 := mt (congrArg Complex.re) (by
    rw [Complex.sub_re, Complex.zero_re]; linarith)
  have hv0 : mchTravVtilde L 1 (0 + L.halfPeriod₃) = ℘'[L] 1 / (2 * (L.e₃ - ℘[L] 1)) := by
    rw [mchTravVtilde_def, zero_add, L.derivWeierstrassP_halfPeriod₃, ← L.e₃_def]
    field_simp [hden0]; ring
  have hv1 : mchTravVtilde L 1 ((L.halfPeriod₁.re : ℂ) + L.halfPeriod₃) =
      ℘'[L] 1 / (2 * (L.e₂ - ℘[L] 1)) := by
    rw [mchTravVtilde_def, harg1, L.derivWeierstrassP_add_coe, L.weierstrassP_add_coe,
      L.derivWeierstrassP_halfPeriod₂, ← L.e₂_def]
    field_simp [hden1]; ring
  have hv_ne : mchTravVtilde L 1 (0 + L.halfPeriod₃) ≠
      mchTravVtilde L 1 ((L.halfPeriod₁.re : ℂ) + L.halfPeriod₃) := by
    intro heq
    rw [hv0, hv1] at heq
    have hden0' : 2 * (L.e₃ - ℘[L] 1) ≠ 0 := mul_ne_zero two_ne_zero hden0
    have hden1' : 2 * (L.e₂ - ℘[L] 1) ≠ 0 := mul_ne_zero two_ne_zero hden1
    have hcross : ℘'[L] 1 * (2 * (L.e₂ - ℘[L] 1)) = ℘'[L] 1 * (2 * (L.e₃ - ℘[L] 1)) :=
      (div_eq_div_iff hden0' hden1').mp heq
    have heq_den := mul_left_cancel₀ (mul_ne_zero hD1_ne two_ne_zero)
      (by linear_combination hcross :
        (℘'[L] 1 * 2) * (L.e₂ - ℘[L] 1) = (℘'[L] 1 * 2) * (L.e₃ - ℘[L] 1))
    exact L.e₂_ne_e₃ (by linear_combination heq_den)
  have hv_sum_ne : mchTravVtilde L 1 (0 + L.halfPeriod₃) +
      mchTravVtilde L 1 ((L.halfPeriod₁.re : ℂ) + L.halfPeriod₃) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [Complex.add_re, Complex.zero_re] at hre
    have hp0 := mchTravExample23_vtilde_pos 0
    have hp1 := mchTravExample23_vtilde_pos L.halfPeriod₁.re
    simp only [Complex.ofReal_zero] at hp0
    linarith
  intro hUeq
  rw [mchTravProfileU_def, mchTravProfileU_def] at hUeq
  have hsq_eq : mchTravVtilde L 1 (0 + L.halfPeriod₃) ^ 2 =
      mchTravVtilde L 1 ((L.halfPeriod₁.re : ℂ) + L.halfPeriod₃) ^ 2 := by
    have hmul : (-2 * mchTravCtilde L 1) * (mchTravVtilde L 1 (0 + L.halfPeriod₃) ^ 2 -
        mchTravVtilde L 1 ((L.halfPeriod₁.re : ℂ) + L.halfPeriod₃) ^ 2) = 0 := by
      linear_combination hUeq
    exact eq_of_sub_eq_zero ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hct_ne))
  have hfac : (mchTravVtilde L 1 (0 + L.halfPeriod₃) -
        mchTravVtilde L 1 ((L.halfPeriod₁.re : ℂ) + L.halfPeriod₃)) *
      (mchTravVtilde L 1 (0 + L.halfPeriod₃) +
        mchTravVtilde L 1 ((L.halfPeriod₁.re : ℂ) + L.halfPeriod₃)) = 0 := by
    linear_combination hsq_eq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exact hv_ne (sub_eq_zero.mp hsub)
  · exact hv_sum_ne hadd
/-- **Example 2.3 unconditional existence of a global smooth bounded non-constant periodic mCH
travelling-wave solution**: for $g_2 = 4$, $g_3 = -1$, and $W = 1$, there exist a rectangular
lattice $L$, a global $C^\infty$ non-constant bounded $T$-periodic profile $U : \mathbb{R} \to
\mathbb{R}$ with exact period $T = \mathrm{Re}\big(4(\omega_1 \zeta_L(1) -
\zeta_L(\omega_1))\big) > 0$ parameterized by $z_{\mathbb{R}} = \mathrm{mchTravRealCoordZ}(L,
1, 0, \omega_3)$, such that $u(x, t) = U(x - c t)$ solves both `IsMCHMomentumSolOn` and
`IsMCHExpandedSolOn` globally on $\mathbb{R} \times \mathbb{R}$. -/
theorem mchTravExample23_exists_global_periodic_solution :
    ∃ (L : PeriodPair) (U : ℝ → ℝ) (T B : ℝ),
      L.g₂ = 4 ∧ L.g₃ = -1 ∧ IsRectangularBasis L ∧
      (1 : ℂ) ∉ L.lattice ∧ ℘'[L] 1 ≠ 0 ∧
      (mchTravVelocityC L 1).im = 0 ∧ (mchTravCtilde L 1).im = 0 ∧
      0 < (mchTravCtilde L 1).re ∧
      (∀ s : ℝ, 0 < (mchTravVtilde L 1 ((s : ℂ) + L.halfPeriod₃)).re) ∧
      0 < T ∧
      T = (4 * (L.halfPeriod₁ * L.weierstrassZeta 1 -
        1 * L.weierstrassZeta L.halfPeriod₁)).re ∧
      ContDiff ℝ ∞ U ∧ Function.Periodic U T ∧
      (∀ z : ℝ, |U z| ≤ B) ∧ (∃ z₁ z₂ : ℝ, U z₁ ≠ U z₂) ∧
      (∀ s : ℝ, U (mchTravRealCoordZ L 1 0 L.halfPeriod₃ s) =
        (mchTravProfileU L 1 ((s : ℂ) + L.halfPeriod₃)).re) ∧
      IsMCHMomentumSolOn (travellingWaveAnsatz (mchTravVelocityC L 1).re U) Set.univ ∧
      IsMCHExpandedSolOn (travellingWaveAnsatz (mchTravVelocityC L 1).re U) Set.univ := by
  let L := exampleCubicLattice
  have hL := exampleCubicLattice_isRectangularBasis
  obtain ⟨-, h1_notMem, -, -, hD1_neg, hD1_im, -⟩ := exampleCubicLattice_halfPeriod₁_gt_one
  have hW : (1 : ℂ) ∉ L.lattice := by simpa using h1_notMem
  have hW' : ℘'[L] 1 ≠ 0 := mt (congrArg Complex.re) hD1_neg.ne
  have hct_pos : 0 < (mchTravCtilde L 1).re := by
    rw [mchTravCtilde_def, complex_eq_ofReal_of_im_eq_zero hD1_im]
    norm_cast
    exact div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg two_pos hD1_neg)
  obtain ⟨U, T, B, hc_im, hct_im, hT_pos, hT_eq, hU_cd, hU_per, hU_bdd, hU_param, -, hmom, hexp⟩ :=
    mchTrav_global_periodic_solves_mch L hL 1 0 hW hW' mchTravExample23_vtilde_pos
  have hnonconst : ∃ z₁ z₂ : ℝ, U z₁ ≠ U z₂ := by
    refine ⟨mchTravRealCoordZ L 1 0 L.halfPeriod₃ 0,
      mchTravRealCoordZ L 1 0 L.halfPeriod₃ L.halfPeriod₁.re, fun heq ↦ ?_⟩
    simp only [Complex.ofReal_one] at hU_param
    rw [hU_param 0, hU_param L.halfPeriod₁.re] at heq
    have h0 := (isRectangularBasis_mchTrav_slice_im_zero hL hW 0).2
    have h1 := (isRectangularBasis_mchTrav_slice_im_zero hL hW L.halfPeriod₁.re).2
    simp only [Complex.ofReal_one, Complex.ofReal_zero] at h0 h1 heq
    exact mchTravExample23_profileU_nonconst (Complex.ext heq (h0.trans h1.symm))
  exact ⟨L, U, T, B, exampleCubicLattice_g₂, exampleCubicLattice_g₃, hL, hW, hW',
    by simpa using hc_im, by simpa using hct_im, by simpa using hct_pos,
    mchTravExample23_vtilde_pos, hT_pos, by simpa using hT_eq, hU_cd, hU_per, hU_bdd, hnonconst,
    by simpa using hU_param, by simpa using hmom, by simpa using hexp⟩
end Papers.arxiv_2205_14767
end
