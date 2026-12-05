module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farbod Hassani, Julian Adamek, Martin Kunz,
   Pan Shi, Peter Wittwer, "A new instability in clustering dark energy?", arXiv:2204.13098
   (v1), https://arxiv.org/abs/2204.13098v1, DOI: https://doi.org/10.1088/1361-6382/ace148.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13098.SphericalSymmetry
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Early-Time Asymptotics, Scaling, and Spherical Hopf–Cole Solutions

This module completes Section 4.1 (`Spherically`, lines 462–502) of Hassani, Adamek, Kunz, Shi,
and Wittwer, *"A new instability in clustering dark energy?"* (`arXiv:2204.13098v1`), building on
`Papers/arxiv_2204_13098/SphericalSymmetry.lean`, using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

* `epsilon2_earlyTime_residual`, `epsilon2_earlyTime_governed_by_first_two_terms`,
  `epsilon0_earlyTime_residual`: early-time ($N \to -\infty$) asymptotic solutions
  $\epsilon_2 \sim \frac{8}{45} e^N \Psi_2^2$ and
  $\epsilon_0 \sim \frac{8}{105} c_s^2 \frac{17 - 6w}{2 - 9w(1 - w)} e^{2N} \Psi_2^2$ of
  Eqs. (4.10)–(4.11), together with confirmation that the third and fourth nonlinear terms of
  Eq. (4.7) are subdominant at $O(e^{2N})$.
* `epsilon2_exact_negPsi2`: exact global solution for $\Psi_2 < 0$,
  $\epsilon_2(N) = -\frac{2}{3}\Psi_2 - \sqrt{-\Psi_2}\,e^{-N/2} + \frac{1}{2}e^{-N}$, and its
  asymptotics as $N \to +\infty$.
* `solvesEpsilon2ODE_scaleInvariant`: exact scaling symmetry
  $\Psi_2 \mapsto \lambda^2 \Psi_2$, $\epsilon_2(N) \mapsto \lambda^2 \epsilon_2(N + 2\ln\lambda)$
  of Eq. (4.11).
* `sphericalPDEMatterTruncatedRHS`, `solvesSphericalPDEMatterTruncated`, `radialHelmholtzODE`,
  `radialSinhKernel`, `sphericalHopfCole_psiODE_iff`, `sphericalHopfCole_reduction`,
  `radialSinhKernel_solves_helmholtz`, `sphericalHopfCole_exact_solution`,
  `sphericalHopfCole_prescribes_taylor2`: spherical Hopf–Cole reduction Eq. (4.12) and the exact
  $\sinh(kr)/(kr)$ solution prescribing any $(\Psi_0, \Psi_2 > 0)$ second-order Taylor data at
  $r = 0$.
* `sphericalSymmetry_joint_nonvacuity_witness`: non-vacuity witness jointly satisfying the
  matter-domination 3D/spherical reduction, linear potential ODE, $\Psi_2 < 0$ exact branch, and
  truncated Hopf–Cole solution.
-/

namespace Papers.arxiv_2204_13098

open Topology Filter

public section

/-! ### 5. Early-Time Asymptotics, Exact $\Psi_2 < 0$ Solution & Scaling -/

private lemma exp_le_one_of_nonpos {x : ℝ} (hx : x ≤ 0) : Real.exp x ≤ 1 :=
  (Real.exp_le_exp.mpr hx).trans Real.exp_zero.le

private lemma hasDerivAt_exp_mul (k x : ℝ) :
    HasDerivAt (fun n : ℝ ↦ Real.exp (k * n)) (k * Real.exp (k * x)) x := by
  have hlin : HasDerivAt (fun n : ℝ ↦ k * n) k x := by
    simpa using (hasDerivAt_id' x).const_mul k
  have hc := (Real.hasDerivAt_exp (k * x)).comp x hlin
  simpa [Function.comp_def, mul_comm] using hc

private lemma abs_add_mul_exp_le {a b N : ℝ} (hN : N ≤ 0) :
    |a + b * Real.exp N| ≤ |a| + |b| := by
  refine (abs_add_le a (b * Real.exp N)).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_pos (Real.exp_pos N)]
  exact mul_le_of_le_one_right (abs_nonneg b) (exp_le_one_of_nonpos hN)

private lemma isBigO_exp_mul_atBot {g : ℝ → ℝ} {k C : ℝ} (_hC : 0 ≤ C)
    (hg : ∀ᶠ N in atBot, |g N| ≤ C) :
    (fun N ↦ Real.exp (k * N) * g N) =O[atBot] (fun N ↦ Real.exp (k * N)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [hg] with N hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (k * N)),
    mul_comm (Real.exp (k * N)) (|g N|)]
  exact mul_le_mul_of_nonneg_right hN (Real.exp_pos (k * N)).le

/-- Early-time residual identity and $O(e^{2N})$ bound for $\epsilon_2(N) = \frac{8}{45}
e^N \Psi_2^2$ (`main.tex` line 462). -/
theorem epsilon2_earlyTime_residual (w Ψ₂ : ℝ) :
    let eps₂ : ℝ → ℝ := fun N ↦ (8 / 45) * Real.exp N * Ψ₂ ^ 2
    (∀ N : ℝ, epsilon2ODELHS w eps₂ N - epsilon2ODERHS w Ψ₂ eps₂ N =
      Real.exp (2 * N) *
        (5 * ((2 / 3) * Ψ₂ + eps₂ N) ^ 3 -
          ((2 / 3) * Ψ₂ * ((1 / 2) * (17 - 6 * w) + 7) + (1 / 3) * (2 - 6 * w) * Ψ₂) *
            ((8 / 45) * Ψ₂ ^ 2) -
          ((1 / 2) * (17 - 6 * w) + 7) * ((8 / 45) * Ψ₂ ^ 2) ^ 2 * Real.exp N)) ∧
    (fun N ↦ epsilon2ODELHS w eps₂ N - epsilon2ODERHS w Ψ₂ eps₂ N) =O[atBot]
      (fun N ↦ Real.exp (2 * N)) := by
  intro eps₂
  have hd1 : ∀ N : ℝ, deriv eps₂ N = eps₂ N := fun N ↦ by
    have hc := ((Real.hasDerivAt_exp N).const_mul (8 / 45 : ℝ)).mul_const (Ψ₂ ^ 2)
    exact (by simpa [eps₂, mul_assoc] using hc : HasDerivAt eps₂ (eps₂ N) N).deriv
  have hres : ∀ N : ℝ, epsilon2ODELHS w eps₂ N - epsilon2ODERHS w Ψ₂ eps₂ N =
      Real.exp (2 * N) *
        (5 * ((2 / 3) * Ψ₂ + eps₂ N) ^ 3 -
          ((2 / 3) * Ψ₂ * ((1 / 2) * (17 - 6 * w) + 7) + (1 / 3) * (2 - 6 * w) * Ψ₂) *
            ((8 / 45) * Ψ₂ ^ 2) -
          ((1 / 2) * (17 - 6 * w) + 7) * ((8 / 45) * Ψ₂ ^ 2) ^ 2 * Real.exp N) := by
    intro N
    rw [epsilon2ODELHS_apply, epsilon2ODERHS_apply, funext hd1, hd1 N,
      show Real.exp (2 * N) = Real.exp N ^ 2 by rw [two_mul, Real.exp_add, sq]]
    dsimp only [eps₂]; ring
  refine ⟨hres, ?_⟩
  simp_rw [hres]
  let A : ℝ := (8 / 45) * Ψ₂ ^ 2
  let B : ℝ := (2 / 3) * Ψ₂ * ((1 / 2) * (17 - 6 * w) + 7) + (1 / 3) * (2 - 6 * w) * Ψ₂
  let M : ℝ := 5 * (|(2 / 3) * Ψ₂| + |A|) ^ 3 + |B * A| + |((1 / 2) * (17 - 6 * w) + 7) * A ^ 2|
  refine isBigO_exp_mul_atBot (C := M) (by dsimp only [M]; positivity) ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with N hN
  have h01 : |(2 / 3) * Ψ₂ + eps₂ N| ≤ |(2 / 3) * Ψ₂| + |A| := by
    simpa [eps₂, A, mul_right_comm] using abs_add_mul_exp_le (a := (2 / 3) * Ψ₂) (b := A) hN
  have h1 : |5 * ((2 / 3) * Ψ₂ + eps₂ N) ^ 3| ≤ 5 * (|(2 / 3) * Ψ₂| + |A|) ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h01 3) (by norm_num)
  have h23 : |-B * A - ((1 / 2) * (17 - 6 * w) + 7) * A ^ 2 * Real.exp N| ≤
      |B * A| + |((1 / 2) * (17 - 6 * w) + 7) * A ^ 2| := by
    rw [show -B * A - ((1 / 2) * (17 - 6 * w) + 7) * A ^ 2 * Real.exp N =
      -(B * A) + (-(((1 / 2) * (17 - 6 * w) + 7) * A ^ 2)) * Real.exp N by ring]
    exact (abs_add_mul_exp_le hN).trans_eq (by rw [abs_neg, abs_neg])
  have htri := abs_add_le (5 * ((2 / 3) * Ψ₂ + eps₂ N) ^ 3)
    (-B * A - ((1 / 2) * (17 - 6 * w) + 7) * A ^ 2 * Real.exp N)
  rw [show 5 * ((2 / 3) * Ψ₂ + eps₂ N) ^ 3 +
      (-B * A - ((1 / 2) * (17 - 6 * w) + 7) * A ^ 2 * Real.exp N) =
    5 * ((2 / 3) * Ψ₂ + eps₂ N) ^ 3 - B * A -
      ((1 / 2) * (17 - 6 * w) + 7) * A ^ 2 * Real.exp N by ring] at htri
  dsimp only [M]; linarith

/-- Confirmation (`main.tex` line 462) that with $\epsilon_2(N) = \frac{8}{45} e^N \Psi_2^2$ and
$\epsilon_0(N) = c_0 e^{2N}$, the third and fourth nonlinear terms on the right-hand side of
Eq. (4.7) are $O(e^{2N})$ as $N \to -\infty$, while the first two quadratic-gradient terms match
the leading $O(e^N)$ coefficient of the $\epsilon_2$ equation. -/
theorem epsilon2_earlyTime_governed_by_first_two_terms
    {w c_s2 Ψ₀ H₀ Ψ₂ c₀ r : ℝ} (hw : w ≠ 1 / 3) (_hr : r ≠ 0) :
    let eps₀ : ℝ → ℝ := fun N ↦ c₀ * Real.exp (2 * N)
    let eps₂ : ℝ → ℝ := fun N ↦ (8 / 45) * Real.exp N * Ψ₂ ^ 2
    let Psi := potentialQuad Ψ₀ H₀ Ψ₂
    let piTilde := piTildeAnsatz w c_s2 Ψ₀ H₀ Ψ₂ eps₀ eps₂
    let term12 : ℝ → ℝ := fun N ↦
      ((4 - 3 * w) / (2 * H₀ ^ 2)) * deriv (piTilde N) r ^ 2 * Real.exp N -
        ((deriv Psi r - 2 * deriv (fun s ↦ deriv (fun n ↦ piTilde n s) N) r) / H₀ ^ 2) *
          deriv (piTilde N) r * Real.exp N
    let term34 : ℝ → ℝ := fun N ↦
      ((3 * piTilde N r + 2 * deriv (fun n ↦ piTilde n r) N - 2 * Psi r) / (2 * H₀ ^ 2 * r)) *
          (2 * deriv (piTilde N) r + r * deriv (deriv (piTilde N)) r) * Real.exp N -
        (deriv (piTilde N) r ^ 2 *
            (2 * deriv (piTilde N) r + 3 * r * deriv (deriv (piTilde N)) r)) /
          (2 * H₀ ^ 4 * r) * Real.exp (2 * N)
    (∀ N : ℝ, sphericalPDEMatterRHS H₀ w Psi piTilde N r = term12 N + term34 N) ∧
    (fun N ↦ term12 N - (1 / 2) * H₀ ^ 2 * r ^ 2 * ((4 / 9) * (1 - 3 * w) * Ψ₂ ^ 2 * Real.exp N))
      =O[atBot] (fun N ↦ Real.exp (2 * N)) ∧
    term34 =O[atBot] (fun N ↦ Real.exp (2 * N)) := by
  intro eps₀ eps₂ Psi piTilde term12 term34
  have _hw5 : 5 - 15 * w ≠ 0 := by intro h; apply hw; linarith
  have hpi_N : ∀ N s : ℝ, deriv (fun n ↦ piTilde n s) N =
      (4 * c_s2 / (5 - 15 * w)) * Ψ₂ * Real.exp N + 2 * eps₀ N +
        (1 / 2) * s ^ 2 * H₀ ^ 2 * eps₂ N := by
    intro N s
    have h1 : HasDerivAt (fun _ : ℝ ↦ (2 / 3) * Ψ₀ + (1 / 3) * s ^ 2 * H₀ ^ 2 * Ψ₂) 0 N :=
      hasDerivAt_const N _
    have h2 : HasDerivAt (fun n ↦ (4 * c_s2 / (5 - 15 * w)) * Ψ₂ * Real.exp n)
        ((4 * c_s2 / (5 - 15 * w)) * Ψ₂ * Real.exp N) N := (Real.hasDerivAt_exp N).const_mul _
    have h3 : HasDerivAt eps₀ (2 * eps₀ N) N := by
      convert (hasDerivAt_exp_mul 2 N).const_mul c₀ using 1; dsimp only [eps₀]; ring
    have h4 : HasDerivAt (fun n ↦ (1 / 2) * s ^ 2 * H₀ ^ 2 * eps₂ n)
        ((1 / 2) * s ^ 2 * H₀ ^ 2 * eps₂ N) N := by
      convert (((Real.hasDerivAt_exp N).const_mul (8 / 45 : ℝ)).mul_const (Ψ₂ ^ 2)).const_mul
        ((1 / 2) * s ^ 2 * H₀ ^ 2) using 1
    have heq : (fun n ↦ piTilde n s) = fun n ↦
        (2 / 3) * Ψ₀ + (1 / 3) * s ^ 2 * H₀ ^ 2 * Ψ₂ +
          (4 * c_s2 / (5 - 15 * w)) * Ψ₂ * Real.exp n + eps₀ n +
          (1 / 2) * s ^ 2 * H₀ ^ 2 * eps₂ n := by
      ext n; simp only [piTilde, piTildeAnsatz_apply]
    rw [heq, (((h1.fun_add h2).fun_add h3).fun_add h4).deriv]; ring
  have hdr_dN : ∀ N : ℝ,
      deriv (fun s ↦ deriv (fun n ↦ piTilde n s) N) r = r * H₀ ^ 2 * eps₂ N := by
    intro N
    rw [show (fun s ↦ deriv (fun n ↦ piTilde n s) N) = fun s ↦
        (4 * c_s2 / (5 - 15 * w)) * Ψ₂ * Real.exp N + 2 * eps₀ N +
          (1 / 2) * s ^ 2 * H₀ ^ 2 * eps₂ N from funext (hpi_N N)]
    have hd := (hasDerivAt_const r
      ((4 * c_s2 / (5 - 15 * w)) * Ψ₂ * Real.exp N + 2 * eps₀ N)).fun_add
      ((((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)).mul_const (H₀ ^ 2)).mul_const (eps₂ N))
    rw [hd.deriv]; ring
  have hdr_pi_fun : ∀ N : ℝ,
      deriv (piTilde N) = fun s ↦ s * H₀ ^ 2 * ((2 / 3) * Ψ₂ + eps₂ N) := by
    intro N; ext s
    have hd1 := (hasDerivAt_const s ((2 / 3) * Ψ₀)).fun_add
      ((((hasDerivAt_pow 2 s).const_mul (1 / 3 : ℝ)).mul_const (H₀ ^ 2)).mul_const Ψ₂)
    have hd3 := ((hd1.fun_add
      (hasDerivAt_const s ((4 * c_s2 / (5 - 15 * w)) * Ψ₂ * Real.exp N))).fun_add
      (hasDerivAt_const s (eps₀ N))).fun_add
      ((((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).mul_const (H₀ ^ 2)).mul_const (eps₂ N))
    have heq : piTilde N = fun t ↦ (2 / 3) * Ψ₀ + (1 / 3) * t ^ 2 * H₀ ^ 2 * Ψ₂ +
        (4 * c_s2 / (5 - 15 * w)) * Ψ₂ * Real.exp N + eps₀ N +
        (1 / 2) * t ^ 2 * H₀ ^ 2 * eps₂ N := by
      ext t; simp only [piTilde, piTildeAnsatz_apply]
    rw [heq, hd3.deriv]; ring
  have hd2r_pi : ∀ N : ℝ,
      deriv (deriv (piTilde N)) r = H₀ ^ 2 * ((2 / 3) * Ψ₂ + eps₂ N) := by
    intro N; rw [hdr_pi_fun N]
    have hd := ((hasDerivAt_id' r).mul_const (H₀ ^ 2)).mul_const ((2 / 3) * Ψ₂ + eps₂ N)
    rw [hd.deriv, one_mul]
  have hdr_Psi : deriv Psi r = r * H₀ ^ 2 * Ψ₂ := by
    have hd := (hasDerivAt_const r Ψ₀).fun_add
      ((((hasDerivAt_pow 2 r).const_mul (1 / 2 : ℝ)).mul_const (H₀ ^ 2)).mul_const Ψ₂)
    rw [show Psi = fun s ↦ Ψ₀ + (1 / 2) * s ^ 2 * H₀ ^ 2 * Ψ₂ from
      funext (fun s ↦ potentialQuad_apply Ψ₀ H₀ Ψ₂ s), hd.deriv]; ring
  have hrhs : ∀ N : ℝ, sphericalPDEMatterRHS H₀ w Psi piTilde N r = term12 N + term34 N := fun N ↦
    by rw [sphericalPDEMatterRHS_apply]; dsimp only [term12, term34]; ring
  refine ⟨hrhs, ?_, ?_⟩
  · have hdiff_eq : ∀ N : ℝ,
        term12 N - (1 / 2) * H₀ ^ 2 * r ^ 2 * ((4 / 9) * (1 - 3 * w) * Ψ₂ ^ 2 * Real.exp N) =
          Real.exp (2 * N) *
            (((4 - 3 * w) / (2 * H₀ ^ 2)) *
                (r * H₀ ^ 2 * (4 / 3 * Ψ₂ + (8 / 45) * Ψ₂ ^ 2 * Real.exp N)) *
                (r * H₀ ^ 2 * ((8 / 45) * Ψ₂ ^ 2)) -
              (r * H₀ ^ 2 * (Ψ₂ * (8 / 45) * Ψ₂ ^ 2 -
                2 * (8 / 45) * Ψ₂ ^ 2 * (2 / 3 * Ψ₂ + (8 / 45) * Ψ₂ ^ 2 * Real.exp N))) * r) := by
      intro N; dsimp only [term12]
      rw [hdr_pi_fun N, hdr_Psi, hdr_dN N,
        show Real.exp (2 * N) = Real.exp N ^ 2 by rw [two_mul, Real.exp_add, sq]]
      by_cases hH₀ : H₀ = 0
      · subst hH₀; simp [eps₂]
      · dsimp only [eps₂]; field_simp; ring
    simp_rw [hdiff_eq]
    by_cases hH₀ : H₀ = 0
    · subst hH₀
      refine isBigO_exp_mul_atBot le_rfl ?_
      filter_upwards with N; simp
    · let K1 := |((4 - 3 * w) / (2 * H₀ ^ 2)) * (r * H₀ ^ 2 * ((8 / 45) * Ψ₂ ^ 2))| *
        (|r * H₀ ^ 2 * (4 / 3 * Ψ₂)| + |r * H₀ ^ 2 * ((8 / 45) * Ψ₂ ^ 2)|)
      let K2 := |r| * (|r * H₀ ^ 2 * (Ψ₂ * (8 / 45) * Ψ₂ ^ 2 -
          2 * (8 / 45) * Ψ₂ ^ 2 * (2 / 3 * Ψ₂))| +
        |r * H₀ ^ 2 * (2 * (8 / 45) * Ψ₂ ^ 2 * ((8 / 45) * Ψ₂ ^ 2))|)
      refine isBigO_exp_mul_atBot (C := K1 + K2) (by dsimp only [K1, K2]; positivity) ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with N hN
      have hpa : |((4 - 3 * w) / (2 * H₀ ^ 2)) *
            (r * H₀ ^ 2 * (4 / 3 * Ψ₂ + (8 / 45) * Ψ₂ ^ 2 * Real.exp N)) *
            (r * H₀ ^ 2 * ((8 / 45) * Ψ₂ ^ 2))| ≤ K1 := by
        rw [show ((4 - 3 * w) / (2 * H₀ ^ 2)) *
            (r * H₀ ^ 2 * (4 / 3 * Ψ₂ + (8 / 45) * Ψ₂ ^ 2 * Real.exp N)) *
            (r * H₀ ^ 2 * ((8 / 45) * Ψ₂ ^ 2)) =
          (((4 - 3 * w) / (2 * H₀ ^ 2)) * (r * H₀ ^ 2 * ((8 / 45) * Ψ₂ ^ 2))) *
            (r * H₀ ^ 2 * (4 / 3 * Ψ₂) + r * H₀ ^ 2 * ((8 / 45) * Ψ₂ ^ 2) * Real.exp N) by ring,
          abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_add_mul_exp_le hN) (abs_nonneg _)
      have hpb : |(r * H₀ ^ 2 * (Ψ₂ * (8 / 45) * Ψ₂ ^ 2 -
            2 * (8 / 45) * Ψ₂ ^ 2 * (2 / 3 * Ψ₂ + (8 / 45) * Ψ₂ ^ 2 * Real.exp N))) * r| ≤ K2 := by
        rw [show (r * H₀ ^ 2 * (Ψ₂ * (8 / 45) * Ψ₂ ^ 2 -
            2 * (8 / 45) * Ψ₂ ^ 2 * (2 / 3 * Ψ₂ + (8 / 45) * Ψ₂ ^ 2 * Real.exp N))) * r =
          r * (r * H₀ ^ 2 * (Ψ₂ * (8 / 45) * Ψ₂ ^ 2 - 2 * (8 / 45) * Ψ₂ ^ 2 * (2 / 3 * Ψ₂)) +
            (-(r * H₀ ^ 2 * (2 * (8 / 45) * Ψ₂ ^ 2 * ((8 / 45) * Ψ₂ ^ 2)))) * Real.exp N) by ring,
          abs_mul]
        exact (mul_le_mul_of_nonneg_left (abs_add_mul_exp_le hN) (abs_nonneg _)).trans_eq
          (by dsimp only [K2]; rw [abs_neg])
      exact (abs_sub _ _).trans (add_le_add hpa hpb)
  · have ht34_eq : ∀ N : ℝ, term34 N = Real.exp (2 * N) *
        ((((3 * (4 * c_s2 / (5 - 15 * w) * Ψ₂) + 2 * (4 * c_s2 / (5 - 15 * w) * Ψ₂)) +
            7 * c₀ * Real.exp N + (5 / 2) * r ^ 2 * H₀ ^ 2 * ((8 / 45) * Ψ₂ ^ 2)) /
            (2 * H₀ ^ 2 * r)) *
          (3 * r * H₀ ^ 2 * ((2 / 3) * Ψ₂ + eps₂ N)) -
          ((r * H₀ ^ 2 * ((2 / 3) * Ψ₂ + eps₂ N)) ^ 2 *
            (5 * r * H₀ ^ 2 * ((2 / 3) * Ψ₂ + eps₂ N))) / (2 * H₀ ^ 4 * r)) := by
      intro N; dsimp only [term34]; rw [hpi_N N r, hd2r_pi N, hdr_pi_fun N]
      simp only [piTilde, Psi, piTildeAnsatz_apply, potentialQuad_apply, eps₀, eps₂]
      rw [show Real.exp (2 * N) = Real.exp N ^ 2 by rw [two_mul, Real.exp_add, sq]]; ring
    rw [funext ht34_eq]
    by_cases hH₀ : H₀ = 0
    · subst hH₀; refine isBigO_exp_mul_atBot le_rfl ?_; filter_upwards with N; simp
    · let A : ℝ := (8 / 45) * Ψ₂ ^ 2
      let L : ℝ := |(2 / 3) * Ψ₂| + |A|
      let C1 : ℝ := (|3 * (4 * c_s2 / (5 - 15 * w) * Ψ₂) + 2 * (4 * c_s2 / (5 - 15 * w) * Ψ₂) +
        (5 / 2) * r ^ 2 * H₀ ^ 2 * A| + |7 * c₀|) / |2 * H₀ ^ 2 * r| * (|3 * r * H₀ ^ 2| * L)
      let C2 : ℝ := ((|r * H₀ ^ 2| * L) ^ 2 * (|5 * r * H₀ ^ 2| * L)) / |2 * H₀ ^ 4 * r|
      refine isBigO_exp_mul_atBot (C := C1 + C2) (by dsimp only [C1, C2]; positivity) ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with N hN
      have hL : |(2 / 3) * Ψ₂ + eps₂ N| ≤ L := by
        simpa [eps₂, A, L, mul_right_comm] using abs_add_mul_exp_le (a := (2 / 3) * Ψ₂) (b := A) hN
      have ha1 : |(3 * (4 * c_s2 / (5 - 15 * w) * Ψ₂) + 2 * (4 * c_s2 / (5 - 15 * w) * Ψ₂) +
            7 * c₀ * Real.exp N + (5 / 2) * r ^ 2 * H₀ ^ 2 * A) / (2 * H₀ ^ 2 * r) *
            (3 * r * H₀ ^ 2 * ((2 / 3) * Ψ₂ + eps₂ N))| ≤ C1 := by
        dsimp only [C1]
        rw [abs_mul, abs_div, abs_mul (3 * r * H₀ ^ 2)]
        refine mul_le_mul (div_le_div_of_nonneg_right ?_ (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hL (abs_nonneg _)) (by positivity) (by positivity)
        rw [show 3 * (4 * c_s2 / (5 - 15 * w) * Ψ₂) + 2 * (4 * c_s2 / (5 - 15 * w) * Ψ₂) +
            7 * c₀ * Real.exp N + (5 / 2) * r ^ 2 * H₀ ^ 2 * A =
          (3 * (4 * c_s2 / (5 - 15 * w) * Ψ₂) + 2 * (4 * c_s2 / (5 - 15 * w) * Ψ₂) +
            (5 / 2) * r ^ 2 * H₀ ^ 2 * A) + (7 * c₀) * Real.exp N by ring]
        exact abs_add_mul_exp_le hN
      have ha2 : |(r * H₀ ^ 2 * ((2 / 3) * Ψ₂ + eps₂ N)) ^ 2 *
            (5 * r * H₀ ^ 2 * ((2 / 3) * Ψ₂ + eps₂ N)) / (2 * H₀ ^ 4 * r)| ≤ C2 := by
        dsimp only [C2]
        rw [abs_div, abs_mul (_ ^ 2), abs_pow, abs_mul (r * H₀ ^ 2), abs_mul (5 * r * H₀ ^ 2)]
        exact div_le_div_of_nonneg_right (mul_le_mul
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hL (abs_nonneg _)) 2)
          (mul_le_mul_of_nonneg_left hL (abs_nonneg _)) (by positivity) (by positivity))
          (abs_nonneg _)
      exact (abs_sub _ _).trans (add_le_add ha1 ha2)

/-- Early-time residual identity and $O(e^{3N})$ bound for
$\epsilon_0(N) = \frac{8}{105} c_s^2 \frac{17 - 6w}{2 - 9w(1 - w)} e^{2N} \Psi_2^2$
(`main.tex` line 486). -/
theorem epsilon0_earlyTime_residual {w : ℝ} (hw : 2 - 9 * w * (1 - w) ≠ 0) (c_s2 Ψ₂ : ℝ) :
    let eps₂ : ℝ → ℝ := fun N ↦ (8 / 45) * Real.exp N * Ψ₂ ^ 2
    let K : ℝ := (8 / 105) * c_s2 * ((17 - 6 * w) / (2 - 9 * w * (1 - w))) * Ψ₂ ^ 2
    let eps₀ : ℝ → ℝ := fun N ↦ K * Real.exp (2 * N)
    (∀ N : ℝ, epsilon0ODELHS w eps₀ N - epsilon0ODERHS w c_s2 Ψ₂ eps₀ eps₂ N =
      -Real.exp (3 * N) *
        (7 * Ψ₂ * K +
          (3 / 2) * ((8 / 45) * Ψ₂ ^ 2) * ((4 * c_s2 / (1 - 3 * w)) * Ψ₂) +
          (21 / 2) * ((8 / 45) * Ψ₂ ^ 2) * K * Real.exp N)) ∧
    (fun N ↦ epsilon0ODELHS w eps₀ N - epsilon0ODERHS w c_s2 Ψ₂ eps₀ eps₂ N) =O[atBot]
      (fun N ↦ Real.exp (3 * N)) := by
  intro eps₂ K eps₀
  have hfac : 2 - 9 * w * (1 - w) = (1 - 3 * w) * (2 - 3 * w) := by ring
  have hw1 : 1 - 3 * w ≠ 0 := by intro h0; apply hw; rw [hfac, h0, zero_mul]
  have hw2 : 2 - 3 * w ≠ 0 := by intro h0; apply hw; rw [hfac, h0, mul_zero]
  have hd1 : ∀ N : ℝ, deriv eps₀ N = 2 * eps₀ N := by
    intro N
    have hc := (hasDerivAt_exp_mul 2 N).const_mul K
    have h : HasDerivAt eps₀ (2 * eps₀ N) N := by
      convert hc using 1
      dsimp only [eps₀]; ring
    exact h.deriv
  have hd1_fun : deriv eps₀ = fun N ↦ 2 * eps₀ N := funext hd1
  have hd2 : ∀ N : ℝ, deriv (deriv eps₀) N = 4 * eps₀ N := by
    intro N
    rw [hd1_fun]
    have h : HasDerivAt (fun n ↦ 2 * eps₀ n) (4 * eps₀ N) N := by
      have hc := ((hasDerivAt_exp_mul 2 N).const_mul K).const_mul (2 : ℝ)
      convert hc using 1
      dsimp only [eps₀]; ring
    exact h.deriv
  have hres : ∀ N : ℝ, epsilon0ODELHS w eps₀ N - epsilon0ODERHS w c_s2 Ψ₂ eps₀ eps₂ N =
      -Real.exp (3 * N) *
        (7 * Ψ₂ * K +
          (3 / 2) * ((8 / 45) * Ψ₂ ^ 2) * ((4 * c_s2 / (1 - 3 * w)) * Ψ₂) +
          (21 / 2) * ((8 / 45) * Ψ₂ ^ 2) * K * Real.exp N) := by
    intro N
    let D : ℝ := (1 - 3 * w) * (2 - 3 * w)
    have hD : D ≠ 0 := mul_ne_zero hw1 hw2
    have hK_eq : K * D = (8 / 105) * c_s2 * (17 - 6 * w) * Ψ₂ ^ 2 := by
      have hmul : K * D = (8 / 105) * c_s2 * Ψ₂ ^ 2 * ((17 - 6 * w) / D * D) := by
        dsimp only [K, D]; rw [hfac]; ring
      rw [hmul, div_mul_cancel₀ _ hD]; ring
    have hc_eq : (4 * c_s2 / (1 - 3 * w)) * D = 4 * c_s2 * (2 - 3 * w) := by
      dsimp only [D]; field_simp
    refine mul_right_cancel₀ hD ?_
    rw [epsilon0ODELHS_apply, epsilon0ODERHS_apply, hd1 N, hd2 N]
    have hexp2 : Real.exp (2 * N) = Real.exp N ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have hexp3 : Real.exp (3 * N) = Real.exp N ^ 3 := by
      rw [show (3 * N : ℝ) = 2 * N + N by ring, Real.exp_add, hexp2]; ring
    rw [show eps₀ N = K * Real.exp N ^ 2 by dsimp only [eps₀]; rw [hexp2], hexp3]
    dsimp only [eps₂]
    calc
      ((4 * (K * Real.exp N ^ 2) + 3 / 2 * (1 - 2 * w) * (2 * (K * Real.exp N ^ 2)) -
          9 / 2 * w * (K * Real.exp N ^ 2)) -
          (1 / 2 * (2 * Ψ₂ + 3 * (8 / 45 * Real.exp N * Ψ₂ ^ 2)) *
            (3 * (K * Real.exp N ^ 2) + 2 * (2 * (K * Real.exp N ^ 2)) +
              4 * c_s2 / (1 - 3 * w) * Ψ₂ * Real.exp N) *
            Real.exp N +
            3 * c_s2 * (8 / 45 * Real.exp N * Ψ₂ ^ 2) * Real.exp N)) * D
        = (7 / 2 * (2 - 3 * w) * (K * D) -
            (4 * c_s2 / (1 - 3 * w) * D) * Ψ₂ ^ 2 -
            3 * c_s2 * (8 / 45) * Ψ₂ ^ 2 * D) * Real.exp N ^ 2 -
          (7 * Ψ₂ * (K * D) + 3 / 2 * (8 / 45 * Ψ₂ ^ 2) * ((4 * c_s2 / (1 - 3 * w) * D) * Ψ₂) +
            21 / 2 * (8 / 45 * Ψ₂ ^ 2) * (K * D) * Real.exp N) * Real.exp N ^ 3 := by ring
      _ = -(7 * Ψ₂ * (K * D) +
            3 / 2 * (8 / 45 * Ψ₂ ^ 2) * ((4 * c_s2 / (1 - 3 * w) * D) * Ψ₂) +
            21 / 2 * (8 / 45 * Ψ₂ ^ 2) * (K * D) * Real.exp N) * Real.exp N ^ 3 := by
          rw [hK_eq, hc_eq]; dsimp only [D]; ring
      _ = -Real.exp N ^ 3 *
            (7 * Ψ₂ * K + 3 / 2 * (8 / 45 * Ψ₂ ^ 2) * (4 * c_s2 / (1 - 3 * w) * Ψ₂) +
              21 / 2 * (8 / 45 * Ψ₂ ^ 2) * K * Real.exp N) * D := by ring
  refine ⟨hres, ?_⟩
  simp_rw [hres]
  let A0 : ℝ := 7 * Ψ₂ * K + (3 / 2) * ((8 / 45) * Ψ₂ ^ 2) * ((4 * c_s2 / (1 - 3 * w)) * Ψ₂)
  let B0 : ℝ := (21 / 2) * ((8 / 45) * Ψ₂ ^ 2) * K
  rw [show (fun N ↦ -Real.exp (3 * N) * (A0 + B0 * Real.exp N)) =
      fun N ↦ Real.exp (3 * N) * (-(A0 + B0 * Real.exp N)) from funext fun N ↦ by ring]
  refine isBigO_exp_mul_atBot (C := |A0| + |B0|) (by positivity) ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with N hN
  rw [abs_neg]
  exact abs_add_mul_exp_le hN

/-- Exact global solution of Eq. (4.11) for $\Psi_2 < 0$,
$\epsilon_2(N) = -\frac{2}{3}\Psi_2 - \sqrt{-\Psi_2}\,e^{-N/2} + \frac{1}{2}e^{-N}$, together with
its late-time decay $(2/3)\Psi_2 + \epsilon_2(N) \to 0$ and asymptotic ratio
$\to -\sqrt{-\Psi_2}/H_0$ (`main.tex` line 473). -/
theorem epsilon2_exact_negPsi2 {Ψ₂ : ℝ} (hΨ₂ : Ψ₂ < 0) (w : ℝ) :
    let eps₂ : ℝ → ℝ := fun N ↦
      -(2 / 3) * Ψ₂ - Real.sqrt (-Ψ₂) * Real.exp (-N / 2) + (1 / 2) * Real.exp (-N)
    solvesEpsilon2ODE w Ψ₂ eps₂ Set.univ ∧
      Tendsto (fun N ↦ (2 / 3) * Ψ₂ + eps₂ N) atTop (𝓝 0) ∧
      (∀ {H₀ : ℝ}, H₀ ≠ 0 →
        Tendsto (fun N ↦ ((2 / 3) * Ψ₂ + eps₂ N) / (H₀ * Real.exp (-N / 2))) atTop
          (𝓝 (-Real.sqrt (-Ψ₂) / H₀))) := by
  intro eps₂
  let s : ℝ := Real.sqrt (-Ψ₂)
  have hd_half : ∀ N : ℝ, HasDerivAt (fun n : ℝ ↦ Real.exp (-n / 2))
      (-(1 / 2) * Real.exp (-N / 2)) N := fun N ↦ by
    convert hasDerivAt_exp_mul (-1 / 2) N using 1
    · ext n; congr 1; ring
    · rw [show (-N / 2 : ℝ) = (-1 / 2) * N by ring]; ring
  have hd_neg : ∀ N : ℝ, HasDerivAt (fun n : ℝ ↦ Real.exp (-n)) (-Real.exp (-N)) N := fun N ↦ by
    convert hasDerivAt_exp_mul (-1) N using 1
    · ext n; congr 1; ring
    · rw [show (-N : ℝ) = (-1) * N by ring]; ring
  have hd1 : ∀ N : ℝ, deriv eps₂ N =
      (1 / 2) * s * Real.exp (-N / 2) - (1 / 2) * Real.exp (-N) := fun N ↦ by
    have h1 : HasDerivAt (fun _ : ℝ ↦ -(2 / 3) * Ψ₂) 0 N := hasDerivAt_const N _
    have htot := (h1.fun_sub ((hd_half N).const_mul s)).fun_add ((hd_neg N).const_mul (1 / 2 : ℝ))
    change deriv eps₂ N = _
    rw [htot.deriv]; ring
  have hd2 : ∀ N : ℝ, deriv (deriv eps₂) N =
      -(1 / 4) * s * Real.exp (-N / 2) + (1 / 2) * Real.exp (-N) := fun N ↦ by
    rw [funext hd1]
    have htot := ((hd_half N).const_mul ((1 / 2) * s)).fun_sub ((hd_neg N).const_mul (1 / 2 : ℝ))
    rw [htot.deriv]; ring
  have hode : solvesEpsilon2ODE w Ψ₂ eps₂ Set.univ := by
    rw [solvesEpsilon2ODE_iff]
    intro N _
    rw [epsilon2ODELHS_apply, epsilon2ODERHS_apply, hd1 N, hd2 N]
    have he1 : Real.exp N = (Real.exp (-N / 2))⁻¹ ^ 2 := by
      rw [← Real.exp_neg, sq, ← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (2 * N) = (Real.exp (-N / 2))⁻¹ ^ 4 := by
      rw [two_mul, Real.exp_add, he1]; ring
    have hen : Real.exp (-N) = Real.exp (-N / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he_ne : Real.exp (-N / 2) ≠ 0 := (Real.exp_pos (-N / 2)).ne'
    have hsq2 : Real.sqrt (-Ψ₂) ^ 2 = -Ψ₂ := Real.sq_sqrt (by linarith)
    have hsq3 : Real.sqrt (-Ψ₂) ^ 3 = -Ψ₂ * Real.sqrt (-Ψ₂) := by rw [pow_succ, hsq2]
    dsimp only [eps₂, s]
    rw [he1, he2, hen]
    field_simp
    ring_nf
    rw [hsq3, hsq2]
    ring
  have ht1 : Tendsto (fun N : ℝ ↦ Real.exp (-N / 2)) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).congr fun N ↦ ?_
    simp; ring
  have hlim1 : Tendsto (fun N ↦ (2 / 3) * Ψ₂ + eps₂ N) atTop (𝓝 0) := by
    rw [show (fun N ↦ (2 / 3) * Ψ₂ + eps₂ N) =
        fun N ↦ -s * Real.exp (-N / 2) + (1 / 2) * Real.exp (-N) from
      funext fun N ↦ by dsimp only [eps₂, s]; ring]
    simpa using (ht1.const_mul (-s)).add
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1 / 2 : ℝ))
  refine ⟨hode, hlim1, ?_⟩
  intro H₀ hH₀
  rw [show (fun N ↦ ((2 / 3) * Ψ₂ + eps₂ N) / (H₀ * Real.exp (-N / 2))) =
      fun N ↦ -s / H₀ + (1 / (2 * H₀)) * Real.exp (-N / 2) from funext fun N ↦ by
    have hexp : Real.exp (-N) = Real.exp (-N / 2) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have he_ne : Real.exp (-N / 2) ≠ 0 := (Real.exp_pos (-N / 2)).ne'
    dsimp only [eps₂, s]; rw [hexp]; field_simp; ring]
  simpa using tendsto_const_nhds.add (ht1.const_mul (1 / (2 * H₀)))

/-- Exact scaling symmetry of Eq. (4.11) (`main.tex` line 475): for $\lambda > 0$,
$\Psi_2 \mapsto \lambda^2 \Psi_2$, $\epsilon_2(N) \mapsto \lambda^2 \epsilon_2(N + 2\ln\lambda)$
scales the $\epsilon_2$ ODE residual by $\lambda^2$ and preserves solutions. -/
theorem solvesEpsilon2ODE_scaleInvariant {w Ψ₂ lam : ℝ} (hlam : 0 < lam)
    (eps₂ : ℝ → ℝ) {I : Set ℝ} (hcd : ∀ M ∈ I, ContDiffAt ℝ 2 eps₂ M) :
    let eps₂' : ℝ → ℝ := fun N ↦ lam ^ 2 * eps₂ (N + 2 * Real.log lam)
    (∀ M ∈ I, ∀ N : ℝ, M = N + 2 * Real.log lam →
      epsilon2ODELHS w eps₂' N - epsilon2ODERHS w (lam ^ 2 * Ψ₂) eps₂' N =
        lam ^ 2 * (epsilon2ODELHS w eps₂ M - epsilon2ODERHS w Ψ₂ eps₂ M)) ∧
    (solvesEpsilon2ODE w Ψ₂ eps₂ I →
      solvesEpsilon2ODE w (lam ^ 2 * Ψ₂) eps₂' ((fun M ↦ M - 2 * Real.log lam) '' I)) := by
  intro eps₂'
  have hres : ∀ M ∈ I, ∀ N : ℝ, M = N + 2 * Real.log lam →
      epsilon2ODELHS w eps₂' N - epsilon2ODERHS w (lam ^ 2 * Ψ₂) eps₂' N =
        lam ^ 2 * (epsilon2ODELHS w eps₂ M - epsilon2ODERHS w Ψ₂ eps₂ M) := by
    intro M hM N hMN
    have hMcd := hcd M hM
    have hd1_ev : ∀ᶠ n in 𝓝 N, deriv eps₂' n = lam ^ 2 * deriv eps₂ (n + 2 * Real.log lam) := by
      have hcd_ev : ∀ᶠ m in 𝓝 M, DifferentiableAt ℝ eps₂ m :=
        hMcd.eventually_differentiableAt (by norm_num)
      have htend : Tendsto (fun n : ℝ ↦ n + 2 * Real.log lam) (𝓝 N) (𝓝 M) := by
        rw [hMN]
        exact ((continuousAt_id : ContinuousAt (fun n : ℝ ↦ n) N).add continuousAt_const).tendsto
      filter_upwards [htend hcd_ev] with n hn
      have hn' : DifferentiableAt ℝ eps₂ (n + 2 * Real.log lam) := hn
      have hcomp := (hn'.hasDerivAt.comp n
        ((hasDerivAt_id' n).add_const (2 * Real.log lam))).const_mul (lam ^ 2)
      rw [show eps₂' = fun y ↦ lam ^ 2 * (eps₂ ∘ fun t : ℝ ↦ t + 2 * Real.log lam) y from rfl,
        hcomp.deriv, mul_one]
    have hd1 : deriv eps₂' N = lam ^ 2 * deriv eps₂ M := by simpa [hMN] using hd1_ev.self_of_nhds
    have hd2 : deriv (deriv eps₂') N = lam ^ 2 * deriv (deriv eps₂) M := by
      rw [Filter.EventuallyEq.deriv_eq hd1_ev]
      have hd2_at' : HasDerivAt (deriv eps₂) (deriv (deriv eps₂) M) (N + 2 * Real.log lam) :=
        hMN ▸ ((hMcd.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
      have hcomp := (hd2_at'.comp N
        ((hasDerivAt_id' N).add_const (2 * Real.log lam))).const_mul (lam ^ 2)
      rw [show (fun n ↦ lam ^ 2 * deriv eps₂ (n + 2 * Real.log lam)) =
          fun y ↦ lam ^ 2 * ((deriv eps₂) ∘ fun t : ℝ ↦ t + 2 * Real.log lam) y from rfl,
        hcomp.deriv, mul_one]
    have hexp_lam : Real.exp (2 * Real.log lam) = lam ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log hlam, sq]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hexp1 : Real.exp N = lam⁻¹ ^ 2 * Real.exp M := by
      rw [hMN, Real.exp_add, hexp_lam]; field_simp
    have hexp2 : Real.exp (2 * N) = lam⁻¹ ^ 4 * Real.exp (2 * M) := by
      rw [two_mul, Real.exp_add, hexp1, two_mul, Real.exp_add]; ring
    rw [epsilon2ODELHS_apply, epsilon2ODERHS_apply, epsilon2ODELHS_apply, epsilon2ODERHS_apply,
      hd1, hd2, hexp1, hexp2]
    dsimp only [eps₂']; rw [← hMN]; field_simp
  refine ⟨hres, ?_⟩
  intro hsol
  rw [solvesEpsilon2ODE_iff] at hsol ⊢
  intro N hN
  rcases hN with ⟨M, hM, rfl⟩
  have hr := hres M hM (M - 2 * Real.log lam) (by ring)
  rw [hsol M hM, sub_self, mul_zero] at hr
  exact sub_eq_zero.mp hr

/-! ### 6. Spherical Hopf–Cole Solution (Eq. (4.12), `main.tex:491-502`) -/

/-- Truncated right-hand side of the matter-domination spherical PDE (`main.tex` line 491),
retaining only the first two quadratic-in-gradient terms of Eq. (4.7). -/
noncomputable def sphericalPDEMatterTruncatedRHS (H₀ w : ℝ)
    (Psi : ℝ → ℝ) (piTilde : ℝ → ℝ → ℝ) (N r : ℝ) : ℝ :=
  let drpi := deriv (piTilde N) r
  let drdNpi := deriv (fun s ↦ deriv (fun n ↦ piTilde n s) N) r
  let drPsi := deriv Psi r
  ((4 - 3 * w) / (2 * H₀ ^ 2)) * drpi ^ 2 * Real.exp N
    - ((drPsi - 2 * drdNpi) / H₀ ^ 2) * drpi * Real.exp N

/-- Unapplied definitional equality for `sphericalPDEMatterTruncatedRHS`. -/
theorem sphericalPDEMatterTruncatedRHS_def :
    sphericalPDEMatterTruncatedRHS = fun H₀ w Psi piTilde N r ↦
      let drpi := deriv (piTilde N) r
      let drdNpi := deriv (fun s ↦ deriv (fun n ↦ piTilde n s) N) r
      let drPsi := deriv Psi r
      ((4 - 3 * w) / (2 * H₀ ^ 2)) * drpi ^ 2 * Real.exp N
        - ((drPsi - 2 * drdNpi) / H₀ ^ 2) * drpi * Real.exp N := by rfl

/-- Pointwise evaluation of `sphericalPDEMatterTruncatedRHS`. -/
@[simp]
theorem sphericalPDEMatterTruncatedRHS_apply (H₀ w : ℝ)
    (Psi : ℝ → ℝ) (piTilde : ℝ → ℝ → ℝ) (N r : ℝ) :
    sphericalPDEMatterTruncatedRHS H₀ w Psi piTilde N r =
      ((4 - 3 * w) / (2 * H₀ ^ 2)) * deriv (piTilde N) r ^ 2 * Real.exp N
        - ((deriv Psi r - 2 * deriv (fun s ↦ deriv (fun n ↦ piTilde n s) N) r) / H₀ ^ 2) *
            deriv (piTilde N) r * Real.exp N := by rfl

/-- Predicate stating that `piTilde` solves the truncated matter-domination spherical PDE on `J`.
-/
def solvesSphericalPDEMatterTruncated (w c_s2 H₀ : ℝ)
    (Psi : ℝ → ℝ) (piTilde : ℝ → ℝ → ℝ) (J : Set (ℝ × ℝ)) : Prop :=
  ∀ N r, (N, r) ∈ J →
    sphericalPDEMatterLHS w c_s2 H₀ Psi piTilde N r =
      sphericalPDEMatterTruncatedRHS H₀ w Psi piTilde N r

/-- Unapplied definitional equality for `solvesSphericalPDEMatterTruncated`. -/
theorem solvesSphericalPDEMatterTruncated_def :
    solvesSphericalPDEMatterTruncated = fun w c_s2 H₀ Psi piTilde J ↦
      ∀ N r, (N, r) ∈ J →
        sphericalPDEMatterLHS w c_s2 H₀ Psi piTilde N r =
          sphericalPDEMatterTruncatedRHS H₀ w Psi piTilde N r := by rfl

/-- Unfolding lemma for `solvesSphericalPDEMatterTruncated`. -/
@[simp]
theorem solvesSphericalPDEMatterTruncated_iff (w c_s2 H₀ : ℝ)
    (Psi : ℝ → ℝ) (piTilde : ℝ → ℝ → ℝ) (J : Set (ℝ × ℝ)) :
    solvesSphericalPDEMatterTruncated w c_s2 H₀ Psi piTilde J ↔
      ∀ N r, (N, r) ∈ J →
        sphericalPDEMatterLHS w c_s2 H₀ Psi piTilde N r =
          sphericalPDEMatterTruncatedRHS H₀ w Psi piTilde N r := by rfl

/-- Radial modified Helmholtz ODE $k^2 v - \frac{2}{r} v' - v'' = 0$ on `I` (`main.tex`
line 497). -/
def radialHelmholtzODE (kSq : ℝ) (v : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ r ∈ I, kSq * v r - (2 / r) * deriv v r - deriv (deriv v) r = 0

/-- Unapplied definitional equality for `radialHelmholtzODE`. -/
theorem radialHelmholtzODE_def :
    radialHelmholtzODE = fun kSq v I ↦
      ∀ r ∈ I, kSq * v r - (2 / r) * deriv v r - deriv (deriv v) r = 0 := by rfl

/-- Unfolding lemma for `radialHelmholtzODE`. -/
@[simp]
theorem radialHelmholtzODE_iff (kSq : ℝ) (v : ℝ → ℝ) (I : Set ℝ) :
    radialHelmholtzODE kSq v I ↔
      ∀ r ∈ I, kSq * v r - (2 / r) * deriv v r - deriv (deriv v) r = 0 := by rfl

/-- Regular spherical Helmholtz kernel $v(r) = D \frac{\sinh(kr)}{kr}$ extended continuously to
$v(0) = D$ (`main.tex` line 500). -/
noncomputable def radialSinhKernel (D k r : ℝ) : ℝ :=
  if k * r = 0 then D else D * Real.sinh (k * r) / (k * r)

/-- Unapplied definitional equality for `radialSinhKernel`. -/
theorem radialSinhKernel_def :
    radialSinhKernel = fun D k r ↦
      if k * r = 0 then D else D * Real.sinh (k * r) / (k * r) := by rfl

/-- Pointwise evaluation of `radialSinhKernel`. -/
@[simp]
theorem radialSinhKernel_apply (D k r : ℝ) :
    radialSinhKernel D k r =
      if k * r = 0 then D else D * Real.sinh (k * r) / (k * r) := by rfl

/-- Evaluation of `radialSinhKernel` at $r = 0$. -/
theorem radialSinhKernel_zero (D k : ℝ) : radialSinhKernel D k 0 = D := by
  simp [radialSinhKernel_apply]

/-- Evaluation of `radialSinhKernel` when $k \neq 0$ and $r \neq 0$. -/
theorem radialSinhKernel_of_ne_zero (D : ℝ) {k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0) :
    radialSinhKernel D k r = D * Real.sinh (k * r) / (k * r) := by
  simp [radialSinhKernel_apply, mul_ne_zero hk hr]

/-- Positivity of `radialSinhKernel D k r` for $D > 0$ and all $k, r \in \mathbb{R}$. -/
theorem radialSinhKernel_pos {D k : ℝ} (hD : 0 < D) (r : ℝ) :
    0 < radialSinhKernel D k r := by
  rw [radialSinhKernel_apply]
  split_ifs with h0
  · exact hD
  · rcases lt_trichotomy (k * r) 0 with hlt | heq | hgt
    · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hD (Real.sinh_neg_iff.mpr hlt)) hlt
    · exact absurd heq h0
    · exact div_pos (mul_pos hD (Real.sinh_pos_iff.mpr hgt)) hgt

/-- Reduction of the truncated matter-domination PDE under the stationary-profile ansatz
$\tilde{\pi}(N, r) = C e^N + \frac{2}{3}\Psi(r)$ to the radial potential equation Eq. (4.12)
(`main.tex` line 493). -/
theorem sphericalHopfCole_psiODE_iff {w c_s2 H₀ C : ℝ} (hH₀ : H₀ ≠ 0)
    {Ψ : ℝ → ℝ} {J : Set (ℝ × ℝ)}
    (hΨ : ∀ {N r : ℝ}, (N, r) ∈ J → ContDiffAt ℝ 2 Ψ r) :
    solvesSphericalPDEMatterTruncated w c_s2 H₀ Ψ (fun N r ↦ C * Real.exp N + (2 / 3) * Ψ r) J ↔
      ∀ N r, (N, r) ∈ J →
        (15 / 4) * H₀ ^ 2 * (1 - 3 * w) * C -
            c_s2 * ((2 / r) * deriv Ψ r + deriv (deriv Ψ) r) =
          (1 / 3 - w) * deriv Ψ r ^ 2 := by
  let piTilde : ℝ → ℝ → ℝ := fun N r ↦ C * Real.exp N + (2 / 3) * Ψ r
  have hres : ∀ {N r : ℝ}, (N, r) ∈ J →
      sphericalPDEMatterLHS w c_s2 H₀ Ψ piTilde N r -
          sphericalPDEMatterTruncatedRHS H₀ w Ψ piTilde N r =
        (2 * Real.exp N / (3 * H₀ ^ 2)) *
          ((15 / 4) * H₀ ^ 2 * (1 - 3 * w) * C -
              c_s2 * ((2 / r) * deriv Ψ r + deriv (deriv Ψ) r) -
            (1 / 3 - w) * deriv Ψ r ^ 2) := by
    intro N r hNr
    have hcd := hΨ hNr
    have hpi_N : ∀ s m : ℝ, deriv (fun n ↦ piTilde n s) m = C * Real.exp m := fun s m ↦ by
      have hd := (hasDerivAt_const m ((2 / 3) * Ψ s)).fun_add
        ((Real.hasDerivAt_exp m).const_mul C)
      rw [show (fun n ↦ piTilde n s) = fun n ↦ (2 / 3) * Ψ s + C * Real.exp n from
          funext fun n ↦ by dsimp only [piTilde]; ring, hd.deriv, zero_add]
    have hpi_dN : deriv (fun n ↦ piTilde n r) N = C * Real.exp N := hpi_N r N
    have hpi_d2N : deriv (deriv (fun n ↦ piTilde n r)) N = C * Real.exp N := by
      rw [funext (hpi_N r), ((Real.hasDerivAt_exp N).const_mul C).deriv]
    have hdr_dN : deriv (fun s ↦ deriv (fun n ↦ piTilde n s) N) r = 0 := by
      rw [show (fun s ↦ deriv (fun n ↦ piTilde n s) N) = fun _ ↦ C * Real.exp N from
          funext fun s ↦ hpi_N s N, deriv_const]
    have hpi_d_ev : ∀ᶠ s in 𝓝 r, deriv (piTilde N) s = (2 / 3) * deriv Ψ s := by
      filter_upwards [hcd.eventually_differentiableAt (by norm_num)] with s hs
      have hd := (hasDerivAt_const s (C * Real.exp N)).fun_add (hs.hasDerivAt.const_mul (2 / 3))
      change deriv (fun t ↦ C * Real.exp N + (2 / 3) * Ψ t) s = _
      rw [hd.deriv, zero_add]
    have hdr_pi : deriv (piTilde N) r = (2 / 3) * deriv Ψ r := hpi_d_ev.self_of_nhds
    have hd2r_pi : deriv (deriv (piTilde N)) r = (2 / 3) * deriv (deriv Ψ) r := by
      rw [Filter.EventuallyEq.deriv_eq hpi_d_ev]
      have hd := ((hcd.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
      exact (hd.const_mul (2 / 3 : ℝ)).deriv
    rw [sphericalPDEMatterLHS_apply, sphericalPDEMatterTruncatedRHS_apply, hpi_dN, hpi_d2N,
      hdr_dN, hdr_pi, hd2r_pi]
    dsimp only [piTilde]
    have hH0sq : H₀ ^ 2 ≠ 0 := pow_ne_zero 2 hH₀
    field_simp; ring
  rw [solvesSphericalPDEMatterTruncated_iff]
  constructor
  · intro hsol N r hNr
    have hr := hres hNr
    rw [hsol N r hNr, sub_self, eq_comm, mul_eq_zero] at hr
    rcases hr with hzero | hdiff
    · exact absurd hzero (div_pos (mul_pos two_pos (Real.exp_pos N))
        (mul_pos three_pos (sq_pos_iff.mpr hH₀))).ne'
    · exact sub_eq_zero.mp hdiff
  · intro hode N r hNr
    have hr := hres hNr
    rw [hode N r hNr, sub_self, mul_zero] at hr
    exact sub_eq_zero.mp hr

/-- Spherical Hopf–Cole reduction Eq. (4.12) (`main.tex` lines 495–497): for $H_0 \neq 0$,
$c_s^2 \neq 0$, $w \neq 1/3$, and $v > 0$ ($C^2$ on $I$), substituting
$\Psi(r) = \frac{3 c_s^2}{1 - 3w}\ln v(r)$ and $\tilde{\pi}(N,r) = C e^N + \frac{2}{3}\Psi(r)$
reduces the truncated matter-domination spherical PDE on $J \times I$ ($J$ nonempty) to the linear
radial modified Helmholtz ODE with $k^2 = \frac{5 H_0^2 (1 - 3w)^2 C}{4 c_s^4}$. -/
theorem sphericalHopfCole_reduction {w c_s2 H₀ C : ℝ} (hH₀ : H₀ ≠ 0) (hc : c_s2 ≠ 0)
    (hw : w ≠ 1 / 3) {v : ℝ → ℝ} {J I : Set ℝ} (hJ : J.Nonempty)
    (hv_pos : ∀ r ∈ I, 0 < v r) (hv_cd : ∀ r ∈ I, ContDiffAt ℝ 2 v r) :
    let Ψ : ℝ → ℝ := fun r ↦ (3 * c_s2 / (1 - 3 * w)) * Real.log (v r)
    solvesSphericalPDEMatterTruncated w c_s2 H₀ Ψ (fun N r ↦ C * Real.exp N + (2 / 3) * Ψ r)
        (J ×ˢ I) ↔
      radialHelmholtzODE (5 * H₀ ^ 2 * (1 - 3 * w) ^ 2 * C / (4 * c_s2 ^ 2)) v I := by
  intro Ψ
  have hw1 : 1 - 3 * w ≠ 0 := by intro h0; apply hw; linarith
  have hΨ_cd : ∀ {N r : ℝ}, (N, r) ∈ J ×ˢ I → ContDiffAt ℝ 2 Ψ r := fun {_ r} hNr ↦
    contDiffAt_const.mul ((hv_cd r hNr.2).log (hv_pos r hNr.2).ne')
  have hΨ_d : ∀ {r : ℝ}, r ∈ I →
      deriv Ψ r = (3 * c_s2 / (1 - 3 * w)) * (deriv v r / v r) ∧
      deriv (deriv Ψ) r = (3 * c_s2 / (1 - 3 * w)) *
        ((deriv (deriv v) r * v r - deriv v r ^ 2) / v r ^ 2) := by
    intro r hr
    have hcd := hv_cd r hr
    have hpos := hv_pos r hr
    have hv_ev : ∀ᶠ s in 𝓝 r, v s ≠ 0 ∧ DifferentiableAt ℝ v s :=
      (hcd.continuousAt.eventually_ne hpos.ne').and (hcd.eventually_differentiableAt (by norm_num))
    have hd1_ev : ∀ᶠ s in 𝓝 r,
        deriv Ψ s = (3 * c_s2 / (1 - 3 * w)) * (deriv v s / v s) := by
      filter_upwards [hv_ev] with s ⟨hs_ne, hs_d⟩
      exact ((hs_d.hasDerivAt.log hs_ne).const_mul (3 * c_s2 / (1 - 3 * w))).deriv
    have hd2 : deriv (deriv Ψ) r = (3 * c_s2 / (1 - 3 * w)) *
        ((deriv (deriv v) r * v r - deriv v r ^ 2) / v r ^ 2) := by
      rw [Filter.EventuallyEq.deriv_eq hd1_ev]
      have hd1_v : HasDerivAt v (deriv v r) r := (hcd.differentiableAt two_ne_zero).hasDerivAt
      have hd2_v : HasDerivAt (deriv v) (deriv (deriv v) r) r :=
        ((hcd.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
      have hquot := (hd2_v.fun_div hd1_v hpos.ne').const_mul (3 * c_s2 / (1 - 3 * w))
      simpa [sq] using hquot.deriv
    exact ⟨hd1_ev.self_of_nhds, hd2⟩
  have hres : ∀ {r : ℝ}, r ∈ I →
      (15 / 4) * H₀ ^ 2 * (1 - 3 * w) * C -
          c_s2 * ((2 / r) * deriv Ψ r + deriv (deriv Ψ) r) -
          (1 / 3 - w) * deriv Ψ r ^ 2 =
        (3 * c_s2 ^ 2 / ((1 - 3 * w) * v r)) *
          ((5 * H₀ ^ 2 * (1 - 3 * w) ^ 2 * C / (4 * c_s2 ^ 2)) * v r -
            (2 / r) * deriv v r - deriv (deriv v) r) := by
    intro r hr
    have ⟨hd1, hd2⟩ := hΨ_d hr
    have hv_ne : v r ≠ 0 := (hv_pos r hr).ne'
    rw [hd1, hd2]
    by_cases hr0 : r = 0
    · subst hr0; simp only [div_zero, zero_mul, zero_add]; field_simp; ring
    · field_simp; ring
  rw [sphericalHopfCole_psiODE_iff hH₀ hΨ_cd, radialHelmholtzODE_iff]
  constructor
  · intro hode r hr
    rcases hJ with ⟨N₀, hN₀⟩
    have hrr := hres hr
    rw [hode N₀ r ⟨hN₀, hr⟩, sub_self, eq_comm, mul_eq_zero] at hrr
    rcases hrr with hzero | hhelm
    · exact absurd hzero (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc))
        (mul_ne_zero hw1 (hv_pos r hr).ne'))
    · exact hhelm
  · intro hhelm N r hNr
    have hrr := hres hNr.2
    rw [hhelm r hNr.2, mul_zero] at hrr
    exact sub_eq_zero.mp hrr

private lemma radialSinhKernel_eventuallyEq {D k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0) :
    radialSinhKernel D k =ᶠ[𝓝 r] fun s : ℝ ↦ (D / k) * Real.sinh (k * s) * s⁻¹ := by
  filter_upwards [eventually_ne_nhds hr] with s hs
  rw [radialSinhKernel_of_ne_zero D hk hs]
  field_simp

/-- For any $D \in \mathbb{R}$ and $k \neq 0$, `radialSinhKernel D k` is $C^2$ on $(0, \infty)$ and
solves the radial modified Helmholtz ODE $k^2 v - \frac{2}{r} v' - v'' = 0$ on $(0, \infty)$. -/
theorem radialSinhKernel_solves_helmholtz (D : ℝ) {k : ℝ} (hk : k ≠ 0) :
    (∀ r ∈ Set.Ioi (0 : ℝ), ContDiffAt ℝ 2 (radialSinhKernel D k) r) ∧
      radialHelmholtzODE (k ^ 2) (radialSinhKernel D k) (Set.Ioi (0 : ℝ)) := by
  let v := radialSinhKernel D k
  have hcd : ∀ r ∈ Set.Ioi (0 : ℝ), ContDiffAt ℝ 2 v r := fun r hr ↦ by
    have h_mul : ContDiff ℝ 2 (fun s : ℝ ↦ (D / k) * Real.sinh (k * s)) :=
      contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))
    exact (h_mul.contDiffAt.mul (contDiffAt_id.inv (ne_of_gt hr))).congr_of_eventuallyEq
      (radialSinhKernel_eventuallyEq hk hr.ne')
  refine ⟨hcd, ?_⟩
  rw [radialHelmholtzODE_iff]
  intro r hr
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hfirst_ev : ∀ᶠ s in 𝓝 r, v s + s * deriv v s = D * Real.cosh (k * s) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    have hprod_ev : (fun t : ℝ ↦ t * v t) =ᶠ[𝓝 s] fun t : ℝ ↦ (D / k) * Real.sinh (k * t) := by
      filter_upwards [eventually_gt_nhds hs] with t ht
      rw [show v t = radialSinhKernel D k t from rfl,
        radialSinhKernel_of_ne_zero D hk (ne_of_gt ht)]
      field_simp
    have hprod_d : HasDerivAt (fun t : ℝ ↦ t * v t) (1 * v s + s * deriv v s) s :=
      (hasDerivAt_id' s).fun_mul ((hcd s hs).differentiableAt two_ne_zero).hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ k * t) k s := by simpa using (hasDerivAt_id' s).const_mul k
    have hsinh_d := ((Real.hasDerivAt_sinh (k * s)).comp s hlin).const_mul (D / k)
    have heq_d := hprod_d.deriv.symm.trans (Filter.EventuallyEq.deriv_eq hprod_ev)
    rw [show (fun t : ℝ ↦ (D / k) * Real.sinh (k * t)) =
        fun y ↦ (D / k) * (Real.sinh ∘ HMul.hMul k) y from rfl, hsinh_d.deriv] at heq_d
    calc v s + s * deriv v s = 1 * v s + s * deriv v s := by ring
      _ = (D / k) * (Real.cosh (k * s) * k) := heq_d
      _ = D * Real.cosh (k * s) := by field_simp
  have hdv_d : HasDerivAt (deriv v) (deriv (deriv v) r) r :=
    (((hcd r hr).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hvr_d : HasDerivAt v (deriv v r) r := ((hcd r hr).differentiableAt two_ne_zero).hasDerivAt
  have hlhs_d : HasDerivAt (fun s : ℝ ↦ v s + s * deriv v s)
      (2 * deriv v r + r * deriv (deriv v) r) r := by
    convert hvr_d.fun_add ((hasDerivAt_id' r).fun_mul hdv_d) using 1; ring
  have hrhs_d : HasDerivAt (fun s : ℝ ↦ D * Real.cosh (k * s)) (D * Real.sinh (k * r) * k) r := by
    have hlin : HasDerivAt (fun s : ℝ ↦ k * s) k r := by simpa using (hasDerivAt_id' r).const_mul k
    simpa [mul_assoc] using ((Real.hasDerivAt_cosh (k * r)).comp r hlin).const_mul D
  have heq2 : 2 * deriv v r + r * deriv (deriv v) r = D * Real.sinh (k * r) * k := by
    rw [← hlhs_d.deriv, Filter.EventuallyEq.deriv_eq hfirst_ev, hrhs_d.deriv]
  change k ^ 2 * v r - 2 / r * deriv v r - deriv (deriv v) r = 0
  rw [show v r = D * Real.sinh (k * r) / (k * r) from radialSinhKernel_of_ne_zero D hk hr_ne]
  calc
    k ^ 2 * (D * Real.sinh (k * r) / (k * r)) - 2 / r * deriv v r - deriv (deriv v) r
      = (k * (D * Real.sinh (k * r) * k) - k * (2 * deriv v r + r * deriv (deriv v) r)) /
          (k * r) := by field_simp; ring
    _ = 0 := by rw [heq2, sub_self, zero_div]

/-- Exact spherical Hopf–Cole solution of the truncated matter-domination PDE Eq. (4.7)
(`main.tex` lines 500–501) for any $H_0 \neq 0$, $c_s^2 > 0$, $w \neq 1/3$, $C > 0$, $D > 0$. -/
theorem sphericalHopfCole_exact_solution {w c_s2 H₀ C D : ℝ} (hH₀ : H₀ ≠ 0) (hc : 0 < c_s2)
    (hw : w ≠ 1 / 3) (hC : 0 < C) (hD : 0 < D) :
    let k : ℝ := Real.sqrt (5 * H₀ ^ 2 * (1 - 3 * w) ^ 2 * C / (4 * c_s2 ^ 2))
    let v : ℝ → ℝ := radialSinhKernel D k
    let Ψ : ℝ → ℝ := fun r ↦ (3 * c_s2 / (1 - 3 * w)) * Real.log (v r)
    let piTilde : ℝ → ℝ → ℝ := fun N r ↦ C * Real.exp N + (2 / 3) * Ψ r
    (0 < k) ∧
    (∀ r : ℝ, 0 < v r) ∧
    (∀ r ∈ Set.Ioi (0 : ℝ), ContDiffAt ℝ 2 v r) ∧
    solvesSphericalPDEMatterTruncated w c_s2 H₀ Ψ piTilde (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  intro k v Ψ piTilde
  have hw1 : 1 - 3 * w ≠ 0 := by intro h0; apply hw; linarith
  have hkSq_pos : 0 < 5 * H₀ ^ 2 * (1 - 3 * w) ^ 2 * C / (4 * c_s2 ^ 2) :=
    div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_iff.mpr hH₀))
      (sq_pos_iff.mpr hw1)) hC) (mul_pos (by norm_num) (sq_pos_iff.mpr hc.ne'))
  have hk_pos : 0 < k := Real.sqrt_pos.mpr hkSq_pos
  have hkSq : k ^ 2 = 5 * H₀ ^ 2 * (1 - 3 * w) ^ 2 * C / (4 * c_s2 ^ 2) :=
    Real.sq_sqrt hkSq_pos.le
  have ⟨hcd, hhelm⟩ := radialSinhKernel_solves_helmholtz D hk_pos.ne'
  refine ⟨hk_pos, fun r ↦ radialSinhKernel_pos hD r, hcd, ?_⟩
  have hred := sphericalHopfCole_reduction (C := C) hH₀ hc.ne' hw Set.univ_nonempty
    (fun r _ ↦ radialSinhKernel_pos hD r) hcd
  dsimp only at hred
  change solvesSphericalPDEMatterTruncated w c_s2 H₀ Ψ
    (fun N r ↦ C * Real.exp N + (2 / 3) * Ψ r) (Set.univ ×ˢ Set.Ioi (0 : ℝ))
  exact hred.mpr (by rwa [← hkSq])

private lemma le_on_Icc_of_deriv {a : ℝ} (ha : 0 ≤ a) {f f' g g' : ℝ → ℝ}
    (h0 : f 0 = g 0)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) a, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Set.Icc (0 : ℝ) a, HasDerivAt g (g' x) x)
    (hle : ∀ x ∈ Set.Icc (0 : ℝ) a, f' x ≤ g' x) :
    ∀ x ∈ Set.Icc (0 : ℝ) a, f x ≤ g x := by
  have hmono : MonotoneOn (fun x ↦ g x - f x) (Set.Icc 0 a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 a) ?_ ?_ ?_
    · exact fun x hx ↦ ((hg x hx).fun_sub (hf x hx)).continuousAt.continuousWithinAt
    · intro x hx
      exact ((hg x (interior_subset hx)).fun_sub
        (hf x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [((hg x (interior_subset hx)).fun_sub (hf x (interior_subset hx))).deriv]
      linarith [hle x (interior_subset hx)]
  intro x hx
  have h := hmono (Set.left_mem_Icc.mpr ha) hx hx.1
  dsimp only at h
  linarith

private lemma abs_sinh_sub_cube_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sinh x - x - x ^ 3 / 6| ≤ (Real.exp 1 / 120) * |x| ^ 5 ∧
      |x * Real.cosh x - Real.sinh x - x ^ 3 / 3| ≤ (Real.exp 1 / 30) * |x| ^ 5 := by
  let I : Set ℝ := Set.Icc 0 1
  let E : ℝ := Real.exp 1
  have hcosh_le : ∀ y ∈ I, Real.cosh y ≤ E := fun y hy ↦ by
    rw [Real.cosh_eq]
    have h1 : Real.exp y ≤ E := Real.exp_le_exp.mpr hy.2
    have h2 : Real.exp (-y) ≤ E := Real.exp_le_exp.mpr (by linarith [hy.1])
    linarith
  have hs0 : ∀ y ∈ I, 0 ≤ Real.sinh y := le_on_Icc_of_deriv zero_le_one (by simp)
    (fun y _ ↦ hasDerivAt_const y 0) (fun y _ ↦ Real.hasDerivAt_sinh y)
    (fun y _ ↦ (Real.cosh_pos y).le)
  have hs_le : ∀ y ∈ I, Real.sinh y ≤ E * y := le_on_Icc_of_deriv zero_le_one (by simp)
    (fun y _ ↦ Real.hasDerivAt_sinh y)
    (fun y _ ↦ by simpa using (hasDerivAt_id' y).const_mul E) hcosh_le
  have hc1_0 : ∀ y ∈ I, 1 ≤ Real.cosh y := le_on_Icc_of_deriv zero_le_one (by simp)
    (fun y _ ↦ hasDerivAt_const y 1) (fun y _ ↦ Real.hasDerivAt_cosh y) hs0
  have hc1_le : ∀ y ∈ I, Real.cosh y ≤ 1 + (E / 2) * y ^ 2 :=
    le_on_Icc_of_deriv zero_le_one (by simp) (fun y _ ↦ Real.hasDerivAt_cosh y)
      (fun y _ ↦ by
        convert (hasDerivAt_const y 1).fun_add ((hasDerivAt_pow 2 y).const_mul (E / 2)) using 1
        ring) hs_le
  have hs1_0 : ∀ y ∈ I, y ≤ Real.sinh y := le_on_Icc_of_deriv zero_le_one (by simp)
    (fun y _ ↦ hasDerivAt_id' y) (fun y _ ↦ Real.hasDerivAt_sinh y) hc1_0
  have hs1_le : ∀ y ∈ I, Real.sinh y ≤ y + (E / 6) * y ^ 3 :=
    le_on_Icc_of_deriv zero_le_one (by simp) (fun y _ ↦ Real.hasDerivAt_sinh y)
      (fun y _ ↦ by
        convert (hasDerivAt_id' y).fun_add ((hasDerivAt_pow 3 y).const_mul (E / 6)) using 1
        ring) hc1_le
  have hc2_0 : ∀ y ∈ I, 1 + y ^ 2 / 2 ≤ Real.cosh y :=
    le_on_Icc_of_deriv zero_le_one (by simp)
      (fun y _ ↦ by
        convert (hasDerivAt_const y 1).fun_add ((hasDerivAt_pow 2 y).div_const 2) using 1
        ring)
      (fun y _ ↦ Real.hasDerivAt_cosh y) hs1_0
  have hc2_le : ∀ y ∈ I, Real.cosh y ≤ 1 + y ^ 2 / 2 + (E / 24) * y ^ 4 :=
    le_on_Icc_of_deriv zero_le_one (by simp) (fun y _ ↦ Real.hasDerivAt_cosh y)
      (fun y _ ↦ by
        convert ((hasDerivAt_const y 1).fun_add ((hasDerivAt_pow 2 y).div_const 2)).fun_add
          ((hasDerivAt_pow 4 y).const_mul (E / 24)) using 1
        ring) hs1_le
  have hs3_0 : ∀ y ∈ I, y + y ^ 3 / 6 ≤ Real.sinh y :=
    le_on_Icc_of_deriv zero_le_one (by simp)
      (fun y _ ↦ by
        convert (hasDerivAt_id' y).fun_add ((hasDerivAt_pow 3 y).div_const 6) using 1
        ring)
      (fun y _ ↦ Real.hasDerivAt_sinh y) hc2_0
  have hs3_le : ∀ y ∈ I, Real.sinh y ≤ y + y ^ 3 / 6 + (E / 120) * y ^ 5 :=
    le_on_Icc_of_deriv zero_le_one (by simp) (fun y _ ↦ Real.hasDerivAt_sinh y)
      (fun y _ ↦ by
        convert ((hasDerivAt_id' y).fun_add ((hasDerivAt_pow 3 y).div_const 6)).fun_add
          ((hasDerivAt_pow 5 y).const_mul (E / 120)) using 1
        ring) hc2_le
  have hg_0 : ∀ y ∈ I, y ^ 3 / 3 ≤ y * Real.cosh y - Real.sinh y :=
    le_on_Icc_of_deriv zero_le_one (by simp)
      (fun y _ ↦ by convert (hasDerivAt_pow 3 y).div_const 3 using 1)
      (fun y _ ↦ by
        convert ((hasDerivAt_id' y).fun_mul (Real.hasDerivAt_cosh y)).fun_sub
          (Real.hasDerivAt_sinh y) using 1)
      (fun y hy ↦ by nlinarith [hy.1, hs1_0 y hy])
  have hg_le : ∀ y ∈ I, y * Real.cosh y - Real.sinh y ≤ y ^ 3 / 3 + (E / 30) * y ^ 5 :=
    le_on_Icc_of_deriv zero_le_one (by simp)
      (fun y _ ↦ by
        convert ((hasDerivAt_id' y).fun_mul (Real.hasDerivAt_cosh y)).fun_sub
          (Real.hasDerivAt_sinh y) using 1)
      (fun y _ ↦ by
        convert ((hasDerivAt_pow 3 y).div_const 3).fun_add
          ((hasDerivAt_pow 5 y).const_mul (E / 30)) using 1)
      (fun y hy ↦ by nlinarith [hy.1, hs1_le y hy])
  rcases le_total 0 x with hx0 | hx0
  · have hy : x ∈ I := ⟨hx0, by rwa [abs_of_nonneg hx0] at hx⟩
    rw [abs_of_nonneg hx0, abs_of_nonneg (by linarith [hs3_0 x hy]),
      abs_of_nonneg (by linarith [hg_0 x hy])]
    exact ⟨by linarith [hs3_le x hy], by linarith [hg_le x hy]⟩
  · have hy : -x ∈ I := ⟨neg_nonneg.mpr hx0, by rwa [abs_of_nonpos hx0] at hx⟩
    have e1 : Real.sinh x - x - x ^ 3 / 6 = -(Real.sinh (-x) - (-x) - (-x) ^ 3 / 6) := by
      rw [Real.sinh_neg]; ring
    have e2 : x * Real.cosh x - Real.sinh x - x ^ 3 / 3 =
        -((-x) * Real.cosh (-x) - Real.sinh (-x) - (-x) ^ 3 / 3) := by
      rw [Real.cosh_neg, Real.sinh_neg]; ring
    rw [abs_of_nonpos hx0, e1, e2, abs_neg, abs_neg,
      abs_of_nonneg (by linarith [hs3_0 (-x) hy]),
      abs_of_nonneg (by linarith [hg_0 (-x) hy])]
    exact ⟨by linarith [hs3_le (-x) hy], by linarith [hg_le (-x) hy]⟩

private lemma abs_log_one_add_sub_self_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ u ^ 2 := by
  let I : Set ℝ := Set.Icc 0 (1 / 2)
  have hpow2 : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := fun y ↦ by
    simpa using hasDerivAt_pow 2 y
  rcases le_total 0 u with hu0 | hu0
  · have hy : u ∈ I := ⟨hu0, by rwa [abs_of_nonneg hu0] at hu⟩
    have hlog_d : ∀ y ∈ I, HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + y)) y := by
      intro y hy'
      simpa using ((hasDerivAt_id' y).const_add (1 : ℝ)).log (by linarith [hy'.1] : 1 + y ≠ 0)
    have h1 := le_on_Icc_of_deriv (by norm_num) (by simp) hlog_d (fun y _ ↦ hasDerivAt_id' y)
      (fun y hy' ↦ by rw [div_le_one (by linarith [hy'.1])]; linarith [hy'.1]) u hy
    have h2 := le_on_Icc_of_deriv (f := fun y ↦ y - y ^ 2) (by norm_num) (by simp)
      (fun y _ ↦ (hasDerivAt_id' y).fun_sub (hpow2 y)) hlog_d
      (fun y hy' ↦ by rw [le_div_iff₀ (by linarith [hy'.1])]; nlinarith [hy'.1]) u hy
    rw [abs_le]; constructor <;> linarith
  · let t := -u
    have ht : t ∈ I := ⟨neg_nonneg.mpr hu0, by dsimp only [t]; rwa [abs_of_nonpos hu0] at hu⟩
    have hlog_d : ∀ y ∈ I, HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - y)) y := by
      intro y hy'
      have hl : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) y := by
        simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)
      simpa [neg_div] using hl.log (by linarith [hy'.2] : 1 - y ≠ 0)
    have h1 := le_on_Icc_of_deriv (by norm_num) (by simp) hlog_d
      (fun y _ ↦ (hasDerivAt_id' y).fun_neg) (fun y hy' ↦ by
        rw [neg_div, neg_le_neg_iff, one_le_div (by linarith [hy'.2])]; linarith [hy'.1]) t ht
    have h2 := le_on_Icc_of_deriv (f := fun y ↦ -y - y ^ 2) (by norm_num) (by simp)
      (fun y _ ↦ (hasDerivAt_id' y).fun_neg.fun_sub (hpow2 y)) hlog_d (fun y hy' ↦ by
        rw [neg_div, show -1 - 2 * y = -(1 + 2 * y) by ring, neg_le_neg_iff,
          div_le_iff₀ (by linarith [hy'.2])]; nlinarith [hy'.1, hy'.2]) t ht
    rw [show 1 + u = 1 - t by dsimp only [t]; ring, show u ^ 2 = t ^ 2 by dsimp only [t]; ring,
      abs_le]
    dsimp only [t] at h1 h2
    constructor <;> linarith

/-- Prescribing arbitrary quadratic extremum Taylor data $(\Psi_0, \Psi_2 > 0)$ at $r = 0$ via
the spherical Hopf–Cole $\sinh(kr)/(kr)$ solution (`main.tex` line 501): for any
$\Psi_0 \in \mathbb{R}$, $\Psi_2 > 0$, $c_s^2 > 0$, $w < 1/3$, and $H_0 > 0$, choosing
$C = \frac{4 c_s^2}{5(1 - 3w)}\Psi_2 > 0$ and $D = \exp\bigl(\frac{1 - 3w}{3 c_s^2}\Psi_0\bigr) > 0$
produces an exact regular solution of the truncated matter-domination spherical PDE Eq. (4.7) whose
potential $\Psi$ satisfies $\Psi(0) = \Psi_0$, $\Psi'(0) = 0$, $\Psi''(0) = H_0^2 \Psi_2$, and
$(\Psi(r) - (\Psi_0 + \frac{1}{2} r^2 H_0^2 \Psi_2)) / r^2 \to 0$ as $r \to 0$. -/
theorem sphericalHopfCole_prescribes_taylor2 (Ψ₀ : ℝ) {Ψ₂ c_s2 w H₀ : ℝ}
    (hΨ₂ : 0 < Ψ₂) (hc : 0 < c_s2) (hw : w < 1 / 3) (hH₀ : 0 < H₀) :
    ∃ C > 0, ∃ D > 0,
      let k : ℝ := Real.sqrt (5 * H₀ ^ 2 * (1 - 3 * w) ^ 2 * C / (4 * c_s2 ^ 2))
      let v : ℝ → ℝ := radialSinhKernel D k
      let Ψ : ℝ → ℝ := fun r ↦ (3 * c_s2 / (1 - 3 * w)) * Real.log (v r)
      let piTilde : ℝ → ℝ → ℝ := fun N r ↦ C * Real.exp N + (2 / 3) * Ψ r
      (∀ r : ℝ, 0 < v r) ∧
      solvesSphericalPDEMatterTruncated w c_s2 H₀ Ψ piTilde (Set.univ ×ˢ Set.Ioi (0 : ℝ)) ∧
      Ψ 0 = Ψ₀ ∧
      HasDerivAt Ψ 0 0 ∧
      HasDerivAt (deriv Ψ) (H₀ ^ 2 * Ψ₂) 0 ∧
      Tendsto (fun r ↦ (Ψ r - potentialQuad Ψ₀ H₀ Ψ₂ r) / r ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have hw1_pos : 0 < 1 - 3 * w := by linarith
  let C : ℝ := (4 / 5) * c_s2 / (1 - 3 * w) * Ψ₂
  let D : ℝ := Real.exp ((1 - 3 * w) * Ψ₀ / (3 * c_s2))
  have hC : 0 < C := mul_pos (div_pos (mul_pos (by norm_num) hc) hw1_pos) hΨ₂
  have hD : 0 < D := Real.exp_pos _
  refine ⟨C, hC, D, hD, ?_⟩
  intro k v Ψ piTilde
  have hex := sphericalHopfCole_exact_solution hH₀.ne' hc hw.ne hC hD
  have hk_pos : 0 < k := hex.1
  have hv_pos : ∀ r : ℝ, 0 < v r := hex.2.1
  have hsol : solvesSphericalPDEMatterTruncated w c_s2 H₀ Ψ piTilde (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    hex.2.2.2
  have hv0 : v 0 = D := radialSinhKernel_zero D k
  have hv_r : ∀ {r : ℝ}, r ≠ 0 → v r = D * Real.sinh (k * r) / (k * r) := fun hr ↦
    radialSinhKernel_of_ne_zero D hk_pos.ne' hr
  have hk_sq : k ^ 2 = (1 - 3 * w) * H₀ ^ 2 * Ψ₂ / c_s2 := by
    have hk_def : k ^ 2 = 5 * H₀ ^ 2 * (1 - 3 * w) ^ 2 * C / (4 * c_s2 ^ 2) := by
      dsimp only [k]; exact Real.sq_sqrt (by positivity)
    rw [hk_def]; dsimp only [C]; field_simp
  have hΨ0 : Ψ 0 = Ψ₀ := by
    dsimp only [Ψ]; rw [hv0]; dsimp only [D]; rw [Real.log_exp]; field_simp
  have hkr_small : ∀ᶠ r : ℝ in 𝓝 0, |k * r| ≤ 1 := by
    have hcont : ContinuousAt (fun r : ℝ ↦ |k * r|) 0 :=
      ((continuous_const.mul continuous_id).abs).continuousAt
    filter_upwards [hcont.tendsto.eventually (Iio_mem_nhds (by simp : |k * 0| < 1))] with
      r hr; exact hr.le
  have hv_at0 : HasDerivAt v 0 0 := by
    rw [hasDerivAt_iff_tendsto]
    let M0 : ℝ := D * k ^ 2 * (1 / 6 + Real.exp 1 / 120)
    have hM0_tend : Tendsto (fun r : ℝ ↦ M0 * |r|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.const_mul M0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM0_tend
      (Filter.Eventually.of_forall fun r ↦ by positivity) ?_
    filter_upwards [hkr_small] with r hr
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hsinh := (abs_sinh_sub_cube_le hr).1
      rw [sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, hv_r hr0, hv0]
      have h1 : |Real.sinh (k * r) - k * r| ≤ (1 / 6 + Real.exp 1 / 120) * |k * r| ^ 3 := by
        have ha := abs_add_le (Real.sinh (k * r) - k * r - (k * r) ^ 3 / 6) ((k * r) ^ 3 / 6)
        rw [sub_add_cancel] at ha
        have hpow5 : |k * r| ^ 5 ≤ |k * r| ^ 3 := by
          have hsq : |k * r| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (k * r)]
          calc |k * r| ^ 5 = |k * r| ^ 3 * |k * r| ^ 2 := by ring
            _ ≤ |k * r| ^ 3 * 1 := mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = |k * r| ^ 3 := mul_one _
        have h5 : (Real.exp 1 / 120) * |k * r| ^ 5 ≤ (Real.exp 1 / 120) * |k * r| ^ 3 :=
          mul_le_mul_of_nonneg_left hpow5 (by positivity)
        have h2 : |(k * r) ^ 3 / 6| = (1 / 6) * |k * r| ^ 3 := by
          rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_pow]; ring
        linarith
      have hkr_ne : k * r ≠ 0 := mul_ne_zero hk_pos.ne' hr0
      have hrpos : 0 < |r| := abs_pos.mpr hr0
      have hdiff_eq : |r|⁻¹ * |D * Real.sinh (k * r) / (k * r) - D| =
          D / (k * r ^ 2) * |Real.sinh (k * r) - k * r| := by
        rw [show D * Real.sinh (k * r) / (k * r) - D =
            D * (Real.sinh (k * r) - k * r) / (k * r) by field_simp,
          abs_div, abs_mul, abs_mul, abs_of_pos hD, abs_of_pos hk_pos]
        field_simp; rw [sq_abs]
      rw [hdiff_eq]
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
      rw [abs_mul, abs_of_pos hk_pos, mul_pow, ← sq_abs r]
      dsimp only [M0]; field_simp [hrpos.ne']
  have hΨ_at0 : HasDerivAt Ψ 0 0 := by
    simpa [Ψ] using (hv_at0.log (hv_pos 0).ne').const_mul (3 * c_s2 / (1 - 3 * w))
  have hv_cd_all : ∀ r : ℝ, r ≠ 0 → ContDiffAt ℝ 2 v r := fun r hr ↦ by
    have h_mul : ContDiff ℝ 2 (fun s : ℝ ↦ (D / k) * Real.sinh (k * s)) :=
      contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))
    exact (h_mul.contDiffAt.mul (contDiffAt_id.inv hr)).congr_of_eventuallyEq
      (radialSinhKernel_eventuallyEq hk_pos.ne' hr)
  have hv_deriv_ne : ∀ r : ℝ, r ≠ 0 →
      deriv v r = D * (k * r * Real.cosh (k * r) - Real.sinh (k * r)) / (k * r ^ 2) := by
    intro r hr
    have hlin : HasDerivAt (fun s : ℝ ↦ k * s) k r := by simpa using (hasDerivAt_id' r).const_mul k
    have hd_num := ((Real.hasDerivAt_sinh (k * r)).comp r hlin).const_mul (D / k)
    have hd_tot := hd_num.fun_mul (hasDerivAt_inv hr)
    rw [Filter.EventuallyEq.deriv_eq (radialSinhKernel_eventuallyEq hk_pos.ne' hr),
      show (fun s ↦ (D / k) * Real.sinh (k * s) * s⁻¹) =
        fun i ↦ (D / k) * (Real.sinh ∘ HMul.hMul k) i * i⁻¹ from rfl, hd_tot.deriv]
    dsimp only [Function.comp_def]; field_simp; ring
  have hdv_at0 : HasDerivAt (deriv v) (D * k ^ 2 / 3) 0 := by
    rw [hasDerivAt_iff_tendsto]
    let M1 : ℝ := D * k ^ 4 * (Real.exp 1 / 30)
    have hM1_tend : Tendsto (fun r : ℝ ↦ M1 * r ^ 2) (𝓝 0) (𝓝 0) := by
      have h0 : ContinuousAt (fun r : ℝ ↦ M1 * r ^ 2) 0 :=
        continuousAt_const.mul (continuousAt_id.pow 2)
      simpa using h0.tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hM1_tend
      (Filter.Eventually.of_forall fun r ↦ by positivity) ?_
    filter_upwards [hkr_small] with r hr
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hsinh := (abs_sinh_sub_cube_le hr).2
      rw [sub_zero, hv_at0.deriv, sub_zero, hv_deriv_ne r hr0, Real.norm_eq_abs,
        Real.norm_eq_abs, smul_eq_mul]
      have hdiff_eq : |r|⁻¹ * |D * (k * r * Real.cosh (k * r) - Real.sinh (k * r)) / (k * r ^ 2) -
          r * (D * k ^ 2 / 3)| =
          (D / (k * |r| ^ 3)) *
            |k * r * Real.cosh (k * r) - Real.sinh (k * r) - (k * r) ^ 3 / 3| := by
        rw [show D * (k * r * Real.cosh (k * r) - Real.sinh (k * r)) / (k * r ^ 2) -
              r * (D * k ^ 2 / 3) =
            D * (k * r * Real.cosh (k * r) - Real.sinh (k * r) - (k * r) ^ 3 / 3) / (k * r ^ 2) by
              field_simp,
          abs_div, abs_mul, abs_mul, abs_of_pos hD, abs_of_pos hk_pos, abs_pow]
        have hr_ne : |r| ≠ 0 := abs_ne_zero.mpr hr0
        field_simp
      rw [hdiff_eq]
      refine (mul_le_mul_of_nonneg_left hsinh (by positivity)).trans_eq ?_
      rw [abs_mul, abs_of_pos hk_pos, mul_pow, show r ^ 2 = |r| ^ 2 from (sq_abs r).symm]
      have hr_ne : |r| ≠ 0 := abs_ne_zero.mpr hr0
      dsimp only [M1]; field_simp
  have hdΨ_fun : deriv Ψ = fun r ↦ (3 * c_s2 / (1 - 3 * w)) * (deriv v r / v r) := by
    ext r
    have hdiff : DifferentiableAt ℝ v r :=
      if hr0 : r = 0 then hr0 ▸ hv_at0.differentiableAt
      else (hv_cd_all r hr0).differentiableAt two_ne_zero
    exact ((hdiff.hasDerivAt.log (hv_pos r).ne').const_mul (3 * c_s2 / (1 - 3 * w))).deriv
  have hdΨ_at0 : HasDerivAt (deriv Ψ) (H₀ ^ 2 * Ψ₂) 0 := by
    rw [hdΨ_fun]
    have hq := (hdv_at0.fun_div hv_at0 (hv_pos 0).ne').const_mul (3 * c_s2 / (1 - 3 * w))
    rw [hv_at0.deriv, hv0] at hq
    rwa [show (3 * c_s2 / (1 - 3 * w)) * ((D * k ^ 2 / 3 * D - 0 * 0) / D ^ 2) = H₀ ^ 2 * Ψ₂ by
      rw [hk_sq]; field_simp; ring] at hq
  have htaylor : Tendsto (fun r ↦ (Ψ r - potentialQuad Ψ₀ H₀ Ψ₂ r) / r ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    let u : ℝ → ℝ := fun r ↦ v r / D - 1
    have hu0 : u 0 = 0 := by dsimp only [u]; rw [hv0, div_self hD.ne', sub_self]
    have hc_u : ContinuousAt u 0 := (hv_at0.continuousAt.div_const D).sub continuousAt_const
    have hev_u : Tendsto u (𝓝 0) (𝓝 0) := by simpa [hu0] using hc_u.tendsto
    have hev2 : ∀ᶠ r : ℝ in 𝓝 0, |u r| < 1 / 2 :=
      (continuous_abs.continuousAt.tendsto.comp hev_u).eventually
        (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 2))
    have hev_r1 : ∀ᶠ r : ℝ in 𝓝 0, |r| ≤ 1 := by
      filter_upwards [continuous_abs.continuousAt.tendsto.eventually
        (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1))] with r hr; exact hr.le
    let C_t : ℝ := (3 * c_s2 / (1 - 3 * w)) *
      ((Real.exp 1 / 120) * k ^ 4 + 2 * (k ^ 2 / 6) ^ 2 + 2 * ((Real.exp 1 / 120) * k ^ 4) ^ 2)
    have hCt_tend : Tendsto (fun r : ℝ ↦ C_t * r ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : ContinuousAt (fun r : ℝ ↦ C_t * r ^ 2) 0 :=
        continuousAt_const.mul (continuousAt_id.pow 2)
      exact (by simpa using h0.tendsto : Tendsto (fun r : ℝ ↦ C_t * r ^ 2) (𝓝 0) (𝓝 0)).mono_left
        nhdsWithin_le_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simp_rw [Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCt_tend
      (Filter.Eventually.of_forall fun r ↦ abs_nonneg _) ?_
    filter_upwards [(hkr_small.and (hev2.and hev_r1)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r ⟨hr1, hu_lt, hr_1⟩ (hr0 : r ≠ 0)
    have hu_half : |u r| ≤ 1 / 2 := hu_lt.le
    have hu_diff : |u r - (k * r) ^ 2 / 6| ≤ (Real.exp 1 / 120) * k ^ 4 * r ^ 4 := by
      have hsinh := (abs_sinh_sub_cube_le hr1).1
      have hkr : k * r ≠ 0 := mul_ne_zero hk_pos.ne' hr0
      have hu_eq : u r - (k * r) ^ 2 / 6 =
          (Real.sinh (k * r) - k * r - (k * r) ^ 3 / 6) / (k * r) := by
        dsimp only [u]; rw [hv_r hr0]; field_simp
      rw [hu_eq, abs_div]
      refine (div_le_div_of_nonneg_right hsinh (abs_pos.mpr hkr).le).trans_eq ?_
      rw [abs_mul, abs_of_pos hk_pos, mul_pow,
        show r ^ 4 = |r| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      have hr_ne : |r| ≠ 0 := abs_ne_zero.mpr hr0
      field_simp
    have hΨ_sub : Ψ r - potentialQuad Ψ₀ H₀ Ψ₂ r =
        (3 * c_s2 / (1 - 3 * w)) * (Real.log (1 + u r) - (k * r) ^ 2 / 6) := by
      have hvr_eq : v r = D * (1 + u r) := by dsimp only [u]; field_simp; ring
      have hlogD : Real.log D = (1 - 3 * w) * Ψ₀ / (3 * c_s2) := by
        dsimp only [D]; exact Real.log_exp _
      dsimp only [Ψ]
      rw [potentialQuad_apply, hvr_eq, Real.log_mul hD.ne' (by linarith [(abs_le.mp hu_half).1]),
        hlogD, mul_pow, hk_sq]
      field_simp; ring
    have hr2_le : r ^ 2 ≤ 1 := by nlinarith [sq_abs r, abs_nonneg r]
    have hr4_le_r2 : r ^ 4 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
    have hr8_le_r4 : r ^ 8 ≤ r ^ 4 := by
      have : r ^ 4 ≤ 1 := hr4_le_r2.trans hr2_le
      nlinarith [sq_nonneg (r ^ 2)]
    have h_u_sq : u r ^ 2 ≤ 2 * ((k * r) ^ 2 / 6) ^ 2 + 2 * (u r - (k * r) ^ 2 / 6) ^ 2 := by
      nlinarith [sq_nonneg (u r - 2 * ((k * r) ^ 2 / 6))]
    have h_err_sq :
        (u r - (k * r) ^ 2 / 6) ^ 2 ≤ ((Real.exp 1 / 120) * k ^ 4 * r ^ 4) ^ 2 := by
      rw [← sq_abs (u r - (k * r) ^ 2 / 6)]
      exact pow_le_pow_left₀ (abs_nonneg _) hu_diff 2
    have htri := abs_add_le (Real.log (1 + u r) - u r) (u r - (k * r) ^ 2 / 6)
    rw [sub_add_sub_cancel] at htri
    have hr8_eq : ((Real.exp 1 / 120) * k ^ 4 * r ^ 4) ^ 2 =
        ((Real.exp 1 / 120) * k ^ 4) ^ 2 * r ^ 8 := by ring
    have hk_eq : ((k * r) ^ 2 / 6) ^ 2 = (k ^ 2 / 6) ^ 2 * r ^ 4 := by ring
    have h_err_comb : |Real.log (1 + u r) - (k * r) ^ 2 / 6| ≤
        ((Real.exp 1 / 120) * k ^ 4 + 2 * (k ^ 2 / 6) ^ 2 +
          2 * ((Real.exp 1 / 120) * k ^ 4) ^ 2) * r ^ 4 := by
      have hlog_b := abs_log_one_add_sub_self_le hu_half
      have h_err1 : ((Real.exp 1 / 120) * k ^ 4 * r ^ 4) ^ 2 ≤
          ((Real.exp 1 / 120) * k ^ 4) ^ 2 * r ^ 4 := by
        rw [hr8_eq]; exact mul_le_mul_of_nonneg_left hr8_le_r4 (by positivity)
      rw [add_mul, add_mul, mul_assoc 2, mul_assoc 2]
      linarith [hk_eq]
    rw [hΨ_sub, abs_div, abs_mul,
      abs_of_pos (div_pos (mul_pos (by norm_num : (0 : ℝ) < 3) hc) hw1_pos), abs_pow, sq_abs]
    refine div_le_of_le_mul₀ (sq_pos_iff.mpr hr0).le (by positivity) ?_
    refine (mul_le_mul_of_nonneg_left h_err_comb
      (div_nonneg (mul_nonneg (by norm_num) hc.le) hw1_pos.le)).trans_eq ?_
    dsimp only [C_t]; ring
  exact ⟨hv_pos, hsol, hΨ0, hΨ_at0, hdΨ_at0, htaylor⟩

/-! ### 7. Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness for Section 4.1 (`Spherically`) on concrete non-degenerate physical
parameters ($w = -9/10$, $c_s^2 = 1/10$, $H_0 = 2$, $\Psi_0 = 3$, $\Psi_2 = \pm 1$, $N(\tau) =
2\ln\tau$ on $(0, \infty)$): simultaneously inhabits the linear potential ODE Eq. (4.6), the
matter-domination 3D/spherical reduction Eq. (4.1)/(4.3)/(4.7), linear mode decay, the exact
$\Psi_2 = -1 < 0$ branch, and the exact spherical Hopf–Cole $\sinh(kr)/(kr)$ solution prescribing
$(\Psi_0, \Psi_2 = 1)$. -/
theorem sphericalSymmetry_joint_nonvacuity_witness :
    let w : ℝ := -9 / 10
    let c_s2 : ℝ := 1 / 10
    let H₀ : ℝ := 2
    let Ψ₀ : ℝ := 3
    let Nτ : ℝ → ℝ := fun τ ↦ 2 * Real.log τ
    solvesLinearPsiODE H₀ 1 w (fun _ ↦ Ψ₀) Set.univ ∧
    solvesSphericalPDEMatter w c_s2 H₀ (fun _ ↦ Ψ₀) (fun _ _ ↦ (2 / 3) * Ψ₀)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) ∧
    solvesSecondOrderKessenceSmallCs w c_s2 (fun τ ↦ hubble H₀ 1 w (Nτ τ))
      (fun _ _ ↦ Ψ₀) (fun τ _ ↦ (2 / 3) * Ψ₀ / hubble H₀ 1 w (Nτ τ))
      (Set.Ioi (0 : ℝ) ×ˢ {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0}) ∧
    Tendsto (fun N ↦ (1 : ℝ) * Real.exp (-3 / 2 * N) + (-2 : ℝ) * Real.exp (3 * w * N))
      atTop (𝓝 0) ∧
    (let eps₂ : ℝ → ℝ := fun N ↦
        -(2 / 3) * (-1) - Real.sqrt (-(-1)) * Real.exp (-N / 2) + (1 / 2) * Real.exp (-N);
      solvesEpsilon2ODE w (-1) eps₂ Set.univ ∧
        Tendsto (fun N ↦ (2 / 3) * (-1) + eps₂ N) atTop (𝓝 0)) ∧
    (∃ C > 0, ∃ D > 0,
      let k : ℝ := Real.sqrt (5 * H₀ ^ 2 * (1 - 3 * w) ^ 2 * C / (4 * c_s2 ^ 2))
      let v : ℝ → ℝ := radialSinhKernel D k
      let Ψ : ℝ → ℝ := fun r ↦ (3 * c_s2 / (1 - 3 * w)) * Real.log (v r)
      let piTilde : ℝ → ℝ → ℝ := fun N r ↦ C * Real.exp N + (2 / 3) * Ψ r
      solvesSphericalPDEMatterTruncated w c_s2 H₀ Ψ piTilde (Set.univ ×ˢ Set.Ioi (0 : ℝ)) ∧
        Ψ 0 = Ψ₀ ∧ deriv Ψ 0 = 0 ∧ deriv (deriv Ψ) 0 = H₀ ^ 2 * 1) := by
  intro w c_s2 H₀ Ψ₀ Nτ
  have hH₀ : H₀ ≠ 0 := by norm_num [H₀]
  have hw_neg : w < 0 := by norm_num [w]
  have hw_lt : w < 1 / 3 := by norm_num [w]
  have hlinPsi := const_solvesLinearPsiODE_matterDom hH₀ w Ψ₀ Set.univ
  have hsphMat : solvesSphericalPDEMatter w c_s2 H₀ (fun _ ↦ Ψ₀) (fun _ _ ↦ (2 / 3) * Ψ₀)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    linear_eq_matterDom w c_s2 H₀ Ψ₀ _
  have hsph : solvesSphericalPDE w c_s2 (hubble H₀ 1 w) (fun _ _ ↦ Ψ₀)
      (fun _ _ ↦ (2 / 3) * Ψ₀) ((Nτ '' Set.Ioi (0 : ℝ)) ×ˢ Set.Ioi (0 : ℝ)) := by
    rw [solvesSphericalPDE_matterDom_iff hH₀]
    exact linear_eq_matterDom w c_s2 H₀ Ψ₀ _
  have h3d : solvesSecondOrderKessenceSmallCs w c_s2 (fun τ ↦ hubble H₀ 1 w (Nτ τ))
      (fun _ _ ↦ Ψ₀) (fun τ _ ↦ (2 / 3) * Ψ₀ / hubble H₀ 1 w (Nτ τ))
      (Set.Ioi (0 : ℝ) ×ˢ {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0}) := by
    refine (solvesSecondOrderKessenceSmallCs_radial_iff_solvesSphericalPDE isOpen_Ioi
      ?_ ?_ ?_ ?_ ?_).mpr hsph
    · intro τ (hτ : 0 < τ)
      have hdN : HasDerivAt Nτ (2 * τ⁻¹) τ := (Real.hasDerivAt_log hτ.ne').const_mul 2
      have hhub : hubble H₀ 1 w (Nτ τ) = 2 * τ⁻¹ := by
        rw [hubble_matterDom (by norm_num : (0 : ℝ) ≤ H₀)]
        have hexp : Real.exp (-(2 * Real.log τ) / 2) = τ⁻¹ := by
          rw [show -(2 * Real.log τ) / 2 = -Real.log τ by ring, Real.exp_neg, Real.exp_log hτ]
        dsimp only [H₀, Nτ]; rw [hexp]
      rwa [hhub]
    · intro τ _
      rw [hubble_matterDom (by norm_num : (0 : ℝ) ≤ H₀)]
      exact mul_ne_zero hH₀ (Real.exp_pos _).ne'
    · intro τ _
      rw [show hubble H₀ 1 w = fun n : ℝ ↦ H₀ * Real.exp (-n / 2) from
        funext (hubble_matterDom (by norm_num : (0 : ℝ) ≤ H₀) w)]
      exact (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.neg.div_const 2))).contDiffAt
    · intro _ _ _ _; exact contDiffAt_const
    · intro _ _ _ _; exact contDiffAt_const
  have hdecay := (linearizedMatterODE_decay (c₁ := 1) (c₂ := -2) hw_neg).2
  have hex_neg := epsilon2_exact_negPsi2 (by norm_num : (-1 : ℝ) < 0) w
  obtain ⟨C, hC, D, hD, hex_pos⟩ :=
    sphericalHopfCole_prescribes_taylor2 Ψ₀ (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < c_s2) hw_lt (by norm_num : (0 : ℝ) < H₀)
  refine ⟨hlinPsi, hsphMat, h3d, hdecay, ⟨hex_neg.1, hex_neg.2.1⟩, C, hC, D, hD, ?_⟩
  exact ⟨hex_pos.2.1, hex_pos.2.2.1, hex_pos.2.2.2.1.deriv, hex_pos.2.2.2.2.1.deriv⟩

end

end Papers.arxiv_2204_13098

