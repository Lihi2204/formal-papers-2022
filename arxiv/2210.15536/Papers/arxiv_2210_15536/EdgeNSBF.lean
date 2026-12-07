module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei A. Avdonin, Kira V. Khmelnytskaya,
   Vladislav V. Kravchenko, "Recovery of a potential on a quantum star graph from Weyl's
   matrix", arXiv:2210.15536, https://arxiv.org/abs/2210.15536, DOI:
   https://doi.org/10.3934/ipi.2023034. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SturmLiouville.NeumannBesselBounds
public import Papers.arxiv_2210_15536.StarGraphWeyl

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Edge NSBF Representations and Potential Recovery

Formalization of Section 4 of Avdonin, Khmelnytskaya, and Kravchenko,
*Recovery of a potential on a quantum star graph from Weyl's matrix* (`arXiv:2210.15536v1`),
carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

On each edge $e_i$ of a compact quantum star graph $G$ with potential $q_i \in L^2(0, L_i)$,
the fundamental solutions $\varphi_i(\rho, x)$, $S_i(\rho, x)$ and their spatial derivatives
$\varphi'_i(\rho, x)$, $S'_i(\rho, x)$ admit Neumann series of spherical Bessel functions
(NSBF) representations converging pointwise on $\mathbb{C}$, uniformly on compact subsets of
$\mathbb{C}$ and horizontal strips $|\mathrm{Im}\,\rho| \le B$, with
$\mathrm{Re}\,\rho$-independent remainder estimates on $\mathbb{R}$. Moreover, the potential
$q_i(x)$ is recovered from the starting coefficient $g_{i,0}(x)$ or $s_{i,0}(x)$ alone.

## Main declarations

* `Papers.arxiv_2210_15536.edgePhiCoeff`, `Papers.arxiv_2210_15536.edgeSinCoeff`,
  `Papers.arxiv_2210_15536.edgePhiDerivCoeff`,
  `Papers.arxiv_2210_15536.edgeSinDerivCoeff`: edge NSBF coefficients
  $g_{i,n}(x)$, $s_{i,n}(x)$, $\gamma_{i,n}(x)$, $\sigma_{i,n}(x)$.
* `Papers.arxiv_2210_15536.edgePhiPartial`, `Papers.arxiv_2210_15536.edgeSinPartial`,
  `Papers.arxiv_2210_15536.edgePhiDerivPartial`,
  `Papers.arxiv_2210_15536.edgeSinDerivPartial`: entire NSBF partial sums
  $\varphi_{i,N}(\rho, x)$, $S_{i,N}(\rho, x)$, $\varphi'_{i,N}(\rho, x)$, $S'_{i,N}(\rho, x)$
  with divided forms for $\rho \ne 0$ and entirety in $\rho$.
* `Papers.arxiv_2210_15536.hasSum_edgePhi_nsbf`, `Papers.arxiv_2210_15536.tsum_edgePhi_nsbf`,
  `Papers.arxiv_2210_15536.hasSum_edgeSin_nsbf`,
  `Papers.arxiv_2210_15536.tsum_edgeSin_nsbf_of_ne_zero`,
  `Papers.arxiv_2210_15536.hasSum_edgePhiDeriv_nsbf`,
  `Papers.arxiv_2210_15536.hasSum_edgeSinDeriv_nsbf`,
  `Papers.arxiv_2210_15536.tsum_edgeSinDeriv_nsbf_of_ne_zero`: exact edge NSBF series
  expansions.
* `Papers.arxiv_2210_15536.edgePhiCoeff_zero_eq`,
  `Papers.arxiv_2210_15536.edgeSinCoeff_zero_eq`,
  `Papers.arxiv_2210_15536.edgePhiDerivCoeff_zero_eq`,
  `Papers.arxiv_2210_15536.edgeSinDerivCoeff_zero_eq`,
  `Papers.arxiv_2210_15536.edgePhiDerivCoeff_zero_eq_deriv`,
  `Papers.arxiv_2210_15536.edgeSinDerivCoeff_zero_eq_deriv`: starting-coefficient identities.
* `Papers.arxiv_2210_15536.norm_edgePhi_sub_edgePhiPartial_le`,
  `Papers.arxiv_2210_15536.norm_mul_edgeSin_sub_edgeSinPartial_le`,
  `Papers.arxiv_2210_15536.norm_edgeSin_sub_edgeSinPartial_le`,
  `Papers.arxiv_2210_15536.tendstoUniformlyOn_strip_edgePhiPartial`,
  `Papers.arxiv_2210_15536.tendstoUniformlyOn_isCompact_edgePhiPartial`,
  `Papers.arxiv_2210_15536.tendstoUniformlyOn_strip_edgeSinPartial`,
  `Papers.arxiv_2210_15536.tendstoUniformlyOn_isCompact_edgeSinPartial`,
  `Papers.arxiv_2210_15536.exists_edgePhi_real_remainder_strict_bound`,
  `Papers.arxiv_2210_15536.exists_edgeSin_real_remainder_strict_bound`,
  `Papers.arxiv_2210_15536.theorem_4_1_nsbf`: remainder estimates, uniform convergence, and
  bundled Theorem 4.1.
* `Papers.arxiv_2210_15536.eq_div_edgePhiCoeff_zero_add_one`,
  `Papers.arxiv_2210_15536.eq_div_mul_edgeSinCoeff_zero`: potential recovery formulas from
  $g_{i,0}(x)$ and $s_{i,0}(x)$.

## Source correspondence

* `Weyl3.tex`
  (`\section{Neumann series of Bessel functions representations}`,
  Theorem 4.1, Eqs. (4.1)–(4.8)): all definitions and theorems in this module.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2210_15536

/-! ### Edge NSBF coefficients and partial sums -/

/-- Edge NSBF coefficient $g_{i,n}(x)$ for the Neumann-normalized fundamental solution
$\varphi_i(\rho, x)$ on edge $e_i$. -/
def edgePhiCoeff {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ) (x : ℝ) : ℝ :=
  SturmLiouville.nsbfPhiCoeff (G.q i) n x

theorem edgePhiCoeff_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ) :
    edgePhiCoeff G i n = SturmLiouville.nsbfPhiCoeff (G.q i) n := by rfl

@[simp] theorem edgePhiCoeff_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ)
    (x : ℝ) :
    edgePhiCoeff G i n x = SturmLiouville.nsbfPhiCoeff (G.q i) n x := by rfl

theorem edgePhiCoeff_zero_right {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ) :
    edgePhiCoeff G i n 0 = 0 := by
  rw [edgePhiCoeff_apply G]; simp

/-- Edge NSBF coefficient $s_{i,n}(x)$ for the Dirichlet-normalized fundamental solution
$S_i(\rho, x)$ on edge $e_i$. -/
def edgeSinCoeff {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ) (x : ℝ) : ℝ :=
  SturmLiouville.nsbfSinCoeff (G.q i) n x

theorem edgeSinCoeff_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ) :
    edgeSinCoeff G i n = SturmLiouville.nsbfSinCoeff (G.q i) n := by rfl

@[simp] theorem edgeSinCoeff_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ)
    (x : ℝ) :
    edgeSinCoeff G i n x = SturmLiouville.nsbfSinCoeff (G.q i) n x := by rfl

theorem edgeSinCoeff_zero_right {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ) :
    edgeSinCoeff G i n 0 = 0 := by
  rw [edgeSinCoeff_apply G]; simp

/-- Edge NSBF derivative coefficient $\gamma_{i,n}(x)$ for $\varphi'_i(\rho, x)$ on edge
$e_i$. -/
def edgePhiDerivCoeff {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ) (x : ℝ) : ℝ :=
  SturmLiouville.nsbfPhiDerivCoeff (G.q i) n x

theorem edgePhiDerivCoeff_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ) :
    edgePhiDerivCoeff G i n = SturmLiouville.nsbfPhiDerivCoeff (G.q i) n := by rfl

@[simp] theorem edgePhiDerivCoeff_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ)
    (x : ℝ) :
    edgePhiDerivCoeff G i n x = SturmLiouville.nsbfPhiDerivCoeff (G.q i) n x := by rfl

theorem edgePhiDerivCoeff_zero_right {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ) :
    edgePhiDerivCoeff G i n 0 = 0 := by
  rw [edgePhiDerivCoeff_apply G]; simp

/-- Edge NSBF derivative coefficient $\sigma_{i,n}(x)$ for $S'_i(\rho, x)$ on edge $e_i$. -/
def edgeSinDerivCoeff {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ) (x : ℝ) : ℝ :=
  SturmLiouville.nsbfSinDerivCoeff (G.q i) n x

theorem edgeSinDerivCoeff_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ) :
    edgeSinDerivCoeff G i n = SturmLiouville.nsbfSinDerivCoeff (G.q i) n := by rfl

@[simp] theorem edgeSinDerivCoeff_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ)
    (x : ℝ) :
    edgeSinDerivCoeff G i n x = SturmLiouville.nsbfSinDerivCoeff (G.q i) n x := by rfl

theorem edgeSinDerivCoeff_zero_right {M : ℕ} (G : StarGraphData M) (i : Fin M) (n : ℕ) :
    edgeSinDerivCoeff G i n 0 = 0 := by
  rw [edgeSinDerivCoeff_apply G]; simp

/-- Entire NSBF partial sum $\varphi_{i,N}(\rho, x)$ on edge $e_i$. -/
def edgePhiPartial {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (ρ : ℂ) (x : ℝ) : ℂ :=
  SturmLiouville.nsbfPhiPartial (G.q i) N ρ x

theorem edgePhiPartial_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) :
    edgePhiPartial G i N = SturmLiouville.nsbfPhiPartial (G.q i) N := by rfl

@[simp] theorem edgePhiPartial_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (ρ : ℂ) (x : ℝ) :
    edgePhiPartial G i N ρ x = SturmLiouville.nsbfPhiPartial (G.q i) N ρ x := by rfl

theorem edgePhiPartial_eq {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (ρ : ℂ)
    (x : ℝ) :
    edgePhiPartial G i N ρ x = cos (ρ * x) + ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ n * (edgePhiCoeff G i n x : ℂ) * sphericalBesselJ (2 * n) (ρ * x) := by
  rw [edgePhiPartial_apply, SturmLiouville.nsbfPhiPartial_def]
  simp only [edgePhiCoeff_apply]

theorem edgePhiPartial_zero_right {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (ρ : ℂ) :
    edgePhiPartial G i N ρ 0 = 1 := by
  rw [edgePhiPartial_apply G]; simp

/-- Entire NSBF partial sum $S_{i,N}(\rho, x)$ on edge $e_i$, extending smoothly across
$\rho = 0$. -/
def edgeSinPartial {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (ρ : ℂ) (x : ℝ) : ℂ :=
  SturmLiouville.nsbfSinPartial (G.q i) N ρ x

theorem edgeSinPartial_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) :
    edgeSinPartial G i N = SturmLiouville.nsbfSinPartial (G.q i) N := by rfl

@[simp] theorem edgeSinPartial_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (ρ : ℂ) (x : ℝ) :
    edgeSinPartial G i N ρ x = SturmLiouville.nsbfSinPartial (G.q i) N ρ x := by rfl

theorem edgeSinPartial_eq {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (ρ : ℂ)
    (x : ℝ) :
    edgeSinPartial G i N ρ x = (x : ℂ) * sphericalBesselJ 0 (ρ * x) +
      (x : ℂ) * ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (edgeSinCoeff G i n x : ℂ) * dividedSphericalBesselJ (2 * n) (ρ * x) := by
  rw [edgeSinPartial_apply, SturmLiouville.nsbfSinPartial_def]
  simp only [edgeSinCoeff_apply]

theorem edgeSinPartial_zero_right {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (ρ : ℂ) :
    edgeSinPartial G i N ρ 0 = 0 := by
  rw [edgeSinPartial_apply G]; simp

/-- Entire NSBF derivative partial sum $\varphi'_{i,N}(\rho, x)$ on edge $e_i$. -/
def edgePhiDerivPartial {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (ρ : ℂ)
    (x : ℝ) : ℂ :=
  SturmLiouville.nsbfPhiDerivPartial (G.q i) N ρ x

theorem edgePhiDerivPartial_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) :
    edgePhiDerivPartial G i N = SturmLiouville.nsbfPhiDerivPartial (G.q i) N := by rfl

@[simp] theorem edgePhiDerivPartial_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (ρ : ℂ) (x : ℝ) :
    edgePhiDerivPartial G i N ρ x = SturmLiouville.nsbfPhiDerivPartial (G.q i) N ρ x := by rfl

theorem edgePhiDerivPartial_eq {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (ρ : ℂ)
    (x : ℝ) :
    edgePhiDerivPartial G i N ρ x = -ρ * sin (ρ * x) +
      (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) * cos (ρ * x) +
      ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (edgePhiDerivCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n) (ρ * x) := by
  rw [edgePhiDerivPartial_apply, SturmLiouville.nsbfPhiDerivPartial_def]
  simp only [edgePhiDerivCoeff_apply]

theorem edgePhiDerivPartial_zero_right {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (ρ : ℂ) :
    edgePhiDerivPartial G i N ρ 0 = 0 := by
  rw [edgePhiDerivPartial_apply G]; simp

/-- Entire NSBF derivative partial sum $S'_{i,N}(\rho, x)$ on edge $e_i$, extending smoothly
across $\rho = 0$. -/
def edgeSinDerivPartial {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (ρ : ℂ)
    (x : ℝ) : ℂ :=
  SturmLiouville.nsbfSinDerivPartial (G.q i) N ρ x

theorem edgeSinDerivPartial_def {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) :
    edgeSinDerivPartial G i N = SturmLiouville.nsbfSinDerivPartial (G.q i) N := by rfl

@[simp] theorem edgeSinDerivPartial_apply {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (ρ : ℂ) (x : ℝ) :
    edgeSinDerivPartial G i N ρ x = SturmLiouville.nsbfSinDerivPartial (G.q i) N ρ x := by rfl

theorem edgeSinDerivPartial_eq {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (ρ : ℂ)
    (x : ℝ) :
    edgeSinDerivPartial G i N ρ x = cos (ρ * x) +
      (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) *
        ((x : ℂ) * sphericalBesselJ 0 (ρ * x)) +
      (x : ℂ) * ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (edgeSinDerivCoeff G i n x : ℂ) *
        dividedSphericalBesselJ (2 * n) (ρ * x) := by
  rw [edgeSinDerivPartial_apply, SturmLiouville.nsbfSinDerivPartial_def]
  simp only [edgeSinDerivCoeff_apply]

theorem edgeSinDerivPartial_zero_right {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (ρ : ℂ) :
    edgeSinDerivPartial G i N ρ 0 = 1 := by
  rw [edgeSinDerivPartial_apply G]; simp

/-- Scaled partial sum $\rho S_{i,N}(\rho, x)$ for all $\rho \in \mathbb{C}$. -/
theorem mul_edgeSinPartial_eq {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (ρ : ℂ)
    (x : ℝ) :
    ρ * edgeSinPartial G i N ρ x = sin (ρ * x) + ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ n * (edgeSinCoeff G i n x : ℂ) * sphericalBesselJ (2 * n + 1) (ρ * x) := by
  rw [edgeSinPartial_eq, mul_add, ← mul_assoc ρ (x : ℂ) (sphericalBesselJ 0 _),
    show ρ * (x : ℂ) * sphericalBesselJ 0 (ρ * x) = sin (ρ * x) from
      mul_sphericalBesselJ_zero_eq_sin (ρ * x),
    ← mul_assoc ρ (x : ℂ), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  calc (ρ * (x : ℂ)) * ((-1 : ℂ) ^ n * (edgeSinCoeff G i n x : ℂ) *
          dividedSphericalBesselJ (2 * n) (ρ * x))
      = (-1 : ℂ) ^ n * (edgeSinCoeff G i n x : ℂ) *
          ((ρ * (x : ℂ)) * dividedSphericalBesselJ (2 * n) (ρ * x)) := by ring
    _ = (-1 : ℂ) ^ n * (edgeSinCoeff G i n x : ℂ) *
          sphericalBesselJ (2 * n + 1) (ρ * x) := by
        rw [mul_dividedSphericalBesselJ]

/-- Divided form of $S_{i,N}(\rho, x)$ away from $\rho = 0$. -/
theorem edgeSinPartial_eq_of_ne_zero {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    {ρ : ℂ} (hρ : ρ ≠ 0) (x : ℝ) :
    edgeSinPartial G i N ρ x = sin (ρ * x) / ρ +
      (1 / ρ) * ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (edgeSinCoeff G i n x : ℂ) * sphericalBesselJ (2 * n + 1) (ρ * x) := by
  simpa only [edgeSinPartial_apply, edgeSinCoeff_apply] using
    SturmLiouville.nsbfSinPartial_eq_of_ne_zero (G.q i) N hρ x

/-- Scaled partial sum $\rho S'_{i,N}(\rho, x)$ for all $\rho \in \mathbb{C}$. -/
theorem mul_edgeSinDerivPartial_eq {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ) (ρ : ℂ)
    (x : ℝ) :
    ρ * edgeSinDerivPartial G i N ρ x = ρ * cos (ρ * x) +
      (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) * sin (ρ * x) +
      ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (edgeSinDerivCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * x) := by
  have hmul0 : (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) *
      (ρ * ((x : ℂ) * sphericalBesselJ 0 (ρ * x))) =
      (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) * sin (ρ * x) := by
    rw [show ρ * ((x : ℂ) * sphericalBesselJ 0 (ρ * x)) =
        (ρ * (x : ℂ)) * sphericalBesselJ 0 (ρ * x) by ring,
      mul_sphericalBesselJ_zero_eq_sin]
  rw [edgeSinDerivPartial_eq, mul_add, mul_add, mul_left_comm ρ _ ((x : ℂ) * _), hmul0,
    ← mul_assoc ρ (x : ℂ), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  calc (ρ * (x : ℂ)) * ((-1 : ℂ) ^ n * (edgeSinDerivCoeff G i n x : ℂ) *
          dividedSphericalBesselJ (2 * n) (ρ * x))
      = (-1 : ℂ) ^ n * (edgeSinDerivCoeff G i n x : ℂ) *
          ((ρ * (x : ℂ)) * dividedSphericalBesselJ (2 * n) (ρ * x)) := by ring
    _ = (-1 : ℂ) ^ n * (edgeSinDerivCoeff G i n x : ℂ) *
          sphericalBesselJ (2 * n + 1) (ρ * x) := by
        rw [mul_dividedSphericalBesselJ]

/-- Divided form of $S'_{i,N}(\rho, x)$ away from $\rho = 0$. -/
theorem edgeSinDerivPartial_eq_of_ne_zero {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    {ρ : ℂ} (hρ : ρ ≠ 0) (x : ℝ) :
    edgeSinDerivPartial G i N ρ x = cos (ρ * x) +
      (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) * (sin (ρ * x) / ρ) +
      (1 / ρ) * ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n * (edgeSinDerivCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * x) := by
  simpa only [edgeSinDerivPartial_apply, edgeSinDerivCoeff_apply] using
    SturmLiouville.nsbfSinDerivPartial_eq_of_ne_zero (G.q i) N hρ x

/-- Entirety of $\rho \mapsto \varphi_{i,N}(\rho, x)$ on $\mathbb{C}$. -/
theorem differentiable_edgePhiPartial {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (x : ℝ) :
    Differentiable ℂ (fun ρ : ℂ ↦ edgePhiPartial G i N ρ x) := by
  simpa only [edgePhiPartial_apply] using SturmLiouville.differentiable_nsbfPhiPartial (G.q i) N x

/-- Entirety of $\rho \mapsto S_{i,N}(\rho, x)$ on $\mathbb{C}$. -/
theorem differentiable_edgeSinPartial {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (x : ℝ) :
    Differentiable ℂ (fun ρ : ℂ ↦ edgeSinPartial G i N ρ x) := by
  simpa only [edgeSinPartial_apply] using SturmLiouville.differentiable_nsbfSinPartial (G.q i) N x

/-- Entirety of $\rho \mapsto \varphi'_{i,N}(\rho, x)$ on $\mathbb{C}$. -/
theorem differentiable_edgePhiDerivPartial {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (x : ℝ) :
    Differentiable ℂ (fun ρ : ℂ ↦ edgePhiDerivPartial G i N ρ x) := by
  simpa only [edgePhiDerivPartial_apply] using
    SturmLiouville.differentiable_nsbfPhiDerivPartial (G.q i) N x

/-- Entirety of $\rho \mapsto S'_{i,N}(\rho, x)$ on $\mathbb{C}$. -/
theorem differentiable_edgeSinDerivPartial {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (x : ℝ) :
    Differentiable ℂ (fun ρ : ℂ ↦ edgeSinDerivPartial G i N ρ x) := by
  simpa only [edgeSinDerivPartial_apply] using
    SturmLiouville.differentiable_nsbfSinDerivPartial (G.q i) N x

/-! ### Exact edge NSBF series representations -/

/-- NSBF series representation of $\varphi_i(\rho, x)$ for $x \in [0, L_i]$ and
$\rho \in \mathbb{C}$. -/
theorem hasSum_edgePhi_nsbf {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 (G.L i)) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (edgePhiCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n) (ρ * x))
      (edgePhi G i ρ x - cos (ρ * x)) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · simpa only [edgePhi_apply, edgePhiCoeff_apply] using
      SturmLiouville.hasSum_phiSol_nsbf (G.hL i) (G.hq i) ρ ⟨hx0, hx.2⟩

/-- `tsum` form of the NSBF expansion for $\varphi_i(\rho, x)$. -/
theorem tsum_edgePhi_nsbf {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 (G.L i)) :
    edgePhi G i ρ x = cos (ρ * x) + ∑' n : ℕ, (-1 : ℂ) ^ n * (edgePhiCoeff G i n x : ℂ) *
      sphericalBesselJ (2 * n) (ρ * x) := by
  rw [(hasSum_edgePhi_nsbf G i ρ hx).tsum_eq]
  ring

/-- Entire NSBF series representation of $S_i(\rho, x)$ for $x \in [0, L_i]$ and
$\rho \in \mathbb{C}$. -/
theorem hasSum_edgeSin_nsbf {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 (G.L i)) :
    HasSum (fun n : ℕ ↦ (x : ℂ) * ((-1 : ℂ) ^ n * (edgeSinCoeff G i n x : ℂ) *
        dividedSphericalBesselJ (2 * n) (ρ * x)))
      (edgeSin G i ρ x - (x : ℂ) * sphericalBesselJ 0 (ρ * x)) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · simpa only [edgeSin_apply, edgeSinCoeff_apply] using
      SturmLiouville.hasSum_sinSol_nsbf (G.hL i) (G.hq i) ρ ⟨hx0, hx.2⟩

/-- `tsum` form of the entire NSBF expansion for $S_i(\rho, x)$. -/
theorem tsum_edgeSin_nsbf {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 (G.L i)) :
    edgeSin G i ρ x = (x : ℂ) * sphericalBesselJ 0 (ρ * x) +
      (x : ℂ) * ∑' n : ℕ, (-1 : ℂ) ^ n * (edgeSinCoeff G i n x : ℂ) *
        dividedSphericalBesselJ (2 * n) (ρ * x) := by
  rw [← tsum_mul_left, (hasSum_edgeSin_nsbf G i ρ hx).tsum_eq]
  ring

/-- Divided NSBF series representation of $S_i(\rho, x)$ for $\rho \ne 0$ and
$x \in [0, L_i]$. -/
theorem hasSum_edgeSin_nsbf_of_ne_zero {M : ℕ} (G : StarGraphData M) (i : Fin M) {ρ : ℂ}
    (hρ : ρ ≠ 0) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (edgeSinCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * x) / ρ)
      (edgeSin G i ρ x - sin (ρ * x) / ρ) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · simpa only [edgeSin_apply, edgeSinCoeff_apply] using
      SturmLiouville.hasSum_sinSol_nsbf_of_ne_zero (G.hL i) (G.hq i) hρ ⟨hx0, hx.2⟩

/-- `tsum` form of the divided NSBF expansion for $S_i(\rho, x)$ away from $\rho = 0$. -/
theorem tsum_edgeSin_nsbf_of_ne_zero {M : ℕ} (G : StarGraphData M) (i : Fin M) {ρ : ℂ}
    (hρ : ρ ≠ 0) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    edgeSin G i ρ x = sin (ρ * x) / ρ + (1 / ρ) * ∑' n : ℕ,
      (-1 : ℂ) ^ n * (edgeSinCoeff G i n x : ℂ) * sphericalBesselJ (2 * n + 1) (ρ * x) := by
  have hs : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (edgeSinCoeff G i n x : ℂ) *
      sphericalBesselJ (2 * n + 1) (ρ * x)) (ρ * (edgeSin G i ρ x - sin (ρ * x) / ρ)) := by
    refine ((hasSum_edgeSin_nsbf_of_ne_zero G i hρ hx).mul_left ρ).congr_fun fun n ↦ ?_
    field_simp [hρ]
  rw [hs.tsum_eq]
  field_simp [hρ]
  ring

/-- NSBF series representation of $\varphi'_i(\rho, x)$ for $x \in [0, L_i]$ and
$\rho \in \mathbb{C}$. -/
theorem hasSum_edgePhiDeriv_nsbf {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 (G.L i)) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (edgePhiDerivCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n) (ρ * x))
      (edgePhiDeriv G i ρ x - (-ρ * sin (ρ * x) +
        (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) * cos (ρ * x))) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · simpa only [edgePhiDeriv_apply, edgePhiDerivCoeff_apply] using
      SturmLiouville.hasSum_phiDeriv_nsbf (G.hL i) (G.hq i) ρ ⟨hx0, hx.2⟩

/-- `tsum` form of the NSBF expansion for $\varphi'_i(\rho, x)$. -/
theorem tsum_edgePhiDeriv_nsbf {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 (G.L i)) :
    edgePhiDeriv G i ρ x = -ρ * sin (ρ * x) +
      (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) * cos (ρ * x) +
      ∑' n : ℕ, (-1 : ℂ) ^ n * (edgePhiDerivCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n) (ρ * x) := by
  rw [(hasSum_edgePhiDeriv_nsbf G i ρ hx).tsum_eq]
  ring

/-- Entire NSBF series representation of $S'_i(\rho, x)$ for $x \in [0, L_i]$ and
$\rho \in \mathbb{C}$. -/
theorem hasSum_edgeSinDeriv_nsbf {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 (G.L i)) :
    HasSum (fun n : ℕ ↦ (x : ℂ) * ((-1 : ℂ) ^ n * (edgeSinDerivCoeff G i n x : ℂ) *
        dividedSphericalBesselJ (2 * n) (ρ * x)))
      (edgeSinDeriv G i ρ x - (cos (ρ * x) +
        (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) *
          ((x : ℂ) * sphericalBesselJ 0 (ρ * x)))) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · simpa only [edgeSinDeriv_apply, edgeSinDerivCoeff_apply] using
      SturmLiouville.hasSum_sinDeriv_nsbf (G.hL i) (G.hq i) ρ ⟨hx0, hx.2⟩

/-- `tsum` form of the entire NSBF expansion for $S'_i(\rho, x)$. -/
theorem tsum_edgeSinDeriv_nsbf {M : ℕ} (G : StarGraphData M) (i : Fin M) (ρ : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 (G.L i)) :
    edgeSinDeriv G i ρ x = cos (ρ * x) +
      (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) *
        ((x : ℂ) * sphericalBesselJ 0 (ρ * x)) +
      (x : ℂ) * ∑' n : ℕ, (-1 : ℂ) ^ n * (edgeSinDerivCoeff G i n x : ℂ) *
        dividedSphericalBesselJ (2 * n) (ρ * x) := by
  rw [← tsum_mul_left, (hasSum_edgeSinDeriv_nsbf G i ρ hx).tsum_eq]
  ring

/-- Divided NSBF series representation of $S'_i(\rho, x)$ for $\rho \ne 0$ and
$x \in [0, L_i]$. -/
theorem hasSum_edgeSinDeriv_nsbf_of_ne_zero {M : ℕ} (G : StarGraphData M) (i : Fin M) {ρ : ℂ}
    (hρ : ρ ≠ 0) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (edgeSinDerivCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * x) / ρ)
      (edgeSinDeriv G i ρ x - (cos (ρ * x) +
        (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) * (sin (ρ * x) / ρ))) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · simpa only [edgeSinDeriv_apply, edgeSinDerivCoeff_apply] using
      SturmLiouville.hasSum_sinDeriv_nsbf_of_ne_zero (G.hL i) (G.hq i) hρ ⟨hx0, hx.2⟩

/-- `tsum` form of the divided NSBF expansion for $S'_i(\rho, x)$ away from $\rho = 0$. -/
theorem tsum_edgeSinDeriv_nsbf_of_ne_zero {M : ℕ} (G : StarGraphData M) (i : Fin M) {ρ : ℂ}
    (hρ : ρ ≠ 0) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    edgeSinDeriv G i ρ x = cos (ρ * x) +
      (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) * (sin (ρ * x) / ρ) +
      (1 / ρ) * ∑' n : ℕ, (-1 : ℂ) ^ n * (edgeSinDerivCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * x) := by
  have hs : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (edgeSinDerivCoeff G i n x : ℂ) *
      sphericalBesselJ (2 * n + 1) (ρ * x))
      (ρ * (edgeSinDeriv G i ρ x - (cos (ρ * x) +
        (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) * (sin (ρ * x) / ρ)))) := by
    refine ((hasSum_edgeSinDeriv_nsbf_of_ne_zero G i hρ hx).mul_left ρ).congr_fun fun n ↦ ?_
    field_simp [hρ]
  rw [hs.tsum_eq]
  field_simp [hρ]
  ring

/-! ### Starting coefficients on each edge -/

/-- Starting coefficient identity $g_{i,0}(x) = \varphi_i(0, x) - 1$ for $x \in [0, L_i]$. -/
theorem edgePhiCoeff_zero_eq {M : ℕ} (G : StarGraphData M) (i : Fin M) {x : ℝ}
    (hx : x ∈ Icc 0 (G.L i)) :
    (edgePhiCoeff G i 0 x : ℂ) = edgePhi G i 0 x - 1 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · simpa only [edgePhiCoeff_apply, edgePhi_apply] using
      SturmLiouville.nsbfPhiCoeff_zero_eq (G.hL i) (G.hq i) ⟨hx0, hx.2⟩

/-- Starting coefficient identity $s_{i,0}(x) = 3\bigl(S_i(0, x) / x - 1\bigr)$ for
$x \in (0, L_i]$. -/
theorem edgeSinCoeff_zero_eq {M : ℕ} (G : StarGraphData M) (i : Fin M) {x : ℝ}
    (hx : x ∈ Ioc 0 (G.L i)) :
    (edgeSinCoeff G i 0 x : ℂ) = 3 * (edgeSin G i 0 x / (x : ℂ) - 1) := by
  simpa only [edgeSinCoeff_apply, edgeSin_apply] using
    SturmLiouville.nsbfSinCoeff_zero_eq (G.hL i) (G.hq i) hx

/-- Starting derivative coefficient identity
$\gamma_{i,0}(x) = \varphi'_i(0, x) - \frac{1}{2}\int_0^x q_i(t)\,dt$ for
$x \in [0, L_i]$. -/
theorem edgePhiDerivCoeff_zero_eq {M : ℕ} (G : StarGraphData M) (i : Fin M) {x : ℝ}
    (hx : x ∈ Icc 0 (G.L i)) :
    (edgePhiDerivCoeff G i 0 x : ℂ) =
      edgePhiDeriv G i 0 x - (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · simpa only [edgePhiDerivCoeff_apply, edgePhiDeriv_apply] using
      SturmLiouville.nsbfPhiDerivCoeff_zero_eq (G.hL i) (G.hq i) ⟨hx0, hx.2⟩

/-- Starting derivative coefficient identity
$\sigma_{i,0}(x) = 3\,\frac{S'_i(0, x) - 1}{x} - \frac{3}{2}\int_0^x q_i(t)\,dt$ for
$x \in (0, L_i]$. -/
theorem edgeSinDerivCoeff_zero_eq {M : ℕ} (G : StarGraphData M) (i : Fin M) {x : ℝ}
    (hx : x ∈ Ioc 0 (G.L i)) :
    (edgeSinDerivCoeff G i 0 x : ℂ) = 3 * ((edgeSinDeriv G i 0 x - 1) / (x : ℂ)) -
      (((3 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) := by
  simpa only [edgeSinDerivCoeff_apply, edgeSinDeriv_apply] using
    SturmLiouville.nsbfSinDerivCoeff_zero_eq (G.hL i) (G.hq i) hx

/-- First derivative $g'_{i,0}(x) = \int_0^x q_i(t)\,\mathrm{Re}\,\varphi_i(0, t)\,dt$ on
$(0, L_i)$ for continuous edge potential $q_i$. -/
theorem hasDerivAt_edgePhiCoeff_zero {M : ℕ} (G : StarGraphData M) (i : Fin M)
    (hq_cont : ContinuousOn (G.q i) (Icc 0 (G.L i))) {x : ℝ} (hx : x ∈ Ioo 0 (G.L i)) :
    HasDerivAt (fun t ↦ edgePhiCoeff G i 0 t)
      (∫ t in (0 : ℝ)..x, G.q i t * (edgePhi G i 0 t).re) x := by
  simpa only [edgePhiCoeff_def, edgePhi_apply] using
    SturmLiouville.hasDerivAt_nsbfPhiCoeff_zero (G.hL i) hq_cont hx

/-- Starting derivative coefficient identity in derivative form
$\gamma_{i,0}(x) = g'_{i,0}(x) - \frac{1}{2}\int_0^x q_i(t)\,dt$ on $(0, L_i)$ for continuous
edge potential $q_i$. -/
theorem edgePhiDerivCoeff_zero_eq_deriv {M : ℕ} (G : StarGraphData M) (i : Fin M)
    (hq_cont : ContinuousOn (G.q i) (Icc 0 (G.L i))) {x : ℝ} (hx : x ∈ Ioo 0 (G.L i)) :
    edgePhiDerivCoeff G i 0 x =
      deriv (fun t ↦ edgePhiCoeff G i 0 t) x - (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u := by
  have h0L : (0 : ℝ) ∈ Icc 0 (G.L i) := ⟨le_rfl, (G.hL i).le⟩
  have hxIcc : x ∈ Icc 0 (G.L i) := ⟨hx.1.le, hx.2.le⟩
  have hp_cont : ContinuousOn (SturmLiouville.phiSol (G.q i) 0) (Icc 0 (G.L i)) :=
    SturmLiouville.continuousOn_cauchySol (G.hL i) (G.hq i) 0 1 0
  have hint : IntervalIntegrable
      (fun t ↦ ((G.q i t : ℂ) - 0 ^ 2) * SturmLiouville.cauchySol (G.q i) 0 1 0 t)
      volume 0 x :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (hq_cont.mono (uIcc_subset_Icc h0L hxIcc))).sub continuousOn_const).mul
      (hp_cont.mono (uIcc_subset_Icc h0L hxIcc)) |>.intervalIntegrable
  have hcomm := (Complex.reCLM : ℂ →L[ℝ] ℝ).intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomm
  have hderiv_re : (edgePhiDeriv G i 0 x).re =
      ∫ t in (0 : ℝ)..x, G.q i t * (edgePhi G i 0 t).re := by
    rw [edgePhiDeriv_apply, SturmLiouville.phiDeriv_def, SturmLiouville.cauchySolDeriv_def,
      zero_add, ← hcomm]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [SturmLiouville.phiSol_def]
  have hre := congrArg Complex.re (edgePhiDerivCoeff_zero_eq G i hxIcc)
  simp only [Complex.ofReal_re, Complex.sub_re] at hre
  rw [hre, hderiv_re, (hasDerivAt_edgePhiCoeff_zero G i hq_cont hx).deriv]

/-- First derivative $\bigl(x s_{i,0}(x)\bigr)' = 3\int_0^x q_i(t)\,\mathrm{Re}\,S_i(0, t)\,dt$
on $(0, L_i)$ for continuous edge potential $q_i$. -/
theorem hasDerivAt_mul_edgeSinCoeff_zero {M : ℕ} (G : StarGraphData M) (i : Fin M)
    (hq_cont : ContinuousOn (G.q i) (Icc 0 (G.L i))) {x : ℝ} (hx : x ∈ Ioo 0 (G.L i)) :
    HasDerivAt (fun t ↦ t * edgeSinCoeff G i 0 t)
      (3 * ∫ t in (0 : ℝ)..x, G.q i t * (edgeSin G i 0 t).re) x := by
  simpa only [edgeSinCoeff_def, edgeSin_apply] using
    SturmLiouville.hasDerivAt_mul_nsbfSinCoeff_zero (G.hL i) hq_cont hx

/-- Starting derivative coefficient identity in derivative form
$\sigma_{i,0}(x) = \frac{s_{i,0}(x)}{x} + s'_{i,0}(x) - \frac{3}{2}\int_0^x q_i(t)\,dt$ on
$(0, L_i)$ for continuous edge potential $q_i$. -/
theorem edgeSinDerivCoeff_zero_eq_deriv {M : ℕ} (G : StarGraphData M) (i : Fin M)
    (hq_cont : ContinuousOn (G.q i) (Icc 0 (G.L i))) {x : ℝ} (hx : x ∈ Ioo 0 (G.L i)) :
    edgeSinDerivCoeff G i 0 x =
      edgeSinCoeff G i 0 x / x + deriv (fun t ↦ edgeSinCoeff G i 0 t) x -
        (3 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u := by
  simpa only [edgeSinDerivCoeff_def, edgeSinCoeff_def] using
    SturmLiouville.nsbfSinDerivCoeff_zero_eq_deriv (G.hL i) hq_cont hx

/-! ### Remainder estimates, uniform convergence, and Theorem 4.1 -/

private lemma tendstoUniformlyOn_const_complex (c : ℂ) (s : Set ℂ) :
    TendstoUniformlyOn (fun (_ : ℕ) (_ : ℂ) ↦ c) (fun _ ↦ c) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact Filter.Eventually.of_forall fun _ _ _ ↦ by simpa using hε

/-- Horizontal-strip remainder bound for $\varphi_{i,N}(\rho, x)$ on $x \in [0, L_i]$. -/
theorem norm_edgePhi_sub_edgePhiPartial_le {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    ‖edgePhi G i ρ x - edgePhiPartial G i N ρ x‖ ≤
      x * legendreEvenTail N
        (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) x (x * u)) *
        Real.sqrt 2 * Real.cosh (ρ * x).im := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · simpa only [edgePhi_apply, edgePhiPartial_apply] using
      SturmLiouville.norm_phiSol_sub_nsbfPhiPartial_le (G.hL i) (G.hq i) N ρ ⟨hx0, hx.2⟩

/-- Scaled horizontal-strip remainder bound for $\rho S_{i,N}(\rho, x)$ on
$x \in [0, L_i]$. -/
theorem norm_mul_edgeSin_sub_edgeSinPartial_le {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    ‖ρ * (edgeSin G i ρ x - edgeSinPartial G i N ρ x)‖ ≤
      x * legendreOddTail N
        (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) x (x * u)) *
        Real.sqrt 2 * Real.cosh (ρ * x).im := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · simpa only [edgeSin_apply, edgeSinPartial_apply] using
      SturmLiouville.norm_mul_sinSol_sub_nsbfSinPartial_le (G.hL i) (G.hq i) N ρ ⟨hx0, hx.2⟩

/-- Horizontal-strip remainder bound for $S_{i,N}(\rho, x)$ on $x \in [0, L_i]$. -/
theorem norm_edgeSin_sub_edgeSinPartial_le {M : ℕ} (G : StarGraphData M) (i : Fin M) (N : ℕ)
    (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    ‖edgeSin G i ρ x - edgeSinPartial G i N ρ x‖ ≤
      x ^ 2 * legendreOddTail N
        (fun u ↦ SturmLiouville.povznerLevitanKernel (G.q i) x (x * u)) *
        Real.sqrt 2 * Real.cosh (ρ * x).im := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · simpa only [edgeSin_apply, edgeSinPartial_apply] using
      SturmLiouville.norm_sinSol_sub_nsbfSinPartial_le (G.hL i) (G.hq i) N ρ ⟨hx0, hx.2⟩

/-- Horizontal-strip remainder bound for $\varphi'_{i,N}(\rho, x)$ on $x \in [0, L_i]$. -/
theorem norm_edgePhiDeriv_sub_edgePhiDerivPartial_le {M : ℕ} (G : StarGraphData M) (i : Fin M)
    (N : ℕ) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    ‖edgePhiDeriv G i ρ x - edgePhiDerivPartial G i N ρ x‖ ≤
      x * legendreEvenTail N
        (fun u ↦ SturmLiouville.povznerLevitanDerivKernel (G.q i) x (x * u)) *
        Real.sqrt 2 * Real.cosh (ρ * x).im := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · simpa only [edgePhiDeriv_apply, edgePhiDerivPartial_apply] using
      SturmLiouville.norm_phiDeriv_sub_nsbfPhiDerivPartial_le (G.hL i) (G.hq i) N ρ ⟨hx0, hx.2⟩

/-- Scaled horizontal-strip remainder bound for $\rho S'_{i,N}(\rho, x)$ on
$x \in [0, L_i]$. -/
theorem norm_mul_edgeSinDeriv_sub_edgeSinDerivPartial_le {M : ℕ} (G : StarGraphData M)
    (i : Fin M) (N : ℕ) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    ‖ρ * (edgeSinDeriv G i ρ x - edgeSinDerivPartial G i N ρ x)‖ ≤
      x * legendreOddTail N
        (fun u ↦ SturmLiouville.povznerLevitanDerivKernel (G.q i) x (x * u)) *
        Real.sqrt 2 * Real.cosh (ρ * x).im := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · simpa only [edgeSinDeriv_apply, edgeSinDerivPartial_apply] using
      SturmLiouville.norm_mul_sinDeriv_sub_nsbfSinDerivPartial_le
        (G.hL i) (G.hq i) N ρ ⟨hx0, hx.2⟩

/-- Horizontal-strip remainder bound for $S'_{i,N}(\rho, x)$ on $x \in [0, L_i]$. -/
theorem norm_edgeSinDeriv_sub_edgeSinDerivPartial_le {M : ℕ} (G : StarGraphData M) (i : Fin M)
    (N : ℕ) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    ‖edgeSinDeriv G i ρ x - edgeSinDerivPartial G i N ρ x‖ ≤
      x ^ 2 * legendreOddTail N
        (fun u ↦ SturmLiouville.povznerLevitanDerivKernel (G.q i) x (x * u)) *
        Real.sqrt 2 * Real.cosh (ρ * x).im := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · simpa only [edgeSinDeriv_apply, edgeSinDerivPartial_apply] using
      SturmLiouville.norm_sinDeriv_sub_nsbfSinDerivPartial_le (G.hL i) (G.hq i) N ρ ⟨hx0, hx.2⟩

/-- Uniform convergence on horizontal strips $|\mathrm{Im}\,\rho| \le B$ of
$\varphi_{i,N}(\rho, x) \to \varphi_i(\rho, x)$ for $x \in [0, L_i]$. -/
theorem tendstoUniformlyOn_strip_edgePhiPartial {M : ℕ} (G : StarGraphData M) (i : Fin M)
    {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) (B : ℝ) :
    TendstoUniformlyOn (fun N ρ ↦ edgePhiPartial G i N ρ x) (fun ρ ↦ edgePhi G i ρ x)
      atTop {ρ : ℂ | |ρ.im| ≤ B} := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simpa [edgePhiPartial_zero_right, edgePhi_zero] using
      tendstoUniformlyOn_const_complex 1 {ρ : ℂ | |ρ.im| ≤ B}
  · simpa only [edgePhiPartial_apply, edgePhi_apply] using
      SturmLiouville.tendstoUniformlyOn_strip_nsbfPhiPartial (G.hL i) (G.hq i) ⟨hx0, hx.2⟩ B

/-- Uniform convergence on compact subsets of $\mathbb{C}$ of
$\varphi_{i,N}(\rho, x) \to \varphi_i(\rho, x)$ for $x \in [0, L_i]$. -/
theorem tendstoUniformlyOn_isCompact_edgePhiPartial {M : ℕ} (G : StarGraphData M) (i : Fin M)
    {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N ρ ↦ edgePhiPartial G i N ρ x) (fun ρ ↦ edgePhi G i ρ x)
      atTop K := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simpa [edgePhiPartial_zero_right, edgePhi_zero] using tendstoUniformlyOn_const_complex 1 K
  · simpa only [edgePhiPartial_apply, edgePhi_apply] using
      SturmLiouville.tendstoUniformlyOn_isCompact_nsbfPhiPartial (G.hL i) (G.hq i)
        ⟨hx0, hx.2⟩ hK

/-- Uniform convergence on horizontal strips $|\mathrm{Im}\,\rho| \le B$ of
$S_{i,N}(\rho, x) \to S_i(\rho, x)$ for $x \in [0, L_i]$. -/
theorem tendstoUniformlyOn_strip_edgeSinPartial {M : ℕ} (G : StarGraphData M) (i : Fin M)
    {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) (B : ℝ) :
    TendstoUniformlyOn (fun N ρ ↦ edgeSinPartial G i N ρ x) (fun ρ ↦ edgeSin G i ρ x)
      atTop {ρ : ℂ | |ρ.im| ≤ B} := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simpa [edgeSinPartial_zero_right, edgeSin_zero] using
      tendstoUniformlyOn_const_complex 0 {ρ : ℂ | |ρ.im| ≤ B}
  · simpa only [edgeSinPartial_apply, edgeSin_apply] using
      SturmLiouville.tendstoUniformlyOn_strip_nsbfSinPartial (G.hL i) (G.hq i) ⟨hx0, hx.2⟩ B

/-- Uniform convergence on compact subsets of $\mathbb{C}$ of
$S_{i,N}(\rho, x) \to S_i(\rho, x)$ for $x \in [0, L_i]$. -/
theorem tendstoUniformlyOn_isCompact_edgeSinPartial {M : ℕ} (G : StarGraphData M) (i : Fin M)
    {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N ρ ↦ edgeSinPartial G i N ρ x) (fun ρ ↦ edgeSin G i ρ x)
      atTop K := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simpa [edgeSinPartial_zero_right, edgeSin_zero] using tendstoUniformlyOn_const_complex 0 K
  · simpa only [edgeSinPartial_apply, edgeSin_apply] using
      SturmLiouville.tendstoUniformlyOn_isCompact_nsbfSinPartial (G.hL i) (G.hq i)
        ⟨hx0, hx.2⟩ hK

/-- Uniform convergence on horizontal strips $|\mathrm{Im}\,\rho| \le B$ of
$\varphi'_{i,N}(\rho, x) \to \varphi'_i(\rho, x)$ for $x \in [0, L_i]$. -/
theorem tendstoUniformlyOn_strip_edgePhiDerivPartial {M : ℕ} (G : StarGraphData M) (i : Fin M)
    {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) (B : ℝ) :
    TendstoUniformlyOn (fun N ρ ↦ edgePhiDerivPartial G i N ρ x)
      (fun ρ ↦ edgePhiDeriv G i ρ x) atTop {ρ : ℂ | |ρ.im| ≤ B} := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simpa [edgePhiDerivPartial_zero_right, edgePhiDeriv_zero] using
      tendstoUniformlyOn_const_complex 0 {ρ : ℂ | |ρ.im| ≤ B}
  · simpa only [edgePhiDerivPartial_apply, edgePhiDeriv_apply] using
      SturmLiouville.tendstoUniformlyOn_strip_nsbfPhiDerivPartial (G.hL i) (G.hq i)
        ⟨hx0, hx.2⟩ B

/-- Uniform convergence on compact subsets of $\mathbb{C}$ of
$\varphi'_{i,N}(\rho, x) \to \varphi'_i(\rho, x)$ for $x \in [0, L_i]$. -/
theorem tendstoUniformlyOn_isCompact_edgePhiDerivPartial {M : ℕ} (G : StarGraphData M)
    (i : Fin M) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N ρ ↦ edgePhiDerivPartial G i N ρ x)
      (fun ρ ↦ edgePhiDeriv G i ρ x) atTop K := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simpa [edgePhiDerivPartial_zero_right, edgePhiDeriv_zero] using
      tendstoUniformlyOn_const_complex 0 K
  · simpa only [edgePhiDerivPartial_apply, edgePhiDeriv_apply] using
      SturmLiouville.tendstoUniformlyOn_isCompact_nsbfPhiDerivPartial (G.hL i) (G.hq i)
        ⟨hx0, hx.2⟩ hK

/-- Uniform convergence on horizontal strips $|\mathrm{Im}\,\rho| \le B$ of
$S'_{i,N}(\rho, x) \to S'_i(\rho, x)$ for $x \in [0, L_i]$. -/
theorem tendstoUniformlyOn_strip_edgeSinDerivPartial {M : ℕ} (G : StarGraphData M) (i : Fin M)
    {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) (B : ℝ) :
    TendstoUniformlyOn (fun N ρ ↦ edgeSinDerivPartial G i N ρ x)
      (fun ρ ↦ edgeSinDeriv G i ρ x) atTop {ρ : ℂ | |ρ.im| ≤ B} := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simpa [edgeSinDerivPartial_zero_right, edgeSinDeriv_zero] using
      tendstoUniformlyOn_const_complex 1 {ρ : ℂ | |ρ.im| ≤ B}
  · simpa only [edgeSinDerivPartial_apply, edgeSinDeriv_apply] using
      SturmLiouville.tendstoUniformlyOn_strip_nsbfSinDerivPartial (G.hL i) (G.hq i)
        ⟨hx0, hx.2⟩ B

/-- Uniform convergence on compact subsets of $\mathbb{C}$ of
$S'_{i,N}(\rho, x) \to S'_i(\rho, x)$ for $x \in [0, L_i]$. -/
theorem tendstoUniformlyOn_isCompact_edgeSinDerivPartial {M : ℕ} (G : StarGraphData M)
    (i : Fin M) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) {K : Set ℂ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N ρ ↦ edgeSinDerivPartial G i N ρ x)
      (fun ρ ↦ edgeSinDeriv G i ρ x) atTop K := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simpa [edgeSinDerivPartial_zero_right, edgeSinDeriv_zero] using
      tendstoUniformlyOn_const_complex 1 K
  · simpa only [edgeSinDerivPartial_apply, edgeSinDeriv_apply] using
      SturmLiouville.tendstoUniformlyOn_isCompact_nsbfSinDerivPartial (G.hL i) (G.hq i)
        ⟨hx0, hx.2⟩ hK

private lemma exists_real_strict_bound_of_strip_and_bound {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hstrip : TendstoUniformlyOn F f atTop {ρ : ℂ | |ρ.im| ≤ 0})
    (hbd : ∃ C : ℕ → ℝ, ∀ (N : ℕ) (ρ : ℝ), ‖f (ρ : ℂ) - F N (ρ : ℂ)‖ ≤ C N) :
    ∃ ε : ℕ → ℝ, (∀ N : ℕ, 0 < ε N) ∧ Tendsto ε atTop (nhds 0) ∧
      ∀ (N : ℕ) (ρ : ℝ), ‖f (ρ : ℂ) - F N (ρ : ℂ)‖ < ε N := by
  obtain ⟨C, hC⟩ := hbd
  let b : ℕ → ℝ := fun N ↦ sSup (Set.range fun ρ : ℝ ↦ ‖f (ρ : ℂ) - F N (ρ : ℂ)‖)
  have hne : ∀ N, (Set.range fun ρ : ℝ ↦ ‖f (ρ : ℂ) - F N (ρ : ℂ)‖).Nonempty := fun N ↦
    ⟨_, 0, rfl⟩
  have hbdd : ∀ N, BddAbove (Set.range fun ρ : ℝ ↦ ‖f (ρ : ℂ) - F N (ρ : ℂ)‖) := fun N ↦
    ⟨C N, by rintro r ⟨ρ, rfl⟩; exact hC N ρ⟩
  have hle : ∀ (N : ℕ) (ρ : ℝ), ‖f (ρ : ℂ) - F N (ρ : ℂ)‖ ≤ b N := fun N ρ ↦
    le_csSup (hbdd N) ⟨ρ, rfl⟩
  have hnn : ∀ N, 0 ≤ b N := fun N ↦ (norm_nonneg _).trans (hle N 0)
  have htend : Tendsto b atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hstrip (δ / 2) (half_pos hδ))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hsup : b N ≤ δ / 2 := by
      refine csSup_le (hne N) ?_
      rintro r ⟨ρ, rfl⟩
      have hmem : (ρ : ℂ) ∈ {z : ℂ | |z.im| ≤ 0} := by simp
      have hdist := hN₀ N hN (ρ : ℂ) hmem
      rw [Complex.dist_eq] at hdist
      exact hdist.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn N)]
    exact hsup.trans_lt (half_lt_self hδ)
  refine ⟨fun N ↦ b N + 1 / ((N : ℝ) + 1), fun N ↦ ?_, ?_, fun N ρ ↦ ?_⟩
  · have h1 : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    linarith [hnn N]
  · simpa only [add_zero] using htend.add tendsto_one_div_add_atTop_nhds_zero_nat
  · have h1 : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    exact (hle N ρ).trans_lt (lt_add_of_pos_right _ h1)

/-- Strict positive $\mathrm{Re}\,\rho$-independent real-axis remainder bound for
$\varphi_{i,N}(\rho, x)$ on $x \in [0, L_i]$. -/
theorem exists_edgePhi_real_remainder_strict_bound {M : ℕ} (G : StarGraphData M) (i : Fin M)
    {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    ∃ ε : ℕ → ℝ, (∀ N : ℕ, 0 < ε N) ∧ Tendsto ε atTop (nhds 0) ∧
      ∀ (N : ℕ) (ρ : ℝ), ‖edgePhi G i (ρ : ℂ) x - edgePhiPartial G i N (ρ : ℂ) x‖ < ε N := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · refine ⟨fun N ↦ 1 / ((N : ℝ) + 1), fun N ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, fun N ρ ↦ ?_⟩
    simp only [edgePhi_zero, edgePhiPartial_zero_right, sub_self, norm_zero]
    positivity
  · simpa only [edgePhi_apply, edgePhiPartial_apply] using
      SturmLiouville.exists_nsbfPhi_real_remainder_strict_bound (G.hL i) (G.hq i) ⟨hx0, hx.2⟩

/-- Strict positive $\mathrm{Re}\,\rho$-independent real-axis remainder bound for
$S_{i,N}(\rho, x)$ on $x \in [0, L_i]$:
$\|S_i(\rho, x) - S_{i,N}(\rho, x)\| < \varepsilon_{i,N}(x)$ for all $\rho \in \mathbb{R}$
with $\varepsilon_{i,N}(x) > 0$ and $\varepsilon_{i,N}(x) \to 0$ as $N \to \infty$. -/
theorem exists_edgeSin_real_remainder_strict_bound {M : ℕ} (G : StarGraphData M) (i : Fin M)
    {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    ∃ ε : ℕ → ℝ, (∀ N : ℕ, 0 < ε N) ∧ Tendsto ε atTop (nhds 0) ∧
      ∀ (N : ℕ) (ρ : ℝ), ‖edgeSin G i (ρ : ℂ) x - edgeSinPartial G i N (ρ : ℂ) x‖ < ε N := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · refine ⟨fun N ↦ 1 / ((N : ℝ) + 1), fun N ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, fun N ρ ↦ ?_⟩
    simp only [edgeSin_zero, edgeSinPartial_zero_right, sub_self, norm_zero]
    positivity
  · simpa only [edgeSin_apply, edgeSinPartial_apply] using
      SturmLiouville.exists_nsbfSin_real_remainder_strict_bound (G.hL i) (G.hq i) ⟨hx0, hx.2⟩

/-- Strict positive $\mathrm{Re}\,\rho$-independent real-axis remainder bound for
$\varphi'_{i,N}(\rho, x)$ on $x \in [0, L_i]$. -/
theorem exists_edgePhiDeriv_real_remainder_strict_bound {M : ℕ} (G : StarGraphData M)
    (i : Fin M) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    ∃ ε : ℕ → ℝ, (∀ N : ℕ, 0 < ε N) ∧ Tendsto ε atTop (nhds 0) ∧
      ∀ (N : ℕ) (ρ : ℝ),
        ‖edgePhiDeriv G i (ρ : ℂ) x - edgePhiDerivPartial G i N (ρ : ℂ) x‖ < ε N := by
  refine exists_real_strict_bound_of_strip_and_bound
    (tendstoUniformlyOn_strip_edgePhiDerivPartial G i hx 0)
    ⟨fun N ↦ x * legendreEvenTail N
        (fun u ↦ SturmLiouville.povznerLevitanDerivKernel (G.q i) x (x * u)) * Real.sqrt 2,
      fun N ρ ↦ ?_⟩
  have h := norm_edgePhiDeriv_sub_edgePhiDerivPartial_le G i N (ρ : ℂ) hx
  have him : ((ρ : ℂ) * (x : ℂ)).im = 0 := by simp
  rw [him, Real.cosh_zero, mul_one] at h
  exact h

/-- Strict positive $\mathrm{Re}\,\rho$-independent real-axis remainder bound for
$S'_{i,N}(\rho, x)$ on $x \in [0, L_i]$. -/
theorem exists_edgeSinDeriv_real_remainder_strict_bound {M : ℕ} (G : StarGraphData M)
    (i : Fin M) {x : ℝ} (hx : x ∈ Icc 0 (G.L i)) :
    ∃ ε : ℕ → ℝ, (∀ N : ℕ, 0 < ε N) ∧ Tendsto ε atTop (nhds 0) ∧
      ∀ (N : ℕ) (ρ : ℝ),
        ‖edgeSinDeriv G i (ρ : ℂ) x - edgeSinDerivPartial G i N (ρ : ℂ) x‖ < ε N := by
  refine exists_real_strict_bound_of_strip_and_bound
    (tendstoUniformlyOn_strip_edgeSinDerivPartial G i hx 0)
    ⟨fun N ↦ x ^ 2 * legendreOddTail N
        (fun u ↦ SturmLiouville.povznerLevitanDerivKernel (G.q i) x (x * u)) * Real.sqrt 2,
      fun N ρ ↦ ?_⟩
  have h := norm_edgeSinDeriv_sub_edgeSinDerivPartial_le G i N (ρ : ℂ) hx
  have him : ((ρ : ℂ) * (x : ℂ)).im = 0 := by simp
  rw [him, Real.cosh_zero, mul_one] at h
  exact h

/-! ### Theorem 4.1 (NSBF representations on edge $e_i$) -/

/-- Theorem 4.1 (NSBF representations on edge $e_i$): exact series representations
$\varphi_i$, $S_i$, $\varphi'_i$, $S'_i$, starting-coefficient formulas, uniform convergence on
compact sets and horizontal strips, and $\mathrm{Re}\,\rho$-independent real-axis remainder
bounds for every $x \in [0, L_i]$. -/
theorem theorem_4_1_nsbf {M : ℕ} (G : StarGraphData M) (i : Fin M) {x : ℝ}
    (hx : x ∈ Icc 0 (G.L i)) :
    (∀ ρ : ℂ,
      HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (edgePhiCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n) (ρ * x))
        (edgePhi G i ρ x - cos (ρ * x)) ∧
      HasSum (fun n : ℕ ↦ (x : ℂ) * ((-1 : ℂ) ^ n * (edgeSinCoeff G i n x : ℂ) *
        dividedSphericalBesselJ (2 * n) (ρ * x)))
        (edgeSin G i ρ x - (x : ℂ) * sphericalBesselJ 0 (ρ * x)) ∧
      HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (edgePhiDerivCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n) (ρ * x))
        (edgePhiDeriv G i ρ x - (-ρ * sin (ρ * x) +
          (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) * cos (ρ * x))) ∧
      HasSum (fun n : ℕ ↦ (x : ℂ) * ((-1 : ℂ) ^ n * (edgeSinDerivCoeff G i n x : ℂ) *
        dividedSphericalBesselJ (2 * n) (ρ * x)))
        (edgeSinDeriv G i ρ x - (cos (ρ * x) +
          (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) *
            ((x : ℂ) * sphericalBesselJ 0 (ρ * x))))) ∧
    (∀ {ρ : ℂ}, ρ ≠ 0 →
      HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (edgeSinCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * x) / ρ)
        (edgeSin G i ρ x - sin (ρ * x) / ρ) ∧
      HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (edgeSinDerivCoeff G i n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * x) / ρ)
        (edgeSinDeriv G i ρ x - (cos (ρ * x) +
          (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) * (sin (ρ * x) / ρ)))) ∧
    ((edgePhiCoeff G i 0 x : ℂ) = edgePhi G i 0 x - 1 ∧
      (x ∈ Ioc 0 (G.L i) →
        (edgeSinCoeff G i 0 x : ℂ) = 3 * (edgeSin G i 0 x / (x : ℂ) - 1)) ∧
      (edgePhiDerivCoeff G i 0 x : ℂ) = edgePhiDeriv G i 0 x -
        (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ) ∧
      (x ∈ Ioc 0 (G.L i) →
        (edgeSinDerivCoeff G i 0 x : ℂ) = 3 * ((edgeSinDeriv G i 0 x - 1) / (x : ℂ)) -
          (((3 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u : ℝ) : ℂ)) ∧
      (ContinuousOn (G.q i) (Icc 0 (G.L i)) → x ∈ Ioo 0 (G.L i) →
        edgePhiDerivCoeff G i 0 x =
          deriv (fun t ↦ edgePhiCoeff G i 0 t) x - (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u ∧
        edgeSinDerivCoeff G i 0 x =
          edgeSinCoeff G i 0 x / x + deriv (fun t ↦ edgeSinCoeff G i 0 t) x -
            (3 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, G.q i u)) ∧
    (∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun N ρ ↦ edgePhiPartial G i N ρ x)
        (fun ρ ↦ edgePhi G i ρ x) atTop K ∧
      TendstoUniformlyOn (fun N ρ ↦ edgeSinPartial G i N ρ x)
        (fun ρ ↦ edgeSin G i ρ x) atTop K ∧
      TendstoUniformlyOn (fun N ρ ↦ edgePhiDerivPartial G i N ρ x)
        (fun ρ ↦ edgePhiDeriv G i ρ x) atTop K ∧
      TendstoUniformlyOn (fun N ρ ↦ edgeSinDerivPartial G i N ρ x)
        (fun ρ ↦ edgeSinDeriv G i ρ x) atTop K) ∧
    (∀ B : ℝ,
      TendstoUniformlyOn (fun N ρ ↦ edgePhiPartial G i N ρ x)
        (fun ρ ↦ edgePhi G i ρ x) atTop {ρ : ℂ | |ρ.im| ≤ B} ∧
      TendstoUniformlyOn (fun N ρ ↦ edgeSinPartial G i N ρ x)
        (fun ρ ↦ edgeSin G i ρ x) atTop {ρ : ℂ | |ρ.im| ≤ B} ∧
      TendstoUniformlyOn (fun N ρ ↦ edgePhiDerivPartial G i N ρ x)
        (fun ρ ↦ edgePhiDeriv G i ρ x) atTop {ρ : ℂ | |ρ.im| ≤ B} ∧
      TendstoUniformlyOn (fun N ρ ↦ edgeSinDerivPartial G i N ρ x)
        (fun ρ ↦ edgeSinDeriv G i ρ x) atTop {ρ : ℂ | |ρ.im| ≤ B}) ∧
    ((∃ ε : ℕ → ℝ, (∀ N : ℕ, 0 < ε N) ∧ Tendsto ε atTop (nhds 0) ∧
        ∀ (N : ℕ) (ρ : ℝ), ‖edgePhi G i (ρ : ℂ) x - edgePhiPartial G i N (ρ : ℂ) x‖ < ε N) ∧
      (∃ ε : ℕ → ℝ, (∀ N : ℕ, 0 < ε N) ∧ Tendsto ε atTop (nhds 0) ∧
        ∀ (N : ℕ) (ρ : ℝ), ‖edgeSin G i (ρ : ℂ) x - edgeSinPartial G i N (ρ : ℂ) x‖ < ε N) ∧
      (∃ ε : ℕ → ℝ, (∀ N : ℕ, 0 < ε N) ∧ Tendsto ε atTop (nhds 0) ∧
        ∀ (N : ℕ) (ρ : ℝ),
          ‖edgePhiDeriv G i (ρ : ℂ) x - edgePhiDerivPartial G i N (ρ : ℂ) x‖ < ε N) ∧
      (∃ ε : ℕ → ℝ, (∀ N : ℕ, 0 < ε N) ∧ Tendsto ε atTop (nhds 0) ∧
        ∀ (N : ℕ) (ρ : ℝ),
          ‖edgeSinDeriv G i (ρ : ℂ) x - edgeSinDerivPartial G i N (ρ : ℂ) x‖ < ε N)) := by
  refine ⟨fun ρ ↦ ⟨hasSum_edgePhi_nsbf G i ρ hx, hasSum_edgeSin_nsbf G i ρ hx,
      hasSum_edgePhiDeriv_nsbf G i ρ hx, hasSum_edgeSinDeriv_nsbf G i ρ hx⟩,
    fun hρ ↦ ⟨hasSum_edgeSin_nsbf_of_ne_zero G i hρ hx,
      hasSum_edgeSinDeriv_nsbf_of_ne_zero G i hρ hx⟩,
    ⟨edgePhiCoeff_zero_eq G i hx, fun hx' ↦ edgeSinCoeff_zero_eq G i hx',
      edgePhiDerivCoeff_zero_eq G i hx, fun hx' ↦ edgeSinDerivCoeff_zero_eq G i hx',
      fun hq_cont hx' ↦ ⟨edgePhiDerivCoeff_zero_eq_deriv G i hq_cont hx',
        edgeSinDerivCoeff_zero_eq_deriv G i hq_cont hx'⟩⟩,
    fun K hK ↦ ⟨tendstoUniformlyOn_isCompact_edgePhiPartial G i hx hK,
      tendstoUniformlyOn_isCompact_edgeSinPartial G i hx hK,
      tendstoUniformlyOn_isCompact_edgePhiDerivPartial G i hx hK,
      tendstoUniformlyOn_isCompact_edgeSinDerivPartial G i hx hK⟩,
    fun B ↦ ⟨tendstoUniformlyOn_strip_edgePhiPartial G i hx B,
      tendstoUniformlyOn_strip_edgeSinPartial G i hx B,
      tendstoUniformlyOn_strip_edgePhiDerivPartial G i hx B,
      tendstoUniformlyOn_strip_edgeSinDerivPartial G i hx B⟩,
    ⟨exists_edgePhi_real_remainder_strict_bound G i hx,
      exists_edgeSin_real_remainder_strict_bound G i hx,
      exists_edgePhiDeriv_real_remainder_strict_bound G i hx,
      exists_edgeSinDeriv_real_remainder_strict_bound G i hx⟩⟩

/-! ### Potential recovery from the first NSBF coefficients -/

/-- Second derivative $g''_{i,0}(x) = q_i(x)\bigl(g_{i,0}(x) + 1\bigr)$ on $(0, L_i)$ for
continuous edge potential $q_i$. -/
theorem hasDerivAt_edgePhiCoeff_zero_deriv {M : ℕ} (G : StarGraphData M) (i : Fin M)
    (hq_cont : ContinuousOn (G.q i) (Icc 0 (G.L i))) {x : ℝ} (hx : x ∈ Ioo 0 (G.L i)) :
    HasDerivAt (deriv (fun t ↦ edgePhiCoeff G i 0 t))
      (G.q i x * (edgePhiCoeff G i 0 x + 1)) x := by
  simpa only [edgePhiCoeff_def] using
    SturmLiouville.hasDerivAt_nsbfPhiCoeff_zero_deriv (G.hL i) hq_cont hx

/-- Potential recovery formula $q_i(x) = g''_{i,0}(x) / \bigl(g_{i,0}(x) + 1\bigr)$ at every
$x \in (0, L_i)$ where $g_{i,0}(x) + 1 \ne 0$. -/
theorem eq_div_edgePhiCoeff_zero_add_one {M : ℕ} (G : StarGraphData M) (i : Fin M)
    (hq_cont : ContinuousOn (G.q i) (Icc 0 (G.L i))) {x : ℝ} (hx : x ∈ Ioo 0 (G.L i))
    (hne : edgePhiCoeff G i 0 x + 1 ≠ 0) :
    G.q i x = deriv (deriv (fun t ↦ edgePhiCoeff G i 0 t)) x / (edgePhiCoeff G i 0 x + 1) := by
  simpa only [edgePhiCoeff_def] using
    SturmLiouville.eq_div_nsbfPhiCoeff_zero_add_one (G.hL i) hq_cont hx hne

/-- Second derivative $\bigl(x s_{i,0}(x)\bigr)'' = q_i(x)\bigl(x s_{i,0}(x) + 3x\bigr)$ on
$(0, L_i)$ for continuous edge potential $q_i$. -/
theorem hasDerivAt_mul_edgeSinCoeff_zero_deriv {M : ℕ} (G : StarGraphData M) (i : Fin M)
    (hq_cont : ContinuousOn (G.q i) (Icc 0 (G.L i))) {x : ℝ} (hx : x ∈ Ioo 0 (G.L i)) :
    HasDerivAt (deriv (fun t ↦ t * edgeSinCoeff G i 0 t))
      (G.q i x * (x * edgeSinCoeff G i 0 x + 3 * x)) x := by
  simpa only [edgeSinCoeff_def] using
    SturmLiouville.hasDerivAt_mul_nsbfSinCoeff_zero_deriv (G.hL i) hq_cont hx

/-- Potential recovery formula
$q_i(x) = \bigl(x s_{i,0}(x)\bigr)'' / \bigl(x s_{i,0}(x) + 3x\bigr)$ at every $x \in (0, L_i)$
where $x s_{i,0}(x) + 3x \ne 0$. -/
theorem eq_div_mul_edgeSinCoeff_zero {M : ℕ} (G : StarGraphData M) (i : Fin M)
    (hq_cont : ContinuousOn (G.q i) (Icc 0 (G.L i))) {x : ℝ} (hx : x ∈ Ioo 0 (G.L i))
    (hne : x * edgeSinCoeff G i 0 x + 3 * x ≠ 0) :
    G.q i x = deriv (deriv (fun t ↦ t * edgeSinCoeff G i 0 t)) x /
      (x * edgeSinCoeff G i 0 x + 3 * x) := by
  simpa only [edgeSinCoeff_def] using
    SturmLiouville.eq_div_mul_nsbfSinCoeff_zero (G.hL i) hq_cont hx hne

end Papers.arxiv_2210_15536

end
