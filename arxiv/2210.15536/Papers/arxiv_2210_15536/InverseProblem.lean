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

public import PaperLib.Analysis.SturmLiouville.CharacteristicZeros
public import Papers.arxiv_2210_15536.DirectProblem
public import Papers.arxiv_2210_15536.InverseWeylReduction
public import Papers.arxiv_2210_15536.TwoSpectraInverse

/-!
# Spectral Reduction (Theorem 6.1) and Full Six-Step Inverse Pipeline

Formalization of Subsections 6.2 (*Reduction to the two-spectra inverse problem on the edge*,
Theorem 6.1) and 6.3 (*Solution of the inverse problem*, unified six-step reconstruction diagram)
of Avdonin, Khmelnytskaya, and Kravchenko, *Recovery of a potential on a quantum star graph from
Weyl's matrix* (`arXiv:2210.15536v1`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2210_15536.edgeSin_end_eq_zero_iff_isDirichletDirichletEigenvalue`,
  `Papers.arxiv_2210_15536.edgeTerm_zero_eq_zero_iff_isDirichletDirichletEigenvalue`,
  `Papers.arxiv_2210_15536.edgePhi_end_eq_zero_iff_isNeumannDirichletEigenvalue`:
  identification of roots of $S_i(\rho, L_i)$, $T_i(\rho, 0)$, and $\varphi_i(\rho, L_i)$ with
  the Dirichlet–Dirichlet and Neumann–Dirichlet spectra on each edge $e_i$.
* `Papers.arxiv_2210_15536.theorem_6_1_edge_zeros_close`,
  `Papers.arxiv_2210_15536.theorem_6_1_zeros_close`: Theorem 6.1 establishing uniform
  $\varepsilon$-closeness of all zeros of $S_{i,N}(\cdot, L_i)$ and $\varphi_{i,N}(\cdot, L_i)$
  to those of $S_i(\cdot, L_i)$ and $\varphi_i(\cdot, L_i)$, conservation of multiplicities, simple
  asymptotic tail bijection, and absence of extraneous zeros, first per edge and then simultaneously
  across the entire star graph.
* `Papers.arxiv_2210_15536.inverse_problem_six_step_pipeline`,
  `Papers.arxiv_2210_15536.inverse_problem_six_step_from_weylMatrix`: end-to-end six-step
  inverse problem pipeline from non-real spectral samples $\mathbf{M}(\rho_k^2)$ to edge potentials
  $q_i(x)$.
* `Papers.arxiv_2210_15536.tendstoUniformlyOn_nonrealStrip_type1_normalized_residual_zero`,
  `Papers.arxiv_2210_15536.tendstoUniformlyOn_nonrealStrip_type2_normalized_residual_zero`,
  `Papers.arxiv_2210_15536.continuousOn_weylMatrix_of_compact_nonreal`,
  `Papers.arxiv_2210_15536.exists_bound_weylMatrix_of_compact_nonreal`,
  `Papers.arxiv_2210_15536.tendstoUniformlyOn_compact_nonreal_type1_residual_zero`,
  `Papers.arxiv_2210_15536.tendstoUniformlyOn_compact_nonreal_type2_residual_zero`:
  unconditional non-real strip and compact non-real uniform residual convergence for
  `weylMatrix`.

## Source correspondence

* `Weyl3.tex`:
  - Subsection 6.2, Theorem 6.1: `theorem_6_1_edge_zeros_close`, `theorem_6_1_zeros_close`,
    and the eigenvalue characterizations `edgeSin_end_eq_zero_iff_isDirichletDirichletEigenvalue`,
    `edgePhi_end_eq_zero_iff_isNeumannDirichletEigenvalue`.
  - Section 6, Subsection 6.3 six-step reconstruction diagram (Steps
    (1)–(6)): `inverse_problem_six_step_pipeline`, `inverse_problem_six_step_from_weylMatrix`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_15536

open Complex Filter MeasureTheory Metric Set
open scoped Real Topology Matrix

/-! ### Edge characteristic functions and two boundary-value spectra (§6.2) -/

/-- $\rho^2$ is a Dirichlet–Dirichlet eigenvalue of $-y'' + q_i y = \lambda y$ on $[0, L_i]$ if
and only if $S_i(\rho, L_i) = 0$. -/
theorem edgeSin_end_eq_zero_iff_isDirichletDirichletEigenvalue {M : ℕ} (G : StarGraphData M)
    (i : Fin M) (ρ : ℂ) :
    edgeSin G i ρ (G.L i) = 0 ↔
      SturmLiouville.IsDirichletDirichletEigenvalue (G.q i) (G.L i) (ρ ^ 2) := by
  rw [edgeSin_apply,
    SturmLiouville.isDirichletDirichletEigenvalue_iff_sinSol_eq_zero (G.hL i) (G.hq i) ρ]

/-- $\rho^2$ is a Dirichlet–Dirichlet eigenvalue on $[0, L_i]$ if and only if
$T_i(\rho, 0) = 0$. -/
theorem edgeTerm_zero_eq_zero_iff_isDirichletDirichletEigenvalue {M : ℕ} (G : StarGraphData M)
    (i : Fin M) (ρ : ℂ) :
    edgeTerm G i ρ 0 = 0 ↔
      SturmLiouville.IsDirichletDirichletEigenvalue (G.q i) (G.L i) (ρ ^ 2) := by
  rw [edgeTerm_apply,
    SturmLiouville.isDirichletDirichletEigenvalue_iff_termSol_zero_eq_zero (G.hL i) (G.hq i) ρ]

/-- $\rho^2$ is a Neumann–Dirichlet eigenvalue of $-y'' + q_i y = \lambda y$ on $[0, L_i]$ if and
only if $\varphi_i(\rho, L_i) = 0$. -/
theorem edgePhi_end_eq_zero_iff_isNeumannDirichletEigenvalue {M : ℕ} (G : StarGraphData M)
    (i : Fin M) (ρ : ℂ) :
    edgePhi G i ρ (G.L i) = 0 ↔
      SturmLiouville.IsNeumannDirichletEigenvalue (G.q i) (G.L i) (ρ ^ 2) := by
  rw [edgePhi_apply,
    SturmLiouville.isNeumannDirichletEigenvalue_iff_phiSol_eq_zero (G.hL i) (G.hq i) ρ]

/-- Reality of eigenvalues and simple non-vanishing derivative properties for edge DD and ND
roots $\mu, \nu \in \mathbb{C}$. -/
theorem edge_spectra_real_and_nondegenerate {M : ℕ} (G : StarGraphData M) (i : Fin M) :
    (∀ μ : ℂ, edgeSin G i μ (G.L i) = 0 →
      (μ ^ 2).im = 0 ∧ edgeSinDeriv G i μ (G.L i) ≠ 0) ∧
    (∀ ν : ℂ, edgePhi G i ν (G.L i) = 0 →
      (ν ^ 2).im = 0 ∧ edgePhiDeriv G i ν (G.L i) ≠ 0 ∧ edgeSin G i ν (G.L i) ≠ 0) := by
  refine ⟨fun μ hμ ↦ ?_, fun ν hν ↦ ?_⟩
  · rw [edgeSin_apply] at hμ
    exact ⟨SturmLiouville.im_sq_eq_zero_of_sinSol_end_eq_zero (G.hL i) (G.hq i) hμ, by
      simpa only [edgeSinDeriv_apply] using
        SturmLiouville.sinDeriv_end_ne_zero_of_sinSol_end_eq_zero (G.hL i) (G.hq i) hμ⟩
  · rw [edgePhi_apply] at hν
    exact ⟨SturmLiouville.im_sq_eq_zero_of_phiSol_end_eq_zero (G.hL i) (G.hq i) hν,
      by simpa only [edgePhiDeriv_apply] using
        SturmLiouville.phiDeriv_end_ne_zero_of_phiSol_end_eq_zero (G.hL i) (G.hq i) hν,
      by simpa only [edgeSin_apply] using
        SturmLiouville.sinSol_end_ne_zero_of_phiSol_end_eq_zero (G.hL i) (G.hq i) hν⟩

/-! ### Theorem 6.1: Uniform closeness of characteristic zeros and absence of extraneous roots -/

/-- Theorem 6.1 (per-edge form): for every edge $e_i$ and $\varepsilon > 0$, there exists
$N_0 \in \mathbb{N}$ (together with interior cut radii $R_\varphi, R_S > 0$, isolating disks inside
$B(0, R_\varphi)$ and $B(0, R_S)$, and disjoint asymptotic tail disks of radius
$r_{\mathrm{tail}} \in (0, \varepsilon)$) such that for all $N \ge N_0$, all zeros of
$\varphi_i(\cdot, L_i)$ and $S_i(\cdot, L_i)$ are uniformly approximated within $\varepsilon$ by
zeros of $\varphi_{i,N}(\cdot, L_i)$ and $S_{i,N}(\cdot, L_i)$, multiplicities are conserved on
every interior isolating disk, each tail disk contains a unique simple zero of both exact and
truncated functions, and neither $\varphi_{i,N}(\cdot, L_i)$ nor $S_{i,N}(\cdot, L_i)$ has any
extraneous zeros. -/
theorem theorem_6_1_edge_zeros_close {M : ℕ} (G : StarGraphData M) (i : Fin M) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ Rφ > 0, ∃ RS > 0, ∃ r_tail > 0,
      ∃ Sφ : Finset ℂ, ∃ rφ : ℂ → ℝ, ∃ SS : Finset ℂ, ∃ rS : ℂ → ℝ,
      r_tail < ε ∧
      (∀ z ∈ Sφ, z ∈ ball 0 Rφ ∧ edgePhi G i z (G.L i) = 0 ∧ 0 < rφ z ∧ rφ z < ε ∧
        closedBall z (rφ z) ⊆ ball 0 Rφ) ∧
      (∀ z ∈ ball 0 Rφ, edgePhi G i z (G.L i) = 0 → z ∈ Sφ) ∧
      (∀ z₁ ∈ Sφ, ∀ z₂ ∈ Sφ, z₁ ≠ z₂ →
        Disjoint (closedBall z₁ (rφ z₁)) (closedBall z₂ (rφ z₂))) ∧
      (∀ k : ℤ, Rφ < ‖((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ)‖ →
        Disjoint (closedBall ((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ) r_tail)
          (closedBall 0 Rφ)) ∧
      (∀ z ∈ SS, z ∈ ball 0 RS ∧ edgeSin G i z (G.L i) = 0 ∧ 0 < rS z ∧ rS z < ε ∧
        closedBall z (rS z) ⊆ ball 0 RS) ∧
      (∀ z ∈ ball 0 RS, edgeSin G i z (G.L i) = 0 → z ∈ SS) ∧
      (∀ z₁ ∈ SS, ∀ z₂ ∈ SS, z₁ ≠ z₂ →
        Disjoint (closedBall z₁ (rS z₁)) (closedBall z₂ (rS z₂))) ∧
      (∀ k : ℤ, RS < ‖(((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ)‖ →
        Disjoint (closedBall (((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ) r_tail) (closedBall 0 RS)) ∧
      ∀ N ≥ N₀,
        ((∀ z : ℂ, edgePhi G i z (G.L i) = 0 →
            ∃ w : ℂ, edgePhiPartial G i N w (G.L i) = 0 ∧ dist w z < ε) ∧
          (∀ w : ℂ, edgePhiPartial G i N w (G.L i) = 0 →
            ∃ z : ℂ, edgePhi G i z (G.L i) = 0 ∧ dist w z < ε) ∧
          (∀ z ∈ Sφ,
            (∑ᶠ w ∈ ball z (rφ z), analyticOrderNatAt (fun ρ ↦ edgePhiPartial G i N ρ (G.L i)) w) =
              analyticOrderNatAt (fun ρ ↦ edgePhi G i ρ (G.L i)) z) ∧
          (∀ k : ℤ, Rφ < ‖((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ)‖ →
            (∑ᶠ w ∈ ball ((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ) r_tail,
              analyticOrderNatAt (fun ρ ↦ edgePhiPartial G i N ρ (G.L i)) w) = 1 ∧
            (∑ᶠ z ∈ ball ((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ) r_tail,
              analyticOrderNatAt (fun ρ ↦ edgePhi G i ρ (G.L i)) z) = 1) ∧
          (∀ ρ : ℂ, (∀ z ∈ Sφ, ρ ∉ ball z (rφ z)) →
            (∀ k : ℤ, Rφ < ‖((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ)‖ →
              ρ ∉ ball ((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ) r_tail) →
            edgePhi G i ρ (G.L i) ≠ 0 ∧ edgePhiPartial G i N ρ (G.L i) ≠ 0)) ∧
        ((∀ z : ℂ, edgeSin G i z (G.L i) = 0 →
            ∃ w : ℂ, edgeSinPartial G i N w (G.L i) = 0 ∧ dist w z < ε) ∧
          (∀ w : ℂ, edgeSinPartial G i N w (G.L i) = 0 →
            ∃ z : ℂ, edgeSin G i z (G.L i) = 0 ∧ dist w z < ε) ∧
          (∀ z ∈ SS,
            (∑ᶠ w ∈ ball z (rS z), analyticOrderNatAt (fun ρ ↦ edgeSinPartial G i N ρ (G.L i)) w) =
              analyticOrderNatAt (fun ρ ↦ edgeSin G i ρ (G.L i)) z) ∧
          (∀ k : ℤ, RS < ‖(((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ)‖ →
            (∑ᶠ w ∈ ball (((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ) r_tail,
              analyticOrderNatAt (fun ρ ↦ edgeSinPartial G i N ρ (G.L i)) w) = 1 ∧
            (∑ᶠ z ∈ ball (((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ) r_tail,
              analyticOrderNatAt (fun ρ ↦ edgeSin G i ρ (G.L i)) z) = 1) ∧
          (∀ ρ : ℂ, (∀ z ∈ SS, ρ ∉ ball z (rS z)) →
            (∀ k : ℤ, RS < ‖(((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ)‖ →
              ρ ∉ ball (((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ) r_tail) →
            edgeSin G i ρ (G.L i) ≠ 0 ∧ edgeSinPartial G i N ρ (G.L i) ≠ 0)) := by
  simpa only [edgePhi_apply, edgePhiPartial_apply, edgeSin_apply, edgeSinPartial_apply] using
    SturmLiouville.exists_nsbf_zeros_close (G.hL i) (G.hq i) hε

private def EdgeZerosOk {M : ℕ} (G : StarGraphData M) (i : Fin M) (ε : ℝ) (N₀ : ℕ)
    (Rφ RS r_tail : ℝ) (Sφ SS : Finset ℂ) (rφ rS : ℂ → ℝ) : Prop :=
  0 < Rφ ∧ 0 < RS ∧ 0 < r_tail ∧ r_tail < ε ∧
  (∀ z ∈ Sφ, z ∈ ball 0 Rφ ∧ edgePhi G i z (G.L i) = 0 ∧
    0 < rφ z ∧ rφ z < ε ∧ closedBall z (rφ z) ⊆ ball 0 Rφ) ∧
  (∀ z ∈ ball 0 Rφ, edgePhi G i z (G.L i) = 0 → z ∈ Sφ) ∧
  (∀ z₁ ∈ Sφ, ∀ z₂ ∈ Sφ, z₁ ≠ z₂ →
    Disjoint (closedBall z₁ (rφ z₁)) (closedBall z₂ (rφ z₂))) ∧
  (∀ k : ℤ, Rφ < ‖((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ)‖ →
    Disjoint (closedBall ((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ) r_tail)
      (closedBall 0 Rφ)) ∧
  (∀ z ∈ SS, z ∈ ball 0 RS ∧ edgeSin G i z (G.L i) = 0 ∧
    0 < rS z ∧ rS z < ε ∧ closedBall z (rS z) ⊆ ball 0 RS) ∧
  (∀ z ∈ ball 0 RS, edgeSin G i z (G.L i) = 0 → z ∈ SS) ∧
  (∀ z₁ ∈ SS, ∀ z₂ ∈ SS, z₁ ≠ z₂ →
    Disjoint (closedBall z₁ (rS z₁)) (closedBall z₂ (rS z₂))) ∧
  (∀ k : ℤ, RS < ‖(((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ)‖ →
    Disjoint (closedBall (((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ) r_tail) (closedBall 0 RS)) ∧
  ∀ N ≥ N₀,
    ((∀ z : ℂ, edgePhi G i z (G.L i) = 0 →
        ∃ w : ℂ, edgePhiPartial G i N w (G.L i) = 0 ∧ dist w z < ε) ∧
      (∀ w : ℂ, edgePhiPartial G i N w (G.L i) = 0 →
        ∃ z : ℂ, edgePhi G i z (G.L i) = 0 ∧ dist w z < ε) ∧
      (∀ z ∈ Sφ,
        (∑ᶠ w ∈ ball z (rφ z),
          analyticOrderNatAt (fun ρ ↦ edgePhiPartial G i N ρ (G.L i)) w) =
          analyticOrderNatAt (fun ρ ↦ edgePhi G i ρ (G.L i)) z) ∧
      (∀ k : ℤ, Rφ < ‖((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ)‖ →
        (∑ᶠ w ∈ ball ((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ) r_tail,
          analyticOrderNatAt (fun ρ ↦ edgePhiPartial G i N ρ (G.L i)) w) = 1 ∧
        (∑ᶠ z ∈ ball ((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ) r_tail,
          analyticOrderNatAt (fun ρ ↦ edgePhi G i ρ (G.L i)) z) = 1) ∧
      (∀ ρ : ℂ, (∀ z ∈ Sφ, ρ ∉ ball z (rφ z)) →
        (∀ k : ℤ, Rφ < ‖((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ)‖ →
          ρ ∉ ball ((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ) r_tail) →
        edgePhi G i ρ (G.L i) ≠ 0 ∧ edgePhiPartial G i N ρ (G.L i) ≠ 0)) ∧
    ((∀ z : ℂ, edgeSin G i z (G.L i) = 0 →
        ∃ w : ℂ, edgeSinPartial G i N w (G.L i) = 0 ∧ dist w z < ε) ∧
      (∀ w : ℂ, edgeSinPartial G i N w (G.L i) = 0 →
        ∃ z : ℂ, edgeSin G i z (G.L i) = 0 ∧ dist w z < ε) ∧
      (∀ z ∈ SS,
        (∑ᶠ w ∈ ball z (rS z),
          analyticOrderNatAt (fun ρ ↦ edgeSinPartial G i N ρ (G.L i)) w) =
          analyticOrderNatAt (fun ρ ↦ edgeSin G i ρ (G.L i)) z) ∧
      (∀ k : ℤ, RS < ‖(((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ)‖ →
        (∑ᶠ w ∈ ball (((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ) r_tail,
          analyticOrderNatAt (fun ρ ↦ edgeSinPartial G i N ρ (G.L i)) w) = 1 ∧
        (∑ᶠ z ∈ ball (((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ) r_tail,
          analyticOrderNatAt (fun ρ ↦ edgeSin G i ρ (G.L i)) z) = 1) ∧
      (∀ ρ : ℂ, (∀ z ∈ SS, ρ ∉ ball z (rS z)) →
        (∀ k : ℤ, RS < ‖(((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ)‖ →
          ρ ∉ ball (((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ) r_tail) →
        edgeSin G i ρ (G.L i) ≠ 0 ∧ edgeSinPartial G i N ρ (G.L i) ≠ 0))

private lemma edgeZerosOk_mono {M : ℕ} {G : StarGraphData M} {i : Fin M} {ε : ℝ}
    {N₀ N₁ : ℕ} {Rφ RS r_tail : ℝ} {Sφ SS : Finset ℂ} {rφ rS : ℂ → ℝ}
    (h : EdgeZerosOk G i ε N₀ Rφ RS r_tail Sφ SS rφ rS) (hN : N₀ ≤ N₁) :
    EdgeZerosOk G i ε N₁ Rφ RS r_tail Sφ SS rφ rS :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.1, fun N hN' ↦ h.2.2.2.2.2.2.2.2.2.2.2.2 N (hN.trans hN')⟩

private lemma theorem_6_1_zeros_close_finset {M : ℕ} (G : StarGraphData M) {ε : ℝ} (hε : 0 < ε)
    (s : Finset (Fin M)) :
    ∃ N₀ : ℕ, ∃ Rφ RS r_tail : Fin M → ℝ,
      ∃ Sφ SS : Fin M → Finset ℂ, ∃ rφ rS : Fin M → ℂ → ℝ,
      ∀ i ∈ s, EdgeZerosOk G i ε N₀ (Rφ i) (RS i) (r_tail i) (Sφ i) (SS i) (rφ i) (rS i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ ε / 2, fun _ ↦ ∅, fun _ ↦ ∅, fun _ _ ↦ ε / 2,
      fun _ _ ↦ ε / 2, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | @insert a s ha ih =>
    obtain ⟨N_s, Rφ_s, RS_s, rt_s, Sφ_s, SS_s, rφ_s, rS_s, hs⟩ := ih
    obtain ⟨N_a, Rφ_a, hRφ_a, RS_a, hRS_a, rt_a, hrt_a, Sφ_a, rφ_a, SS_a, rS_a,
      hrt_lt, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, haN⟩ :=
      theorem_6_1_edge_zeros_close G a hε
    have ha_ok : EdgeZerosOk G a ε N_a Rφ_a RS_a rt_a Sφ_a SS_a rφ_a rS_a :=
      ⟨hRφ_a, hRS_a, hrt_a, hrt_lt, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, haN⟩
    refine ⟨max N_a N_s,
      fun i ↦ if i = a then Rφ_a else Rφ_s i,
      fun i ↦ if i = a then RS_a else RS_s i,
      fun i ↦ if i = a then rt_a else rt_s i,
      fun i ↦ if i = a then Sφ_a else Sφ_s i,
      fun i ↦ if i = a then SS_a else SS_s i,
      fun i ↦ if i = a then rφ_a else rφ_s i,
      fun i ↦ if i = a then rS_a else rS_s i, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · simp only [↓reduceIte]
      exact edgeZerosOk_mono ha_ok (le_max_left N_a N_s)
    · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
      simp only [hne, ↓reduceIte]
      exact edgeZerosOk_mono (hs i his) (le_max_right N_a N_s)

/-- Theorem 6.1 (graph-wide simultaneous form): for every star graph $G$ and every
$\varepsilon > 0$, a single uniform truncation order $N_0 \in \mathbb{N}$ simultaneously witnesses
$\varepsilon$-closeness, conservation of multiplicities, simple asymptotic root bijection, and
absence of extraneous zeros for both $\varphi_{i,N}(\cdot, L_i)$ and $S_{i,N}(\cdot, L_i)$ across
every edge $i \in \mathrm{Fin}\,M$. -/
theorem theorem_6_1_zeros_close {M : ℕ} (G : StarGraphData M) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ Rφ RS r_tail : Fin M → ℝ,
      ∃ Sφ SS : Fin M → Finset ℂ, ∃ rφ rS : Fin M → ℂ → ℝ,
      ∀ i : Fin M,
        0 < Rφ i ∧ 0 < RS i ∧ 0 < r_tail i ∧ r_tail i < ε ∧
        (∀ z ∈ Sφ i, z ∈ ball 0 (Rφ i) ∧ edgePhi G i z (G.L i) = 0 ∧
          0 < rφ i z ∧ rφ i z < ε ∧ closedBall z (rφ i z) ⊆ ball 0 (Rφ i)) ∧
        (∀ z ∈ ball 0 (Rφ i), edgePhi G i z (G.L i) = 0 → z ∈ Sφ i) ∧
        (∀ z₁ ∈ Sφ i, ∀ z₂ ∈ Sφ i, z₁ ≠ z₂ →
          Disjoint (closedBall z₁ (rφ i z₁)) (closedBall z₂ (rφ i z₂))) ∧
        (∀ k : ℤ, Rφ i < ‖((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ)‖ →
          Disjoint (closedBall ((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ) (r_tail i))
            (closedBall 0 (Rφ i))) ∧
        (∀ z ∈ SS i, z ∈ ball 0 (RS i) ∧ edgeSin G i z (G.L i) = 0 ∧
          0 < rS i z ∧ rS i z < ε ∧ closedBall z (rS i z) ⊆ ball 0 (RS i)) ∧
        (∀ z ∈ ball 0 (RS i), edgeSin G i z (G.L i) = 0 → z ∈ SS i) ∧
        (∀ z₁ ∈ SS i, ∀ z₂ ∈ SS i, z₁ ≠ z₂ →
          Disjoint (closedBall z₁ (rS i z₁)) (closedBall z₂ (rS i z₂))) ∧
        (∀ k : ℤ, RS i < ‖(((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ)‖ →
          Disjoint (closedBall (((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ) (r_tail i))
            (closedBall 0 (RS i))) ∧
        ∀ N ≥ N₀,
          ((∀ z : ℂ, edgePhi G i z (G.L i) = 0 →
              ∃ w : ℂ, edgePhiPartial G i N w (G.L i) = 0 ∧ dist w z < ε) ∧
            (∀ w : ℂ, edgePhiPartial G i N w (G.L i) = 0 →
              ∃ z : ℂ, edgePhi G i z (G.L i) = 0 ∧ dist w z < ε) ∧
            (∀ z ∈ Sφ i,
              (∑ᶠ w ∈ ball z (rφ i z),
                analyticOrderNatAt (fun ρ ↦ edgePhiPartial G i N ρ (G.L i)) w) =
                analyticOrderNatAt (fun ρ ↦ edgePhi G i ρ (G.L i)) z) ∧
            (∀ k : ℤ, Rφ i < ‖((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ)‖ →
              (∑ᶠ w ∈ ball ((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ) (r_tail i),
                analyticOrderNatAt (fun ρ ↦ edgePhiPartial G i N ρ (G.L i)) w) = 1 ∧
              (∑ᶠ z ∈ ball ((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ) (r_tail i),
                analyticOrderNatAt (fun ρ ↦ edgePhi G i ρ (G.L i)) z) = 1) ∧
            (∀ ρ : ℂ, (∀ z ∈ Sφ i, ρ ∉ ball z (rφ i z)) →
              (∀ k : ℤ, Rφ i < ‖((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ)‖ →
                ρ ∉ ball ((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ) (r_tail i)) →
              edgePhi G i ρ (G.L i) ≠ 0 ∧ edgePhiPartial G i N ρ (G.L i) ≠ 0)) ∧
          ((∀ z : ℂ, edgeSin G i z (G.L i) = 0 →
              ∃ w : ℂ, edgeSinPartial G i N w (G.L i) = 0 ∧ dist w z < ε) ∧
            (∀ w : ℂ, edgeSinPartial G i N w (G.L i) = 0 →
              ∃ z : ℂ, edgeSin G i z (G.L i) = 0 ∧ dist w z < ε) ∧
            (∀ z ∈ SS i,
              (∑ᶠ w ∈ ball z (rS i z),
                analyticOrderNatAt (fun ρ ↦ edgeSinPartial G i N ρ (G.L i)) w) =
                analyticOrderNatAt (fun ρ ↦ edgeSin G i ρ (G.L i)) z) ∧
            (∀ k : ℤ, RS i < ‖(((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ)‖ →
              (∑ᶠ w ∈ ball (((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ) (r_tail i),
                analyticOrderNatAt (fun ρ ↦ edgeSinPartial G i N ρ (G.L i)) w) = 1 ∧
              (∑ᶠ z ∈ ball (((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ) (r_tail i),
                analyticOrderNatAt (fun ρ ↦ edgeSin G i ρ (G.L i)) z) = 1) ∧
            (∀ ρ : ℂ, (∀ z ∈ SS i, ρ ∉ ball z (rS i z)) →
              (∀ k : ℤ, RS i < ‖(((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ)‖ →
                ρ ∉ ball (((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ) (r_tail i)) →
              edgeSin G i ρ (G.L i) ≠ 0 ∧ edgeSinPartial G i N ρ (G.L i) ≠ 0)) := by
  obtain ⟨N₀, Rφ, RS, r_tail, Sφ, SS, rφ, rS, h⟩ :=
    theorem_6_1_zeros_close_finset G hε Finset.univ
  exact ⟨N₀, Rφ, RS, r_tail, Sφ, SS, rφ, rS, fun i ↦ h i (Finset.mem_univ i)⟩

/-! ### Full six-step inverse-problem pipeline (§6.3) -/

/-- Complete six-step inverse-problem reconstruction pipeline of Section 6 for a compact quantum
star graph $G$ with $M \ge 2$ edges:
* **(0) Direct Weyl-matrix foundations**: uniqueness and symmetry of $W_k = \mathbf{M}(\rho_k^2)$
  and reality of the edge DD and ND eigenvalues $\mu_{i,k}^2, \nu_{i,k}^2 \in \mathbb{R}$.
* **(1) Step (1) ($\mathbf{M}(\rho_k^2) \Rightarrow \{g_{i,n}(L_i), s_{i,n}(L_i)\}$)**: vanishing
  as $N \to \infty$ of the residuals for both the $M_k = 0$ type-1-only system ($3(N+1)$ unknowns)
  and the general $M_k$-subset system ($(M+1)(N+1)$ unknowns, for any $J_i \subseteq
  \mathrm{type2IndexSet}\,i$), together with the sample-size thresholds $3(N+1) \le m$ and
  $\lceil (M+1)(N+1)/(M-1) \rceil \le m \iff (M+1)(N+1) \le m(M-1)$.
* **(2) Step (2) ($\{g_{i,n}(L_i), s_{i,n}(L_i)\} \Rightarrow$ two spectra)**: uniform
  $\varepsilon$-closeness of the zeros of $S_{i,N}(\cdot, L_i)$ and $\varphi_{i,N}(\cdot, L_i)$ to
  the exact DD and ND spectral roots across every edge $e_i$ (Theorem 6.1).
* **(3)–(6) Edge two-spectra reconstruction ($\{\mu_{i,k}\}, \{\nu_{i,k}\} \Rightarrow
  \{t_{i,n}(0)\} \Rightarrow \{\beta_{i,k}\} \Rightarrow (g_{i,n}(x), t_{i,n}(x)) \Rightarrow
  q_i(x)$)**: Step (3) residual convergence to $\{t_{i,n}(0)\}$, Step (4) non-vanishing real
  multipliers $\beta_{i,k}$ and convergence $T_{i,N}(\nu_{i,k}, 0) \to 1/\beta_{i,k}$, Step (5)
  residual convergence of the $K_N \times 2(N_c+1)$ interior system at $x_i$, and Step (6) exact
  recovery of $q_i(x_i)$ from the first component $g_{i,0}$ when $q_i$ is continuous and
  $\varphi_i(0, x_i) \ne 0$. -/
theorem inverse_problem_six_step_pipeline {M m K_D K_N : ℕ} (G : StarGraphData M)
    (hM : 2 ≤ M) (ρs : Fin m → ℂ) (hρ : ∀ k : Fin m, (ρs k ^ 2).im ≠ 0)
    (W : Fin m → Matrix (Fin M) (Fin M) ℂ) (hW : ∀ k : Fin m, IsWeylMatrixAt G (ρs k) (W k))
    (μs : Fin M → Fin K_D → ℂ) (hμ : ∀ i k, edgeSin G i (μs i k) (G.L i) = 0)
    (νs : Fin M → Fin K_N → ℂ) (hν : ∀ i k, edgePhi G i (νs i k) (G.L i) = 0)
    (J : Fin M → Finset (Fin M)) (hJ : ∀ i : Fin M, J i ⊆ type2IndexSet i)
    (x : Fin M → ℝ) (hx : ∀ i : Fin M, x i ∈ Ioo 0 (G.L i)) :
    (∀ k : Fin m, W k = weylMatrix G (ρs k) ∧ (W k).IsSymm) ∧
    (∀ i : Fin M,
      (∀ k : Fin K_D,
        SturmLiouville.IsDirichletDirichletEigenvalue (G.q i) (G.L i) ((μs i k) ^ 2) ∧
        (μs i k ^ 2).im = 0) ∧
      (∀ k : Fin K_N,
        SturmLiouville.IsNeumannDirichletEigenvalue (G.q i) (G.L i) ((νs i k) ^ 2) ∧
        (νs i k ^ 2).im = 0)) ∧
    (∀ i : Fin M,
      Tendsto (fun N : ℕ ↦
        ‖(type1Matrix G ρs W N i).mulVec (type1TrueVec G i N) - type1Rhs G ρs W i‖)
        atTop (nhds 0) ∧
      Tendsto (fun N : ℕ ↦
        ‖(subsetSystemMatrix G ρs W N i (J i)).mulVec (fullSystemTrueVec G i N) -
          subsetSystemRhs G ρs W i (J i)‖)
        atTop (nhds 0) ∧
      (∀ N : ℕ,
        Fintype.card (Fin (N + 1) ⊕ Fin (N + 1) ⊕ Fin (N + 1)) = 3 * (N + 1) ∧
        (Fintype.card (Fin (N + 1) ⊕ Fin (N + 1) ⊕ Fin (N + 1)) ≤ Fintype.card (Fin m) ↔
          3 * (N + 1) ≤ m) ∧
        Fintype.card (Fin (N + 1) ⊕ (Fin M × Fin (N + 1))) = (M + 1) * (N + 1) ∧
        (Nat.ceil (((M + 1) * (N + 1) : ℚ) / (M - 1)) ≤ m ↔ (M + 1) * (N + 1) ≤ m * (M - 1)))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∃ Rφ RS r_tail : Fin M → ℝ,
      ∃ Sφ SS : Fin M → Finset ℂ, ∃ rφ rS : Fin M → ℂ → ℝ,
      ∀ i : Fin M,
        0 < Rφ i ∧ 0 < RS i ∧ 0 < r_tail i ∧ r_tail i < ε ∧
        ∀ N ≥ N₀,
          ((∀ z : ℂ, edgePhi G i z (G.L i) = 0 →
              ∃ w : ℂ, edgePhiPartial G i N w (G.L i) = 0 ∧ dist w z < ε) ∧
            (∀ w : ℂ, edgePhiPartial G i N w (G.L i) = 0 →
              ∃ z : ℂ, edgePhi G i z (G.L i) = 0 ∧ dist w z < ε) ∧
            (∀ z ∈ Sφ i,
              (∑ᶠ w ∈ ball z (rφ i z),
                analyticOrderNatAt (fun ρ ↦ edgePhiPartial G i N ρ (G.L i)) w) =
                analyticOrderNatAt (fun ρ ↦ edgePhi G i ρ (G.L i)) z) ∧
            (∀ k : ℤ, Rφ i < ‖((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ)‖ →
              (∑ᶠ w ∈ ball ((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ) (r_tail i),
                analyticOrderNatAt (fun ρ ↦ edgePhiPartial G i N ρ (G.L i)) w) = 1 ∧
              (∑ᶠ z ∈ ball ((((k : ℝ) + 1 / 2) * Real.pi / G.L i : ℝ) : ℂ) (r_tail i),
                analyticOrderNatAt (fun ρ ↦ edgePhi G i ρ (G.L i)) z) = 1)) ∧
          ((∀ z : ℂ, edgeSin G i z (G.L i) = 0 →
              ∃ w : ℂ, edgeSinPartial G i N w (G.L i) = 0 ∧ dist w z < ε) ∧
            (∀ w : ℂ, edgeSinPartial G i N w (G.L i) = 0 →
              ∃ z : ℂ, edgeSin G i z (G.L i) = 0 ∧ dist w z < ε) ∧
            (∀ z ∈ SS i,
              (∑ᶠ w ∈ ball z (rS i z),
                analyticOrderNatAt (fun ρ ↦ edgeSinPartial G i N ρ (G.L i)) w) =
                analyticOrderNatAt (fun ρ ↦ edgeSin G i ρ (G.L i)) z) ∧
            (∀ k : ℤ, RS i < ‖(((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ)‖ →
              (∑ᶠ w ∈ ball (((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ) (r_tail i),
                analyticOrderNatAt (fun ρ ↦ edgeSinPartial G i N ρ (G.L i)) w) = 1 ∧
              (∑ᶠ z ∈ ball (((k : ℝ) * Real.pi / G.L i : ℝ) : ℂ) (r_tail i),
                analyticOrderNatAt (fun ρ ↦ edgeSin G i ρ (G.L i)) z) = 1))) ∧
    (∀ i : Fin M,
      Tendsto (fun N : ℕ ↦ ‖(ddTermCoeffMatrix G i (μs i) N).mulVec (ddTermCoeffTrueVec G i N) -
          ddTermCoeffRhs G i (μs i)‖) atTop (nhds 0) ∧
        (∀ k : Fin K_N, edgeMultiplier G i (νs i k) ≠ 0 ∧ (edgeMultiplier G i (νs i k)).im = 0 ∧
          Tendsto (fun N : ℕ ↦ edgeTermPartial G i N (νs i k) 0) atTop
            (nhds (edgeMultiplier G i (νs i k))⁻¹)) ∧
        Tendsto (fun N_c : ℕ ↦
          ‖(interiorSystemMatrix G i (νs i) (fun k ↦ edgeMultiplier G i (νs i k))
              (x i) N_c).mulVec (interiorTrueVec G i (x i) N_c) -
            interiorSystemRhs G i (νs i) (fun k ↦ edgeMultiplier G i (νs i k)) (x i)‖)
          atTop (nhds 0) ∧
        (ContinuousOn (G.q i) (Icc 0 (G.L i)) → edgePhi G i 0 (x i) ≠ 0 → ∀ N_c : ℕ,
          G.q i (x i) = deriv (deriv (fun t ↦ (interiorTrueVec G i t N_c (Sum.inl 0)).re)) (x i) /
            ((interiorTrueVec G i (x i) N_c (Sum.inl 0)).re + 1))) := by
  refine ⟨fun k ↦ ⟨eq_weylMatrix_of_isWeylMatrixAt (hρ k) (hW k), isSymm_of_isWeylMatrixAt (hW k)⟩,
    fun i ↦ ⟨fun k ↦ ⟨(edgeSin_end_eq_zero_iff_isDirichletDirichletEigenvalue G i (μs i k)).mp
        (hμ i k), (edge_spectra_real_and_nondegenerate G i).1 (μs i k) (hμ i k) |>.1⟩,
      fun k ↦ ⟨(edgePhi_end_eq_zero_iff_isNeumannDirichletEigenvalue G i (νs i k)).mp (hν i k),
        (edge_spectra_real_and_nondegenerate G i).2 (νs i k) (hν i k) |>.1⟩⟩,
    fun i ↦ ⟨tendsto_type1_residual_zero G ρs W hW hM i,
      tendsto_subsetSystem_residual_zero G ρs W hW hM i (hJ i),
      fun N ↦ ⟨card_type1Unknowns N, card_type1Unknowns_le_iff N m,
        card_fullSystemUnknowns M N, ceil_fullSystem_le_iff hM N m⟩⟩,
    fun ε hε ↦ ?_,
    fun i ↦ twoSpectra_inverse_steps G i (μs i) (hμ i) (νs i) (hν i) (hx i)⟩
  obtain ⟨N₀, Rφ, RS, r_tail, Sφ, SS, rφ, rS, hclose⟩ := theorem_6_1_zeros_close G hε
  refine ⟨N₀, Rφ, RS, r_tail, Sφ, SS, rφ, rS, fun i ↦ ?_⟩
  rcases hclose i with ⟨hRφ, hRS, hrpos, hrlt, _, _, _, _, _, _, _, _, hN⟩
  refine ⟨hRφ, hRS, hrpos, hrlt, fun N hN' ↦ ?_⟩
  rcases hN N hN' with ⟨⟨h1, h2, h3, h4, _⟩, ⟨g1, g2, g3, g4, _⟩⟩
  exact ⟨⟨h1, h2, h3, h4⟩, ⟨g1, g2, g3, g4⟩⟩

/-- Canonical specialization of the six-step inverse-problem pipeline driven directly by the
constructive Weyl matrix `weylMatrix G (ρs k)` at non-real spectral samples
$\rho_k^2 \notin \mathbb{R}$. -/
theorem inverse_problem_six_step_from_weylMatrix {M m K_D K_N : ℕ} (G : StarGraphData M)
    (hM : 2 ≤ M) (ρs : Fin m → ℂ) (hρ : ∀ k : Fin m, (ρs k ^ 2).im ≠ 0)
    (μs : Fin M → Fin K_D → ℂ) (hμ : ∀ i k, edgeSin G i (μs i k) (G.L i) = 0)
    (νs : Fin M → Fin K_N → ℂ) (hν : ∀ i k, edgePhi G i (νs i k) (G.L i) = 0)
    (J : Fin M → Finset (Fin M)) (hJ : ∀ i : Fin M, J i ⊆ type2IndexSet i)
    (x : Fin M → ℝ) (hx : ∀ i : Fin M, x i ∈ Ioo 0 (G.L i)) :
    (∀ k : Fin m, IsWeylMatrixAt G (ρs k) (weylMatrix G (ρs k)) ∧
      (weylMatrix G (ρs k)).IsSymm) ∧
    (∀ i : Fin M,
      Tendsto (fun N : ℕ ↦
        ‖(type1Matrix G ρs (fun k ↦ weylMatrix G (ρs k)) N i).mulVec (type1TrueVec G i N) -
          type1Rhs G ρs (fun k ↦ weylMatrix G (ρs k)) i‖)
        atTop (nhds 0) ∧
      Tendsto (fun N : ℕ ↦
        ‖(subsetSystemMatrix G ρs (fun k ↦ weylMatrix G (ρs k)) N i (J i)).mulVec
            (fullSystemTrueVec G i N) -
          subsetSystemRhs G ρs (fun k ↦ weylMatrix G (ρs k)) i (J i)‖)
        atTop (nhds 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ i : Fin M, ∀ N ≥ N₀,
      ((∀ z : ℂ, edgePhi G i z (G.L i) = 0 →
          ∃ w : ℂ, edgePhiPartial G i N w (G.L i) = 0 ∧ dist w z < ε) ∧
        (∀ w : ℂ, edgePhiPartial G i N w (G.L i) = 0 →
          ∃ z : ℂ, edgePhi G i z (G.L i) = 0 ∧ dist w z < ε)) ∧
      ((∀ z : ℂ, edgeSin G i z (G.L i) = 0 →
          ∃ w : ℂ, edgeSinPartial G i N w (G.L i) = 0 ∧ dist w z < ε) ∧
        (∀ w : ℂ, edgeSinPartial G i N w (G.L i) = 0 →
          ∃ z : ℂ, edgeSin G i z (G.L i) = 0 ∧ dist w z < ε))) ∧
    (∀ i : Fin M,
      Tendsto (fun N : ℕ ↦ ‖(ddTermCoeffMatrix G i (μs i) N).mulVec (ddTermCoeffTrueVec G i N) -
          ddTermCoeffRhs G i (μs i)‖) atTop (nhds 0) ∧
        (∀ k : Fin K_N, edgeMultiplier G i (νs i k) ≠ 0 ∧ (edgeMultiplier G i (νs i k)).im = 0 ∧
          Tendsto (fun N : ℕ ↦ edgeTermPartial G i N (νs i k) 0) atTop
            (nhds (edgeMultiplier G i (νs i k))⁻¹)) ∧
        Tendsto (fun N_c : ℕ ↦
          ‖(interiorSystemMatrix G i (νs i) (fun k ↦ edgeMultiplier G i (νs i k))
              (x i) N_c).mulVec (interiorTrueVec G i (x i) N_c) -
            interiorSystemRhs G i (νs i) (fun k ↦ edgeMultiplier G i (νs i k)) (x i)‖)
          atTop (nhds 0) ∧
        (ContinuousOn (G.q i) (Icc 0 (G.L i)) → edgePhi G i 0 (x i) ≠ 0 → ∀ N_c : ℕ,
          G.q i (x i) = deriv (deriv (fun t ↦ (interiorTrueVec G i t N_c (Sum.inl 0)).re)) (x i) /
            ((interiorTrueVec G i (x i) N_c (Sum.inl 0)).re + 1))) := by
  let W : Fin m → Matrix (Fin M) (Fin M) ℂ := fun k ↦ weylMatrix G (ρs k)
  have hW : ∀ k : Fin m, IsWeylMatrixAt G (ρs k) (W k) := fun k ↦
    isWeylMatrixAt_weylMatrix (hρ k)
  rcases inverse_problem_six_step_pipeline G hM ρs hρ W hW μs hμ νs hν J hJ x hx with
    ⟨h0, _, h1, h2, h3⟩
  refine ⟨fun k ↦ ⟨hW k, (h0 k).2⟩, fun i ↦ ⟨(h1 i).1, (h1 i).2.1⟩, fun ε hε ↦ ?_, h3⟩
  obtain ⟨N₀, _, _, _, _, _, _, _, hclose⟩ := h2 ε hε
  refine ⟨N₀, fun i N hN ↦ ?_⟩
  rcases (hclose i).2.2.2.2 N hN with ⟨⟨p1, p2, _, _⟩, ⟨s1, s2, _, _⟩⟩
  exact ⟨⟨p1, p2⟩, ⟨s1, s2⟩⟩

/-! ### Unconditional non-real strip and compact instantiations for `weylMatrix` -/

/-- Unconditional uniform convergence on the non-real horizontal strip
$\{\rho \in \mathbb{C} : \mathrm{Im}(\rho^2) \ne 0 \land |\mathrm{Im}\,\rho| \le B\}$ of the
normalized type-1 residual for the canonical Weyl matrix `weylMatrix G`. -/
theorem tendstoUniformlyOn_nonrealStrip_type1_normalized_residual_zero {M : ℕ}
    (G : StarGraphData M) (hM : 2 ≤ M) (i : Fin M) (B : ℝ) :
    TendstoUniformlyOn (fun N ρ ↦
        (((1 + ‖ρ‖ + ‖weylMatrix G ρ i i‖ + ‖weylMatrix G ρ i (cycSucc i)‖ : ℝ) : ℂ)⁻¹) *
          (type1SystemEval G (weylMatrix G ρ) ρ N i
            (fun n ↦ (edgePhiCoeff G i n (G.L i) : ℂ))
            (fun n ↦ (edgeSinCoeff G i n (G.L i) : ℂ))
            (fun n ↦ (edgeSinCoeff G (cycSucc i) n (G.L (cycSucc i)) : ℂ)) -
          type1SystemRhs G (weylMatrix G ρ) ρ i))
      (fun _ ↦ 0) atTop {z : ℂ | (z ^ 2).im ≠ 0 ∧ |z.im| ≤ B} :=
  tendstoUniformlyOn_strip_type1_normalized_residual_zero G (weylMatrix G) hM i B
    (fun _ hz ↦ hz.2) (fun _ hz ↦ isWeylMatrixAt_weylMatrix hz.1)

/-- Unconditional uniform convergence on the non-real horizontal strip
$\{\rho \in \mathbb{C} : \mathrm{Im}(\rho^2) \ne 0 \land |\mathrm{Im}\,\rho| \le B\}$ of the
normalized type-2 residual for the canonical Weyl matrix `weylMatrix G`. -/
theorem tendstoUniformlyOn_nonrealStrip_type2_normalized_residual_zero {M : ℕ}
    (G : StarGraphData M) (i j : Fin M) (hj : j ∈ type2IndexSet i) (B : ℝ) :
    TendstoUniformlyOn (fun N ρ ↦
        (((1 + ‖weylMatrix G ρ i j‖ + ‖weylMatrix G ρ i (cycSucc j)‖ : ℝ) : ℂ)⁻¹) *
          (type2SystemEval G (weylMatrix G ρ) ρ N i j
            (fun k n ↦ (edgeSinCoeff G k n (G.L k) : ℂ)) -
          type2SystemRhs G (weylMatrix G ρ) ρ i j))
      (fun _ ↦ 0) atTop {z : ℂ | (z ^ 2).im ≠ 0 ∧ |z.im| ≤ B} :=
  tendstoUniformlyOn_strip_type2_normalized_residual_zero G (weylMatrix G) i j hj B
    (fun _ hz ↦ hz.2) (fun _ hz ↦ isWeylMatrixAt_weylMatrix hz.1)

private lemma end_mem_Icc_ip {M : ℕ} (G : StarGraphData M) (i : Fin M) : G.L i ∈ Icc 0 (G.L i) :=
  ⟨(G.hL i).le, le_rfl⟩

private lemma continuousOn_edgePhi_end {M : ℕ} (G : StarGraphData M) (i : Fin M) {K : Set ℂ}
    (hK : IsCompact K) :
    ContinuousOn (fun ρ ↦ edgePhi G i ρ (G.L i)) K :=
  (tendstoUniformlyOn_isCompact_edgePhiPartial G i (end_mem_Icc_ip G i) hK).continuousOn
    (Filter.Frequently.of_forall fun N ↦
      (differentiable_edgePhiPartial G i N (G.L i)).continuous.continuousOn)

private lemma continuousOn_edgeSin_end {M : ℕ} (G : StarGraphData M) (i : Fin M) {K : Set ℂ}
    (hK : IsCompact K) :
    ContinuousOn (fun ρ ↦ edgeSin G i ρ (G.L i)) K :=
  (tendstoUniformlyOn_isCompact_edgeSinPartial G i (end_mem_Icc_ip G i) hK).continuousOn
    (Filter.Frequently.of_forall fun N ↦
      (differentiable_edgeSinPartial G i N (G.L i)).continuous.continuousOn)

private lemma continuousOn_edgePhiDeriv_end {M : ℕ} (G : StarGraphData M) (i : Fin M) {K : Set ℂ}
    (hK : IsCompact K) :
    ContinuousOn (fun ρ ↦ edgePhiDeriv G i ρ (G.L i)) K :=
  (tendstoUniformlyOn_isCompact_edgePhiDerivPartial G i (end_mem_Icc_ip G i) hK).continuousOn
    (Filter.Frequently.of_forall fun N ↦
      (differentiable_edgePhiDerivPartial G i N (G.L i)).continuous.continuousOn)

private lemma continuousOn_edgeSinDeriv_end {M : ℕ} (G : StarGraphData M) (i : Fin M) {K : Set ℂ}
    (hK : IsCompact K) :
    ContinuousOn (fun ρ ↦ edgeSinDeriv G i ρ (G.L i)) K :=
  (tendstoUniformlyOn_isCompact_edgeSinDerivPartial G i (end_mem_Icc_ip G i) hK).continuousOn
    (Filter.Frequently.of_forall fun N ↦
      (differentiable_edgeSinDerivPartial G i N (G.L i)).continuous.continuousOn)

private lemma continuousOn_directSystemMatrix_entry {M : ℕ} (G : StarGraphData M) {K : Set ℂ}
    (hK : IsCompact K) (r c : Fin M) :
    ContinuousOn (fun ρ ↦ directSystemMatrix G ρ r c) K := by
  simp only [directSystemMatrix_apply]
  split_ifs
  · exact continuousOn_edgeSin_end G r hK
  · exact (continuousOn_edgeSin_end G c hK).neg
  · exact continuousOn_const
  · exact continuousOn_edgeSinDeriv_end G c hK

private lemma continuousOn_directSystemMatrix {M : ℕ} (G : StarGraphData M) {K : Set ℂ}
    (hK : IsCompact K) :
    ContinuousOn (fun ρ ↦ directSystemMatrix G ρ) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_matrix fun r c ↦
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_directSystemMatrix_entry G hK r c)

private lemma continuousOn_directRhs {M : ℕ} (G : StarGraphData M) (i : Fin M) {K : Set ℂ}
    (hK : IsCompact K) :
    ContinuousOn (fun ρ ↦ directRhs G ρ i) K := by
  rw [continuousOn_pi]
  intro r
  simp only [directRhs_apply]
  split_ifs
  · exact (continuousOn_edgePhi_end G i hK).sub (continuousOn_edgePhi_end G i hK)
  · exact (continuousOn_edgePhi_end G i hK).sub continuousOn_const
  · exact continuousOn_const.sub (continuousOn_edgePhi_end G i hK)
  · exact continuousOn_const
  · exact (continuousOn_edgePhiDeriv_end G i hK).neg

/-- Entrywise continuity of the canonical Weyl matrix `weylMatrix G` on any compact subset
$K \subseteq \{z \in \mathbb{C} : \mathrm{Im}(z^2) \ne 0\}$. -/
theorem continuousOn_weylMatrix_of_compact_nonreal {M : ℕ} (G : StarGraphData M) {K : Set ℂ}
    (hK : IsCompact K) (hK_nr : K ⊆ {z : ℂ | (z ^ 2).im ≠ 0}) (r c : Fin M) :
    ContinuousOn (fun ρ ↦ weylMatrix G ρ r c) K := by
  have hA := continuousOn_directSystemMatrix G hK
  have hb := continuousOn_directRhs G r hK
  have hdet : ContinuousOn (fun ρ ↦ (directSystemMatrix G ρ).det) K :=
    Continuous.comp_continuousOn continuous_id.matrix_det hA
  have hadj_entry : ∀ a b : Fin M,
      ContinuousOn (fun ρ ↦ (directSystemMatrix G ρ).adjugate a b) K := by
    intro a b
    have hsub_entry : ∀ row col : Fin M,
        ContinuousOn (fun ρ ↦ (directSystemMatrix G ρ).updateRow b (Pi.single a 1) row col) K := by
      intro row col
      by_cases hrow : row = b
      · subst hrow
        simp only [Matrix.updateRow_self]
        exact continuousOn_const
      · simp only [Matrix.updateRow_ne hrow]
        exact continuousOn_directSystemMatrix_entry G hK row col
    have hsub : ContinuousOn (fun ρ ↦ (directSystemMatrix G ρ).updateRow b (Pi.single a 1)) K := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_matrix fun row col ↦
        continuousOn_iff_continuous_domRestrict.mp (hsub_entry row col)
    have hdet_sub :
        ContinuousOn (fun ρ ↦ ((directSystemMatrix G ρ).updateRow b (Pi.single a 1)).det) K :=
      Continuous.comp_continuousOn continuous_id.matrix_det hsub
    simpa only [Matrix.adjugate_apply] using hdet_sub
  have hdet_inv : ContinuousOn (fun ρ ↦ ((directSystemMatrix G ρ).det)⁻¹) K :=
    hdet.inv₀ fun ρ hρ ↦ det_directSystemMatrix_ne_zero (hK_nr hρ)
  have hinv_entry : ∀ a b : Fin M,
      ContinuousOn (fun ρ ↦ (directSystemMatrix G ρ)⁻¹ a b) K := by
    intro a b
    refine ContinuousOn.congr (hdet_inv.mul (hadj_entry a b)) fun ρ _ ↦ ?_
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Pi.mul_apply]
  have hmul : ContinuousOn (fun ρ ↦ ((directSystemMatrix G ρ)⁻¹.mulVec (directRhs G ρ r)) c) K := by
    simp only [Matrix.mulVec, dotProduct]
    have hsum : ∀ s : Finset (Fin M),
        ContinuousOn (fun ρ ↦ ∑ j ∈ s, (directSystemMatrix G ρ)⁻¹ c j * directRhs G ρ r j) K := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert j s hjs ih =>
        simp only [Finset.sum_insert hjs]
        exact ((hinv_entry c j).mul ((continuousOn_pi.mp hb) j)).add ih
    exact hsum Finset.univ
  simpa only [weylMatrix_apply] using hmul

/-- Uniform boundedness of `weylMatrix G` on any compact non-real set
$K \subseteq \{z \in \mathbb{C} : \mathrm{Im}(z^2) \ne 0\}$. -/
theorem exists_bound_weylMatrix_of_compact_nonreal {M : ℕ} (G : StarGraphData M) {K : Set ℂ}
    (hK : IsCompact K) (hK_nr : K ⊆ {z : ℂ | (z ^ 2).im ≠ 0}) :
    ∃ CW : ℝ, ∀ ρ ∈ K, ∀ r c : Fin M, ‖weylMatrix G ρ r c‖ ≤ CW := by
  let C : Fin M → Fin M → ℝ := fun r c ↦
    Classical.choose (hK.exists_bound_of_continuousOn
      (continuousOn_weylMatrix_of_compact_nonreal G hK hK_nr r c))
  refine ⟨∑ r : Fin M, ∑ c : Fin M, max (C r c) 0, fun ρ hρ r c ↦ ?_⟩
  have hrc : ‖weylMatrix G ρ r c‖ ≤ max (C r c) 0 :=
    (Classical.choose_spec (hK.exists_bound_of_continuousOn
      (continuousOn_weylMatrix_of_compact_nonreal G hK hK_nr r c)) ρ hρ).trans (le_max_left _ _)
  have hsum_c : max (C r c) 0 ≤ ∑ c' : Fin M, max (C r c') 0 :=
    Finset.single_le_sum (fun c' _ ↦ le_max_right _ _) (Finset.mem_univ c)
  have hsum_r : (∑ c' : Fin M, max (C r c') 0) ≤
      ∑ r' : Fin M, ∑ c' : Fin M, max (C r' c') 0 :=
    Finset.single_le_sum (fun r' _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
      (Finset.mem_univ r)
  exact hrc.trans (hsum_c.trans hsum_r)

/-- Unconditional uniform convergence on any compact non-real set
$K \subseteq \{z \in \mathbb{C} : \mathrm{Im}(z^2) \ne 0\}$ of the unnormalized type-1 residual
for `weylMatrix G`. -/
theorem tendstoUniformlyOn_compact_nonreal_type1_residual_zero {M : ℕ} (G : StarGraphData M)
    (hM : 2 ≤ M) (i : Fin M) {K : Set ℂ} (hK : IsCompact K)
    (hK_nr : K ⊆ {z : ℂ | (z ^ 2).im ≠ 0}) :
    TendstoUniformlyOn (fun N ρ ↦
        type1SystemEval G (weylMatrix G ρ) ρ N i
          (fun n ↦ (edgePhiCoeff G i n (G.L i) : ℂ))
          (fun n ↦ (edgeSinCoeff G i n (G.L i) : ℂ))
          (fun n ↦ (edgeSinCoeff G (cycSucc i) n (G.L (cycSucc i)) : ℂ)) -
          type1SystemRhs G (weylMatrix G ρ) ρ i)
      (fun _ ↦ 0) atTop K := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (Complex.continuous_im.continuousOn : ContinuousOn (fun z : ℂ ↦ z.im) K)
  obtain ⟨CW, hCW⟩ := exists_bound_weylMatrix_of_compact_nonreal G hK hK_nr
  exact tendstoUniformlyOn_bounded_strip_type1_residual_zero G (weylMatrix G) hM i B R CW
    (fun ρ hρ ↦ ⟨by simpa [Real.norm_eq_abs] using hB ρ hρ, hR ρ hρ⟩)
    (fun _ hρ ↦ isWeylMatrixAt_weylMatrix (hK_nr hρ)) hCW

/-- Unconditional uniform convergence on any compact non-real set
$K \subseteq \{z \in \mathbb{C} : \mathrm{Im}(z^2) \ne 0\}$ of the type-2 residual for
`weylMatrix G`. -/
theorem tendstoUniformlyOn_compact_nonreal_type2_residual_zero {M : ℕ} (G : StarGraphData M)
    (i j : Fin M) (hj : j ∈ type2IndexSet i) {K : Set ℂ} (hK : IsCompact K)
    (hK_nr : K ⊆ {z : ℂ | (z ^ 2).im ≠ 0}) :
    TendstoUniformlyOn (fun N ρ ↦
        type2SystemEval G (weylMatrix G ρ) ρ N i j
          (fun k n ↦ (edgeSinCoeff G k n (G.L k) : ℂ)) -
          type2SystemRhs G (weylMatrix G ρ) ρ i j)
      (fun _ ↦ 0) atTop K := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (Complex.continuous_im.continuousOn : ContinuousOn (fun z : ℂ ↦ z.im) K)
  obtain ⟨CW, hCW⟩ := exists_bound_weylMatrix_of_compact_nonreal G hK hK_nr
  exact tendstoUniformlyOn_strip_type2_residual_zero G (weylMatrix G) i j hj B CW
    (fun ρ hρ ↦ by simpa [Real.norm_eq_abs] using hB ρ hρ)
    (fun _ hρ ↦ isWeylMatrixAt_weylMatrix (hK_nr hρ)) hCW

private example {M : ℕ} (G : StarGraphData M) :
    let S : Set ℂ := {z : ℂ | 1 ≤ z.re ∧ z.re ≤ 100 ∧ z.im = 1 / 10}
    (1 + (1 / 10 : ℝ) * Complex.I ∈ S) ∧
    (S ⊆ {z : ℂ | |z.im| ≤ 1 ∧ ‖z‖ ≤ 101}) ∧
    (∀ ρ ∈ S, IsWeylMatrixAt G ρ (weylMatrix G ρ)) := by
  intro S
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, fun ρ hρ ↦ ⟨?_, ?_⟩, fun ρ hρ ↦ ?_⟩
  · simp [hρ.2.2]; norm_num
  · have hre : ‖(ρ.re : ℂ)‖ ≤ 100 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hρ.1])]
      exact hρ.2.1
    have him : ‖((ρ.im : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, hρ.2.2]
      norm_num
    calc ‖ρ‖ = ‖(ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(ρ.re : ℂ)‖ + ‖(ρ.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ ≤ 100 + 1 := add_le_add hre him
      _ = 101 := by norm_num
  · refine isWeylMatrixAt_weylMatrix ?_
    have hsq : (ρ ^ 2).im = 2 * ρ.re * ρ.im := by
      simp [sq]; ring
    rw [hsq, hρ.2.2]
    linarith [hρ.1]

end Papers.arxiv_2210_15536

end
