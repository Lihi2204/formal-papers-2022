module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Marsic, Christophe Geuzaine,
   Herbert De Gersem, "Transmission operators for the non-overlapping Schwarz method for solving
   Helmholtz problems in rectangular cavities", arXiv:2205.06518,
   https://arxiv.org/abs/2205.06518v3, DOI: https://doi.org/10.1016/j.camwa.2023.02.019. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.PDE.BoxSineBasis

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Cavity Helmholtz Problem, Non-Overlapping Schwarz Iteration, and Fourier-Mode Reduction

This module formalizes the two-dimensional rectangular cavity model problem, the parallel
non-overlapping optimized Schwarz domain decomposition scheme, the substructured interface
fixed-point linear system, and the transverse sine Fourier-mode reduction to one-dimensional
boundary value problems from Sections 2 and 3.1 of N. Marsic, C. Geuzaine, and H. De Gersem,
*Transmission operators for the non-overlapping Schwarz method for solving Helmholtz problems in
rectangular cavities* (`arXiv:2205.06518v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_06518.point2D`, `Papers.arxiv_2205_06518.cavityDomain`,
  `Papers.arxiv_2205_06518.openCavity`,
  `Papers.arxiv_2205_06518.openCavity_eq_openBox`: planar point constructor `!₂[x, y]`, closed
  rectangular
  cavity $[-\ell/2, \ell/2] \times [0, h]$, and open cavity interior bridged directly to
  `TauCeti.PDE.openBox !₂[-ℓ / 2, 0] !₂[ℓ / 2, h]`.
* `Papers.arxiv_2205_06518.leftWall`, `Papers.arxiv_2205_06518.rightWall`,
  `Papers.arxiv_2205_06518.horizWalls`,
  `Papers.arxiv_2205_06518.cavityBoundary`, `Papers.arxiv_2205_06518.closure_openCavity`,
  `Papers.arxiv_2205_06518.frontier_openCavity`: vertical and horizontal boundary walls and exact
  closure
  and frontier characterizations of the open cavity for $\ell > 0, h > 0$.
* `Papers.arxiv_2205_06518.interfacePos`, `Papers.arxiv_2205_06518.subdomain0`,
  `Papers.arxiv_2205_06518.subdomain1`,
  `Papers.arxiv_2205_06518.openSubdomain0`, `Papers.arxiv_2205_06518.openSubdomain1`,
  `Papers.arxiv_2205_06518.interfaceLine`, `Papers.arxiv_2205_06518.subdomainLen01`,
  `Papers.arxiv_2205_06518.subdomainLen10`, `Papers.arxiv_2205_06518.normalVec01`,
  `Papers.arxiv_2205_06518.normalVec10`:
  non-overlapping two-subdomain partition at $x = \gamma(t) = t\ell - \ell/2$, subdomain lengths
  $\ell_{01} + \ell_{10} = \ell$, and opposite unit interface normals.
* `Papers.arxiv_2205_06518.helmholtzOp`, `Papers.arxiv_2205_06518.laplacian_point2D_mul`,
  `Papers.arxiv_2205_06518.IsHelmholtzCavitySolution`,
  `Papers.arxiv_2205_06518.cavityEigenvalue`,
  `Papers.arxiv_2205_06518.cavityEigenvalue_eq_openBoxDirichletEigenvalue`,
  `Papers.arxiv_2205_06518.IsNonResonantWavenumber`,
  `Papers.arxiv_2205_06518.isNonResonantWavenumber_two_one_one`,
  `Papers.arxiv_2205_06518.eq_zero_of_isHelmholtzCavitySolution_zero`,
  `Papers.arxiv_2205_06518.eq_of_isHelmholtzCavitySolution`: the 2D Helmholtz operator $\Delta p +
  k^2 p$,
  separable product Laplacian formula, Dirichlet eigenvalues bridged to
  `TauCeti.PDE.openBoxDirichletEigenvalue`, and unconditional non-resonant uniqueness via the
  Dirichlet sine `HilbertBasis` and weak $H^1_0$ formulation.
* `Papers.arxiv_2205_06518.normalDeriv01`, `Papers.arxiv_2205_06518.normalDeriv10`,
  `Papers.arxiv_2205_06518.interfaceTrace`, `Papers.arxiv_2205_06518.robinTrace01`,
  `Papers.arxiv_2205_06518.robinTrace10`, `Papers.arxiv_2205_06518.IsSchwarzStep`,
  `Papers.arxiv_2205_06518.concatSubdomainSol`,
  `Papers.arxiv_2205_06518.interfaceTrace_eq_and_normalDeriv_eq_of_robinTrace_eq`,
  `Papers.arxiv_2205_06518.IsSchwarzStep.interfaceTrace_eq_and_normalDeriv_eq_of_fixedPoint`,
  `Papers.arxiv_2205_06518.interfaceRobinPair`,
  `Papers.arxiv_2205_06518.substructured_fixedPoint_iff`,
  `Papers.arxiv_2205_06518.substructured_error_step`: outward normal derivatives, interface Robin
  traces,
  parallel Schwarz step predicate, fixed-point trace and normal-derivative matching under injective
  $\mathcal{S}_{01} + \mathcal{S}_{10}$, solution concatenation, and substructured fixed-point
  linear system $(\mathcal{I} - \mathcal{A})\mathbf{d} = \mathbf{b}$.
* `Papers.arxiv_2205_06518.fourierModeFreq`, `Papers.arxiv_2205_06518.fourierFreqSet`,
  `Papers.arxiv_2205_06518.sineWaveMode`, `Papers.arxiv_2205_06518.finiteSineExpansion`,
  `Papers.arxiv_2205_06518.sineWaveMode_eq_zero_on_horizWalls`,
  `Papers.arxiv_2205_06518.helmholtzOp_sineWaveMode`,
  `Papers.arxiv_2205_06518.IsModeHelmholtzODE`,
  `Papers.arxiv_2205_06518.isModeHelmholtzODE_of_contDiff`,
  `Papers.arxiv_2205_06518.IsFourierModeSchwarzStep`,
  `Papers.arxiv_2205_06518.isSchwarzStep_sineWaveMode_iff_isFourierModeSchwarzStep`: transverse
  sine modes
  with frequencies $s = m\pi/h \in \mathbb{S}$, automatic horizontal-wall vanishing, exact
  PDE-to-ODE reduction, intrinsic 1D subdomain mode Schwarz system, and exact equivalence with the
  2D Schwarz step on transverse sine modes.

## Source correspondence

* `\label{sec:problem}`, `\label{fig:domain}` (`ddm.tex:203–239, 286–287`):
  `Papers.arxiv_2205_06518.point2D`, `Papers.arxiv_2205_06518.cavityDomain`,
  `Papers.arxiv_2205_06518.openCavity`,
  `Papers.arxiv_2205_06518.openCavity_eq_openBox`, `Papers.arxiv_2205_06518.leftWall`,
  `Papers.arxiv_2205_06518.rightWall`,
  `Papers.arxiv_2205_06518.horizWalls`, `Papers.arxiv_2205_06518.cavityBoundary`,
  `Papers.arxiv_2205_06518.closure_openCavity`, `Papers.arxiv_2205_06518.frontier_openCavity`,
  `Papers.arxiv_2205_06518.interfacePos`, `Papers.arxiv_2205_06518.subdomain0`,
  `Papers.arxiv_2205_06518.subdomain1`,
  `Papers.arxiv_2205_06518.interfaceLine`,
  `Papers.arxiv_2205_06518.cavityDomain_eq_subdomain0_union_subdomain1`,
  `Papers.arxiv_2205_06518.subdomain0_inter_subdomain1`,
  `Papers.arxiv_2205_06518.subdomainLen01`,
  `Papers.arxiv_2205_06518.subdomainLen10`,
  `Papers.arxiv_2205_06518.subdomainLen01_add_subdomainLen10`,
  `Papers.arxiv_2205_06518.normalVec01`, `Papers.arxiv_2205_06518.normalVec10`,
  `Papers.arxiv_2205_06518.normalVec01_eq_neg_normalVec10`.
* `\label{eq:helmholtz}`, `\label{eq:helmholtz:gamma}`
  (`ddm.tex:241–255, 321–322`): `Papers.arxiv_2205_06518.helmholtzOp`,
  `Papers.arxiv_2205_06518.IsHelmholtzCavitySolution`,
  `Papers.arxiv_2205_06518.cavityEigenvalue`,
  `Papers.arxiv_2205_06518.IsNonResonantWavenumber`,
  `Papers.arxiv_2205_06518.eq_zero_of_isHelmholtzCavitySolution_zero`,
  `Papers.arxiv_2205_06518.eq_of_isHelmholtzCavitySolution`.
* `\label{eq:ddm}`, `\label{eq:ddm:lin}`
  (`ddm.tex:257–306`): `Papers.arxiv_2205_06518.normalDeriv01`,
  `Papers.arxiv_2205_06518.normalDeriv10`,
  `Papers.arxiv_2205_06518.interfaceTrace`, `Papers.arxiv_2205_06518.robinTrace01`,
  `Papers.arxiv_2205_06518.robinTrace10`, `Papers.arxiv_2205_06518.IsSchwarzStep`,
  `Papers.arxiv_2205_06518.concatSubdomainSol`,
  `Papers.arxiv_2205_06518.IsSchwarzStep.interfaceTrace_eq_and_normalDeriv_eq_of_fixedPoint`,
  `Papers.arxiv_2205_06518.interfaceRobinPair`,
  `Papers.arxiv_2205_06518.substructured_fixedPoint_iff`.
* `\label{sec:S:dirichlet}`,
  `\label{eq:ddm:fourier:bnd:1}` (`ddm.tex:318–381`): `Papers.arxiv_2205_06518.fourierModeFreq`,
  `Papers.arxiv_2205_06518.fourierFreqSet`, `Papers.arxiv_2205_06518.sineWaveMode`,
  `Papers.arxiv_2205_06518.finiteSineExpansion`,
  `Papers.arxiv_2205_06518.sineWaveMode_eq_zero_on_horizWalls`,
  `Papers.arxiv_2205_06518.helmholtzOp_sineWaveMode`,
  `Papers.arxiv_2205_06518.IsModeHelmholtzODE`,
  `Papers.arxiv_2205_06518.IsFourierModeSchwarzStep`,
  `Papers.arxiv_2205_06518.isSchwarzStep_sineWaveMode_iff_isFourierModeSchwarzStep`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_06518

open Bornology Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. Rectangular cavity geometry and two-subdomain partition -/

section Geometry

/-- Planar point $(x, y) \in \mathbb{R}^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
def point2D (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

/-- Definitional expansion of `Papers.arxiv_2205_06518.point2D`. -/
theorem point2D_def (x y : ℝ) : point2D x y = !₂[x, y] := rfl

/-- First coordinate of `point2D x y`. -/
@[simp, grind =] theorem point2D_zero (x y : ℝ) : point2D x y 0 = x := rfl

/-- Second coordinate of `point2D x y`. -/
@[simp, grind =] theorem point2D_one (x y : ℝ) : point2D x y 1 = y := rfl

/-- Coordinate reconstruction identity for `EuclideanSpace ℝ (Fin 2)` via `point2D`. -/
@[simp, grind =] theorem eta_point2D (q : EuclideanSpace ℝ (Fin 2)) : point2D (q 0) (q 1) = q := by
  ext i; fin_cases i <;> rfl

/-- Injectivity characterization of `point2D`. -/
@[simp, grind =] theorem point2D_inj {x₁ y₁ x₂ y₂ : ℝ} :
    point2D x₁ y₁ = point2D x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h,
    by simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h⟩,
   fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

private lemma isClosed_rect2D (a₀ b₀ a₁ b₁ : ℝ) :
    IsClosed {q : EuclideanSpace ℝ (Fin 2) | a₀ ≤ q 0 ∧ q 0 ≤ b₀ ∧ a₁ ≤ q 1 ∧ q 1 ≤ b₁} := by
  have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) := PiLp.continuous_apply 2 _ 1
  exact (isClosed_le continuous_const hc0).inter ((isClosed_le hc0 continuous_const).inter
    ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const)))

/-- The closed two-dimensional rectangular cavity domain
$\Omega = [-\ell/2, \ell/2] \times [0, h] \subseteq \mathbb{R}^2$. -/
def cavityDomain (ℓ h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | -ℓ / 2 ≤ q 0 ∧ q 0 ≤ ℓ / 2 ∧ 0 ≤ q 1 ∧ q 1 ≤ h}

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityDomain`. -/
theorem cavityDomain_def (ℓ h : ℝ) :
    cavityDomain ℓ h = {q | -ℓ / 2 ≤ q 0 ∧ q 0 ≤ ℓ / 2 ∧ 0 ≤ q 1 ∧ q 1 ≤ h} := rfl

/-- Membership characterization for `cavityDomain`. -/
@[simp, grind =] theorem mem_cavityDomain_iff (ℓ h : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ cavityDomain ℓ h ↔ -ℓ / 2 ≤ q 0 ∧ q 0 ≤ ℓ / 2 ∧ 0 ≤ q 1 ∧ q 1 ≤ h := Iff.rfl

/-- Every closed rectangular cavity `cavityDomain ℓ h` is closed in $\mathbb{R}^2$. -/
theorem isClosed_cavityDomain (ℓ h : ℝ) : IsClosed (cavityDomain ℓ h) :=
  isClosed_rect2D (-ℓ / 2) (ℓ / 2) 0 h

/-- The open interior $(-\ell/2, \ell/2) \times (0, h)$ of the rectangular cavity as a bundled
open set in `EuclideanSpace ℝ (Fin 2)`. -/
def openCavity (ℓ h : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{q | -ℓ / 2 < q 0 ∧ q 0 < ℓ / 2 ∧ 0 < q 1 ∧ q 1 < h}, by
    convert (TauCeti.PDE.openBox ![-ℓ / 2, 0] ![ℓ / 2, h]).isOpen using 1
    ext q; simp [Fin.forall_fin_two, and_assoc]⟩

/-- Underlying set of `openCavity`. -/
@[simp, grind =] theorem coe_openCavity (ℓ h : ℝ) :
    (openCavity ℓ h : Set (EuclideanSpace ℝ (Fin 2))) =
      {q | -ℓ / 2 < q 0 ∧ q 0 < ℓ / 2 ∧ 0 < q 1 ∧ q 1 < h} := rfl

/-- Membership characterization for `openCavity`. -/
@[simp, grind =] theorem mem_openCavity_iff (ℓ h : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ openCavity ℓ h ↔ -ℓ / 2 < q 0 ∧ q 0 < ℓ / 2 ∧ 0 < q 1 ∧ q 1 < h := Iff.rfl

/-- Direct identification of `Papers.arxiv_2205_06518.openCavity` with
`TauCeti.PDE.openBox !₂[-ℓ / 2, 0] !₂[ℓ / 2, h]`. -/
theorem openCavity_eq_openBox (ℓ h : ℝ) :
    openCavity ℓ h = TauCeti.PDE.openBox !₂[-ℓ / 2, 0] !₂[ℓ / 2, h] := by
  ext q
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_openCavity_iff, TauCeti.PDE.mem_openBox_iff,
    Fin.forall_fin_two]
  dsimp
  tauto

/-- The left vertical wall $\Gamma_l = \{-\ell/2\} \times [0, h]$ of the cavity. -/
def leftWall (ℓ h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | q 0 = -ℓ / 2 ∧ 0 ≤ q 1 ∧ q 1 ≤ h}

/-- Definitional expansion of `Papers.arxiv_2205_06518.leftWall`. -/
theorem leftWall_def (ℓ h : ℝ) : leftWall ℓ h = {q | q 0 = -ℓ / 2 ∧ 0 ≤ q 1 ∧ q 1 ≤ h} := rfl

/-- Membership characterization for `leftWall`. -/
@[simp, grind =] theorem mem_leftWall_iff (ℓ h : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ leftWall ℓ h ↔ q 0 = -ℓ / 2 ∧ 0 ≤ q 1 ∧ q 1 ≤ h := Iff.rfl

/-- The right vertical wall $\Gamma_r = \{+\ell/2\} \times [0, h]$ of the cavity. -/
def rightWall (ℓ h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | q 0 = ℓ / 2 ∧ 0 ≤ q 1 ∧ q 1 ≤ h}

/-- Definitional expansion of `Papers.arxiv_2205_06518.rightWall`. -/
theorem rightWall_def (ℓ h : ℝ) : rightWall ℓ h = {q | q 0 = ℓ / 2 ∧ 0 ≤ q 1 ∧ q 1 ≤ h} := rfl

/-- Membership characterization for `rightWall`. -/
@[simp, grind =] theorem mem_rightWall_iff (ℓ h : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ rightWall ℓ h ↔ q 0 = ℓ / 2 ∧ 0 ≤ q 1 ∧ q 1 ≤ h := Iff.rfl

/-- The horizontal walls $\Gamma_w = [-\ell/2, \ell/2] \times \{0, h\}$ of the cavity. -/
def horizWalls (ℓ h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | -ℓ / 2 ≤ q 0 ∧ q 0 ≤ ℓ / 2 ∧ (q 1 = 0 ∨ q 1 = h)}

/-- Definitional expansion of `Papers.arxiv_2205_06518.horizWalls`. -/
theorem horizWalls_def (ℓ h : ℝ) :
    horizWalls ℓ h = {q | -ℓ / 2 ≤ q 0 ∧ q 0 ≤ ℓ / 2 ∧ (q 1 = 0 ∨ q 1 = h)} := rfl

/-- Membership characterization for `horizWalls`. -/
@[simp, grind =] theorem mem_horizWalls_iff (ℓ h : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ horizWalls ℓ h ↔ -ℓ / 2 ≤ q 0 ∧ q 0 ≤ ℓ / 2 ∧ (q 1 = 0 ∨ q 1 = h) := Iff.rfl

/-- The full cavity boundary $\Gamma = \Gamma_l \cup \Gamma_w \cup \Gamma_r$. -/
def cavityBoundary (ℓ h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  leftWall ℓ h ∪ horizWalls ℓ h ∪ rightWall ℓ h

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityBoundary`. -/
theorem cavityBoundary_def (ℓ h : ℝ) :
    cavityBoundary ℓ h = leftWall ℓ h ∪ horizWalls ℓ h ∪ rightWall ℓ h := rfl

/-- Membership characterization for `cavityBoundary`. -/
@[simp, grind =] theorem mem_cavityBoundary_iff (ℓ h : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ cavityBoundary ℓ h ↔
      (q ∈ leftWall ℓ h ∨ q ∈ horizWalls ℓ h) ∨ q ∈ rightWall ℓ h := Iff.rfl

/-- For $\ell \ge 0$ and $h \ge 0$, the closed cavity is the union of its open interior and
boundary $\Gamma$. -/
theorem openCavity_union_cavityBoundary {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hh : 0 ≤ h) :
    (openCavity ℓ h : Set (EuclideanSpace ℝ (Fin 2))) ∪ cavityBoundary ℓ h =
      cavityDomain ℓ h := by
  ext q
  simp only [mem_union, SetLike.mem_coe, mem_openCavity_iff, mem_cavityBoundary_iff,
    mem_leftWall_iff, mem_horizWalls_iff, mem_rightWall_iff, mem_cavityDomain_iff]
  refine ⟨fun hq ↦ ?_, fun ⟨hq0_lo, hq0_hi, hq1_lo, hq1_hi⟩ ↦ ?_⟩
  · rcases hq with ⟨h1, h2, h3, h4⟩ | ((⟨h1, h3, h4⟩ | ⟨h1, h2, h3 | h4⟩) | ⟨h2, h3, h4⟩)
    · exact ⟨h1.le, h2.le, h3.le, h4.le⟩
    · exact ⟨h1.symm.le, by linarith, h3, h4⟩
    · exact ⟨h1, h2, h3.symm.le, by linarith⟩
    · exact ⟨h1, h2, by linarith, h4.le⟩
    · exact ⟨by linarith, h2.le, h3, h4⟩
  · rcases eq_or_lt_of_le hq0_lo with h0l | h0l
    · exact Or.inr (Or.inl (Or.inl ⟨h0l.symm, hq1_lo, hq1_hi⟩))
    · rcases eq_or_lt_of_le hq0_hi with h0r | h0r
      · exact Or.inr (Or.inr ⟨h0r, hq1_lo, hq1_hi⟩)
      · rcases eq_or_lt_of_le hq1_lo with h1b | h1b
        · exact Or.inr (Or.inl (Or.inr ⟨hq0_lo, hq0_hi, Or.inl h1b.symm⟩))
        · rcases eq_or_lt_of_le hq1_hi with h1t | h1t
          · exact Or.inr (Or.inl (Or.inr ⟨hq0_lo, hq0_hi, Or.inr h1t⟩))
          · exact Or.inl ⟨h0l, h0r, h1b, h1t⟩

/-- For $\ell > 0$ and $h > 0$, the topological closure of `openCavity ℓ h` is the closed cavity
`cavityDomain ℓ h`. -/
theorem closure_openCavity {ℓ h : ℝ} (hℓ : 0 < ℓ) (hh : 0 < h) :
    closure (openCavity ℓ h : Set (EuclideanSpace ℝ (Fin 2))) = cavityDomain ℓ h := by
  refine Subset.antisymm (closure_minimal
    (fun _ hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩)
    (isClosed_cavityDomain ℓ h)) fun q hq ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  let c : EuclideanSpace ℝ (Fin 2) := point2D 0 (h / 2)
  let θ : ℝ := min (1 / 2) (ε / (2 * (‖q - c‖ + 1)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by positivity))
  have h1θ_pos : 0 < 1 - θ := sub_pos.2 (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  let z : EuclideanSpace ℝ (Fin 2) := (1 - θ) • q + θ • c
  refine ⟨z, ?_, ?_⟩
  · simp only [SetLike.mem_coe, mem_openCavity_iff]
    have hz0 : z 0 = (1 - θ) * q 0 := by simp [z, c]
    have hz1 : z 1 = (1 - θ) * q 1 + θ * (h / 2) := by simp [z, c]
    rw [hz0, hz1]
    exact ⟨by nlinarith [hq.1], by nlinarith [hq.2.1],
      by nlinarith [hq.2.2.1], by nlinarith [hq.2.2.2]⟩
  · have hsub : q - z = θ • (q - c) := by
      ext i; simp only [z, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
    have hmul : θ * ‖q - c‖ ≤ ε / (2 * (‖q - c‖ + 1)) * ‖q - c‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    have hden : 0 < 2 * (‖q - c‖ + 1) := by positivity
    refine lt_of_le_of_lt hmul ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [norm_nonneg (q - c)]

/-- For $\ell > 0$ and $h > 0$, the topological frontier of `openCavity ℓ h` is the boundary
`cavityBoundary ℓ h`. -/
theorem frontier_openCavity {ℓ h : ℝ} (hℓ : 0 < ℓ) (hh : 0 < h) :
    frontier (openCavity ℓ h : Set (EuclideanSpace ℝ (Fin 2))) = cavityBoundary ℓ h := by
  rw [(openCavity ℓ h).isOpen.frontier_eq, closure_openCavity hℓ hh,
    ← openCavity_union_cavityBoundary hℓ.le hh.le]
  ext q
  simp only [Set.mem_sdiff, mem_union, SetLike.mem_coe, mem_openCavity_iff, mem_cavityBoundary_iff,
    mem_leftWall_iff, mem_horizWalls_iff, mem_rightWall_iff]
  refine ⟨fun ⟨hq, hnot⟩ ↦ hq.resolve_left hnot, fun hq ↦ ⟨Or.inr hq, ?_⟩⟩
  rintro ⟨h1, h2, h3, h4⟩
  rcases hq with (⟨heq, _, _⟩ | ⟨_, _, heq | heq⟩) | ⟨heq, _, _⟩ <;> linarith

/-- Horizontal coordinate $\gamma(t) = t\ell - \ell/2$ of the interface between $\Omega_0$ and
$\Omega_1$. -/
def interfacePos (ℓ t : ℝ) : ℝ := t * ℓ - ℓ / 2

/-- Definitional expansion of `Papers.arxiv_2205_06518.interfacePos`. -/
theorem interfacePos_def (ℓ t : ℝ) : interfacePos ℓ t = t * ℓ - ℓ / 2 := rfl

/-- The left closed subdomain $\Omega_0 = [-\ell/2, \gamma(t)] \times [0, h]$. -/
def subdomain0 (ℓ h t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | -ℓ / 2 ≤ q 0 ∧ q 0 ≤ interfacePos ℓ t ∧ 0 ≤ q 1 ∧ q 1 ≤ h}

/-- Definitional expansion of `Papers.arxiv_2205_06518.subdomain0`. -/
theorem subdomain0_def (ℓ h t : ℝ) :
    subdomain0 ℓ h t = {q | -ℓ / 2 ≤ q 0 ∧ q 0 ≤ interfacePos ℓ t ∧ 0 ≤ q 1 ∧ q 1 ≤ h} := rfl

/-- Membership characterization for `subdomain0`. -/
@[simp, grind =] theorem mem_subdomain0_iff (ℓ h t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ subdomain0 ℓ h t ↔ -ℓ / 2 ≤ q 0 ∧ q 0 ≤ interfacePos ℓ t ∧ 0 ≤ q 1 ∧ q 1 ≤ h := Iff.rfl

/-- The left closed subdomain `subdomain0 ℓ h t` is closed. -/
theorem isClosed_subdomain0 (ℓ h t : ℝ) : IsClosed (subdomain0 ℓ h t) :=
  isClosed_rect2D (-ℓ / 2) (interfacePos ℓ t) 0 h

/-- The right closed subdomain $\Omega_1 = [\gamma(t), \ell/2] \times [0, h]$. -/
def subdomain1 (ℓ h t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | interfacePos ℓ t ≤ q 0 ∧ q 0 ≤ ℓ / 2 ∧ 0 ≤ q 1 ∧ q 1 ≤ h}

/-- Definitional expansion of `Papers.arxiv_2205_06518.subdomain1`. -/
theorem subdomain1_def (ℓ h t : ℝ) :
    subdomain1 ℓ h t = {q | interfacePos ℓ t ≤ q 0 ∧ q 0 ≤ ℓ / 2 ∧ 0 ≤ q 1 ∧ q 1 ≤ h} := rfl

/-- Membership characterization for `subdomain1`. -/
@[simp, grind =] theorem mem_subdomain1_iff (ℓ h t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ subdomain1 ℓ h t ↔ interfacePos ℓ t ≤ q 0 ∧ q 0 ≤ ℓ / 2 ∧ 0 ≤ q 1 ∧ q 1 ≤ h := Iff.rfl

/-- The right closed subdomain `subdomain1 ℓ h t` is closed. -/
theorem isClosed_subdomain1 (ℓ h t : ℝ) : IsClosed (subdomain1 ℓ h t) :=
  isClosed_rect2D (interfacePos ℓ t) (ℓ / 2) 0 h

/-- The open interior $(-\ell/2, \gamma(t)) \times (0, h)$ of the left subdomain $\Omega_0$. -/
def openSubdomain0 (ℓ h t : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{q | -ℓ / 2 < q 0 ∧ q 0 < interfacePos ℓ t ∧ 0 < q 1 ∧ q 1 < h}, by
    convert (TauCeti.PDE.openBox ![-ℓ / 2, 0] ![interfacePos ℓ t, h]).isOpen using 1
    ext q; simp [Fin.forall_fin_two, and_assoc]⟩

/-- Underlying set of `openSubdomain0`. -/
@[simp, grind =] theorem coe_openSubdomain0 (ℓ h t : ℝ) :
    (openSubdomain0 ℓ h t : Set (EuclideanSpace ℝ (Fin 2))) =
      {q | -ℓ / 2 < q 0 ∧ q 0 < interfacePos ℓ t ∧ 0 < q 1 ∧ q 1 < h} := rfl

/-- Membership characterization for `openSubdomain0`. -/
@[simp, grind =] theorem mem_openSubdomain0_iff (ℓ h t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ openSubdomain0 ℓ h t ↔
      -ℓ / 2 < q 0 ∧ q 0 < interfacePos ℓ t ∧ 0 < q 1 ∧ q 1 < h := Iff.rfl

/-- The open interior $(\gamma(t), \ell/2) \times (0, h)$ of the right subdomain $\Omega_1$. -/
def openSubdomain1 (ℓ h t : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{q | interfacePos ℓ t < q 0 ∧ q 0 < ℓ / 2 ∧ 0 < q 1 ∧ q 1 < h}, by
    convert (TauCeti.PDE.openBox ![interfacePos ℓ t, 0] ![ℓ / 2, h]).isOpen using 1
    ext q; simp [Fin.forall_fin_two, and_assoc]⟩

/-- Underlying set of `openSubdomain1`. -/
@[simp, grind =] theorem coe_openSubdomain1 (ℓ h t : ℝ) :
    (openSubdomain1 ℓ h t : Set (EuclideanSpace ℝ (Fin 2))) =
      {q | interfacePos ℓ t < q 0 ∧ q 0 < ℓ / 2 ∧ 0 < q 1 ∧ q 1 < h} := rfl

/-- Membership characterization for `openSubdomain1`. -/
@[simp, grind =] theorem mem_openSubdomain1_iff (ℓ h t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ openSubdomain1 ℓ h t ↔
      interfacePos ℓ t < q 0 ∧ q 0 < ℓ / 2 ∧ 0 < q 1 ∧ q 1 < h := Iff.rfl

/-- The shared artificial interface $\Sigma_{01} = \Sigma_{10} = \{\gamma(t)\} \times [0, h]$
between $\Omega_0$ and $\Omega_1$. -/
def interfaceLine (ℓ h t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | q 0 = interfacePos ℓ t ∧ 0 ≤ q 1 ∧ q 1 ≤ h}

/-- Definitional expansion of `Papers.arxiv_2205_06518.interfaceLine`. -/
theorem interfaceLine_def (ℓ h t : ℝ) :
    interfaceLine ℓ h t = {q | q 0 = interfacePos ℓ t ∧ 0 ≤ q 1 ∧ q 1 ≤ h} := rfl

/-- Membership characterization for `interfaceLine`. -/
@[simp, grind =] theorem mem_interfaceLine_iff (ℓ h t : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ interfaceLine ℓ h t ↔ q 0 = interfacePos ℓ t ∧ 0 ≤ q 1 ∧ q 1 ≤ h := Iff.rfl

/-- For $\ell \ge 0$ and $t \in [0, 1]$, the cavity $\Omega$ decomposes as
$\Omega_0 \cup \Omega_1$. -/
theorem cavityDomain_eq_subdomain0_union_subdomain1 {ℓ h t : ℝ} (hℓ : 0 ≤ ℓ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    cavityDomain ℓ h = subdomain0 ℓ h t ∪ subdomain1 ℓ h t := by
  have hγ_lo : -ℓ / 2 ≤ interfacePos ℓ t := by rw [interfacePos_def]; nlinarith [ht.1]
  have hγ_hi : interfacePos ℓ t ≤ ℓ / 2 := by rw [interfacePos_def]; nlinarith [ht.2]
  ext q
  simp only [mem_cavityDomain_iff, mem_union, mem_subdomain0_iff, mem_subdomain1_iff]
  refine ⟨fun ⟨h0l, h0r, h1l, h1r⟩ ↦ ?_, fun hq ↦ ?_⟩
  · rcases le_total (q 0) (interfacePos ℓ t) with hle | hge
    · exact Or.inl ⟨h0l, hle, h1l, h1r⟩
    · exact Or.inr ⟨hge, h0r, h1l, h1r⟩
  · rcases hq with ⟨h0l, hle, h1l, h1r⟩ | ⟨hge, h0r, h1l, h1r⟩
    · exact ⟨h0l, hle.trans hγ_hi, h1l, h1r⟩
    · exact ⟨hγ_lo.trans hge, h0r, h1l, h1r⟩

/-- For $\ell \ge 0$ and $t \in [0, 1]$, the intersection $\Omega_0 \cap \Omega_1$ of the two
non-overlapping subdomains is the interface line $\Sigma_{01} = \Sigma_{10}$. -/
theorem subdomain0_inter_subdomain1 {ℓ h t : ℝ} (hℓ : 0 ≤ ℓ) (ht : t ∈ Icc (0 : ℝ) 1) :
    subdomain0 ℓ h t ∩ subdomain1 ℓ h t = interfaceLine ℓ h t := by
  have hγ_lo : -ℓ / 2 ≤ interfacePos ℓ t := by rw [interfacePos_def]; nlinarith [ht.1]
  have hγ_hi : interfacePos ℓ t ≤ ℓ / 2 := by rw [interfacePos_def]; nlinarith [ht.2]
  ext q
  simp only [mem_inter_iff, mem_subdomain0_iff, mem_subdomain1_iff, mem_interfaceLine_iff]
  refine ⟨fun ⟨⟨_, hle, h1l, h1r⟩, ⟨hge, _, _, _⟩⟩ ↦ ⟨le_antisymm hle hge, h1l, h1r⟩,
    fun ⟨heq, h1l, h1r⟩ ↦ ?_⟩
  rw [heq]
  exact ⟨⟨hγ_lo, le_rfl, h1l, h1r⟩, ⟨le_rfl, hγ_hi, h1l, h1r⟩⟩

/-- Horizontal length $\ell_{01} = t\ell$ of the left subdomain $\Omega_0$. -/
def subdomainLen01 (ℓ t : ℝ) : ℝ := t * ℓ

/-- Definitional expansion of `Papers.arxiv_2205_06518.subdomainLen01`. -/
theorem subdomainLen01_def (ℓ t : ℝ) : subdomainLen01 ℓ t = t * ℓ := rfl

/-- Horizontal length $\ell_{10} = (1 - t)\ell$ of the right subdomain $\Omega_1$. -/
def subdomainLen10 (ℓ t : ℝ) : ℝ := (1 - t) * ℓ

/-- Definitional expansion of `Papers.arxiv_2205_06518.subdomainLen10`. -/
theorem subdomainLen10_def (ℓ t : ℝ) : subdomainLen10 ℓ t = (1 - t) * ℓ := rfl

/-- The subdomain lengths sum to the full cavity length: $\ell_{01} + \ell_{10} = \ell$. -/
@[simp] theorem subdomainLen01_add_subdomainLen10 (ℓ t : ℝ) :
    subdomainLen01 ℓ t + subdomainLen10 ℓ t = ℓ := by
  rw [subdomainLen01_def, subdomainLen10_def]; ring

/-- Distance from the left wall $-\ell/2$ to $\gamma(t)$ equals $\ell_{01}$. -/
@[simp] theorem interfacePos_sub_neg_half (ℓ t : ℝ) :
    interfacePos ℓ t - (-ℓ / 2) = subdomainLen01 ℓ t := by
  rw [interfacePos_def, subdomainLen01_def]; ring

/-- Distance from $\gamma(t)$ to the right wall $\ell/2$ equals $\ell_{10}$. -/
@[simp] theorem half_sub_interfacePos (ℓ t : ℝ) :
    ℓ / 2 - interfacePos ℓ t = subdomainLen10 ℓ t := by
  rw [interfacePos_def, subdomainLen10_def]; ring

/-- Outward unit normal vector $\mathbf{n}_{01} = (1, 0)$ to $\Omega_0$ along $\Sigma_{01}$. -/
def normalVec01 : EuclideanSpace ℝ (Fin 2) := point2D 1 0

/-- Definitional expansion of `Papers.arxiv_2205_06518.normalVec01`. -/
theorem normalVec01_def : normalVec01 = point2D 1 0 := rfl

/-- Outward unit normal vector $\mathbf{n}_{10} = (-1, 0)$ to $\Omega_1$ along $\Sigma_{10}$. -/
def normalVec10 : EuclideanSpace ℝ (Fin 2) := point2D (-1) 0

/-- Definitional expansion of `Papers.arxiv_2205_06518.normalVec10`. -/
theorem normalVec10_def : normalVec10 = point2D (-1) 0 := rfl

/-- Opposite orientation of the non-overlapping interface unit normals:
$\mathbf{n}_{01} = -\mathbf{n}_{10}$. -/
theorem normalVec01_eq_neg_normalVec10 : normalVec01 = -normalVec10 := by
  ext i; fin_cases i <;> simp [normalVec01, normalVec10]

/-- Opposite orientation of the non-overlapping interface unit normals:
$\mathbf{n}_{10} = -\mathbf{n}_{01}$. -/
theorem normalVec10_eq_neg_normalVec01 : normalVec10 = -normalVec01 := by
  ext i; fin_cases i <;> simp [normalVec01, normalVec10]

/-- Unit Euclidean norm of `normalVec01`. -/
@[simp] theorem norm_normalVec01 : ‖normalVec01‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [normalVec01]

/-- Unit Euclidean norm of `normalVec10`. -/
@[simp] theorem norm_normalVec10 : ‖normalVec10‖ = 1 := by
  rw [normalVec10_eq_neg_normalVec01, norm_neg, norm_normalVec01]

end Geometry

/-! ### 2. 2D time-harmonic Helmholtz cavity BVP and non-resonance uniqueness -/

section HelmholtzBVP

/-- The two-dimensional time-harmonic Helmholtz differential operator
$(\Delta p)(x) + k^2 p(x)$ for complex-valued fields $p : \mathbb{R}^2 \to \mathbb{C}$. -/
def helmholtzOp (k : ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Δ p x + (k : ℂ) ^ 2 * p x

/-- Definitional expansion of `Papers.arxiv_2205_06518.helmholtzOp`. -/
theorem helmholtzOp_def (k : ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzOp k p x = Δ p x + (k : ℂ) ^ 2 * p x := rfl

/-- The Helmholtz operator maps the zero field to zero. -/
@[simp] theorem helmholtzOp_zero (k : ℝ) :
    helmholtzOp k (0 : EuclideanSpace ℝ (Fin 2) → ℂ) = 0 := by
  ext x
  change Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℂ)) x + (k : ℂ) ^ 2 * 0 = 0
  rw [laplacian_const]; simp

/-- Addition linearity of `Papers.arxiv_2205_06518.helmholtzOp` for $C^2$ fields at a point. -/
theorem helmholtzOp_add {k : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (h₁ : ContDiffAt ℝ 2 p₁ x) (h₂ : ContDiffAt ℝ 2 p₂ x) :
    helmholtzOp k (p₁ + p₂) x = helmholtzOp k p₁ x + helmholtzOp k p₂ x := by
  rw [helmholtzOp_def, helmholtzOp_def, helmholtzOp_def, h₁.laplacian_add h₂, Pi.add_apply]; ring

/-- Negation linearity of `Papers.arxiv_2205_06518.helmholtzOp`. -/
theorem helmholtzOp_neg (k : ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzOp k (-p) x = -helmholtzOp k p x := by
  rw [helmholtzOp_def, helmholtzOp_def, laplacian_neg, Pi.neg_apply, Pi.neg_apply]; ring

/-- Subtraction linearity of `Papers.arxiv_2205_06518.helmholtzOp` for $C^2$ fields at a point. -/
theorem helmholtzOp_sub {k : ℝ} {p₁ p₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (h₁ : ContDiffAt ℝ 2 p₁ x) (h₂ : ContDiffAt ℝ 2 p₂ x) :
    helmholtzOp k (p₁ - p₂) x = helmholtzOp k p₁ x - helmholtzOp k p₂ x := by
  rw [helmholtzOp_def, helmholtzOp_def, helmholtzOp_def, h₁.laplacian_sub h₂, Pi.sub_apply]; ring

/-- Complex scalar linearity of `Papers.arxiv_2205_06518.helmholtzOp` for $C^2$ fields at a point.
-/
theorem helmholtzOp_smul {k : ℝ} (c : ℂ) {p : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hp : ContDiffAt ℝ 2 p x) :
    helmholtzOp k (c • p) x = c * helmholtzOp k p x := by
  rw [helmholtzOp_def, helmholtzOp_def, laplacian_smul c hp, Pi.smul_apply, smul_eq_mul]; ring

private lemma differentiable_deriv_of_contDiff_two {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u) :
    Differentiable ℝ (deriv u) := by
  simpa only [iteratedDeriv_one] using
    hu.differentiable_iteratedDeriv 1 (by norm_num : ((1 : ℕ) : WithTop ℕ∞) < 2)

private lemma fderiv_along_basisFun {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    {q : EuclideanSpace ℝ (Fin 2)} (hg : DifferentiableAt ℝ g q) (i : Fin 2) :
    HasDerivAt (g ∘ fun t : ℝ ↦ q + (t - q i) • EuclideanSpace.basisFun (Fin 2) ℝ i)
      (fderiv ℝ g q (EuclideanSpace.basisFun (Fin 2) ℝ i)) (q i) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hline : HasDerivAt (fun t : ℝ ↦ q + (t - q i) • e i) (e i) (q i) := by
    simpa using (((hasDerivAt_id' (q i)).sub_const (q i)).smul_const (e i)).const_add q
  exact HasFDerivAt.comp_hasDerivAt (q i) (by simpa using hg.hasFDerivAt) hline

/-- Exact planar Laplacian of a separable product $q \mapsto u(q_0) v(q_1)$ for $C^2$ one-variable
functions $u, v : \mathbb{R} \to \mathbb{C}$:
$\Delta(u(q_0) v(q_1))(x, y) = u''(x) v(y) + u(x) v''(y)$. -/
theorem laplacian_point2D_mul {u v : ℝ → ℂ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x y : ℝ) :
    Δ (fun q : EuclideanSpace ℝ (Fin 2) ↦ u (q 0) * v (q 1)) (point2D x y) =
      deriv (deriv u) x * v y + u x * deriv (deriv v) y := by
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun q ↦ u (q 0) * v (q 1)
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hf : ContDiff ℝ 2 f :=
    (hu.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
      (hv.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  have hdf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ f) (point2D x y) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (point2D x y)
  have hdu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdu2 : Differentiable ℝ (deriv u) := differentiable_deriv_of_contDiff_two hu
  have hdv1 : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hdv2 : Differentiable ℝ (deriv v) := differentiable_deriv_of_contDiff_two hv
  have hf_e0 : ∀ q : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ f q (e 0) = deriv u (q 0) * v (q 1) := fun q ↦ by
    have h1 := fderiv_along_basisFun (hdf1 q) 0
    have heq : (f ∘ fun t : ℝ ↦ q + (t - q 0) • e 0) = fun t ↦ u t * v (q 1) := by
      ext t; change u ((q + (t - q 0) • e 0) 0) * v ((q + (t - q 0) • e 0) 1) = u t * v (q 1)
      simp [e, EuclideanSpace.basisFun_apply]
    rw [heq] at h1
    exact (h1.unique (((hdu1 (q 0)).hasDerivAt).mul (hasDerivAt_const (q 0) (v (q 1))))).trans
      (by ring)
  have hf_e1 : ∀ q : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ f q (e 1) = u (q 0) * deriv v (q 1) := fun q ↦ by
    have h1 := fderiv_along_basisFun (hdf1 q) 1
    have heq : (f ∘ fun t : ℝ ↦ q + (t - q 1) • e 1) = fun t ↦ u (q 0) * v t := by
      ext t; change u ((q + (t - q 1) • e 1) 0) * v ((q + (t - q 1) • e 1) 1) = u (q 0) * v t
      simp [e, EuclideanSpace.basisFun_apply]
    rw [heq] at h1
    exact (h1.unique ((hasDerivAt_const (q 1) (u (q 0))).mul ((hdv1 (q 1)).hasDerivAt))).trans
      (by ring)
  have hdir0 : fderiv ℝ (fun q ↦ fderiv ℝ f q (e 0)) (point2D x y) (e 0) =
      deriv (deriv u) x * v y := by
    have h1 := fderiv_along_basisFun (hdf2.clm_apply (differentiableAt_const (e 0))) 0
    have heq : ((fun q ↦ fderiv ℝ f q (e 0)) ∘ fun t : ℝ ↦
        point2D x y + (t - point2D x y 0) • e 0) = fun t ↦ deriv u t * v y := by
      ext t; dsimp only [Function.comp_apply]; rw [hf_e0]; simp [e, EuclideanSpace.basisFun_apply]
    rw [heq, point2D_zero] at h1
    exact (h1.unique (((hdu2 x).hasDerivAt).mul (hasDerivAt_const x (v y)))).trans (by ring)
  have hdir1 : fderiv ℝ (fun q ↦ fderiv ℝ f q (e 1)) (point2D x y) (e 1) =
      u x * deriv (deriv v) y := by
    have h1 := fderiv_along_basisFun (hdf2.clm_apply (differentiableAt_const (e 1))) 1
    have heq : ((fun q ↦ fderiv ℝ f q (e 1)) ∘ fun t : ℝ ↦
        point2D x y + (t - point2D x y 1) • e 1) = fun t ↦ u x * deriv v t := by
      ext t; dsimp only [Function.comp_apply]; rw [hf_e1]; simp [e, EuclideanSpace.basisFun_apply]
    rw [heq, point2D_one] at h1
    exact (h1.unique ((hasDerivAt_const y (u x)).mul ((hdv2 y).hasDerivAt))).trans (by ring)
  change Δ f (point2D x y) = _
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hdf2, Fin.sum_univ_two, hdir0, hdir1]

/-- Classical solution predicate for the two-dimensional time-harmonic Helmholtz Dirichlet boundary
value problem $\Delta p + k^2 p = g$ on $(-\ell/2, \ell/2) \times (0, h)$ with $p = 0$ on
$\Gamma$. -/
def IsHelmholtzCavitySolution (ℓ h k : ℝ)
    (g p : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  ContDiffOn ℝ 2 p (openCavity ℓ h) ∧
    ContinuousOn p (cavityDomain ℓ h) ∧
    (∀ x ∈ openCavity ℓ h, helmholtzOp k p x = g x) ∧
    (∀ x ∈ cavityBoundary ℓ h, p x = 0)

/-- Unfolding equivalence for `IsHelmholtzCavitySolution`. -/
@[simp, grind =] theorem isHelmholtzCavitySolution_iff (ℓ h k : ℝ)
    (g p : EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsHelmholtzCavitySolution ℓ h k g p ↔
      ContDiffOn ℝ 2 p (openCavity ℓ h) ∧
        ContinuousOn p (cavityDomain ℓ h) ∧
        (∀ x ∈ openCavity ℓ h, helmholtzOp k p x = g x) ∧
        (∀ x ∈ cavityBoundary ℓ h, p x = 0) := Iff.rfl

/-- The identically zero field solves the homogeneous Helmholtz cavity BVP for every $\ell, h, k$.
-/
theorem isHelmholtzCavitySolution_zero (ℓ h k : ℝ) :
    IsHelmholtzCavitySolution ℓ h k 0 0 :=
  ⟨contDiffOn_const, continuousOn_const, fun _ _ ↦ by rw [helmholtzOp_zero], fun _ _ ↦ rfl⟩

/-- The difference of two classical solutions of the Helmholtz cavity BVP with the same source $g$
is a classical solution of the homogeneous problem with $g = 0$. -/
theorem IsHelmholtzCavitySolution.sub {ℓ h k : ℝ}
    {g p₁ p₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hp₁ : IsHelmholtzCavitySolution ℓ h k g p₁)
    (hp₂ : IsHelmholtzCavitySolution ℓ h k g p₂) :
    IsHelmholtzCavitySolution ℓ h k 0 (p₁ - p₂) := by
  rcases hp₁ with ⟨hc2₁, hcont₁, hpde₁, hbc₁⟩
  rcases hp₂ with ⟨hc2₂, hcont₂, hpde₂, hbc₂⟩
  refine ⟨hc2₁.sub hc2₂, hcont₁.sub hcont₂, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hnhds := (openCavity ℓ h).isOpen.mem_nhds hx
    rw [helmholtzOp_sub (hc2₁.contDiffAt hnhds) (hc2₂.contDiffAt hnhds),
      hpde₁ x hx, hpde₂ x hx, sub_self, Pi.zero_apply]
  · simp [hbc₁ x hx, hbc₂ x hx]

/-- The $(m_x + 1, m_y + 1)$-th Dirichlet Laplacian eigenvalue
$(((m_x + 1)\pi/\ell)^2 + ((m_y + 1)\pi/h)^2)$ of the rectangular cavity
$[-\ell/2, \ell/2] \times [0, h]$. -/
def cavityEigenvalue (ℓ h : ℝ) (mx my : ℕ) : ℝ :=
  (((mx + 1 : ℕ) : ℝ) * Real.pi / ℓ) ^ 2 + (((my + 1 : ℕ) : ℝ) * Real.pi / h) ^ 2

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityEigenvalue`. -/
theorem cavityEigenvalue_def (ℓ h : ℝ) (mx my : ℕ) :
    cavityEigenvalue ℓ h mx my =
      (((mx + 1 : ℕ) : ℝ) * Real.pi / ℓ) ^ 2 + (((my + 1 : ℕ) : ℝ) * Real.pi / h) ^ 2 := rfl

/-- Direct identification of `Papers.arxiv_2205_06518.cavityEigenvalue` with
`TauCeti.PDE.openBoxDirichletEigenvalue` on `!₂[-ℓ / 2, 0]` and `!₂[ℓ / 2, h]`. -/
theorem cavityEigenvalue_eq_openBoxDirichletEigenvalue (ℓ h : ℝ) (mx my : ℕ) :
    cavityEigenvalue ℓ h mx my =
      TauCeti.PDE.openBoxDirichletEigenvalue !₂[-ℓ / 2, 0] !₂[ℓ / 2, h] ![mx, my] := by
  rw [cavityEigenvalue_def, TauCeti.PDE.openBoxDirichletEigenvalue_def, Fin.sum_univ_two]
  have h0 : (!₂[ℓ / 2, h] : EuclideanSpace ℝ (Fin 2)) 0 -
      (!₂[-ℓ / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0 = ℓ := by change ℓ / 2 - (-ℓ / 2) = ℓ; ring
  have h1 : (!₂[ℓ / 2, h] : EuclideanSpace ℝ (Fin 2)) 1 -
      (!₂[-ℓ / 2, 0] : EuclideanSpace ℝ (Fin 2)) 1 = h := by change h - 0 = h; ring
  rw [h0, h1]; rfl

/-- Every Dirichlet Laplacian eigenvalue of the rectangular cavity with $\ell > 0, h > 0$ is
strictly positive. -/
theorem cavityEigenvalue_pos {ℓ h : ℝ} (hℓ : 0 < ℓ) (hh : 0 < h) (mx my : ℕ) :
    0 < cavityEigenvalue ℓ h mx my := by
  rw [cavityEigenvalue_eq_openBoxDirichletEigenvalue]
  refine TauCeti.PDE.openBoxDirichletEigenvalue_pos (fun i ↦ ?_) ![mx, my]
  fin_cases i
  · change -ℓ / 2 < ℓ / 2; linarith
  · change (0 : ℝ) < h; exact hh

/-- Non-resonance hypothesis on the wavenumber $k \in \mathbb{R}$: $k^2$ is distinct from all
Dirichlet Laplacian eigenvalues of the rectangular cavity $[-\ell/2, \ell/2] \times [0, h]$. -/
def IsNonResonantWavenumber (ℓ h k : ℝ) : Prop :=
  ∀ mx my : ℕ, k ^ 2 ≠ cavityEigenvalue ℓ h mx my

/-- Unfolding equivalence for `IsNonResonantWavenumber`. -/
@[simp, grind =] theorem isNonResonantWavenumber_iff (ℓ h k : ℝ) :
    IsNonResonantWavenumber ℓ h k ↔ ∀ mx my : ℕ, k ^ 2 ≠ cavityEigenvalue ℓ h mx my := Iff.rfl

/-- Concrete non-resonance witness: wavenumber $k = 1$ is non-resonant on the cavity of length
$\ell = 2$ and height $h = 1$. -/
theorem isNonResonantWavenumber_two_one_one : IsNonResonantWavenumber 2 1 1 := by
  intro mx my
  have hmy : (1 : ℝ) ≤ ((my + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos my
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hterm : 4 ≤ (((my + 1 : ℕ) : ℝ) * Real.pi / 1) ^ 2 := by
    have h2 : 2 ≤ ((my + 1 : ℕ) : ℝ) * Real.pi / 1 := by nlinarith
    nlinarith
  have hnonneg : 0 ≤ (((mx + 1 : ℕ) : ℝ) * Real.pi / 2) ^ 2 := sq_nonneg _
  rw [cavityEigenvalue_def]; linarith

private lemma realProj_eq_zero_on_openCavity {ℓ h k : ℝ}
    {p : EuclideanSpace ℝ (Fin 2) → ℂ} (hℓ : 0 < ℓ) (hh : 0 < h)
    (hk : IsNonResonantWavenumber ℓ h k)
    (hp : IsHelmholtzCavitySolution ℓ h k 0 p) (l : ℂ →L[ℝ] ℝ) :
    ∀ x ∈ openCavity ℓ h, l (p x) = 0 := by
  rcases hp with ⟨hp_c2, hp_cont, hp_pde, hp_bc⟩
  let a : Fin 2 → ℝ := ![-ℓ / 2, 0]
  let b : Fin 2 → ℝ := ![ℓ / 2, h]
  have hab : ∀ i : Fin 2, a i < b i := fun i ↦ by
    fin_cases i
    · change -ℓ / 2 < ℓ / 2; linarith
    · change (0 : ℝ) < h; exact hh
  have hbox : openCavity ℓ h = TauCeti.PDE.openBox a b := openCavity_eq_openBox ℓ h
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := l ∘ p
  have hw_c2 : ContDiffOn ℝ 2 w (TauCeti.PDE.openBox a b) := by
    rw [← hbox]; exact l.contDiff.comp_contDiffOn hp_c2
  have hw_cont : ContinuousOn w (closure (TauCeti.PDE.openBox a b : Set _)) := by
    rw [← hbox, closure_openCavity hℓ hh]; exact l.continuous.comp_continuousOn hp_cont
  have hw_bc : ∀ x ∈ frontier (TauCeti.PDE.openBox a b : Set _), w x = 0 := by
    rw [← hbox, frontier_openCavity hℓ hh]; intro x hx; simp [w, hp_bc x hx]
  have hw_lap : ∀ x ∈ (TauCeti.PDE.openBox a b : Set _), Δ w x = -(k ^ 2) * w x := by
    rw [← hbox]; intro x hx
    have hclm : Δ w x = l (Δ p x) :=
      (hp_c2.contDiffAt ((openCavity ℓ h).isOpen.mem_nhds hx)).laplacian_CLM_comp_left
    have hpde_x : Δ p x = -((k ^ 2 : ℝ) • p x) := by
      have h0 := hp_pde x hx
      rw [helmholtzOp_def, Pi.zero_apply] at h0
      have hsmul : ((k ^ 2 : ℝ) • p x : ℂ) = (k : ℂ) ^ 2 * p x := by
        rw [Complex.real_smul]; push_cast; rfl
      rw [hsmul]; exact eq_neg_of_add_eq_zero_left h0
    rw [hclm, hpde_x, map_neg, map_smul, smul_eq_mul, neg_mul]; rfl
  obtain ⟨u, hu_ae, hu_form⟩ :=
    TauCeti.PDE.exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq (mu := volume)
      (TauCeti.PDE.isBounded_openBox a b) hw_c2 hw_cont hw_bc hw_lap
  have hu_zero : u = 0 := by
    by_contra hu_ne
    have heig : TauCeti.PDE.IsDirichletEigenvalue volume (TauCeti.PDE.openBox a b)
        (fun _ ↦ 1) 0 0 (k ^ 2) :=
      (TauCeti.PDE.isDirichletEigenvalue_iff (k ^ 2)).2 ⟨u, hu_ne, hu_form⟩
    obtain ⟨m, hm_pos, hm_eq⟩ :=
      (TauCeti.PDE.isDirichletEigenvalue_laplacian_openBox_iff hab).1 heig
    obtain ⟨mx, hmx⟩ := Nat.exists_eq_succ_of_ne_zero (hm_pos 0).ne'
    obtain ⟨my, hmy⟩ := Nat.exists_eq_succ_of_ne_zero (hm_pos 1).ne'
    refine hk mx my ?_
    rw [hm_eq, cavityEigenvalue_eq_openBoxDirichletEigenvalue,
      TauCeti.PDE.openBoxDirichletEigenvalue_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [a, b, hmx, hmy]
  have hval_zero : TauCeti.W1p.value (u : TauCeti.W1p volume (TauCeti.PDE.openBox a b) 2) = 0 := by
    rw [← TauCeti.W1p0.valueL_apply, hu_zero, map_zero]
  have hae_zero : w =ᵐ[volume.restrict (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin 2)))]
      (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
    filter_upwards [hu_ae,
      Lp.coeFn_zero ℝ 2
        (volume.restrict (TauCeti.PDE.openBox a b : Set (EuclideanSpace ℝ (Fin 2))))]
      with x hx1 hx2
    rw [← hx1, hval_zero, hx2]
  intro x hx
  have hx_box : x ∈ (TauCeti.PDE.openBox a b : Set _) := by rwa [← hbox]
  exact Measure.eqOn_open_of_ae_eq (μ := volume) hae_zero (TauCeti.PDE.openBox a b).isOpen
    hw_c2.continuousOn continuousOn_const hx_box

/-- **Unconditional non-resonant uniqueness for the homogeneous 2D Helmholtz cavity BVP.**
If $\ell > 0$, $h > 0$, and $k^2$ is not a Dirichlet Laplacian eigenvalue of the cavity, then any
classical solution $p$ of $\Delta p + k^2 p = 0$ on $(-\ell/2, \ell/2) \times (0, h)$ with $p = 0$
on $\Gamma$ vanishes identically on the entire closed cavity $[-\ell/2, \ell/2] \times [0, h]$. -/
theorem eq_zero_of_isHelmholtzCavitySolution_zero {ℓ h k : ℝ}
    {p : EuclideanSpace ℝ (Fin 2) → ℂ} (hℓ : 0 < ℓ) (hh : 0 < h)
    (hk : IsNonResonantWavenumber ℓ h k)
    (hp : IsHelmholtzCavitySolution ℓ h k 0 p) :
    ∀ x ∈ cavityDomain ℓ h, p x = 0 := by
  rw [← openCavity_union_cavityBoundary hℓ.le hh.le]
  rintro x (hx_open | hx_bdry)
  · exact Complex.ext (realProj_eq_zero_on_openCavity hℓ hh hk hp Complex.reCLM x hx_open)
      (realProj_eq_zero_on_openCavity hℓ hh hk hp Complex.imCLM x hx_open)
  · exact hp.2.2.2 x hx_bdry

/-- **Unconditional non-resonant uniqueness for the inhomogeneous 2D Helmholtz cavity BVP.**
If $\ell > 0$, $h > 0$, and $k^2$ is not a Dirichlet Laplacian eigenvalue of the cavity, any two
classical solutions $p_1, p_2$ for the same source $g$ agree everywhere on
$[-\ell/2, \ell/2] \times [0, h]$. -/
theorem eq_of_isHelmholtzCavitySolution {ℓ h k : ℝ}
    {g p₁ p₂ : EuclideanSpace ℝ (Fin 2) → ℂ} (hℓ : 0 < ℓ) (hh : 0 < h)
    (hk : IsNonResonantWavenumber ℓ h k)
    (hp₁ : IsHelmholtzCavitySolution ℓ h k g p₁)
    (hp₂ : IsHelmholtzCavitySolution ℓ h k g p₂) :
    ∀ x ∈ cavityDomain ℓ h, p₁ x = p₂ x := fun x hx ↦
  sub_eq_zero.1 (eq_zero_of_isHelmholtzCavitySolution_zero hℓ hh hk (hp₁.sub hp₂) x hx)

end HelmholtzBVP

/-! ### 3. Parallel non-overlapping Schwarz iteration and substructured interface system -/

section SchwarzMethod

/-- Outward normal derivative $\mathbf{n}_{01} \cdot \nabla p(x)$ in direction
$\mathbf{n}_{01} = (1, 0)$. -/
def normalDeriv01 (p : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  fderiv ℝ p x normalVec01

/-- Definitional expansion of `Papers.arxiv_2205_06518.normalDeriv01`. -/
theorem normalDeriv01_def (p : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    normalDeriv01 p x = fderiv ℝ p x normalVec01 := rfl

/-- Outward normal derivative $\mathbf{n}_{10} \cdot \nabla p(x)$ in direction
$\mathbf{n}_{10} = (-1, 0)$. -/
def normalDeriv10 (p : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  fderiv ℝ p x normalVec10

/-- Definitional expansion of `Papers.arxiv_2205_06518.normalDeriv10`. -/
theorem normalDeriv10_def (p : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    normalDeriv10 p x = fderiv ℝ p x normalVec10 := rfl

/-- Opposite sign of the outward normal derivatives `normalDeriv10` and `normalDeriv01`. -/
@[simp] theorem normalDeriv10_eq_neg_normalDeriv01 (p : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    normalDeriv10 p x = -normalDeriv01 p x := by
  rw [normalDeriv10_def, normalDeriv01_def, normalVec10_eq_neg_normalVec01, map_neg]

/-- When $p$ is $\mathbb{R}$-differentiable at $(x, y)$, the outward normal derivative
`normalDeriv01 p (point2D x y)` coincides with the horizontal partial derivative
$\partial_x p(x, y)$. -/
theorem normalDeriv01_point2D_eq_deriv {p : EuclideanSpace ℝ (Fin 2) → ℂ} {x y : ℝ}
    (hp : DifferentiableAt ℝ p (point2D x y)) :
    normalDeriv01 p (point2D x y) = deriv (fun s ↦ p (point2D s y)) x := by
  have hline : HasDerivAt (fun s : ℝ ↦ point2D x y + (s - x) • normalVec01) normalVec01 x := by
    simpa using (((hasDerivAt_id' x).sub_const x).smul_const normalVec01).const_add (point2D x y)
  have hcomp := HasFDerivAt.comp_hasDerivAt x (by simpa using hp.hasFDerivAt) hline
  have heq : (p ∘ fun s : ℝ ↦ point2D x y + (s - x) • normalVec01) = fun s ↦ p (point2D s y) := by
    ext s; dsimp only [Function.comp_apply]; congr 1; ext i; fin_cases i <;> simp [normalVec01]
  rw [heq] at hcomp
  exact hcomp.deriv.symm

/-- When $p$ is $\mathbb{R}$-differentiable at $(x, y)$, the outward normal derivative
`normalDeriv10 p (point2D x y)` equals $-\partial_x p(x, y)$. -/
theorem normalDeriv10_point2D_eq_neg_deriv {p : EuclideanSpace ℝ (Fin 2) → ℂ} {x y : ℝ}
    (hp : DifferentiableAt ℝ p (point2D x y)) :
    normalDeriv10 p (point2D x y) = -deriv (fun s ↦ p (point2D s y)) x := by
  rw [normalDeriv10_eq_neg_normalDeriv01, normalDeriv01_point2D_eq_deriv hp]

/-- Restriction $y \mapsto p(\gamma(t), y)$ of a 2D field $p$ to the interface line
$x = \gamma(t)$. -/
def interfaceTrace (ℓ t : ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℂ) (y : ℝ) : ℂ :=
  p (point2D (interfacePos ℓ t) y)

/-- Definitional expansion of `Papers.arxiv_2205_06518.interfaceTrace`. -/
theorem interfaceTrace_def (ℓ t : ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℂ) :
    interfaceTrace ℓ t p = fun y ↦ p (point2D (interfacePos ℓ t) y) := rfl

/-- Pointwise evaluation of `interfaceTrace`. -/
@[simp, grind =] theorem interfaceTrace_apply (ℓ t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) → ℂ) (y : ℝ) :
    interfaceTrace ℓ t p y = p (point2D (interfacePos ℓ t) y) := rfl

/-- Interface Robin trace $+\mathbf{n}_{01} \cdot \nabla p + \mathcal{S}_{01}(p|_{\Sigma_{01}})$
associated with $\Sigma_{01}$. -/
def robinTrace01 (ℓ t : ℝ) (S01 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ))
    (p : EuclideanSpace ℝ (Fin 2) → ℂ) (y : ℝ) : ℂ :=
  normalDeriv01 p (point2D (interfacePos ℓ t) y) + S01 (interfaceTrace ℓ t p) y

/-- Definitional expansion of `Papers.arxiv_2205_06518.robinTrace01`. -/
theorem robinTrace01_def (ℓ t : ℝ) (S01 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ))
    (p : EuclideanSpace ℝ (Fin 2) → ℂ) :
    robinTrace01 ℓ t S01 p =
      fun y ↦ normalDeriv01 p (point2D (interfacePos ℓ t) y) + S01 (interfaceTrace ℓ t p) y := rfl

/-- Pointwise evaluation of `robinTrace01`. -/
@[simp, grind =] theorem robinTrace01_apply (ℓ t : ℝ) (S01 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ))
    (p : EuclideanSpace ℝ (Fin 2) → ℂ) (y : ℝ) :
    robinTrace01 ℓ t S01 p y =
      normalDeriv01 p (point2D (interfacePos ℓ t) y) + S01 (interfaceTrace ℓ t p) y := rfl

/-- Interface Robin trace $-\mathbf{n}_{01} \cdot \nabla p + \mathcal{S}_{10}(p|_{\Sigma_{10}})$
associated with $\Sigma_{10}$. -/
def robinTrace10 (ℓ t : ℝ) (S10 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ))
    (p : EuclideanSpace ℝ (Fin 2) → ℂ) (y : ℝ) : ℂ :=
  -normalDeriv01 p (point2D (interfacePos ℓ t) y) + S10 (interfaceTrace ℓ t p) y

/-- Definitional expansion of `Papers.arxiv_2205_06518.robinTrace10`. -/
theorem robinTrace10_def (ℓ t : ℝ) (S10 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ))
    (p : EuclideanSpace ℝ (Fin 2) → ℂ) :
    robinTrace10 ℓ t S10 p =
      fun y ↦ -normalDeriv01 p (point2D (interfacePos ℓ t) y) + S10 (interfaceTrace ℓ t p) y := rfl

/-- Pointwise evaluation of `robinTrace10`. -/
@[simp, grind =] theorem robinTrace10_apply (ℓ t : ℝ) (S10 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ))
    (p : EuclideanSpace ℝ (Fin 2) → ℂ) (y : ℝ) :
    robinTrace10 ℓ t S10 p y =
      -normalDeriv01 p (point2D (interfacePos ℓ t) y) + S10 (interfaceTrace ℓ t p) y := rfl

/-- Expressing `robinTrace10` in terms of `normalDeriv10`:
$-\mathbf{n}_{01} \cdot \nabla p + \mathcal{S}_{10}(p) =
+\mathbf{n}_{10} \cdot \nabla p + \mathcal{S}_{10}(p)$. -/
theorem robinTrace10_eq_normalDeriv10_add (ℓ t : ℝ) (S10 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ))
    (p : EuclideanSpace ℝ (Fin 2) → ℂ) (y : ℝ) :
    robinTrace10 ℓ t S10 p y =
      normalDeriv10 p (point2D (interfacePos ℓ t) y) + S10 (interfaceTrace ℓ t p) y := by
  rw [robinTrace10_apply, normalDeriv10_eq_neg_normalDeriv01]

/-- One iteration $(p_0^n, p_1^n) \mapsto (p_0^{n+1}, p_1^{n+1})$ of the parallel non-overlapping
optimized Schwarz method with transmission operators $\mathcal{S}_{01}, \mathcal{S}_{10}$. -/
def IsSchwarzStep (ℓ h t k : ℝ) (S01 S10 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ))
    (g p0Prev p1Prev p0Next p1Next : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  (∀ x ∈ openSubdomain0 ℓ h t, helmholtzOp k p0Next x = g x) ∧
    robinTrace01 ℓ t S01 p0Next = robinTrace01 ℓ t S01 p1Prev ∧
    (∀ x ∈ cavityBoundary ℓ h ∩ subdomain0 ℓ h t, p0Next x = 0) ∧
    (∀ x ∈ openSubdomain1 ℓ h t, helmholtzOp k p1Next x = g x) ∧
    robinTrace10 ℓ t S10 p1Next = robinTrace10 ℓ t S10 p0Prev ∧
    (∀ x ∈ cavityBoundary ℓ h ∩ subdomain1 ℓ h t, p1Next x = 0)

/-- Unfolding equivalence for `IsSchwarzStep`. -/
@[simp, grind =] theorem isSchwarzStep_iff (ℓ h t k : ℝ) (S01 S10 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ))
    (g p0Prev p1Prev p0Next p1Next : EuclideanSpace ℝ (Fin 2) → ℂ) :
    IsSchwarzStep ℓ h t k S01 S10 g p0Prev p1Prev p0Next p1Next ↔
      (∀ x ∈ openSubdomain0 ℓ h t, helmholtzOp k p0Next x = g x) ∧
        robinTrace01 ℓ t S01 p0Next = robinTrace01 ℓ t S01 p1Prev ∧
        (∀ x ∈ cavityBoundary ℓ h ∩ subdomain0 ℓ h t, p0Next x = 0) ∧
        (∀ x ∈ openSubdomain1 ℓ h t, helmholtzOp k p1Next x = g x) ∧
        robinTrace10 ℓ t S10 p1Next = robinTrace10 ℓ t S10 p0Prev ∧
        (∀ x ∈ cavityBoundary ℓ h ∩ subdomain1 ℓ h t, p1Next x = 0) := Iff.rfl

/-- Consistency of the parallel Schwarz scheme: for $\ell \ge 0$ and $t \in [0, 1]$, any classical
global Helmholtz cavity solution $p$ defines a stationary pair $(p, p)$ of `IsSchwarzStep`. -/
theorem IsHelmholtzCavitySolution.isSchwarzStep_self {ℓ h t k : ℝ}
    {g p : EuclideanSpace ℝ (Fin 2) → ℂ} (hℓ : 0 ≤ ℓ) (ht : t ∈ Icc (0 : ℝ) 1)
    (S01 S10 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ))
    (hp : IsHelmholtzCavitySolution ℓ h k g p) :
    IsSchwarzStep ℓ h t k S01 S10 g p p p p := by
  have hγ_lo : -ℓ / 2 ≤ interfacePos ℓ t := by rw [interfacePos_def]; nlinarith [ht.1]
  have hγ_hi : interfacePos ℓ t ≤ ℓ / 2 := by rw [interfacePos_def]; nlinarith [ht.2]
  refine ⟨fun x hx ↦ hp.2.2.1 x ⟨hx.1, hx.2.1.trans_le hγ_hi, hx.2.2.1, hx.2.2.2⟩,
    rfl, fun x hx ↦ hp.2.2.2 x hx.1,
    fun x hx ↦ hp.2.2.1 x ⟨hγ_lo.trans_lt hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩,
    rfl, fun x hx ↦ hp.2.2.2 x hx.1⟩

/-- **Interface trace and normal-derivative matching from Robin trace agreement.**
When $\mathcal{S}_{01} + \mathcal{S}_{10}$ is injective, equality of the two Robin traces at
$x = \gamma(t)$ implies equality of both the Dirichlet traces and the normal derivatives of $p_0$
and $p_1$ along the interface. -/
theorem interfaceTrace_eq_and_normalDeriv_eq_of_robinTrace_eq {ℓ t : ℝ}
    {S01 S10 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)} {p0 p1 : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hinj : Function.Injective (S01 + S10))
    (h01 : robinTrace01 ℓ t S01 p0 = robinTrace01 ℓ t S01 p1)
    (h10 : robinTrace10 ℓ t S10 p1 = robinTrace10 ℓ t S10 p0) :
    interfaceTrace ℓ t p0 = interfaceTrace ℓ t p1 ∧
      ∀ y : ℝ, normalDeriv01 p0 (point2D (interfacePos ℓ t) y) =
        normalDeriv01 p1 (point2D (interfacePos ℓ t) y) := by
  have hsum : (S01 + S10) (interfaceTrace ℓ t p0 - interfaceTrace ℓ t p1) = 0 := by
    ext y
    have hy01 := congrFun h01 y
    have hy10 := congrFun h10 y
    simp only [robinTrace01_apply, robinTrace10_apply] at hy01 hy10
    change S01 (interfaceTrace ℓ t p0 - interfaceTrace ℓ t p1) y +
        S10 (interfaceTrace ℓ t p0 - interfaceTrace ℓ t p1) y = 0
    rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply]
    linear_combination hy01 - hy10
  have htrace : interfaceTrace ℓ t p0 = interfaceTrace ℓ t p1 :=
    sub_eq_zero.1 (hinj (hsum.trans (map_zero (S01 + S10)).symm))
  refine ⟨htrace, fun y ↦ ?_⟩
  have hy01 := congrFun h01 y
  simp only [robinTrace01_apply, htrace] at hy01
  exact add_right_cancel hy01

/-- At any fixed point $(p_0, p_1)$ of `IsSchwarzStep` with $\mathcal{S}_{01} + \mathcal{S}_{10}$
injective, the interface Dirichlet traces and outward normal derivatives of $p_0$ and $p_1$ match.
-/
theorem IsSchwarzStep.interfaceTrace_eq_and_normalDeriv_eq_of_fixedPoint {ℓ h t k : ℝ}
    {S01 S10 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)} {g p0 p1 : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hinj : Function.Injective (S01 + S10))
    (hfp : IsSchwarzStep ℓ h t k S01 S10 g p0 p1 p0 p1) :
    interfaceTrace ℓ t p0 = interfaceTrace ℓ t p1 ∧
      ∀ y : ℝ, normalDeriv01 p0 (point2D (interfacePos ℓ t) y) =
        normalDeriv01 p1 (point2D (interfacePos ℓ t) y) :=
  interfaceTrace_eq_and_normalDeriv_eq_of_robinTrace_eq hinj hfp.2.1 hfp.2.2.2.2.1

/-- Concatenation of subdomain solutions $p_0$ (for $q_0 \le \gamma(t)$) and $p_1$
(for $q_0 > \gamma(t)$) across the interface $q_0 = \gamma(t)$. -/
def concatSubdomainSol (ℓ t : ℝ) (p0 p1 : EuclideanSpace ℝ (Fin 2) → ℂ)
    (q : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if q 0 ≤ interfacePos ℓ t then p0 q else p1 q

/-- Definitional expansion of `Papers.arxiv_2205_06518.concatSubdomainSol`. -/
theorem concatSubdomainSol_def (ℓ t : ℝ) (p0 p1 : EuclideanSpace ℝ (Fin 2) → ℂ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    concatSubdomainSol ℓ t p0 p1 q = if q 0 ≤ interfacePos ℓ t then p0 q else p1 q := rfl

/-- Evaluation of `concatSubdomainSol` to the left of (or on) the interface $q_0 \le \gamma(t)$. -/
@[simp] theorem concatSubdomainSol_of_le {ℓ t : ℝ} (p0 p1 : EuclideanSpace ℝ (Fin 2) → ℂ)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q 0 ≤ interfacePos ℓ t) :
    concatSubdomainSol ℓ t p0 p1 q = p0 q :=
  ite_eq_left hq

/-- Evaluation of `concatSubdomainSol` strictly to the right of the interface $q_0 > \gamma(t)$. -/
@[simp] theorem concatSubdomainSol_of_gt {ℓ t : ℝ} (p0 p1 : EuclideanSpace ℝ (Fin 2) → ℂ)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : interfacePos ℓ t < q 0) :
    concatSubdomainSol ℓ t p0 p1 q = p1 q :=
  ite_eq_right hq.not_ge

/-- On the left closed subdomain $\Omega_0$, `concatSubdomainSol ℓ t p0 p1` agrees with $p_0$. -/
theorem concatSubdomainSol_eq_p0_on_subdomain0 {ℓ h t : ℝ}
    (p0 p1 : EuclideanSpace ℝ (Fin 2) → ℂ) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ subdomain0 ℓ h t) :
    concatSubdomainSol ℓ t p0 p1 q = p0 q :=
  concatSubdomainSol_of_le p0 p1 hq.2.1

/-- When $p_0$ and $p_1$ have matching interface traces, `concatSubdomainSol ℓ t p0 p1` agrees with
$p_1$ on the entire right closed subdomain $\Omega_1$ (including $\Sigma_{10}$). -/
theorem concatSubdomainSol_eq_p1_on_subdomain1 {ℓ h t : ℝ}
    {p0 p1 : EuclideanSpace ℝ (Fin 2) → ℂ}
    (htrace : interfaceTrace ℓ t p0 = interfaceTrace ℓ t p1)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ subdomain1 ℓ h t) :
    concatSubdomainSol ℓ t p0 p1 q = p1 q := by
  by_cases hle : q 0 ≤ interfacePos ℓ t
  · rw [concatSubdomainSol_of_le p0 p1 hle]
    have hqp : q = point2D (interfacePos ℓ t) (q 1) := by
      rw [← le_antisymm hle hq.1, eta_point2D]
    rw [hqp]; exact congrFun htrace (q 1)
  · exact concatSubdomainSol_of_gt p0 p1 (lt_of_not_ge hle)

/-- Continuity of `concatSubdomainSol` on the closed cavity $\Omega$ when $p_0 \in C(\Omega_0)$,
$p_1 \in C(\Omega_1)$, and their interface traces agree. -/
theorem continuousOn_concatSubdomainSol {ℓ h t : ℝ} {p0 p1 : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hℓ : 0 ≤ ℓ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hp0 : ContinuousOn p0 (subdomain0 ℓ h t))
    (hp1 : ContinuousOn p1 (subdomain1 ℓ h t))
    (htrace : interfaceTrace ℓ t p0 = interfaceTrace ℓ t p1) :
    ContinuousOn (concatSubdomainSol ℓ t p0 p1) (cavityDomain ℓ h) := by
  rw [cavityDomain_eq_subdomain0_union_subdomain1 hℓ ht]
  exact ContinuousOn.union_of_isClosed
    (hp0.congr fun _ hq ↦ concatSubdomainSol_eq_p0_on_subdomain0 p0 p1 hq)
    (hp1.congr fun _ hq ↦ concatSubdomainSol_eq_p1_on_subdomain1 htrace hq)
    (isClosed_subdomain0 ℓ h t) (isClosed_subdomain1 ℓ h t)

/-- Boundary vanishing of `concatSubdomainSol` on $\Gamma$ when $p_0$ vanishes on
$\Gamma \cap \Omega_0$ and $p_1$ vanishes on $\Gamma \cap \Omega_1$. -/
theorem concatSubdomainSol_eq_zero_on_cavityBoundary {ℓ h t : ℝ}
    {p0 p1 : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hℓ : 0 ≤ ℓ) (hh : 0 ≤ h) (ht : t ∈ Icc (0 : ℝ) 1)
    (hbc0 : ∀ x ∈ cavityBoundary ℓ h ∩ subdomain0 ℓ h t, p0 x = 0)
    (hbc1 : ∀ x ∈ cavityBoundary ℓ h ∩ subdomain1 ℓ h t, p1 x = 0) :
    ∀ x ∈ cavityBoundary ℓ h, concatSubdomainSol ℓ t p0 p1 x = 0 := by
  intro x hx
  have hx_dom : x ∈ subdomain0 ℓ h t ∪ subdomain1 ℓ h t := by
    rw [← cavityDomain_eq_subdomain0_union_subdomain1 hℓ ht,
      ← openCavity_union_cavityBoundary hℓ hh]
    exact Or.inr hx
  by_cases hle : x 0 ≤ interfacePos ℓ t
  · rw [concatSubdomainSol_of_le p0 p1 hle]
    rcases hx_dom with hx0 | hx1
    · exact hbc0 x ⟨hx, hx0⟩
    · have hγ_lo : -ℓ / 2 ≤ interfacePos ℓ t := by rw [interfacePos_def]; nlinarith [ht.1]
      have hx0_eq : x 0 = interfacePos ℓ t := le_antisymm hle hx1.1
      exact hbc0 x ⟨hx, ⟨by linarith, hle, hx1.2.2.1, hx1.2.2.2⟩⟩
  · rw [concatSubdomainSol_of_gt p0 p1 (lt_of_not_ge hle)]
    rcases hx_dom with hx0 | hx1
    · exact absurd hx0.2.1 hle
    · exact hbc1 x ⟨hx, hx1⟩

/-- Concatenated pair of interface Robin data
$\mathbf{d} = (+\mathbf{n}_{01}\cdot\nabla p_0 + \mathcal{S}_{01}(p_0),
-\mathbf{n}_{01}\cdot\nabla p_1 + \mathcal{S}_{10}(p_1))$ at $(\Sigma_{01}, \Sigma_{10})$. -/
def interfaceRobinPair (ℓ t : ℝ) (S01 S10 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ))
    (p0 p1 : EuclideanSpace ℝ (Fin 2) → ℂ) : (ℝ → ℂ) × (ℝ → ℂ) :=
  (robinTrace01 ℓ t S01 p0, robinTrace10 ℓ t S10 p1)

/-- Definitional expansion of `Papers.arxiv_2205_06518.interfaceRobinPair`. -/
theorem interfaceRobinPair_def (ℓ t : ℝ) (S01 S10 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ))
    (p0 p1 : EuclideanSpace ℝ (Fin 2) → ℂ) :
    interfaceRobinPair ℓ t S01 S10 p0 p1 =
      (robinTrace01 ℓ t S01 p0, robinTrace10 ℓ t S10 p1) := rfl

/-- First component of `interfaceRobinPair`. -/
@[simp] theorem fst_interfaceRobinPair (ℓ t : ℝ) (S01 S10 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ))
    (p0 p1 : EuclideanSpace ℝ (Fin 2) → ℂ) :
    (interfaceRobinPair ℓ t S01 S10 p0 p1).1 = robinTrace01 ℓ t S01 p0 := rfl

/-- Second component of `interfaceRobinPair`. -/
@[simp] theorem snd_interfaceRobinPair (ℓ t : ℝ) (S01 S10 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ))
    (p0 p1 : EuclideanSpace ℝ (Fin 2) → ℂ) :
    (interfaceRobinPair ℓ t S01 S10 p0 p1).2 = robinTrace10 ℓ t S10 p1 := rfl

/-- **Substructured fixed-point linear system equivalence.**
An interface vector $\mathbf{d}$ solves $(\mathcal{I} - \mathcal{A})\mathbf{d} = \mathbf{b}$ if
and only if $\mathbf{d} = \mathcal{A}\mathbf{d} + \mathbf{b}$. -/
theorem substructured_fixedPoint_iff {R : Type*} [Ring R] {D : Type*} [AddCommGroup D]
    [Module R D] (opA : D →ₗ[R] D) (b d : D) :
    (LinearMap.id - opA : D →ₗ[R] D) d = b ↔ d = opA d + b := by
  rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_iff_eq_add', add_comm]

/-- Error propagation identity for the affine fixed-point iteration
$\mathbf{d} \mapsto \mathcal{A}\mathbf{d} + \mathbf{b}$ relative to any solution $\mathbf{d}_*$ of
$(\mathcal{I} - \mathcal{A})\mathbf{d}_* = \mathbf{b}$. -/
theorem substructured_error_step {R : Type*} [Ring R] {D : Type*} [AddCommGroup D]
    [Module R D] (opA : D →ₗ[R] D) {b dSol : D}
    (hSol : (LinearMap.id - opA : D →ₗ[R] D) dSol = b) (d : D) :
    (opA d + b) - dSol = opA (d - dSol) := by
  have hb : b = dSol - opA dSol := by rw [← hSol, LinearMap.sub_apply, LinearMap.id_apply]
  rw [hb, map_sub]; abel

end SchwarzMethod

/-! ### 4. Transverse sine Fourier modes and reduction to 1D mode Schwarz system -/

section FourierModeReduction

/-- The $m$-th transverse sine Fourier frequency $s_m = m \pi / h$ along $y \in [0, h]$. -/
def fourierModeFreq (h : ℝ) (m : ℕ) : ℝ := (m : ℝ) * Real.pi / h

/-- Definitional expansion of `Papers.arxiv_2205_06518.fourierModeFreq`. -/
theorem fourierModeFreq_def (h : ℝ) (m : ℕ) :
    fourierModeFreq h m = (m : ℝ) * Real.pi / h := rfl

/-- For $h > 0$ and $m \ge 1$, the transverse sine frequency $m\pi / h$ is strictly positive. -/
theorem fourierModeFreq_pos {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m) :
    0 < fourierModeFreq h m := by
  rw [fourierModeFreq_def]; have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm; positivity

/-- The set $\mathbb{S} = \{m\pi/h \mid m \in \mathbb{N},\, m \ge 1\}$ of admissible transverse
sine Fourier frequencies on $[0, h]$. -/
def fourierFreqSet (h : ℝ) : Set ℝ :=
  {s : ℝ | ∃ m : ℕ, 0 < m ∧ s = fourierModeFreq h m}

/-- Definitional expansion of `Papers.arxiv_2205_06518.fourierFreqSet`. -/
theorem fourierFreqSet_def (h : ℝ) :
    fourierFreqSet h = {s : ℝ | ∃ m : ℕ, 0 < m ∧ s = fourierModeFreq h m} := rfl

/-- Membership characterization for `fourierFreqSet`. -/
@[simp, grind =] theorem mem_fourierFreqSet_iff (h s : ℝ) :
    s ∈ fourierFreqSet h ↔ ∃ m : ℕ, 0 < m ∧ s = fourierModeFreq h m := Iff.rfl

/-- Every frequency `fourierModeFreq h m` with $m \ge 1$ belongs to `fourierFreqSet h`. -/
theorem fourierModeFreq_mem_fourierFreqSet (h : ℝ) {m : ℕ} (hm : 0 < m) :
    fourierModeFreq h m ∈ fourierFreqSet h := ⟨m, hm, rfl⟩

/-- Single transverse sine wave mode $(x, y) \mapsto \widehat{p}(x) \sin(s y)$ with longitudinal
profile $\widehat{p} : \mathbb{R} \to \mathbb{C}$ and transverse frequency $s \in \mathbb{R}$. -/
def sineWaveMode (s : ℝ) (pHat : ℝ → ℂ) (q : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  pHat (q 0) * Complex.ofReal (Real.sin (s * q 1))

/-- Definitional expansion of `Papers.arxiv_2205_06518.sineWaveMode`. -/
theorem sineWaveMode_def (s : ℝ) (pHat : ℝ → ℂ) :
    sineWaveMode s pHat = fun q ↦ pHat (q 0) * Complex.ofReal (Real.sin (s * q 1)) := rfl

/-- Pointwise evaluation of `sineWaveMode`. -/
@[simp, grind =] theorem sineWaveMode_apply (s : ℝ) (pHat : ℝ → ℂ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    sineWaveMode s pHat q = pHat (q 0) * Complex.ofReal (Real.sin (s * q 1)) := rfl

/-- Evaluation of `Papers.arxiv_2205_06518.sineWaveMode` on `point2D x y`. -/
theorem sineWaveMode_point2D (s : ℝ) (pHat : ℝ → ℂ) (x y : ℝ) :
    sineWaveMode s pHat (point2D x y) = pHat x * Complex.ofReal (Real.sin (s * y)) := rfl

/-- Finite sine Fourier partial sum $\sum_{m=1}^N \widehat{p}_m(x) \sin(m\pi y / h)$. -/
def finiteSineExpansion (h : ℝ) (N : ℕ) (pHat : ℕ → ℝ → ℂ)
    (q : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ m ∈ Finset.Icc 1 N, sineWaveMode (fourierModeFreq h m) (pHat m) q

/-- Definitional expansion of `Papers.arxiv_2205_06518.finiteSineExpansion`. -/
theorem finiteSineExpansion_def (h : ℝ) (N : ℕ) (pHat : ℕ → ℝ → ℂ) :
    finiteSineExpansion h N pHat =
      fun q ↦ ∑ m ∈ Finset.Icc 1 N, sineWaveMode (fourierModeFreq h m) (pHat m) q := rfl

/-- Pointwise evaluation of `finiteSineExpansion`. -/
@[simp] theorem finiteSineExpansion_apply (h : ℝ) (N : ℕ) (pHat : ℕ → ℝ → ℂ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    finiteSineExpansion h N pHat q =
      ∑ m ∈ Finset.Icc 1 N, sineWaveMode (fourierModeFreq h m) (pHat m) q := rfl

/-- **Automatic horizontal-wall Dirichlet boundary condition for transverse sine modes.**
For every $s \in \mathbb{S}$, `sineWaveMode s pHat` vanishes identically on
$\Gamma_w = [-\ell/2, \ell/2] \times \{0, h\}$. -/
theorem sineWaveMode_eq_zero_on_horizWalls {ℓ h s : ℝ} (hs : s ∈ fourierFreqSet h)
    (pHat : ℝ → ℂ) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ horizWalls ℓ h) :
    sineWaveMode s pHat q = 0 := by
  obtain ⟨m, _, rfl⟩ := hs
  rw [sineWaveMode_apply]
  rcases hq.2.2 with hq0 | hqh
  · simp [hq0]
  · rw [hqh]
    by_cases hh : h = 0
    · simp [hh]
    · rw [fourierModeFreq_def, div_mul_cancel₀ _ hh, Real.sin_nat_mul_pi, Complex.ofReal_zero,
        mul_zero]

/-- Every finite transverse sine expansion vanishes identically on the horizontal walls
$\Gamma_w = [-\ell/2, \ell/2] \times \{0, h\}$. -/
theorem finiteSineExpansion_eq_zero_on_horizWalls {ℓ h : ℝ} (N : ℕ) (pHat : ℕ → ℝ → ℂ)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ horizWalls ℓ h) :
    finiteSineExpansion h N pHat q = 0 := by
  rw [finiteSineExpansion_apply]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm_pos : 0 < m := Nat.succ_le_iff.1 (Finset.mem_Icc.1 hm).1
  exact sineWaveMode_eq_zero_on_horizWalls (fourierModeFreq_mem_fourierFreqSet h hm_pos) (pHat m) hq

/-- **Exact PDE-to-ODE reduction of the 2D Helmholtz operator on transverse sine modes.**
For any $C^2$ longitudinal profile $\widehat{p} : \mathbb{R} \to \mathbb{C}$,
$(\Delta + k^2)(\widehat{p}(x)\sin(s y)) =
(\widehat{p}''(x) + (k^2 - s^2)\widehat{p}(x)) \sin(s y)$. -/
theorem helmholtzOp_sineWaveMode {k s : ℝ} {pHat : ℝ → ℂ} (hp : ContDiff ℝ 2 pHat)
    (x y : ℝ) :
    helmholtzOp k (sineWaveMode s pHat) (point2D x y) =
      (deriv (deriv pHat) x + ((k : ℂ) ^ 2 - (s : ℂ) ^ 2) * pHat x) *
        Complex.ofReal (Real.sin (s * y)) := by
  let v : ℝ → ℂ := fun t ↦ Complex.ofReal (Real.sin (s * t))
  have hv : ContDiff ℝ 2 v :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hdv1 : ∀ t : ℝ, deriv v t = Complex.ofReal (s * Real.cos (s * t)) := fun t ↦ by
    have hreal : HasDerivAt (fun r : ℝ ↦ Real.sin (s * r)) (s * Real.cos (s * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul s).sin
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hreal).deriv
  have hdv2 : deriv (deriv v) y = -(s : ℂ) ^ 2 * Complex.ofReal (Real.sin (s * y)) := by
    rw [funext hdv1]
    have hreal : HasDerivAt (fun r : ℝ ↦ s * Real.cos (s * r))
        (-(s ^ 2 * Real.sin (s * y))) y := by
      convert (((hasDerivAt_id' y).const_mul s).cos).const_mul s using 1
      ring
    have hc := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hreal).deriv
    change deriv (fun t : ℝ ↦ Complex.ofReal (s * Real.cos (s * t))) y =
      Complex.ofReal (-(s ^ 2 * Real.sin (s * y))) at hc
    rw [hc]; push_cast; ring
  rw [helmholtzOp_def, sineWaveMode_def, laplacian_point2D_mul hp hv x y, hdv2]
  simp only [v, point2D_zero, point2D_one]; ring

/-- Horizontal outward normal derivative of a transverse sine wave mode:
$\mathbf{n}_{01} \cdot \nabla(\widehat{p}(x)\sin(sy)) = \widehat{p}'(x)\sin(sy)$. -/
theorem normalDeriv01_sineWaveMode {s : ℝ} {pHat : ℝ → ℂ} {x y : ℝ}
    (hp : DifferentiableAt ℝ pHat x) :
    normalDeriv01 (sineWaveMode s pHat) (point2D x y) =
      deriv pHat x * Complex.ofReal (Real.sin (s * y)) := by
  have hc1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) (point2D x y) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hdiff_sin : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ Complex.ofReal (Real.sin (s * q 1))) (point2D x y) :=
    Complex.ofRealCLM.differentiableAt.comp (point2D x y)
      (Real.differentiable_sin.differentiableAt.comp (point2D x y) (hc1.const_mul s))
  have hdiff_p : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ pHat (q 0)) (point2D x y) :=
    hp.comp (point2D x y) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  rw [sineWaveMode_def, normalDeriv01_point2D_eq_deriv (hdiff_p.fun_mul hdiff_sin)]
  simp only [point2D_zero, point2D_one]
  exact (((hp.hasDerivAt).mul
    (hasDerivAt_const x (Complex.ofReal (Real.sin (s * y))))).deriv).trans (by ring)

/-- Intrinsic one-dimensional Fourier-mode Helmholtz ODE
$u''(x) + (k^2 - s^2) u(x) = 0$ on a real subset $I \subseteq \mathbb{R}$, formulated via
`ContDiffOn ℝ 2 u I` and `iteratedDerivWithin 2 u I` so it depends solely on $u|_I$. -/
def IsModeHelmholtzODE (k s : ℝ) (I : Set ℝ) (u : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 2 u I ∧
    ∀ x ∈ I, iteratedDerivWithin 2 u I x + ((k : ℂ) ^ 2 - (s : ℂ) ^ 2) * u x = 0

/-- Unfolding equivalence for `IsModeHelmholtzODE`. -/
@[simp, grind =] theorem isModeHelmholtzODE_iff (k s : ℝ) (I : Set ℝ) (u : ℝ → ℂ) :
    IsModeHelmholtzODE k s I u ↔
      ContDiffOn ℝ 2 u I ∧
        ∀ x ∈ I, iteratedDerivWithin 2 u I x + ((k : ℂ) ^ 2 - (s : ℂ) ^ 2) * u x = 0 := Iff.rfl

/-- On a nondegenerate closed interval $[a, b]$ ($a < b$), `derivWithin` agrees with global `deriv`
for every globally differentiable function $u : \mathbb{R} \to \mathbb{C}$. -/
theorem derivWithin_Icc_eq_deriv {a b : ℝ} (hab : a < b) {u : ℝ → ℂ}
    (hu : Differentiable ℝ u) {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin u (Icc a b) x = deriv u x :=
  (hu x).derivWithin (uniqueDiffOn_Icc hab x hx)

/-- On a nondegenerate closed interval $[a, b]$ ($a < b$), `iteratedDerivWithin 2` agrees with
`deriv (deriv u)` for every globally $C^2$ function $u : \mathbb{R} \to \mathbb{C}$. -/
theorem iteratedDerivWithin_two_Icc_eq_deriv_deriv {a b : ℝ} (hab : a < b) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) {x : ℝ} (hx : x ∈ Icc a b) :
    iteratedDerivWithin 2 u (Icc a b) x = deriv (deriv u) x := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hu.contDiffAt hx,
    iteratedDeriv_eq_iterate]; rfl

/-- Bridge from a global $C^2$ solution of $u''(x) + (k^2 - s^2) u(x) = 0$ on $[a, b]$ ($a < b$)
to the intrinsic interval predicate `IsModeHelmholtzODE k s (Icc a b) u`. -/
theorem isModeHelmholtzODE_of_contDiff {k s a b : ℝ} (hab : a < b) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u)
    (hode : ∀ x ∈ Icc a b, deriv (deriv u) x + ((k : ℂ) ^ 2 - (s : ℂ) ^ 2) * u x = 0) :
    IsModeHelmholtzODE k s (Icc a b) u :=
  ⟨hu.contDiffOn, fun x hx ↦ by
    rw [iteratedDerivWithin_two_Icc_eq_deriv_deriv hab hu hx]; exact hode x hx⟩

private lemma isModeHelmholtzODE_Icc_of_Ioo {k s a b : ℝ} (hab : a < b) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u)
    (hopen : ∀ x ∈ Ioo a b, deriv (deriv u) x + ((k : ℂ) ^ 2 - (s : ℂ) ^ 2) * u x = 0) :
    IsModeHelmholtzODE k s (Icc a b) u := by
  have hdd : Continuous (deriv (deriv u)) := by
    have h2 : Continuous (iteratedDeriv 2 u) := hu.continuous_iteratedDeriv 2 le_rfl
    have heq : iteratedDeriv 2 u = deriv (deriv u) := by
      ext x; rw [iteratedDeriv_eq_iterate]; rfl
    rwa [heq] at h2
  have hcont : Continuous (fun x ↦ deriv (deriv u) x + ((k : ℂ) ^ 2 - (s : ℂ) ^ 2) * u x) :=
    hdd.add (continuous_const.mul hu.continuous)
  have heq : EqOn (fun x ↦ deriv (deriv u) x + ((k : ℂ) ^ 2 - (s : ℂ) ^ 2) * u x) 0
      (closure (Ioo a b)) :=
    EqOn.closure hopen hcont continuous_const
  rw [closure_Ioo hab.ne] at heq
  exact isModeHelmholtzODE_of_contDiff hab hu heq

/-- One iteration $(\widehat{p}_0^n, \widehat{p}_1^n) \mapsto
(\widehat{p}_0^{n+1}, \widehat{p}_1^{n+1})$ of the 1D Fourier-mode non-overlapping Schwarz scheme
at frequency $s$ with transmission symbols $\lambda_{01}, \lambda_{10} \in \mathbb{C}$, formulated
intrinsically on $[-\ell/2, \gamma(t)]$ and $[\gamma(t), \ell/2]$. -/
def IsFourierModeSchwarzStep (ℓ t k s : ℝ) (lam01 lam10 : ℂ)
    (u0Prev u1Prev u0Next u1Next : ℝ → ℂ) : Prop :=
  IsModeHelmholtzODE k s (Icc (-ℓ / 2) (interfacePos ℓ t)) u0Next ∧
    derivWithin u0Next (Icc (-ℓ / 2) (interfacePos ℓ t)) (interfacePos ℓ t) +
        lam01 * u0Next (interfacePos ℓ t) =
      derivWithin u1Prev (Icc (interfacePos ℓ t) (ℓ / 2)) (interfacePos ℓ t) +
        lam01 * u1Prev (interfacePos ℓ t) ∧
    u0Next (-ℓ / 2) = 0 ∧
    IsModeHelmholtzODE k s (Icc (interfacePos ℓ t) (ℓ / 2)) u1Next ∧
    -derivWithin u1Next (Icc (interfacePos ℓ t) (ℓ / 2)) (interfacePos ℓ t) +
        lam10 * u1Next (interfacePos ℓ t) =
      -derivWithin u0Prev (Icc (-ℓ / 2) (interfacePos ℓ t)) (interfacePos ℓ t) +
        lam10 * u0Prev (interfacePos ℓ t) ∧
    u1Next (ℓ / 2) = 0

/-- Unfolding equivalence for `IsFourierModeSchwarzStep`. -/
@[simp, grind =] theorem isFourierModeSchwarzStep_iff (ℓ t k s : ℝ) (lam01 lam10 : ℂ)
    (u0Prev u1Prev u0Next u1Next : ℝ → ℂ) :
    IsFourierModeSchwarzStep ℓ t k s lam01 lam10 u0Prev u1Prev u0Next u1Next ↔
      IsModeHelmholtzODE k s (Icc (-ℓ / 2) (interfacePos ℓ t)) u0Next ∧
        derivWithin u0Next (Icc (-ℓ / 2) (interfacePos ℓ t)) (interfacePos ℓ t) +
            lam01 * u0Next (interfacePos ℓ t) =
          derivWithin u1Prev (Icc (interfacePos ℓ t) (ℓ / 2)) (interfacePos ℓ t) +
            lam01 * u1Prev (interfacePos ℓ t) ∧
        u0Next (-ℓ / 2) = 0 ∧
        IsModeHelmholtzODE k s (Icc (interfacePos ℓ t) (ℓ / 2)) u1Next ∧
        -derivWithin u1Next (Icc (interfacePos ℓ t) (ℓ / 2)) (interfacePos ℓ t) +
            lam10 * u1Next (interfacePos ℓ t) =
          -derivWithin u0Prev (Icc (-ℓ / 2) (interfacePos ℓ t)) (interfacePos ℓ t) +
            lam10 * u0Prev (interfacePos ℓ t) ∧
        u1Next (ℓ / 2) = 0 := Iff.rfl

/-- **Exact equivalence between the 2D Schwarz step and the 1D Fourier-mode Schwarz step.**
For $\ell > 0$, $h > 0$, $t \in (0, 1)$, $s \in \mathbb{S}$, and globally $C^2$ mode profiles, if
the transmission operators $\mathcal{S}_{01}, \mathcal{S}_{10}$ act on $y \mapsto \sin(s y)$ with
symbols $\lambda_{01}, \lambda_{10}$, then the 2D homogeneous Schwarz step holds on the transverse
sine modes if and only if the 1D mode Schwarz step holds. -/
theorem isSchwarzStep_sineWaveMode_iff_isFourierModeSchwarzStep {ℓ h t k s : ℝ}
    {S01 S10 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)} {lam01 lam10 : ℂ}
    {u0Prev u1Prev u0Next u1Next : ℝ → ℂ}
    (hℓ : 0 < ℓ) (hh : 0 < h) (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ fourierFreqSet h)
    (hu0P : ContDiff ℝ 2 u0Prev) (hu1P : ContDiff ℝ 2 u1Prev)
    (hu0N : ContDiff ℝ 2 u0Next) (hu1N : ContDiff ℝ 2 u1Next)
    (hS01 : S01 (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ lam01 * Complex.ofReal (Real.sin (s * y)))
    (hS10 : S10 (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ lam10 * Complex.ofReal (Real.sin (s * y))) :
    IsSchwarzStep ℓ h t k S01 S10 0
        (sineWaveMode s u0Prev) (sineWaveMode s u1Prev)
        (sineWaveMode s u0Next) (sineWaveMode s u1Next) ↔
      IsFourierModeSchwarzStep ℓ t k s lam01 lam10 u0Prev u1Prev u0Next u1Next := by
  let γ := interfacePos ℓ t
  have hγ_lo : -ℓ / 2 < γ := by dsimp [γ]; rw [interfacePos_def]; nlinarith [ht.1]
  have hγ_hi : γ < ℓ / 2 := by dsimp [γ]; rw [interfacePos_def]; nlinarith [ht.2]
  have htr : ∀ u : ℝ → ℂ, interfaceTrace ℓ t (sineWaveMode s u) =
      u γ • (fun y : ℝ ↦ Complex.ofReal (Real.sin (s * y))) := fun u ↦ by
    ext y; simp [γ, interfaceTrace_apply, sineWaveMode_apply]
  have hrob01 : ∀ {u : ℝ → ℂ}, Differentiable ℝ u → ∀ y : ℝ,
      robinTrace01 ℓ t S01 (sineWaveMode s u) y =
        (deriv u γ + lam01 * u γ) * Complex.ofReal (Real.sin (s * y)) := fun {u} hdu y ↦ by
    rw [robinTrace01_apply, normalDeriv01_sineWaveMode (hdu γ), htr u, map_smul, hS01,
      Pi.smul_apply, smul_eq_mul]; ring
  have hrob10 : ∀ {u : ℝ → ℂ}, Differentiable ℝ u → ∀ y : ℝ,
      robinTrace10 ℓ t S10 (sineWaveMode s u) y =
        (-deriv u γ + lam10 * u γ) * Complex.ofReal (Real.sin (s * y)) := fun {u} hdu y ↦ by
    rw [robinTrace10_apply, normalDeriv01_sineWaveMode (hdu γ), htr u, map_smul, hS10,
      Pi.smul_apply, smul_eq_mul]; ring
  have hd0P : Differentiable ℝ u0Prev := hu0P.differentiable (by norm_num)
  have hd1P : Differentiable ℝ u1Prev := hu1P.differentiable (by norm_num)
  have hd0N : Differentiable ℝ u0Next := hu0N.differentiable (by norm_num)
  have hd1N : Differentiable ℝ u1Next := hu1N.differentiable (by norm_num)
  refine ⟨fun hstep ↦ ?_, fun hmode ↦ ?_⟩
  · rcases hstep with ⟨hpde0, htr0, hbc0, hpde1, htr1, hbc1⟩
    obtain ⟨m, hm_pos, hsm⟩ := hs
    let y₀ : ℝ := h / (2 * (m : ℝ))
    have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm_pos
    have hy₀_pos : 0 < y₀ := by dsimp [y₀]; positivity
    have hy₀_lt : y₀ < h := by
      have hle : h / (2 * (m : ℝ)) ≤ h / 2 :=
        div_le_div_of_nonneg_left hh.le two_pos (by linarith)
      linarith
    have hsin_y₀ : Complex.ofReal (Real.sin (s * y₀)) = (1 : ℂ) := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
      have harg : s * y₀ = Real.pi / 2 := by
        rw [hsm, fourierModeFreq_def]; dsimp [y₀]; field_simp [hh.ne', hm_ne]
      rw [harg, Real.sin_pi_div_two, Complex.ofReal_one]
    refine ⟨isModeHelmholtzODE_Icc_of_Ioo hγ_lo hu0N (fun x hx ↦ ?_), ?_, ?_,
      isModeHelmholtzODE_Icc_of_Ioo hγ_hi hu1N (fun x hx ↦ ?_), ?_, ?_⟩
    · have h0 := hpde0 (point2D x y₀) ⟨hx.1, hx.2, hy₀_pos, hy₀_lt⟩
      rwa [helmholtzOp_sineWaveMode hu0N x y₀, hsin_y₀, mul_one, Pi.zero_apply] at h0
    · rw [derivWithin_Icc_eq_deriv hγ_lo hd0N ⟨hγ_lo.le, le_rfl⟩,
        derivWithin_Icc_eq_deriv hγ_hi hd1P ⟨le_rfl, hγ_hi.le⟩]
      have hy := congrFun htr0 y₀
      rwa [hrob01 hd0N y₀, hrob01 hd1P y₀, hsin_y₀, mul_one, mul_one] at hy
    · have h0 := hbc0 (point2D (-ℓ / 2) y₀)
        ⟨Or.inl (Or.inl ⟨rfl, hy₀_pos.le, hy₀_lt.le⟩), ⟨le_rfl, hγ_lo.le, hy₀_pos.le, hy₀_lt.le⟩⟩
      rwa [sineWaveMode_point2D, hsin_y₀, mul_one] at h0
    · have h0 := hpde1 (point2D x y₀) ⟨hx.1, hx.2, hy₀_pos, hy₀_lt⟩
      rwa [helmholtzOp_sineWaveMode hu1N x y₀, hsin_y₀, mul_one, Pi.zero_apply] at h0
    · rw [derivWithin_Icc_eq_deriv hγ_hi hd1N ⟨le_rfl, hγ_hi.le⟩,
        derivWithin_Icc_eq_deriv hγ_lo hd0P ⟨hγ_lo.le, le_rfl⟩]
      have hy := congrFun htr1 y₀
      rwa [hrob10 hd1N y₀, hrob10 hd0P y₀, hsin_y₀, mul_one, mul_one] at hy
    · have h0 := hbc1 (point2D (ℓ / 2) y₀)
        ⟨Or.inr ⟨rfl, hy₀_pos.le, hy₀_lt.le⟩, ⟨hγ_hi.le, le_rfl, hy₀_pos.le, hy₀_lt.le⟩⟩
      rwa [sineWaveMode_point2D, hsin_y₀, mul_one] at h0
  · rcases hmode with ⟨hode0, htr0, hbnd0, hode1, htr1, hbnd1⟩
    refine ⟨fun q hq ↦ ?_, ?_, fun q ⟨hbq, hsq⟩ ↦ ?_, fun q hq ↦ ?_, ?_, fun q ⟨hbq, hsq⟩ ↦ ?_⟩
    · rw [← eta_point2D q, helmholtzOp_sineWaveMode hu0N (q 0) (q 1)]
      have hqx : q 0 ∈ Icc (-ℓ / 2) γ := ⟨hq.1.le, hq.2.1.le⟩
      have h0 := hode0.2 (q 0) hqx
      rw [iteratedDerivWithin_two_Icc_eq_deriv_deriv hγ_lo hu0N hqx] at h0
      rw [h0, zero_mul, Pi.zero_apply]
    · ext y
      rw [hrob01 hd0N y, hrob01 hd1P y,
        ← derivWithin_Icc_eq_deriv hγ_lo hd0N ⟨hγ_lo.le, le_rfl⟩,
        ← derivWithin_Icc_eq_deriv hγ_hi hd1P ⟨le_rfl, hγ_hi.le⟩, htr0]
    · rcases hbq with (hl | hw) | hr
      · simp [sineWaveMode_apply, hl.1, hbnd0]
      · exact sineWaveMode_eq_zero_on_horizWalls hs u0Next hw
      · linarith [hr.1, hsq.2.1, hγ_hi]
    · rw [← eta_point2D q, helmholtzOp_sineWaveMode hu1N (q 0) (q 1)]
      have hqx : q 0 ∈ Icc γ (ℓ / 2) := ⟨hq.1.le, hq.2.1.le⟩
      have h0 := hode1.2 (q 0) hqx
      rw [iteratedDerivWithin_two_Icc_eq_deriv_deriv hγ_hi hu1N hqx] at h0
      rw [h0, zero_mul, Pi.zero_apply]
    · ext y
      rw [hrob10 hd1N y, hrob10 hd0P y,
        ← derivWithin_Icc_eq_deriv hγ_hi hd1N ⟨le_rfl, hγ_hi.le⟩,
        ← derivWithin_Icc_eq_deriv hγ_lo hd0P ⟨hγ_lo.le, le_rfl⟩, htr1]
    · rcases hbq with (hl | hw) | hr
      · linarith [hl.1, hsq.1, hγ_lo]
      · exact sineWaveMode_eq_zero_on_horizWalls hs u1Next hw
      · simp [sineWaveMode_apply, hr.1, hbnd1]

end FourierModeReduction

end Papers.arxiv_2205_06518

end
