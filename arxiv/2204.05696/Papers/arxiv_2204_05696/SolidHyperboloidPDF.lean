module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Yuan Xu, "Positive definite
   functions on a regular domain", arXiv:2204.05696v3, https://arxiv.org/abs/2204.05696, DOI:
   https://doi.org/10.1093/imanum/drae074. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05696.HyperbolicSurface

import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Solid Hyperboloid Geometry, Positive Definite Functions, and Counterexamples

Formalizes Section 4.3 (first part) of Buhmann and Xu, *Positive definite functions on a regular
domain* (`arXiv:2204.05696v3`, `main.tex`, lines 820--865), under
standard Lean axioms: the solid hyperboloid ${}_\varrho\mathbb{X}^{d+1}$, its closed and open
upper/lower sheets ${}_\varrho\mathbb{X}_{\pm}^{d+1}$ and $\mathring{\mathbb{X}}_{\pm}^{d+1}$
(including the apex behavior at $\varrho = 0$), geodesic distance and dimension-corrected isometric
bijections to $\mathbb{S}^{d+1}_{d+1,+}$, compiling counterexamples to `\label{thm:PDF-X}`, and
sharp repaired $\Phi$ and $\mathrm{S}\Phi$ characterizations at the true Gegenbauer parameter
$\lambda = d / 2$.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2204.05696»`:

* `solidHyperboloid`, `upperSolidHyperboloid`, `lowerSolidHyperboloid`,
  `openUpperSolidHyperboloid`, `openLowerSolidHyperboloid`, `solidHyperboloid_eq_union`,
  `disjoint_upper_lowerSolidHyperboloid`, `apex_mem_solidHyperboloid`,
  `apex_notMem_solidHyperboloid_signPos`, `apex_notMem_solidHyperboloid_signNeg`.
* `solidHyperboloidCosDist`, `solidHyperboloidDist`, `solidHyperboloidCosDist_mem_Icc`,
  `cos_solidHyperboloidDist`, `distCosMatrix_solidHyperboloidDist_eq`,
  `sphereToSolidHyperboloid`, `sphereToSolidHyperboloid_fst_apply`,
  `sphereToSolidHyperboloid_snd`, `upperSolidHyperboloidEquiv`, `lowerSolidHyperboloidEquiv`,
  `openUpperSolidHyperboloidEquiv`, `openLowerSolidHyperboloidEquiv`.
* `not_isPosDefOnDomain_upperSolidHyperboloid_gegenbauer_half_two`,
  `not_isStrictlyPosDefOnDomain_upperSolidHyperboloid_param_zero`,
  `not_isStrictlyPosDefOnDomain_cosh_upperSolidHyperboloid`,
  `isPosDefOnDomain_upperSolidHyperboloid_of_gegenbauerCoeff_nonneg`,
  `isPosDefOnDomain_lowerSolidHyperboloid_of_gegenbauerCoeff_nonneg`,
  `isPosDefOnDistDomain_upperSolidHyperboloid_of_gegenbauerCoeff_nonneg`,
  `isPosDefOnDistDomain_lowerSolidHyperboloid_of_gegenbauerCoeff_nonneg`,
  `isPosDefOnDomain_upperSolidHyperboloid_of_hasSum`,
  `isPosDefOnDomain_lowerSolidHyperboloid_of_hasSum`,
  `isStrictlyPosDefOnDomain_openUpperSolidHyperboloid_iff`,
  `isStrictlyPosDefOnDomain_openLowerSolidHyperboloid_iff`,
  `isStrictlyPosDefOnDistDomain_openUpperSolidHyperboloid_iff`,
  `isStrictlyPosDefOnDomain_upperSolidHyperboloid_one_iff`,
  `isStrictlyPosDefOnDomain_lowerSolidHyperboloid_one_iff`,
  `isStrictlyPosDefOnDomain_upperSolidHyperboloid_iff`,
  `isStrictlyPosDefOnDomain_lowerSolidHyperboloid_iff`,
  `isStrictlyPosDefOnDistDomain_upperSolidHyperboloid_iff`,
  `posSemidef_upperSolidHyperboloid_cosDist_gegenbauer`,
  `posSemidef_lowerSolidHyperboloid_cosDist_gegenbauer`,
  `solidHyperboloidBranchKernel`, `solidHyperboloidBranchKernel_apply`,
  `solidHyperboloidBranchKernel_false_false_eq`,
  `solidHyperboloidBranchKernel_eq_sign_of_same_sheet`,
  `posSemidef_upperSolidHyperboloid_branchPlusPlus`,
  `posSemidef_lowerSolidHyperboloid_branchPlusPlus`,
  `exists_evenPoly_fourFold_avg`, `lintegral_sqrt_fiber_double`,
  `solidHyperboloidChebyshevWeight`, `paperChebyshevWeight_neg_radicand_witness`,
  `solidHyperboloidEvenPolySubmodule`, `solidHyperboloidEvenReprodKernel`,
  `solidHyperboloidBranchPlusPlus_one_notMem_evenPolySubmodule`.

## Source correspondence

* `main.tex` (`arXiv:2204.05696v3`), Section 4.3
  (`\label{eq:mapX-S+}`, `\label{thm:PDF-X}`, lines 820--865, 886--889).

## Formalization notes

* **Apex omission at $\varrho = 0$ (`arXiv:2204.05696v3`, `main.tex`, line 832)**: defining
  ${}_\varrho\mathbb{X}_{\pm}^{d+1}$ via $\mathrm{sign}(t) = \pm 1$ omits $(0, 0)$ when
  $\varrho = 0$ (`apex_mem_solidHyperboloid`, `apex_notMem_solidHyperboloid_signPos`,
  `apex_notMem_solidHyperboloid_signNeg`); repaired via `0 ≤ t` and `t ≤ 0`.
* **Dimension drop in `\label{eq:mapX-S+}` (`arXiv:2204.05696v3`, `main.tex`, lines 844--848)**:
  $\xi(x, t) = (x, \sqrt{t^2 - \varrho^2 - \|x\|^2}, \sqrt{1 + \varrho^2 - t^2})$ has $d + 2$
  coordinates and maps bijectively onto $\mathbb{S}^{d+1}_{d+1,+} \subset \mathbb{R}^{d+2}$ rather
  than $\mathbb{S}^d_{d,+} \subset \mathbb{R}^{d+1}$ (`upperSolidHyperboloidEquiv`).
* **Wrong parameter & closed-sheet antipodes in `\label{thm:PDF-X}` (`arXiv:2204.05696v3`,
  `main.tex`, lines 857--864)**: uses $C_n^{(d-1)/2}$ instead of $C_n^{d/2}$, failing
  $\Phi({}_\varrho\mathbb{X}_+^3)$ at $d = 2$
  (`not_isPosDefOnDomain_upperSolidHyperboloid_gegenbauer_half_two`) and degenerating at $d = 1$
  (`not_isStrictlyPosDefOnDomain_upperSolidHyperboloid_param_zero`); closed sheets also admit
  boundary antipodes (`not_isStrictlyPosDefOnDomain_cosh_upperSolidHyperboloid`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix MvPolynomial Nat Polynomial RealInnerProductSpace Topology

namespace Papers.arxiv_2204_05696

open InnerProductSpace Matrix MeasureTheory

/-! ### Section 4.3(a): Solid hyperboloid geometry, distance, and isometric bijections -/

section SolidHyperboloidGeometry

/-- The solid hyperboloid
${}_\varrho\mathbb{X}^{d+1} = \{(x, t) \in \mathbb{R}^d \times \mathbb{R} :
  \|x\| \le \sqrt{t^2 - \varrho^2},\ \varrho \le |t| \le \sqrt{1 + \varrho^2}\}$. -/
@[expose] def solidHyperboloid (d : ℕ) (ϱ : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | ‖p.1‖ ≤ Real.sqrt (p.2 ^ 2 - ϱ ^ 2) ∧ ϱ ≤ |p.2| ∧ |p.2| ≤ Real.sqrt (1 + ϱ ^ 2)}

theorem solidHyperboloid_def (d : ℕ) (ϱ : ℝ) :
    solidHyperboloid d ϱ =
      {p : EuclideanSpace ℝ (Fin d) × ℝ |
        ‖p.1‖ ≤ Real.sqrt (p.2 ^ 2 - ϱ ^ 2) ∧ ϱ ≤ |p.2| ∧ |p.2| ≤ Real.sqrt (1 + ϱ ^ 2)} := by rfl

@[simp, grind =]
theorem mem_solidHyperboloid {d : ℕ} {ϱ : ℝ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ solidHyperboloid d ϱ ↔
      ‖p.1‖ ≤ Real.sqrt (p.2 ^ 2 - ϱ ^ 2) ∧ ϱ ≤ |p.2| ∧ |p.2| ≤ Real.sqrt (1 + ϱ ^ 2) := by rfl

theorem solidHyperboloid_rad1_nonneg {d : ℕ} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (p : solidHyperboloid d ϱ) : 0 ≤ p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2 := by
  have h1 : ϱ ^ 2 ≤ |p.1.2| ^ 2 := sq_le_sq' (by linarith [abs_nonneg p.1.2]) p.2.2.1
  rw [sq_abs] at h1
  have h2 : ‖p.1.1‖ ^ 2 ≤ (Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2)) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg p.1.1, Real.sqrt_nonneg (p.1.2 ^ 2 - ϱ ^ 2)]) p.2.1
  rw [Real.sq_sqrt (by linarith)] at h2; linarith

theorem solidHyperboloid_rad2_nonneg {d : ℕ} {ϱ : ℝ} (p : solidHyperboloid d ϱ) :
    0 ≤ 1 + ϱ ^ 2 - p.1.2 ^ 2 := by
  have h1 : |p.1.2| ^ 2 ≤ (Real.sqrt (1 + ϱ ^ 2)) ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg p.1.2, Real.sqrt_nonneg (1 + ϱ ^ 2)]) p.2.2.2
  rw [sq_abs, Real.sq_sqrt (by positivity)] at h1; linarith

/-- Closed upper sheet ${}_\varrho\mathbb{X}_+^{d+1}$ (`0 ≤ t`). -/
@[expose] def upperSolidHyperboloid (d : ℕ) (ϱ : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p ∈ solidHyperboloid d ϱ | 0 ≤ p.2}

/-- Closed lower sheet ${}_\varrho\mathbb{X}_-^{d+1}$ (`t ≤ 0`). -/
@[expose] def lowerSolidHyperboloid (d : ℕ) (ϱ : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p ∈ solidHyperboloid d ϱ | p.2 ≤ 0}

/-- Open upper sheet $\mathring{\mathbb{X}}_+^{d+1}$. -/
@[expose] def openUpperSolidHyperboloid (d : ℕ) (ϱ : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | ‖p.1‖ < Real.sqrt (p.2 ^ 2 - ϱ ^ 2) ∧ ϱ < p.2 ∧ p.2 < Real.sqrt (1 + ϱ ^ 2)}

/-- Open lower sheet $\mathring{\mathbb{X}}_-^{d+1}$. -/
@[expose] def openLowerSolidHyperboloid (d : ℕ) (ϱ : ℝ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | ‖p.1‖ < Real.sqrt (p.2 ^ 2 - ϱ ^ 2) ∧ -Real.sqrt (1 + ϱ ^ 2) < p.2 ∧ p.2 < -ϱ}

@[simp, grind =]
theorem mem_upperSolidHyperboloid {d : ℕ} {ϱ : ℝ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ upperSolidHyperboloid d ϱ ↔ p ∈ solidHyperboloid d ϱ ∧ 0 ≤ p.2 := by rfl

@[simp, grind =]
theorem mem_lowerSolidHyperboloid {d : ℕ} {ϱ : ℝ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ lowerSolidHyperboloid d ϱ ↔ p ∈ solidHyperboloid d ϱ ∧ p.2 ≤ 0 := by rfl

@[simp, grind =]
theorem mem_openUpperSolidHyperboloid {d : ℕ} {ϱ : ℝ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ openUpperSolidHyperboloid d ϱ ↔
      ‖p.1‖ < Real.sqrt (p.2 ^ 2 - ϱ ^ 2) ∧ ϱ < p.2 ∧ p.2 < Real.sqrt (1 + ϱ ^ 2) := by rfl

@[simp, grind =]
theorem mem_openLowerSolidHyperboloid {d : ℕ} {ϱ : ℝ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ openLowerSolidHyperboloid d ϱ ↔
      ‖p.1‖ < Real.sqrt (p.2 ^ 2 - ϱ ^ 2) ∧ -Real.sqrt (1 + ϱ ^ 2) < p.2 ∧ p.2 < -ϱ := by rfl

theorem openUpperSolidHyperboloid_subset_upper {d : ℕ} {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    openUpperSolidHyperboloid d ϱ ⊆ upperSolidHyperboloid d ϱ := fun p hp ↦ by
  have ht : 0 ≤ p.2 := by linarith [hp.2.1]
  refine ⟨⟨hp.1.le, ?_, ?_⟩, ht⟩ <;> rw [abs_of_nonneg ht] <;>
    [exact hp.2.1.le; exact hp.2.2.le]

theorem openLowerSolidHyperboloid_subset_lower {d : ℕ} {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    openLowerSolidHyperboloid d ϱ ⊆ lowerSolidHyperboloid d ϱ := fun p hp ↦ by
  have ht : p.2 ≤ 0 := by linarith [hp.2.2]
  refine ⟨⟨hp.1.le, ?_, ?_⟩, ht⟩ <;> rw [abs_of_nonpos ht] <;> linarith [hp.2.1, hp.2.2]

theorem solidHyperboloid_eq_union (d : ℕ) (ϱ : ℝ) :
    solidHyperboloid d ϱ = upperSolidHyperboloid d ϱ ∪ lowerSolidHyperboloid d ϱ := by
  ext p; simp only [mem_union, mem_upperSolidHyperboloid, mem_lowerSolidHyperboloid]
  exact ⟨fun hp ↦ (le_total 0 p.2).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩),
    fun h ↦ h.elim And.left And.left⟩

theorem disjoint_upper_lowerSolidHyperboloid (d : ℕ) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    Disjoint (upperSolidHyperboloid d ϱ) (lowerSolidHyperboloid d ϱ) := by
  rw [Set.disjoint_left]; intro p h1 h2
  have h0 : p.2 = 0 := le_antisymm h2.2 h1.2
  have habs := h1.1.2.1; rw [h0, abs_zero] at habs; linarith

theorem upperSolidHyperboloid_eq_sign_pos (d : ℕ) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    upperSolidHyperboloid d ϱ = {p ∈ solidHyperboloid d ϱ | Real.sign p.2 = 1} := by
  ext p; simp only [mem_upperSolidHyperboloid, mem_ofPred_eq]
  refine and_congr_right fun hp ↦ ⟨fun h ↦ Real.sign_of_pos ?_, fun h ↦ ?_⟩
  · have := hp.2.1; rw [abs_of_nonneg h] at this; linarith
  · by_contra hlt; push Not at hlt; rw [Real.sign_of_neg hlt] at h; norm_num at h

theorem lowerSolidHyperboloid_eq_sign_neg (d : ℕ) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    lowerSolidHyperboloid d ϱ = {p ∈ solidHyperboloid d ϱ | Real.sign p.2 = -1} := by
  ext p; simp only [mem_lowerSolidHyperboloid, mem_ofPred_eq]
  refine and_congr_right fun hp ↦ ⟨fun h ↦ Real.sign_of_neg ?_, fun h ↦ ?_⟩
  · have := hp.2.1; rw [abs_of_nonpos h] at this; linarith
  · by_contra hgt; push Not at hgt; rw [Real.sign_of_pos hgt] at h; norm_num at h

theorem apex_mem_solidHyperboloid (d : ℕ) :
    ((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ)) ∈ solidHyperboloid d 0 ∧
      ((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ)) ∈ upperSolidHyperboloid d 0 ∧
      ((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ)) ∈ lowerSolidHyperboloid d 0 :=
  ⟨⟨by simp, by simp, by simp⟩, ⟨⟨by simp, by simp, by simp⟩, le_rfl⟩,
    ⟨⟨by simp, by simp, by simp⟩, le_rfl⟩⟩

theorem apex_notMem_solidHyperboloid_signPos (d : ℕ) :
    ¬ (((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ)) ∈ solidHyperboloid d 0 ∧ Real.sign 0 = 1) := by
  simp

theorem apex_notMem_solidHyperboloid_signNeg (d : ℕ) :
    ¬ (((0 : EuclideanSpace ℝ (Fin d)), (0 : ℝ)) ∈ solidHyperboloid d 0 ∧ Real.sign 0 = -1) := by
  simp

/-- Cosine-distance kernel on ${}_\varrho\mathbb{X}^{d+1}$. -/
def solidHyperboloidCosDist (d : ℕ) (ϱ : ℝ) (p q : solidHyperboloid d ϱ) : ℝ :=
  ⟪p.1.1, q.1.1⟫ +
    Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2) * Real.sqrt (q.1.2 ^ 2 - ϱ ^ 2 - ‖q.1.1‖ ^ 2) +
    Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2) * Real.sqrt (1 + ϱ ^ 2 - q.1.2 ^ 2)

theorem solidHyperboloidCosDist_def (d : ℕ) (ϱ : ℝ) (p q : solidHyperboloid d ϱ) :
    solidHyperboloidCosDist d ϱ p q =
      ⟪p.1.1, q.1.1⟫ +
        Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2) * Real.sqrt (q.1.2 ^ 2 - ϱ ^ 2 - ‖q.1.1‖ ^ 2) +
        Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2) * Real.sqrt (1 + ϱ ^ 2 - q.1.2 ^ 2) := by rfl

@[simp, grind =]
theorem solidHyperboloidCosDist_apply (d : ℕ) (ϱ : ℝ) (p q : solidHyperboloid d ϱ) :
    solidHyperboloidCosDist d ϱ p q =
      ⟪p.1.1, q.1.1⟫ +
        Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2) * Real.sqrt (q.1.2 ^ 2 - ϱ ^ 2 - ‖q.1.1‖ ^ 2) +
        Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2) * Real.sqrt (1 + ϱ ^ 2 - q.1.2 ^ 2) := by rfl

/-- Geodesic distance $\mathsf{d}_{\mathbb{X}}^\varrho = \arccos \circ \mathrm{cosDist}$ on
${}_\varrho\mathbb{X}^{d+1}$. -/
def solidHyperboloidDist (d : ℕ) (ϱ : ℝ) (p q : solidHyperboloid d ϱ) : ℝ :=
  Real.arccos (solidHyperboloidCosDist d ϱ p q)

theorem solidHyperboloidDist_def (d : ℕ) (ϱ : ℝ) (p q : solidHyperboloid d ϱ) :
    solidHyperboloidDist d ϱ p q = Real.arccos (solidHyperboloidCosDist d ϱ p q) := by rfl

@[simp, grind =]
theorem solidHyperboloidDist_apply (d : ℕ) (ϱ : ℝ) (p q : solidHyperboloid d ϱ) :
    solidHyperboloidDist d ϱ p q = Real.arccos (solidHyperboloidCosDist d ϱ p q) := by rfl

theorem solidHyperboloidCosDist_symm (d : ℕ) (ϱ : ℝ) (p q : solidHyperboloid d ϱ) :
    solidHyperboloidCosDist d ϱ p q = solidHyperboloidCosDist d ϱ q p := by
  rw [solidHyperboloidCosDist_def, solidHyperboloidCosDist_def, real_inner_comm,
    mul_comm (Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2)),
    mul_comm (Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2))]

/-- Every point of ${}_\varrho\mathbb{X}^{d+1}$ (`0 ≤ ϱ`) has cosine-distance `1` to itself. -/
theorem solidHyperboloidCosDist_self (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (p : solidHyperboloid d ϱ) :
    solidHyperboloidCosDist d ϱ p p = 1 := by
  rw [solidHyperboloidCosDist_def, real_inner_self_eq_norm_sq,
    Real.mul_self_sqrt (solidHyperboloid_rad1_nonneg hϱ p),
    Real.mul_self_sqrt (solidHyperboloid_rad2_nonneg p)]
  ring

/-- Lift from ${}_\varrho\mathbb{X}^{d+1}$ to $\mathbb{S}^{d+1} \subset \mathbb{R}^{d+2}$ with
signs `s₁, s₂` satisfying `s₁^2 = 1`, `s₂^2 = 1`. -/
def solidHyperboloidLiftSphere (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (s₁ s₂ : ℝ)
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (p : solidHyperboloid d ϱ) :
    sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
  ⟨WithLp.toLp 2 (Fin.snoc (Fin.snoc (fun i : Fin d ↦ p.1.1 i)
      (s₁ * Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2)))
      (s₂ * Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2))), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hx := EuclideanSpace.norm_sq_eq p.1.1
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Real.norm_eq_abs, sq_abs] at hx ⊢
    rw [mul_pow, hs₁, one_mul, Real.sq_sqrt (solidHyperboloid_rad1_nonneg hϱ p),
      mul_pow, hs₂, one_mul, Real.sq_sqrt (solidHyperboloid_rad2_nonneg p), ← hx]
    ring⟩

theorem coe_solidHyperboloidLiftSphere_castSucc_castSucc (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (s₁ s₂ : ℝ) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (p : solidHyperboloid d ϱ) (i : Fin d) :
    (solidHyperboloidLiftSphere d hϱ s₁ s₂ hs₁ hs₂ p : EuclideanSpace ℝ (Fin (d + 2)))
        (Fin.castSucc (Fin.castSucc i)) = p.1.1 i := by
  change Fin.snoc (α := fun _ : Fin (d + 2) ↦ ℝ) _ _ _ = _
  rw [Fin.snoc_castSucc]; change Fin.snoc (α := fun _ : Fin (d + 1) ↦ ℝ) _ _ _ = _
  rw [Fin.snoc_castSucc]

theorem coe_solidHyperboloidLiftSphere_castSucc_last (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (s₁ s₂ : ℝ) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (p : solidHyperboloid d ϱ) :
    (solidHyperboloidLiftSphere d hϱ s₁ s₂ hs₁ hs₂ p : EuclideanSpace ℝ (Fin (d + 2)))
        (Fin.castSucc (Fin.last d)) = s₁ * Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2) := by
  change Fin.snoc (α := fun _ : Fin (d + 2) ↦ ℝ) _ _ _ = _
  rw [Fin.snoc_castSucc]; exact Fin.snoc_last _ _

theorem coe_solidHyperboloidLiftSphere_last (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (s₁ s₂ : ℝ) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (p : solidHyperboloid d ϱ) :
    (solidHyperboloidLiftSphere d hϱ s₁ s₂ hs₁ hs₂ p : EuclideanSpace ℝ (Fin (d + 2)))
        (Fin.last (d + 1)) = s₂ * Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2) := by
  exact Fin.snoc_last (α := fun _ : Fin (d + 2) ↦ ℝ) _ _

theorem inner_solidHyperboloidLiftSphere (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    {s₁ s₂ t₁ t₂ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (ht₁ : t₁ ^ 2 = 1) (ht₂ : t₂ ^ 2 = 1) (p q : solidHyperboloid d ϱ) :
    ⟪(solidHyperboloidLiftSphere d hϱ s₁ s₂ hs₁ hs₂ p : EuclideanSpace ℝ (Fin (d + 2))),
        (solidHyperboloidLiftSphere d hϱ t₁ t₂ ht₁ ht₂ q : EuclideanSpace ℝ (Fin (d + 2)))⟫ =
      ⟪p.1.1, q.1.1⟫ +
        (s₁ * t₁) * (Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2) *
          Real.sqrt (q.1.2 ^ 2 - ϱ ^ 2 - ‖q.1.1‖ ^ 2)) +
        (s₂ * t₂) * (Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2) *
          Real.sqrt (1 + ϱ ^ 2 - q.1.2 ^ 2)) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [coe_solidHyperboloidLiftSphere_castSucc_castSucc,
    coe_solidHyperboloidLiftSphere_castSucc_last, coe_solidHyperboloidLiftSphere_last,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Projection $\mathbb{S}^{d+1} \to {}_\varrho\mathbb{X}^{d+1}$ onto upper (`s = 1`) or lower
(`s = -1`) sheet. -/
def sphereToSolidHyperboloid (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (s : ℝ) (hs : s ^ 2 = 1)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) : solidHyperboloid d ϱ :=
  ⟨(WithLp.toLp 2 (fun i : Fin d ↦
      (ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.castSucc (Fin.castSucc i))),
    s * Real.sqrt (1 + ϱ ^ 2 - ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2)), by
    have hnorm := EuclideanSpace.norm_sq_eq (ξ : EuclideanSpace ℝ (Fin (d + 2)))
    rw [mem_sphere_zero_iff_norm.mp ξ.2, one_pow, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      at hnorm
    simp only [Real.norm_eq_abs, sq_abs] at hnorm
    set x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦
      (ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.castSucc (Fin.castSucc i)))
    have hxsq : ‖x‖ ^ 2 = ∑ i : Fin d,
        ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.castSucc (Fin.castSucc i))) ^ 2 := by
      simpa only [x, Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq x
    have hlast_le : ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg ‖x‖, sq_nonneg ((ξ : EuclideanSpace ℝ (Fin (d + 2)))
        (Fin.castSucc (Fin.last d)))]
    have hrad : 0 ≤ 1 + ϱ ^ 2 - ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2 := by
      nlinarith [sq_nonneg ϱ]
    have ht2 : (s * Real.sqrt (1 + ϱ ^ 2 -
        ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2)) ^ 2 =
        1 + ϱ ^ 2 - ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2 := by
      rw [mul_pow, hs, one_mul, Real.sq_sqrt hrad]
    have hs1 : |s| = 1 := by nlinarith [sq_abs s, abs_nonneg s]
    have habs : |s * Real.sqrt (1 + ϱ ^ 2 -
        ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2)| =
        Real.sqrt (1 + ϱ ^ 2 -
          ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2) := by
      rw [abs_mul, hs1, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine ⟨?_, ?_, ?_⟩
    · rw [ht2]
      calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((ξ : EuclideanSpace ℝ (Fin (d + 2)))
            (Fin.castSucc (Fin.last d)))])
    · rw [habs]
      calc ϱ = Real.sqrt (ϱ ^ 2) := (Real.sqrt_sq hϱ).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
    · rw [habs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((ξ : EuclideanSpace ℝ (Fin (d + 2)))
        (Fin.last (d + 1)))])⟩

@[simp, grind =]
theorem sphereToSolidHyperboloid_fst_apply (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (s : ℝ)
    (hs : s ^ 2 = 1) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) (i : Fin d) :
    (sphereToSolidHyperboloid d hϱ s hs ξ).1.1 i =
      (ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.castSucc (Fin.castSucc i)) := by rfl

@[simp, grind =]
theorem sphereToSolidHyperboloid_snd (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (s : ℝ)
    (hs : s ^ 2 = 1) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    (sphereToSolidHyperboloid d hϱ s hs ξ).1.2 =
      s * Real.sqrt (1 + ϱ ^ 2 -
        ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2) := by rfl

theorem continuous_sphereToSolidHyperboloid (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (s : ℝ)
    (hs : s ^ 2 = 1) : Continuous (sphereToSolidHyperboloid d hϱ s hs) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin (d + 2) ↦ ℝ) (Fin.castSucc (Fin.castSucc i))).comp
        continuous_subtype_val)
  · exact continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub
      (((PiLp.continuous_apply 2 (fun _ : Fin (d + 2) ↦ ℝ) (Fin.last (d + 1))).comp
        continuous_subtype_val).pow 2)))

private lemma fin_succ_two_tail_cases {d : ℕ} {i : Fin (d + 2)} (hi : d + 1 ≤ i.1 + 1) :
    i = Fin.castSucc (Fin.last d) ∨ i = Fin.last (d + 1) := by
  have hlt := i.isLt
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with h | h
  · exact Or.inr (Fin.ext (by simp [h]))
  · exact Or.inl (Fin.ext (by simp; omega))

theorem solidHyperboloid_norm_sq_of_sphere (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (s : ℝ) (hs : s ^ 2 = 1) (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    let p := sphereToSolidHyperboloid d hϱ s hs ξ
    p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2 =
      ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.castSucc (Fin.last d))) ^ 2 ∧
      1 + ϱ ^ 2 - p.1.2 ^ 2 = ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2 := by
  intro p
  have hnorm := EuclideanSpace.norm_sq_eq (ξ : EuclideanSpace ℝ (Fin (d + 2)))
  rw [mem_sphere_zero_iff_norm.mp ξ.2, one_pow, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    at hnorm
  have hxsq := EuclideanSpace.norm_sq_eq p.1.1
  simp only [Real.norm_eq_abs, sq_abs] at hnorm hxsq
  have hlast_le : ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ (∑ i : Fin d, ((ξ : EuclideanSpace ℝ (Fin (d + 2)))
        (Fin.castSucc (Fin.castSucc i))) ^ 2) +
        ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.castSucc (Fin.last d))) ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    linarith
  have hrad : 0 ≤ 1 + ϱ ^ 2 - ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2 := by
    nlinarith [sq_nonneg ϱ]
  have hp2 : p.1.2 ^ 2 = 1 + ϱ ^ 2 -
      ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2 := by
    change (s * Real.sqrt (1 + ϱ ^ 2 -
        ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2)) ^ 2 = _
    rw [mul_pow, hs, one_mul, Real.sq_sqrt hrad]
  have hx_eq : ‖p.1.1‖ ^ 2 =
      ∑ i : Fin d, ((ξ : EuclideanSpace ℝ (Fin (d + 2))) (Fin.castSucc (Fin.castSucc i))) ^ 2 :=
    hxsq
  exact ⟨by linarith, by linarith⟩

private theorem lift_to_quadrant_mem_aux (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (p : solidHyperboloid d ϱ) :
    solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num) p ∈
      sphereQuadrant (d + 1) (d + 1) := fun i hi ↦ by
  rcases fin_succ_two_tail_cases hi with rfl | rfl
  · rw [coe_solidHyperboloidLiftSphere_castSucc_last, one_mul]; exact Real.sqrt_nonneg _
  · rw [coe_solidHyperboloidLiftSphere_last, one_mul]; exact Real.sqrt_nonneg _

theorem lift_left_inv_fst (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {s : ℝ} (hs : s ^ 2 = 1)
    (p : solidHyperboloid d ϱ) :
    (sphereToSolidHyperboloid d hϱ s hs
      (solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num) p)).1.1 = p.1.1 := by
  ext i
  exact coe_solidHyperboloidLiftSphere_castSucc_castSucc d hϱ 1 1 (by norm_num) (by norm_num) p i

theorem lift_left_inv_snd (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {s : ℝ} (hs : s ^ 2 = 1)
    (p : solidHyperboloid d ϱ) :
    (sphereToSolidHyperboloid d hϱ s hs
      (solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num) p)).1.2 = s * |p.1.2| := by
  change s * Real.sqrt (1 + ϱ ^ 2 -
    ((solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num) p :
      EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2) = s * |p.1.2|
  rw [coe_solidHyperboloidLiftSphere_last, one_mul,
    Real.sq_sqrt (solidHyperboloid_rad2_nonneg p),
    show 1 + ϱ ^ 2 - (1 + ϱ ^ 2 - p.1.2 ^ 2) = p.1.2 ^ 2 by ring, Real.sqrt_sq_eq_abs]

theorem lift_right_inv_sphere (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {s : ℝ} (hs : s ^ 2 = 1)
    (ξ : sphereQuadrant (d + 1) (d + 1)) :
    solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num)
      (sphereToSolidHyperboloid d hϱ s hs ξ.1) = ξ.1 := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j) i
  · rw [coe_solidHyperboloidLiftSphere_last, one_mul,
      (solidHyperboloid_norm_sq_of_sphere d hϱ s hs ξ.1).2,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (ξ.2 (Fin.last (d + 1)) (by simp))]
  · rw [coe_solidHyperboloidLiftSphere_castSucc_last, one_mul,
      (solidHyperboloid_norm_sq_of_sphere d hϱ s hs ξ.1).1,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (ξ.2 (Fin.castSucc (Fin.last d)) (by simp))]
  · exact coe_solidHyperboloidLiftSphere_castSucc_castSucc d hϱ 1 1 (by norm_num) (by norm_num)
      (sphereToSolidHyperboloid d hϱ s hs ξ.1) k

/-- Dimension-corrected isometric bijection
${}_\varrho\mathbb{X}_+^{d+1} \simeq \mathbb{S}^{d+1}_{d+1,+}$ (`0 ≤ ϱ`). -/
def upperSolidHyperboloidEquiv (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    upperSolidHyperboloid d ϱ ≃ sphereQuadrant (d + 1) (d + 1) where
  toFun p := ⟨solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num) ⟨p.1, p.2.1⟩,
    fun i hi ↦ by
      rcases fin_succ_two_tail_cases hi with rfl | rfl
      · rw [coe_solidHyperboloidLiftSphere_castSucc_last, one_mul]; exact Real.sqrt_nonneg _
      · rw [coe_solidHyperboloidLiftSphere_last, one_mul]; exact Real.sqrt_nonneg _⟩
  invFun ξ := ⟨(sphereToSolidHyperboloid d hϱ 1 (by norm_num) ξ.1).1,
    ⟨(sphereToSolidHyperboloid d hϱ 1 (by norm_num) ξ.1).2, by
      change 0 ≤ 1 * Real.sqrt _; rw [one_mul]; exact Real.sqrt_nonneg _⟩⟩
  left_inv p := Subtype.ext (Prod.ext (lift_left_inv_fst d hϱ (by norm_num) ⟨p.1, p.2.1⟩)
    (by rw [lift_left_inv_snd d hϱ (by norm_num) ⟨p.1, p.2.1⟩, one_mul, abs_of_nonneg p.2.2]))
  right_inv ξ := Subtype.ext (lift_right_inv_sphere d hϱ (by norm_num) ξ)

/-- Dimension-corrected isometric bijection
${}_\varrho\mathbb{X}_-^{d+1} \simeq \mathbb{S}^{d+1}_{d+1,+}$ (`0 ≤ ϱ`). -/
def lowerSolidHyperboloidEquiv (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    lowerSolidHyperboloid d ϱ ≃ sphereQuadrant (d + 1) (d + 1) where
  toFun p := ⟨solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num) ⟨p.1, p.2.1⟩,
    fun i hi ↦ by
      rcases fin_succ_two_tail_cases hi with rfl | rfl
      · rw [coe_solidHyperboloidLiftSphere_castSucc_last, one_mul]; exact Real.sqrt_nonneg _
      · rw [coe_solidHyperboloidLiftSphere_last, one_mul]; exact Real.sqrt_nonneg _⟩
  invFun ξ := ⟨(sphereToSolidHyperboloid d hϱ (-1) (by norm_num) ξ.1).1,
    ⟨(sphereToSolidHyperboloid d hϱ (-1) (by norm_num) ξ.1).2, by
      change (-1 : ℝ) * Real.sqrt _ ≤ 0
      linarith [Real.sqrt_nonneg (1 + ϱ ^ 2 -
        ((ξ.1 : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2)]⟩⟩
  left_inv p := Subtype.ext (Prod.ext (lift_left_inv_fst d hϱ (by norm_num) ⟨p.1, p.2.1⟩)
    (by rw [lift_left_inv_snd d hϱ (by norm_num) ⟨p.1, p.2.1⟩, abs_of_nonpos p.2.2]; ring))
  right_inv ξ := Subtype.ext (lift_right_inv_sphere d hϱ (by norm_num) ξ)

@[simp]
theorem coe_upperSolidHyperboloidEquiv_apply (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (p : upperSolidHyperboloid d ϱ) :
    ((upperSolidHyperboloidEquiv d hϱ p).1 : EuclideanSpace ℝ (Fin (d + 2))) =
      (solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num) ⟨p.1, p.2.1⟩ :
        EuclideanSpace ℝ (Fin (d + 2))) := by rfl

@[simp]
theorem coe_lowerSolidHyperboloidEquiv_apply (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (p : lowerSolidHyperboloid d ϱ) :
    ((lowerSolidHyperboloidEquiv d hϱ p).1 : EuclideanSpace ℝ (Fin (d + 2))) =
      (solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num) ⟨p.1, p.2.1⟩ :
        EuclideanSpace ℝ (Fin (d + 2))) := by rfl

theorem inner_upperSolidHyperboloidEquiv (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (p q : upperSolidHyperboloid d ϱ) :
    ⟪((upperSolidHyperboloidEquiv d hϱ p).1 : EuclideanSpace ℝ (Fin (d + 2))),
        ((upperSolidHyperboloidEquiv d hϱ q).1 : EuclideanSpace ℝ (Fin (d + 2)))⟫ =
      solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ := by
  rw [coe_upperSolidHyperboloidEquiv_apply, coe_upperSolidHyperboloidEquiv_apply,
    inner_solidHyperboloidLiftSphere, solidHyperboloidCosDist_def]; ring

theorem inner_lowerSolidHyperboloidEquiv (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (p q : lowerSolidHyperboloid d ϱ) :
    ⟪((lowerSolidHyperboloidEquiv d hϱ p).1 : EuclideanSpace ℝ (Fin (d + 2))),
        ((lowerSolidHyperboloidEquiv d hϱ q).1 : EuclideanSpace ℝ (Fin (d + 2)))⟫ =
      solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩ := by
  rw [coe_lowerSolidHyperboloidEquiv_apply, coe_lowerSolidHyperboloidEquiv_apply,
    inner_solidHyperboloidLiftSphere, solidHyperboloidCosDist_def]; ring

theorem solidHyperboloidCosDist_mem_Icc (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (p q : solidHyperboloid d ϱ) : solidHyperboloidCosDist d ϱ p q ∈ Icc (-1 : ℝ) 1 := by
  have hin : ⟪(solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num) p :
        EuclideanSpace ℝ (Fin (d + 2))),
      (solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num) q :
        EuclideanSpace ℝ (Fin (d + 2)))⟫ = solidHyperboloidCosDist d ϱ p q := by
    rw [inner_solidHyperboloidLiftSphere, solidHyperboloidCosDist_def]; ring
  rw [← hin]
  have h := abs_real_inner_le_norm
    (solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num) p :
      EuclideanSpace ℝ (Fin (d + 2)))
    (solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num) q :
      EuclideanSpace ℝ (Fin (d + 2)))
  rw [mem_sphere_zero_iff_norm.mp (solidHyperboloidLiftSphere d hϱ 1 1 _ _ p).2,
    mem_sphere_zero_iff_norm.mp (solidHyperboloidLiftSphere d hϱ 1 1 _ _ q).2, mul_one] at h
  exact abs_le.mp h

/-- Cosine of `solidHyperboloidDist d ϱ p q` (`0 ≤ ϱ`) recovers `solidHyperboloidCosDist d ϱ p q`.
-/
theorem cos_solidHyperboloidDist (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (p q : solidHyperboloid d ϱ) :
    Real.cos (solidHyperboloidDist d ϱ p q) = solidHyperboloidCosDist d ϱ p q := by
  have h := solidHyperboloidCosDist_mem_Icc d hϱ p q
  rw [solidHyperboloidDist_def, Real.cos_arccos h.1 h.2]

theorem distCosMatrix_solidHyperboloidDist_eq (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (f : ℝ → ℝ) {N : ℕ}
    (x : Fin N → solidHyperboloid d ϱ) :
    distCosMatrix (solidHyperboloidDist d ϱ) f x =
      cosDistMatrix (solidHyperboloidCosDist d ϱ) f x :=
  distCosMatrix_eq_cosDistMatrix_of_eq_arccos (solidHyperboloidCosDist_mem_Icc d hϱ)
    (solidHyperboloidDist_def d ϱ) f x

/-- Open-sheet isometric bijection
$\mathring{\mathbb{X}}_+^{d+1} \simeq \mathring{\mathbb{S}}^{d+1}_{d+1,+}$ (`0 ≤ ϱ`). -/
def openUpperSolidHyperboloidEquiv (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    openUpperSolidHyperboloid d ϱ ≃ openSphereQuadrant (d + 1) (d + 1) where
  toFun p := ⟨solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num)
      ⟨p.1, (openUpperSolidHyperboloid_subset_upper hϱ p.2).1⟩, fun i hi ↦ by
    have hp := p.2; have ht0 : 0 ≤ p.1.2 := by linarith [hp.2.1]
    rcases fin_succ_two_tail_cases hi with rfl | rfl
    · rw [coe_solidHyperboloidLiftSphere_castSucc_last, one_mul]
      have hsq : p.1.2 ^ 2 - ϱ ^ 2 > 0 := by nlinarith [hp.2.1]
      have hlt : ‖p.1.1‖ ^ 2 < (Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2)) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg p.1.1, Real.sqrt_pos.mpr hsq]) hp.1
      rw [Real.sq_sqrt hsq.le] at hlt; exact Real.sqrt_pos.mpr (by linarith)
    · rw [coe_solidHyperboloidLiftSphere_last, one_mul]
      have hlt : p.1.2 ^ 2 < (Real.sqrt (1 + ϱ ^ 2)) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_pos.mpr (by positivity : 0 < 1 + ϱ ^ 2), ht0]) hp.2.2
      rw [Real.sq_sqrt (by positivity)] at hlt; exact Real.sqrt_pos.mpr (by linarith)⟩
  invFun ξ := ⟨(sphereToSolidHyperboloid d hϱ 1 (by norm_num) ξ.1).1, by
    set p := sphereToSolidHyperboloid d hϱ 1 (by norm_num) ξ.1
    obtain ⟨h1, h2⟩ := solidHyperboloid_norm_sq_of_sphere d hϱ 1 (by norm_num) ξ.1
    have hp2_nn : 0 ≤ p.1.2 := by change 0 ≤ 1 * Real.sqrt _; rw [one_mul]; exact Real.sqrt_nonneg _
    have hr1 : 0 < p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2 := by
      rw [h1]; exact sq_pos_of_pos (ξ.2 (Fin.castSucc (Fin.last d)) (by simp))
    have hr2 : 0 < 1 + ϱ ^ 2 - p.1.2 ^ 2 := by
      rw [h2]; exact sq_pos_of_pos (ξ.2 (Fin.last (d + 1)) (by simp))
    refine ⟨(Real.sqrt_sq (norm_nonneg _)).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _)
        (by linarith)), by nlinarith [sq_nonneg ‖p.1.1‖], ?_⟩
    have hlt : p.1.2 ^ 2 < (Real.sqrt (1 + ϱ ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith
    nlinarith [Real.sqrt_nonneg (1 + ϱ ^ 2)]⟩
  left_inv p := Subtype.ext (Prod.ext (lift_left_inv_fst d hϱ (by norm_num) _) (by
    rw [lift_left_inv_snd d hϱ (by norm_num) _, one_mul, abs_of_nonneg (by linarith [p.2.2.1])]))
  right_inv ξ := Subtype.ext (lift_right_inv_sphere d hϱ (by norm_num)
    ⟨ξ.1, openSphereQuadrant_subset_sphereQuadrant (d + 1) (d + 1) ξ.2⟩)

/-- Open-sheet isometric bijection
$\mathring{\mathbb{X}}_-^{d+1} \simeq \mathring{\mathbb{S}}^{d+1}_{d+1,+}$ (`0 ≤ ϱ`). -/
def openLowerSolidHyperboloidEquiv (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    openLowerSolidHyperboloid d ϱ ≃ openSphereQuadrant (d + 1) (d + 1) where
  toFun p := ⟨solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num)
      ⟨p.1, (openLowerSolidHyperboloid_subset_lower hϱ p.2).1⟩, fun i hi ↦ by
    have hp := p.2; have ht0 : p.1.2 ≤ 0 := by linarith [hp.2.2]
    rcases fin_succ_two_tail_cases hi with rfl | rfl
    · rw [coe_solidHyperboloidLiftSphere_castSucc_last, one_mul]
      have hsq : p.1.2 ^ 2 - ϱ ^ 2 > 0 := by nlinarith [hp.2.2]
      have hlt : ‖p.1.1‖ ^ 2 < (Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2)) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg p.1.1, Real.sqrt_pos.mpr hsq]) hp.1
      rw [Real.sq_sqrt hsq.le] at hlt; exact Real.sqrt_pos.mpr (by linarith)
    · rw [coe_solidHyperboloidLiftSphere_last, one_mul]
      have hlt : p.1.2 ^ 2 < (Real.sqrt (1 + ϱ ^ 2)) ^ 2 :=
        sq_lt_sq' hp.2.1 (by linarith [Real.sqrt_pos.mpr (by positivity : 0 < 1 + ϱ ^ 2), ht0])
      rw [Real.sq_sqrt (by positivity)] at hlt; exact Real.sqrt_pos.mpr (by linarith)⟩
  invFun ξ := ⟨(sphereToSolidHyperboloid d hϱ (-1) (by norm_num) ξ.1).1, by
    set p := sphereToSolidHyperboloid d hϱ (-1) (by norm_num) ξ.1
    obtain ⟨h1, h2⟩ := solidHyperboloid_norm_sq_of_sphere d hϱ (-1) (by norm_num) ξ.1
    have hp2_np : p.1.2 ≤ 0 := by
      change (-1 : ℝ) * Real.sqrt _ ≤ 0
      linarith [Real.sqrt_nonneg (1 + ϱ ^ 2 -
        ((ξ.1 : EuclideanSpace ℝ (Fin (d + 2))) (Fin.last (d + 1))) ^ 2)]
    have hr1 : 0 < p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2 := by
      rw [h1]; exact sq_pos_of_pos (ξ.2 (Fin.castSucc (Fin.last d)) (by simp))
    have hr2 : 0 < 1 + ϱ ^ 2 - p.1.2 ^ 2 := by
      rw [h2]; exact sq_pos_of_pos (ξ.2 (Fin.last (d + 1)) (by simp))
    have hlt : p.1.2 ^ 2 < (Real.sqrt (1 + ϱ ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith
    refine ⟨(Real.sqrt_sq (norm_nonneg _)).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _)
        (by linarith)), by nlinarith [Real.sqrt_nonneg (1 + ϱ ^ 2)],
      by nlinarith [sq_nonneg ‖p.1.1‖]⟩⟩
  left_inv p := Subtype.ext (Prod.ext (lift_left_inv_fst d hϱ (by norm_num) _)
    (by rw [lift_left_inv_snd d hϱ (by norm_num) _, abs_of_nonpos (by linarith [p.2.2.2])]; ring))
  right_inv ξ := Subtype.ext (lift_right_inv_sphere d hϱ (by norm_num)
    ⟨ξ.1, openSphereQuadrant_subset_sphereQuadrant (d + 1) (d + 1) ξ.2⟩)

theorem inner_openUpperSolidHyperboloidEquiv (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (p q : openUpperSolidHyperboloid d ϱ) :
    ⟪((openUpperSolidHyperboloidEquiv d hϱ p).1 : EuclideanSpace ℝ (Fin (d + 2))),
        ((openUpperSolidHyperboloidEquiv d hϱ q).1 : EuclideanSpace ℝ (Fin (d + 2)))⟫ =
      solidHyperboloidCosDist d ϱ ⟨p.1, (openUpperSolidHyperboloid_subset_upper hϱ p.2).1⟩
        ⟨q.1, (openUpperSolidHyperboloid_subset_upper hϱ q.2).1⟩ := by
  change ⟪(solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num) _ :
      EuclideanSpace ℝ (Fin (d + 2))),
    (solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num) _ :
      EuclideanSpace ℝ (Fin (d + 2)))⟫ = _
  rw [inner_solidHyperboloidLiftSphere, solidHyperboloidCosDist_def]; ring

theorem inner_openLowerSolidHyperboloidEquiv (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (p q : openLowerSolidHyperboloid d ϱ) :
    ⟪((openLowerSolidHyperboloidEquiv d hϱ p).1 : EuclideanSpace ℝ (Fin (d + 2))),
        ((openLowerSolidHyperboloidEquiv d hϱ q).1 : EuclideanSpace ℝ (Fin (d + 2)))⟫ =
      solidHyperboloidCosDist d ϱ ⟨p.1, (openLowerSolidHyperboloid_subset_lower hϱ p.2).1⟩
        ⟨q.1, (openLowerSolidHyperboloid_subset_lower hϱ q.2).1⟩ := by
  change ⟪(solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num) _ :
      EuclideanSpace ℝ (Fin (d + 2))),
    (solidHyperboloidLiftSphere d hϱ 1 1 (by norm_num) (by norm_num) _ :
      EuclideanSpace ℝ (Fin (d + 2)))⟫ = _
  rw [inner_solidHyperboloidLiftSphere, solidHyperboloidCosDist_def]; ring

end SolidHyperboloidGeometry

/-! ### Section 4.3(b): Errata Counterexamples and Repaired $\Phi$ / $\mathrm{S}\Phi$ -/

section SolidHyperboloidPDF

theorem isPosDefOnDomain_upperSolidHyperboloid_iff_quadrant (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (f : ℝ → ℝ) :
    IsPosDefOnDomain (fun p q : upperSolidHyperboloid d ϱ ↦
        solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      IsPosDefOnDomain (fun ξ η : sphereQuadrant (d + 1) (d + 1) ↦
        ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 2))), (η.1 : EuclideanSpace ℝ (Fin (d + 2)))⟫) f :=
  isPosDefOnDomain_congr_equiv (upperSolidHyperboloidEquiv d hϱ)
    (inner_upperSolidHyperboloidEquiv d hϱ) f

theorem isPosDefOnDomain_lowerSolidHyperboloid_iff_quadrant (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (f : ℝ → ℝ) :
    IsPosDefOnDomain (fun p q : lowerSolidHyperboloid d ϱ ↦
        solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      IsPosDefOnDomain (fun ξ η : sphereQuadrant (d + 1) (d + 1) ↦
        ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 2))), (η.1 : EuclideanSpace ℝ (Fin (d + 2)))⟫) f :=
  isPosDefOnDomain_congr_equiv (lowerSolidHyperboloidEquiv d hϱ)
    (inner_lowerSolidHyperboloidEquiv d hϱ) f

theorem isStrictlyPosDefOnDomain_upperSolidHyperboloid_iff_quadrant (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (f : ℝ → ℝ) :
    IsStrictlyPosDefOnDomain (fun p q : upperSolidHyperboloid d ϱ ↦
        solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      IsStrictlyPosDefOnDomain (fun ξ η : sphereQuadrant (d + 1) (d + 1) ↦
        ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 2))), (η.1 : EuclideanSpace ℝ (Fin (d + 2)))⟫) f :=
  isStrictlyPosDefOnDomain_congr_equiv (upperSolidHyperboloidEquiv d hϱ)
    (inner_upperSolidHyperboloidEquiv d hϱ) f

theorem isStrictlyPosDefOnDomain_lowerSolidHyperboloid_iff_quadrant (d : ℕ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (f : ℝ → ℝ) :
    IsStrictlyPosDefOnDomain (fun p q : lowerSolidHyperboloid d ϱ ↦
        solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      IsStrictlyPosDefOnDomain (fun ξ η : sphereQuadrant (d + 1) (d + 1) ↦
        ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 2))), (η.1 : EuclideanSpace ℝ (Fin (d + 2)))⟫) f :=
  isStrictlyPosDefOnDomain_congr_equiv (lowerSolidHyperboloidEquiv d hϱ)
    (inner_lowerSolidHyperboloidEquiv d hϱ) f

/-- **Counterexample (wrong Gegenbauer parameter `(d - 1) / 2` at `d = 2`)**: for every `0 ≤ ϱ`,
`C_2^{1/2}(u) = (3 u^2 - 1) / 2` fails `IsPosDefOnDomain` on `upperSolidHyperboloid 2 ϱ`. -/
theorem not_isPosDefOnDomain_upperSolidHyperboloid_gegenbauer_half_two {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    ¬ IsPosDefOnDomain (fun p q : upperSolidHyperboloid 2 ϱ ↦
        solidHyperboloidCosDist 2 ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)
      (fun u : ℝ ↦ (Polynomial.gegenbauerPoly ℝ (((2 : ℝ) - 1) / 2) 2).eval u) := by
  rw [isPosDefOnDomain_upperSolidHyperboloid_iff_quadrant 2 hϱ,
    isPosDefOnDomain_iff_sum_nonneg fun _ _ ↦ real_inner_comm _ _]
  rintro ⟨-, hnn⟩
  let e : Fin 4 → sphereQuadrant 3 3 := fun i ↦
    ⟨⟨EuclideanSpace.single i (1 : ℝ),
        by rw [mem_sphere_zero_iff_norm, PiLp.norm_single]; norm_num⟩,
      fun j _ ↦ by simp only [PiLp.single_apply]; split_ifs <;> norm_num⟩
  have hinj : Function.Injective e := fun i j hij ↦ by
    have hval := congrArg (fun ξ : sphereQuadrant 3 3 ↦ (ξ.1 : EuclideanSpace ℝ (Fin 4)) i) hij
    simp only [e, PiLp.single_apply, ↓reduceIte] at hval
    by_contra hne
    simp [hne] at hval
  have hsum := hnn 4 e hinj (fun _ ↦ 1)
  have hev (u : ℝ) : (Polynomial.gegenbauerPoly ℝ (((2 : ℝ) - 1) / 2) 2).eval u =
      (3 / 2 : ℝ) * u ^ 2 - 1 / 2 := by
    rw [show (((2 : ℝ) - 1) / 2) = 1 / 2 by norm_num, Polynomial.gegenbauerPoly_half_two]; simp
  have hinner (i j : Fin 4) : ⟪((e i).1 : EuclideanSpace ℝ (Fin 4)),
      ((e j).1 : EuclideanSpace ℝ (Fin 4))⟫ = if i = j then 1 else 0 := by
    change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ = _
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simp only [hev, hinner, one_mul, mul_one, Fin.sum_univ_four] at hsum; norm_num at hsum

/-- **Counterexample (`d = 1` degeneracy of `(d - 1) / 2 = 0`)**: `∑' n, (1/2)^n C_n^0(u) = 1`
fails `IsStrictlyPosDefOnDomain` on `upperSolidHyperboloid 1 ϱ` (`0 ≤ ϱ`). -/
theorem not_isStrictlyPosDefOnDomain_upperSolidHyperboloid_param_zero {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    let f : ℝ → ℝ := fun u ↦ ∑' n : ℕ,
      (1 / 2 : ℝ) ^ n * (Polynomial.gegenbauerPoly ℝ (((1 : ℝ) - 1) / 2) n).eval u
    (∀ u : ℝ, f u = 1) ∧
      ¬ IsStrictlyPosDefOnDomain (fun p q : upperSolidHyperboloid 1 ϱ ↦
        solidHyperboloidCosDist 1 ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f := by
  intro f
  have hfeq : ∀ u : ℝ, f u = 1 := fun u ↦ by
    dsimp only [f]; rw [show (((1 : ℝ) - 1) / 2) = 0 by norm_num, tsum_eq_single 0]
    · simp
    · intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [Polynomial.gegenbauerPoly_zero_param_succ, Polynomial.eval_zero, mul_zero]
  refine ⟨hfeq, ?_⟩
  rw [isStrictlyPosDefOnDomain_upperSolidHyperboloid_iff_quadrant 1 hϱ, funext hfeq]
  have _inst : Nontrivial (sphereQuadrant 2 2) := nontrivial_sphereQuadrant (by omega) 2
  exact not_isStrictlyPosDefOnDomain_const _ 1

/-- **Counterexample (closed-sheet boundary antipodes)**: for `1 ≤ d`, `0 ≤ ϱ`, `Real.cosh`
lies in $\Phi({}_\varrho\mathbb{X}_+^{d+1})$ with infinitely many positive `gegenbauerCoeff (d / 2)`
coefficients yet fails $\mathrm{S}\Phi({}_\varrho\mathbb{X}_+^{d+1})$. -/
theorem not_isStrictlyPosDefOnDomain_cosh_upperSolidHyperboloid {d : ℕ} (hd : 1 ≤ d)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    IsPosDefOnDomain (fun p q : upperSolidHyperboloid d ϱ ↦
        solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) Real.cosh ∧
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff ((d : ℝ) / 2) Real.cosh n}.Infinite ∧
      ¬ IsStrictlyPosDefOnDomain (fun p q : upperSolidHyperboloid d ϱ ↦
        solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) Real.cosh := by
  obtain ⟨hsph, hinf, hnot⟩ :=
    not_isStrictlyPosDefOnDomain_cosh_sphereQuadrant_of_two_le (d := d + 1) (k := d + 1)
      (by omega) (by omega)
  have hparam : (((d + 1 : ℕ) : ℝ) - 1) / 2 = (d : ℝ) / 2 := by push_cast; ring
  rw [hparam] at hinf
  obtain ⟨hf, hnn⟩ := (isPosDefOnDomain_sphere_iff (d := d + 1) (by omega) Real.cosh).mp hsph
  refine ⟨(isPosDefOnDomain_upperSolidHyperboloid_iff_quadrant d hϱ Real.cosh).mpr
      (isPosDefOnDomain_sphereQuadrant_of_gegenbauerCoeff_nonneg (d := d + 1) (by omega)
        (d + 1) hf hnn),
    hinf, mt (isStrictlyPosDefOnDomain_upperSolidHyperboloid_iff_quadrant d hϱ Real.cosh).mp hnot⟩

private lemma param_succ_eq_half (d : ℕ) : (((d + 1 : ℕ) : ℝ) - 1) / 2 = (d : ℝ) / 2 := by
  push_cast; ring

theorem isPosDefOnDomain_upperSolidHyperboloid_of_gegenbauerCoeff_nonneg {d : ℕ} (hd : 1 ≤ d)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n) :
    IsPosDefOnDomain (fun p q : upperSolidHyperboloid d ϱ ↦
        solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f := by
  rw [isPosDefOnDomain_upperSolidHyperboloid_iff_quadrant d hϱ]
  exact isPosDefOnDomain_sphereQuadrant_of_gegenbauerCoeff_nonneg (d := d + 1) (by omega)
    (d + 1) hf (by simpa only [param_succ_eq_half] using hnn)

theorem isPosDefOnDomain_lowerSolidHyperboloid_of_gegenbauerCoeff_nonneg {d : ℕ} (hd : 1 ≤ d)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n) :
    IsPosDefOnDomain (fun p q : lowerSolidHyperboloid d ϱ ↦
        solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f := by
  rw [isPosDefOnDomain_lowerSolidHyperboloid_iff_quadrant d hϱ]
  exact isPosDefOnDomain_sphereQuadrant_of_gegenbauerCoeff_nonneg (d := d + 1) (by omega)
    (d + 1) hf (by simpa only [param_succ_eq_half] using hnn)

theorem isPosDefOnDistDomain_upperSolidHyperboloid_of_gegenbauerCoeff_nonneg {d : ℕ} (hd : 1 ≤ d)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n) :
    IsPosDefOnDistDomain (fun p q : upperSolidHyperboloid d ϱ ↦
        solidHyperboloidDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f :=
  (isPosDefOnDistDomain_iff_of_eq_arccos
    (cosDist := fun p q : upperSolidHyperboloid d ϱ ↦
      solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)
    (fun p q ↦ solidHyperboloidCosDist_mem_Icc d hϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)
    (fun p q ↦ solidHyperboloidDist_def d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f).mpr
    (isPosDefOnDomain_upperSolidHyperboloid_of_gegenbauerCoeff_nonneg hd hϱ hf hnn)

theorem isPosDefOnDistDomain_lowerSolidHyperboloid_of_gegenbauerCoeff_nonneg {d : ℕ} (hd : 1 ≤ d)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n) :
    IsPosDefOnDistDomain (fun p q : lowerSolidHyperboloid d ϱ ↦
        solidHyperboloidDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f :=
  (isPosDefOnDistDomain_iff_of_eq_arccos
    (cosDist := fun p q : lowerSolidHyperboloid d ϱ ↦
      solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)
    (fun p q ↦ solidHyperboloidCosDist_mem_Icc d hϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)
    (fun p q ↦ solidHyperboloidDist_def d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f).mpr
    (isPosDefOnDomain_lowerSolidHyperboloid_of_gegenbauerCoeff_nonneg hd hϱ hf hnn)

theorem isPosDefOnDomain_upperSolidHyperboloid_of_hasSum {d : ℕ} (hd : 1 ≤ d)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {f : ℝ → ℝ} {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 ≤ a n)
    (hsum : Summable (fun n : ℕ ↦ a n * (Polynomial.gegenbauerPoly ℝ ((d : ℝ) / 2) n).eval 1))
    (hhas : ∀ t ∈ Icc (-1 : ℝ) 1,
      HasSum (fun n : ℕ ↦ a n * (Polynomial.gegenbauerPoly ℝ ((d : ℝ) / 2) n).eval t) (f t)) :
    IsPosDefOnDomain (fun p q : upperSolidHyperboloid d ϱ ↦
        solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ∧
      IsPosDefOnDistDomain (fun p q : upperSolidHyperboloid d ϱ ↦
        solidHyperboloidDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f := by
  have hsph := (isPosDefOnDomain_sphere_iff_exists_hasSum (d := d + 1) (by omega) f).mpr
    ⟨a, ha, by simpa only [param_succ_eq_half] using hsum,
      by simpa only [param_succ_eq_half] using hhas⟩
  obtain ⟨hf, hnn⟩ := (isPosDefOnDomain_sphere_iff (d := d + 1) (by omega) f).mp hsph
  rw [param_succ_eq_half] at hnn
  exact ⟨isPosDefOnDomain_upperSolidHyperboloid_of_gegenbauerCoeff_nonneg hd hϱ hf hnn,
    isPosDefOnDistDomain_upperSolidHyperboloid_of_gegenbauerCoeff_nonneg hd hϱ hf hnn⟩

theorem isPosDefOnDomain_lowerSolidHyperboloid_of_hasSum {d : ℕ} (hd : 1 ≤ d)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {f : ℝ → ℝ} {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 ≤ a n)
    (hsum : Summable (fun n : ℕ ↦ a n * (Polynomial.gegenbauerPoly ℝ ((d : ℝ) / 2) n).eval 1))
    (hhas : ∀ t ∈ Icc (-1 : ℝ) 1,
      HasSum (fun n : ℕ ↦ a n * (Polynomial.gegenbauerPoly ℝ ((d : ℝ) / 2) n).eval t) (f t)) :
    IsPosDefOnDomain (fun p q : lowerSolidHyperboloid d ϱ ↦
        solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ∧
      IsPosDefOnDistDomain (fun p q : lowerSolidHyperboloid d ϱ ↦
        solidHyperboloidDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f := by
  have hsph := (isPosDefOnDomain_sphere_iff_exists_hasSum (d := d + 1) (by omega) f).mpr
    ⟨a, ha, by simpa only [param_succ_eq_half] using hsum,
      by simpa only [param_succ_eq_half] using hhas⟩
  obtain ⟨hf, hnn⟩ := (isPosDefOnDomain_sphere_iff (d := d + 1) (by omega) f).mp hsph
  rw [param_succ_eq_half] at hnn
  exact ⟨isPosDefOnDomain_lowerSolidHyperboloid_of_gegenbauerCoeff_nonneg hd hϱ hf hnn,
    isPosDefOnDistDomain_lowerSolidHyperboloid_of_gegenbauerCoeff_nonneg hd hϱ hf hnn⟩

theorem isStrictlyPosDefOnDomain_openUpperSolidHyperboloid_iff {d : ℕ} (hd : 1 ≤ d)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n) :
    IsStrictlyPosDefOnDomain (fun p q : openUpperSolidHyperboloid d ϱ ↦
        solidHyperboloidCosDist d ϱ
          ⟨p.1, (openUpperSolidHyperboloid_subset_upper hϱ p.2).1⟩
          ⟨q.1, (openUpperSolidHyperboloid_subset_upper hϱ q.2).1⟩) f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n}.Infinite := by
  refine (isStrictlyPosDefOnDomain_congr_equiv
    (cosDist₂ := fun ξ η : openSphereQuadrant (d + 1) (d + 1) ↦
      ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 2))), (η.1 : EuclideanSpace ℝ (Fin (d + 2)))⟫)
    (openUpperSolidHyperboloidEquiv d hϱ) (inner_openUpperSolidHyperboloidEquiv d hϱ) f).trans ?_
  simpa only [param_succ_eq_half] using
    isStrictlyPosDefOnDomain_openSphereQuadrant_iff (d := d + 1) (k := d + 1)
      (by omega) (by omega) hf (by simpa only [param_succ_eq_half] using hnn)

theorem isStrictlyPosDefOnDomain_openLowerSolidHyperboloid_iff {d : ℕ} (hd : 1 ≤ d)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n) :
    IsStrictlyPosDefOnDomain (fun p q : openLowerSolidHyperboloid d ϱ ↦
        solidHyperboloidCosDist d ϱ
          ⟨p.1, (openLowerSolidHyperboloid_subset_lower hϱ p.2).1⟩
          ⟨q.1, (openLowerSolidHyperboloid_subset_lower hϱ q.2).1⟩) f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n}.Infinite := by
  refine (isStrictlyPosDefOnDomain_congr_equiv
    (cosDist₂ := fun ξ η : openSphereQuadrant (d + 1) (d + 1) ↦
      ⟪(ξ.1 : EuclideanSpace ℝ (Fin (d + 2))), (η.1 : EuclideanSpace ℝ (Fin (d + 2)))⟫)
    (openLowerSolidHyperboloidEquiv d hϱ) (inner_openLowerSolidHyperboloidEquiv d hϱ) f).trans ?_
  simpa only [param_succ_eq_half] using
    isStrictlyPosDefOnDomain_openSphereQuadrant_iff (d := d + 1) (k := d + 1)
      (by omega) (by omega) hf (by simpa only [param_succ_eq_half] using hnn)

theorem isStrictlyPosDefOnDistDomain_openUpperSolidHyperboloid_iff {d : ℕ} (hd : 1 ≤ d)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n) :
    IsStrictlyPosDefOnDistDomain (fun p q : openUpperSolidHyperboloid d ϱ ↦
        solidHyperboloidDist d ϱ
          ⟨p.1, (openUpperSolidHyperboloid_subset_upper hϱ p.2).1⟩
          ⟨q.1, (openUpperSolidHyperboloid_subset_upper hϱ q.2).1⟩) f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n}.Infinite := by
  refine (isStrictlyPosDefOnDistDomain_iff_of_eq_arccos
    (cosDist := fun p q : openUpperSolidHyperboloid d ϱ ↦ solidHyperboloidCosDist d ϱ
      ⟨p.1, (openUpperSolidHyperboloid_subset_upper hϱ p.2).1⟩
      ⟨q.1, (openUpperSolidHyperboloid_subset_upper hϱ q.2).1⟩)
    (fun p q ↦ solidHyperboloidCosDist_mem_Icc d hϱ _ _)
    (fun p q ↦ solidHyperboloidDist_def d ϱ _ _) f).trans ?_
  exact isStrictlyPosDefOnDomain_openUpperSolidHyperboloid_iff hd hϱ hf hnn

theorem isStrictlyPosDefOnDomain_upperSolidHyperboloid_one_iff {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff ((1 : ℝ) / 2) f n) :
    IsStrictlyPosDefOnDomain (fun p q : upperSolidHyperboloid 1 ϱ ↦
        solidHyperboloidCosDist 1 ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff ((1 : ℝ) / 2) f n}.Infinite ∧
        (∃ n : ℕ, Even n ∧ 0 < Polynomial.gegenbauerCoeff ((1 : ℝ) / 2) f n) ∧
        (∃ n : ℕ, Odd n ∧ 0 < Polynomial.gegenbauerCoeff ((1 : ℝ) / 2) f n) := by
  rw [isStrictlyPosDefOnDomain_upperSolidHyperboloid_iff_quadrant 1 hϱ]
  simpa only [show (((2 : ℕ) : ℝ) - 1) / 2 = (1 : ℝ) / 2 by norm_num] using
    isStrictlyPosDefOnDomain_sphereQuadrant_two_iff (d := 2) (by omega) hf
      (by simpa only [show (((2 : ℕ) : ℝ) - 1) / 2 = (1 : ℝ) / 2 by norm_num] using hnn)

theorem isStrictlyPosDefOnDomain_lowerSolidHyperboloid_one_iff {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff ((1 : ℝ) / 2) f n) :
    IsStrictlyPosDefOnDomain (fun p q : lowerSolidHyperboloid 1 ϱ ↦
        solidHyperboloidCosDist 1 ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      {n : ℕ | 0 < Polynomial.gegenbauerCoeff ((1 : ℝ) / 2) f n}.Infinite ∧
        (∃ n : ℕ, Even n ∧ 0 < Polynomial.gegenbauerCoeff ((1 : ℝ) / 2) f n) ∧
        (∃ n : ℕ, Odd n ∧ 0 < Polynomial.gegenbauerCoeff ((1 : ℝ) / 2) f n) := by
  rw [isStrictlyPosDefOnDomain_lowerSolidHyperboloid_iff_quadrant 1 hϱ]
  simpa only [show (((2 : ℕ) : ℝ) - 1) / 2 = (1 : ℝ) / 2 by norm_num] using
    isStrictlyPosDefOnDomain_sphereQuadrant_two_iff (d := 2) (by omega) hf
      (by simpa only [show (((2 : ℕ) : ℝ) - 1) / 2 = (1 : ℝ) / 2 by norm_num] using hnn)

theorem isStrictlyPosDefOnDomain_upperSolidHyperboloid_iff {d : ℕ} (hd : 2 ≤ d)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n) :
    IsStrictlyPosDefOnDomain (fun p q : upperSolidHyperboloid d ϱ ↦
        solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      {n : ℕ | Even n ∧ 0 < Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n}.Infinite ∧
        {n : ℕ | Odd n ∧ 0 < Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n}.Infinite := by
  rw [isStrictlyPosDefOnDomain_upperSolidHyperboloid_iff_quadrant d hϱ]
  simpa only [param_succ_eq_half] using
    isStrictlyPosDefOnDomain_sphereQuadrant_iff_of_three_le (d := d + 1) (k := d + 1)
      (by omega) (by omega) hf (by simpa only [param_succ_eq_half] using hnn)

theorem isStrictlyPosDefOnDomain_lowerSolidHyperboloid_iff {d : ℕ} (hd : 2 ≤ d)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n) :
    IsStrictlyPosDefOnDomain (fun p q : lowerSolidHyperboloid d ϱ ↦
        solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      {n : ℕ | Even n ∧ 0 < Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n}.Infinite ∧
        {n : ℕ | Odd n ∧ 0 < Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n}.Infinite := by
  rw [isStrictlyPosDefOnDomain_lowerSolidHyperboloid_iff_quadrant d hϱ]
  simpa only [param_succ_eq_half] using
    isStrictlyPosDefOnDomain_sphereQuadrant_iff_of_three_le (d := d + 1) (k := d + 1)
      (by omega) (by omega) hf (by simpa only [param_succ_eq_half] using hnn)

theorem isStrictlyPosDefOnDistDomain_upperSolidHyperboloid_iff {d : ℕ} (hd : 2 ≤ d)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hnn : ∀ n : ℕ, 0 ≤ Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n) :
    IsStrictlyPosDefOnDistDomain (fun p q : upperSolidHyperboloid d ϱ ↦
        solidHyperboloidDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f ↔
      {n : ℕ | Even n ∧ 0 < Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n}.Infinite ∧
        {n : ℕ | Odd n ∧ 0 < Polynomial.gegenbauerCoeff ((d : ℝ) / 2) f n}.Infinite := by
  refine (isStrictlyPosDefOnDistDomain_iff_of_eq_arccos
    (cosDist := fun p q : upperSolidHyperboloid d ϱ ↦
      solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)
    (fun p q ↦ solidHyperboloidCosDist_mem_Icc d hϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)
    (fun p q ↦ solidHyperboloidDist_def d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) f).trans ?_
  exact isStrictlyPosDefOnDomain_upperSolidHyperboloid_iff hd hϱ hf hnn

private lemma posSemidef_sheet_cosDist_gegenbauer {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    {U : Type*} (e : U ≃ sphereQuadrant (d + 1) (d + 1)) (cd : U → U → ℝ)
    (he : ∀ p q : U, ⟪((e p).1 : EuclideanSpace ℝ (Fin (d + 2))),
      ((e q).1 : EuclideanSpace ℝ (Fin (d + 2)))⟫ = cd p q) :
    Matrix.PosSemidef (fun p q : U ↦ (scaledGegenbauerPoly ℝ ((d : ℝ) / 2) n).eval (cd p q)) := by
  have hsph := (InnerProductSpace.posSemidef_gegenbauerPoly_sphere (d := d + 1)
    (by omega) n).submatrix (fun p : U ↦ (e p).1)
  have hscaled := hsph.smul (by positivity : 0 ≤ (((n : ℝ) + (d : ℝ) / 2) / ((d : ℝ) / 2)))
  have hmat : (((((n : ℝ) + (d : ℝ) / 2) / ((d : ℝ) / 2)) •
        Matrix.submatrix (fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
          (Polynomial.gegenbauerPoly ℝ ((((d + 1 : ℕ) : ℝ) - 1) / 2) n).eval
            ⟪(ξ : EuclideanSpace ℝ (Fin (d + 2))), (η : EuclideanSpace ℝ (Fin (d + 2)))⟫)
          (fun p : U ↦ (e p).1) (fun p : U ↦ (e p).1))) =
      (fun p q : U ↦ (scaledGegenbauerPoly ℝ ((d : ℝ) / 2) n).eval (cd p q)) := by
    ext p q
    change (((n : ℝ) + (d : ℝ) / 2) / ((d : ℝ) / 2)) * (Polynomial.gegenbauerPoly ℝ
        ((((d + 1 : ℕ) : ℝ) - 1) / 2) n).eval ⟪((e p).1 : EuclideanSpace ℝ (Fin (d + 2))),
          ((e q).1 : EuclideanSpace ℝ (Fin (d + 2)))⟫ = _
    rw [param_succ_eq_half, he p q, eval_scaledGegenbauerPoly]
  exact hmat ▸ hscaled

/-- Positive semidefiniteness of `Z_n^{d/2}(solidHyperboloidCosDist)` on the upper sheet
${}_\varrho\mathbb{X}_+^{d+1}$ (`1 ≤ d`, `0 ≤ ϱ`). -/
theorem posSemidef_upperSolidHyperboloid_cosDist_gegenbauer {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    Matrix.PosSemidef (fun p q : upperSolidHyperboloid d ϱ ↦
      (scaledGegenbauerPoly ℝ ((d : ℝ) / 2) n).eval
        (solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)) :=
  posSemidef_sheet_cosDist_gegenbauer hd n (upperSolidHyperboloidEquiv d hϱ)
    (fun p q ↦ solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)
    (inner_upperSolidHyperboloidEquiv d hϱ)

/-- Positive semidefiniteness of `Z_n^{d/2}(solidHyperboloidCosDist)` on the lower sheet
${}_\varrho\mathbb{X}_-^{d+1}$ (`1 ≤ d`, `0 ≤ ϱ`). -/
theorem posSemidef_lowerSolidHyperboloid_cosDist_gegenbauer {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    Matrix.PosSemidef (fun p q : lowerSolidHyperboloid d ϱ ↦
      (scaledGegenbauerPoly ℝ ((d : ℝ) / 2) n).eval
        (solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)) :=
  posSemidef_sheet_cosDist_gegenbauer hd n (lowerSolidHyperboloidEquiv d hϱ)
    (fun p q ↦ solidHyperboloidCosDist d ϱ ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩)
    (inner_lowerSolidHyperboloidEquiv d hϱ)

end SolidHyperboloidPDF

section MeasureHelpers

open MeasureTheory

/-- One-dimensional pushforward of `ENNReal.ofReal |s * u / √(c₀ + u²)| * f (s * √(c₀ + u²))`
over the symmetric punctured interval `(-r, 0) ∪ (0, r)` (`0 ≤ c₀`, `0 < r`, `s² = 1`). -/
theorem lintegral_sqrt_fiber_double {c₀ r : ℝ} (hc₀ : 0 ≤ c₀) (hr : 0 < r) {s : ℝ}
    (hs : s ^ 2 = 1) (f : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioo (-r) 0, ENNReal.ofReal |s * u / Real.sqrt (c₀ + u ^ 2)| *
          f (s * Real.sqrt (c₀ + u ^ 2))) +
        (∫⁻ u in Ioo 0 r, ENNReal.ofReal |s * u / Real.sqrt (c₀ + u ^ 2)| *
          f (s * Real.sqrt (c₀ + u ^ 2))) =
      (2 : ℝ≥0∞) * ∫⁻ t in {t : ℝ | 0 < s * t ∧ c₀ < t ^ 2 ∧ t ^ 2 < c₀ + r ^ 2}, f t := by
  let g : ℝ → ℝ := fun u ↦ s * Real.sqrt (c₀ + u ^ 2)
  let g' : ℝ → ℝ := fun u ↦ s * u / Real.sqrt (c₀ + u ^ 2)
  let Timg : Set ℝ := {t : ℝ | 0 < s * t ∧ c₀ < t ^ 2 ∧ t ^ 2 < c₀ + r ^ 2}
  have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; norm_num at hs
  have hderiv (u : ℝ) (hu : u ≠ 0) : HasDerivAt g (g' u) u := by
    have hrad : 0 < c₀ + u ^ 2 := by linarith [sq_pos_of_ne_zero hu]
    have h1 : HasDerivAt (fun v : ℝ ↦ c₀ + v ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_add c₀
    have h3 := (h1.sqrt hrad.ne').const_mul s
    rwa [show s * (2 * u / (2 * Real.sqrt (c₀ + u ^ 2))) = g' u by
      dsimp only [g']; field_simp] at h3
  have hinj_base {u₁ u₂ : ℝ} (h : g u₁ = g u₂) : u₁ ^ 2 = u₂ ^ 2 := by
    have h1 := congrArg (· ^ 2) (mul_left_cancel₀ hs0 h)
    rw [Real.sq_sqrt (by linarith [sq_nonneg u₁]),
      Real.sq_sqrt (by linarith [sq_nonneg u₂])] at h1
    linarith
  have hinj_pos : InjOn g (Ioo 0 r) := fun u₁ hu₁ u₂ hu₂ h ↦ by
    nlinarith [hinj_base h, hu₁.1, hu₂.1]
  have hinj_neg : InjOn g (Ioo (-r) 0) := fun u₁ hu₁ u₂ hu₂ h ↦ by
    nlinarith [hinj_base h, hu₁.2, hu₂.2]
  have hmem_t {t : ℝ} (ht : t ∈ Timg) :
      Real.sqrt (t ^ 2 - c₀) ∈ Ioo 0 r ∧ g (Real.sqrt (t ^ 2 - c₀)) = t ∧
        -Real.sqrt (t ^ 2 - c₀) ∈ Ioo (-r) 0 ∧ g (-Real.sqrt (t ^ 2 - c₀)) = t := by
    obtain ⟨hst, hlo, hhi⟩ := ht
    have hu_pos : 0 < Real.sqrt (t ^ 2 - c₀) := Real.sqrt_pos.mpr (by linarith)
    have hu_lt : Real.sqrt (t ^ 2 - c₀) < r := by
      rw [← Real.sqrt_sq hr.le]; exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hu_sq : (Real.sqrt (t ^ 2 - c₀)) ^ 2 = t ^ 2 - c₀ := Real.sq_sqrt (by linarith)
    have hst_abs : |t| = s * t := by
      have h1 : |s| = 1 := by nlinarith [sq_abs s, abs_nonneg s]
      calc |t| = |s| * |t| := by rw [h1, one_mul]
        _ = |s * t| := (abs_mul s t).symm
        _ = s * t := abs_of_pos hst
    have hphi : s * Real.sqrt (c₀ + (t ^ 2 - c₀)) = t := by
      rw [show c₀ + (t ^ 2 - c₀) = t ^ 2 by ring, Real.sqrt_sq_eq_abs, hst_abs, ← mul_assoc,
        ← sq, hs, one_mul]
    refine ⟨⟨hu_pos, hu_lt⟩, ?_, ⟨by linarith, neg_lt_zero.mpr hu_pos⟩, ?_⟩
    · dsimp only [g]; rw [hu_sq]; exact hphi
    · dsimp only [g]; rw [neg_sq, hu_sq]; exact hphi
  have himg_on {I : Set ℝ} (hpos_sq : ∀ u ∈ I, 0 < u ^ 2 ∧ u ^ 2 < r ^ 2)
      (hinv : ∀ t ∈ Timg, ∃ u ∈ I, g u = t) : g '' I = Timg := by
    ext t; refine ⟨?_, hinv t⟩
    rintro ⟨u, hu, rfl⟩
    have hs1 : s * g u = Real.sqrt (c₀ + u ^ 2) := by
      dsimp only [g]; rw [← mul_assoc, ← sq, hs, one_mul]
    have ht2 : (g u) ^ 2 = c₀ + u ^ 2 := by
      dsimp only [g]; rw [mul_pow, hs, one_mul, Real.sq_sqrt (by positivity)]
    exact ⟨by rw [hs1]; exact Real.sqrt_pos.mpr (by linarith [(hpos_sq u hu).1]),
      by rw [ht2]; linarith [(hpos_sq u hu).1], by rw [ht2]; linarith [(hpos_sq u hu).2]⟩
  have himg_pos : g '' Ioo 0 r = Timg :=
    himg_on (fun u hu ↦ ⟨sq_pos_of_pos hu.1, sq_lt_sq' (by linarith [hu.1]) hu.2⟩)
      (fun t ht ↦ ⟨Real.sqrt (t ^ 2 - c₀), (hmem_t ht).1, (hmem_t ht).2.1⟩)
  have himg_neg : g '' Ioo (-r) 0 = Timg :=
    himg_on (fun u hu ↦ ⟨sq_pos_of_neg hu.2, sq_lt_sq' hu.1 (by linarith [hu.2])⟩)
      (fun t ht ↦ ⟨-Real.sqrt (t ^ 2 - c₀), (hmem_t ht).2.2.1, (hmem_t ht).2.2.2⟩)
  have hg_meas : Measurable g := measurable_const.mul (Real.continuous_sqrt.measurable.comp
    (measurable_const.add (measurable_id.pow_const 2)))
  have heval_side (I : Set ℝ) (hI : MeasurableSet I)
      (hd : ∀ u ∈ I, HasDerivWithinAt g (g' u) I u) (hi : InjOn g I) (him : g '' I = Timg) :
      ∫⁻ u in I, ENNReal.ofReal |g' u| * f (g u) = ∫⁻ t in Timg, f t := by
    have hcov := congrArg (fun ν : Measure ℝ ↦ ν Set.univ)
      (TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul hI hd hi (f := f))
    rw [Measure.map_apply hg_meas MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, withDensity_apply f MeasurableSet.univ,
      setLIntegral_univ, setLIntegral_univ, him] at hcov
    exact hcov
  rw [heval_side (Ioo (-r) 0) measurableSet_Ioo
      (fun u hu ↦ (hderiv u hu.2.ne).hasDerivWithinAt) hinj_neg himg_neg,
    heval_side (Ioo 0 r) measurableSet_Ioo
      (fun u hu ↦ (hderiv u hu.1.ne').hasDerivWithinAt) hinj_pos himg_pos, two_mul]

end MeasureHelpers

section SolidHyperboloidBranchHelpers

instance instCompactSpaceSolidHyperboloid (d : ℕ) (ϱ : ℝ) :
    CompactSpace (solidHyperboloid d ϱ) := by
  rw [← isCompact_iff_compactSpace]
  have hclosed : IsClosed (solidHyperboloid d ϱ) := by
    have hset : solidHyperboloid d ϱ =
        {p : EuclideanSpace ℝ (Fin d) × ℝ | ‖p.1‖ ≤ Real.sqrt (p.2 ^ 2 - ϱ ^ 2)} ∩
          ({p | ϱ ≤ |p.2|} ∩ {p | |p.2| ≤ Real.sqrt (1 + ϱ ^ 2)}) := by
      ext p; rw [mem_solidHyperboloid]; rfl
    rw [hset]
    exact (isClosed_le continuous_fst.norm (Real.continuous_sqrt.comp
      ((continuous_snd.pow 2).sub continuous_const))).inter
      ((isClosed_le continuous_const continuous_snd.abs).inter
        (isClosed_le continuous_snd.abs continuous_const))
  have hsub : solidHyperboloid d ϱ ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (1 + ϱ ^ 2)) ×ˢ
        Icc (-Real.sqrt (1 + ϱ ^ 2)) (Real.sqrt (1 + ϱ ^ 2)) := fun p hp ↦ by
    refine ⟨mem_closedBall_zero_iff.mpr (hp.1.trans (Real.sqrt_le_sqrt ?_)), abs_le.mp hp.2.2⟩
    have h1 : |p.2| ^ 2 ≤ (Real.sqrt (1 + ϱ ^ 2)) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg p.2, Real.sqrt_nonneg (1 + ϱ ^ 2)]) hp.2.2
    rw [sq_abs, Real.sq_sqrt (by positivity)] at h1; nlinarith [sq_nonneg ϱ]
  exact ((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset hclosed hsub

/-- One of the 4 reflection-branch kernels $\mathsf{P}_n^{\pm,\pm}((x, t), (y, s))$ on
${}_\varrho\mathbb{X}^{d+1}$ using $Z_n^{d/2}$. -/
def solidHyperboloidBranchKernel (d n : ℕ) (ϱ : ℝ) (s₁ s₂ : Bool)
    (p q : solidHyperboloid d ϱ) : ℝ :=
  (scaledGegenbauerPoly ℝ ((d : ℝ) / 2) n).eval
    (⟪p.1.1, q.1.1⟫ +
      (if s₁ then (-1 : ℝ) else 1) *
        (Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2) *
          Real.sqrt (q.1.2 ^ 2 - ϱ ^ 2 - ‖q.1.1‖ ^ 2)) +
      (if s₂ then (-1 : ℝ) else 1) *
        (Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2) * Real.sqrt (1 + ϱ ^ 2 - q.1.2 ^ 2)))

@[simp, grind =]
theorem solidHyperboloidBranchKernel_apply (d n : ℕ) (ϱ : ℝ) (s₁ s₂ : Bool)
    (p q : solidHyperboloid d ϱ) :
    solidHyperboloidBranchKernel d n ϱ s₁ s₂ p q =
      (scaledGegenbauerPoly ℝ ((d : ℝ) / 2) n).eval
        (⟪p.1.1, q.1.1⟫ +
          (if s₁ then (-1 : ℝ) else 1) *
            (Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2) *
              Real.sqrt (q.1.2 ^ 2 - ϱ ^ 2 - ‖q.1.1‖ ^ 2)) +
          (if s₂ then (-1 : ℝ) else 1) *
            (Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2) * Real.sqrt (1 + ϱ ^ 2 - q.1.2 ^ 2))) := by rfl

theorem solidHyperboloidBranchKernel_false_false_eq (d n : ℕ) (ϱ : ℝ)
    (p q : solidHyperboloid d ϱ) :
    solidHyperboloidBranchKernel d n ϱ false false p q =
      (scaledGegenbauerPoly ℝ ((d : ℝ) / 2) n).eval (solidHyperboloidCosDist d ϱ p q) := by simp

theorem solidHyperboloidBranchKernel_eq_sign_of_same_sheet (d n : ℕ) (ϱ : ℝ) (s₁ s₂ : Bool)
    {p q : solidHyperboloid d ϱ} (hpos : 0 < p.1.2 * q.1.2) :
    solidHyperboloidBranchKernel d n ϱ s₁ s₂ p q =
      (scaledGegenbauerPoly ℝ ((d : ℝ) / 2) n).eval
        ((⟪p.1.1, q.1.1⟫ +
          (if s₁ then (-1 : ℝ) else 1) *
            (Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2) *
              Real.sqrt (q.1.2 ^ 2 - ϱ ^ 2 - ‖q.1.1‖ ^ 2))) * Real.sign (p.1.2 * q.1.2) +
          (if s₂ then (-1 : ℝ) else 1) *
            (Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2) * Real.sqrt (1 + ϱ ^ 2 - q.1.2 ^ 2))) := by
  rw [solidHyperboloidBranchKernel_apply, Real.sign_of_pos hpos, mul_one]

/-- Positive semidefiniteness of the $(+, +)$-branch kernel `solidHyperboloidBranchKernel d n ϱ
false false` restricted to the upper sheet ${}_\varrho\mathbb{X}_+^{d+1}$ (`1 ≤ d`, `0 ≤ ϱ`). -/
theorem posSemidef_upperSolidHyperboloid_branchPlusPlus {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    Matrix.PosSemidef (fun p q : upperSolidHyperboloid d ϱ ↦
      solidHyperboloidBranchKernel d n ϱ false false ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) := by
  simpa only [solidHyperboloidBranchKernel_false_false_eq] using
    posSemidef_upperSolidHyperboloid_cosDist_gegenbauer hd n hϱ

/-- Positive semidefiniteness of the $(+, +)$-branch kernel `solidHyperboloidBranchKernel d n ϱ
false false` restricted to the lower sheet ${}_\varrho\mathbb{X}_-^{d+1}$ (`1 ≤ d`, `0 ≤ ϱ`). -/
theorem posSemidef_lowerSolidHyperboloid_branchPlusPlus {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    Matrix.PosSemidef (fun p q : lowerSolidHyperboloid d ϱ ↦
      solidHyperboloidBranchKernel d n ϱ false false ⟨p.1, p.2.1⟩ ⟨q.1, q.2.1⟩) := by
  simpa only [solidHyperboloidBranchKernel_false_false_eq] using
    posSemidef_lowerSolidHyperboloid_cosDist_gegenbauer hd n hϱ

private lemma totalDegree_X_sq_le {n : ℕ} (i : Fin n) :
    ((MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ 2).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])

private lemma totalDegree_sum_X_sq_le {d n : ℕ} (f : Fin d → Fin n) :
    (∑ i : Fin d, (MvPolynomial.X (f i) : MvPolynomial (Fin n) ℝ) ^ 2).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i _ ↦ totalDegree_X_sq_le (f i))

/-- Four-fold sign-reflection averaging of a degree-`≤ m` polynomial in `(x, z₁, z₂)` collapses
to a `t`-even polynomial of degree `≤ m` in `(x, t)` along
`z₁^2 = t^2 - ϱ^2 - ‖x‖^2`, `z₂^2 = 1 + ϱ^2 - t^2`. -/
theorem exists_evenPoly_fourFold_avg (d m : ℕ) (ϱ : ℝ)
    (p : MvPolynomial (Fin (d + 2)) ℝ) (hp : p.totalDegree ≤ m) :
    ∃ P : MvPolynomial (Fin (d + 1)) ℝ, P.totalDegree ≤ m ∧
      (∀ s ∈ P.support, Even (s (Fin.last d))) ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)) (t z₁ z₂ : ℝ),
        z₁ ^ 2 = t ^ 2 - ϱ ^ 2 - ‖x‖ ^ 2 → z₂ ^ 2 = 1 + ϱ ^ 2 - t ^ 2 →
        (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool,
          MvPolynomial.eval (Fin.snoc (Fin.snoc (fun i : Fin d ↦ x i)
            ((if s₁ then (-1 : ℝ) else 1) * z₁))
            ((if s₂ then (-1 : ℝ) else 1) * z₂)) p =
          MvPolynomial.eval (Fin.snoc (fun i : Fin d ↦ x i) t) P := by
  let S₂ : MvPolynomial (Fin (d + 1)) ℝ :=
    1 - (∑ i : Fin d, (MvPolynomial.X (Fin.castSucc i) : MvPolynomial (Fin (d + 1)) ℝ) ^ 2) -
      (MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) ℝ) ^ 2
  have hS₂_deg : S₂.totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_sum_X_sq_le _)))
      (totalDegree_X_sq_le _))
  obtain ⟨q₁, hq₁_deg, hq₁_ev⟩ :=
    exists_mvPolynomial_even_last_subst (d + 1) m S₂ hS₂_deg p hp
  let idxShift : Fin (d + 1) → Fin (d + 2) :=
    Fin.lastCases (Fin.last (d + 1)) (fun j : Fin d ↦ Fin.castSucc (Fin.castSucc j))
  let S₁ : MvPolynomial (Fin (d + 1)) ℝ :=
    (MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) ℝ) ^ 2 - MvPolynomial.C (ϱ ^ 2) -
      ∑ i : Fin d, (MvPolynomial.X (Fin.castSucc i) : MvPolynomial (Fin (d + 1)) ℝ) ^ 2
  have hS₁_deg : S₁.totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le (totalDegree_X_sq_le _)
        (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _)))
      (totalDegree_sum_X_sq_le _))
  obtain ⟨P₀, hP₀_deg, hP₀_ev⟩ := exists_mvPolynomial_even_last_subst (d + 1) m S₁
    hS₁_deg (MvPolynomial.rename idxShift q₁)
    ((MvPolynomial.totalDegree_rename_le _ _).trans hq₁_deg)
  let P : MvPolynomial (Fin (d + 1)) ℝ :=
    ∑ s ∈ P₀.support, if Even (s (Fin.last d)) then MvPolynomial.monomial s (P₀.coeff s) else 0
  have hP_deg : P.totalDegree ≤ m :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ by
      split_ifs
      · exact (MvPolynomial.totalDegree_monomial_le s _).trans
          ((MvPolynomial.le_totalDegree hs).trans hP₀_deg)
      · rw [MvPolynomial.totalDegree_zero]; exact Nat.zero_le _)
  have hP_even : ∀ s ∈ P.support, Even (s (Fin.last d)) := fun s hs ↦ by
    obtain ⟨s', -, hsm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    by_cases hev : Even (s' (Fin.last d))
    · rw [ite_eq_left hev] at hsm
      rwa [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hsm)]
    · rw [ite_eq_right hev, MvPolynomial.support_zero] at hsm; simp at hsm
  have hP_eval (v : Fin d → ℝ) (t : ℝ) :
      MvPolynomial.eval (Fin.snoc v t) P =
        (MvPolynomial.eval (Fin.snoc v t) P₀ + MvPolynomial.eval (Fin.snoc v (-t)) P₀) / 2 := by
    have hP_sum : MvPolynomial.eval (Fin.snoc v t) P = ∑ s ∈ P₀.support,
        MvPolynomial.eval (Fin.snoc v t)
          (if Even (s (Fin.last d)) then MvPolynomial.monomial s (P₀.coeff s) else 0) := by
      dsimp only [P]; rw [map_sum]
    rw [hP_sum, MvPolynomial.eval_eq' (Fin.snoc v t) P₀,
      MvPolynomial.eval_eq' (Fin.snoc v (-t)) P₀, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rcases Nat.even_or_odd (s (Fin.last d)) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [ite_eq_left ⟨k, hk⟩, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hk, show k + k = 2 * k by omega, pow_mul, neg_sq]
      ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, hk⟩), map_zero, hk, pow_add, pow_one, pow_add,
        pow_one, show (-t) ^ (2 * k) = t ^ (2 * k) by rw [pow_mul, neg_sq, ← pow_mul]]; ring
  refine ⟨P, hP_deg, hP_even, fun x t z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  have hxsq := EuclideanSpace.norm_sq_eq x; simp only [Real.norm_eq_abs, sq_abs] at hxsq
  have hstep1 (a : ℝ) (ha : a ^ 2 = z₁ ^ 2) :
      (MvPolynomial.eval (Fin.snoc (Fin.snoc (fun i : Fin d ↦ x i) a) z₂) p +
        MvPolynomial.eval (Fin.snoc (Fin.snoc (fun i : Fin d ↦ x i) a) (-z₂)) p) / 2 =
        MvPolynomial.eval (Fin.snoc (fun i : Fin d ↦ x i) a) q₁ := by
    refine hq₁_ev (Fin.snoc (fun i : Fin d ↦ x i) a) z₂ ?_
    simp only [S₂, map_sub, map_one, map_sum, map_pow, MvPolynomial.eval_X, Fin.snoc_castSucc,
      Fin.snoc_last, ← hxsq]; linarith
  have hstep2 (u : ℝ) (hu : u ^ 2 = t ^ 2) :
      (MvPolynomial.eval (Fin.snoc (fun i : Fin d ↦ x i) z₁) q₁ +
        MvPolynomial.eval (Fin.snoc (fun i : Fin d ↦ x i) (-z₁)) q₁) / 2 =
        MvPolynomial.eval (Fin.snoc (fun i : Fin d ↦ x i) u) P₀ := by
    have hS1_ev : z₁ ^ 2 = MvPolynomial.eval (Fin.snoc (fun i : Fin d ↦ x i) u) S₁ := by
      simp only [S₁, map_sub, map_sum, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Fin.snoc_castSucc, Fin.snoc_last, ← hxsq]; linarith
    have h := hP₀_ev (Fin.snoc (fun i : Fin d ↦ x i) u) z₁ hS1_ev
    have hren (w : ℝ) : MvPolynomial.eval (Fin.snoc (Fin.snoc (fun i : Fin d ↦ x i) u) w)
        (MvPolynomial.rename idxShift q₁) =
        MvPolynomial.eval (Fin.snoc (fun i : Fin d ↦ x i) w) q₁ := by
      rw [MvPolynomial.eval_rename]
      refine congrArg (fun v ↦ MvPolynomial.eval v q₁) (funext fun i ↦ ?_)
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [idxShift, Fin.snoc_last, Fin.snoc_castSucc]
    rwa [hren z₁, hren (-z₁)] at h
  have hpos1 := hstep1 z₁ rfl; have hneg1 := hstep1 (-z₁) (neg_sq z₁)
  have hpos2 := hstep2 t rfl; have hneg2 := hstep2 (-t) (neg_sq t)
  rw [hP_eval]; simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, neg_one_mul, one_mul]
  linarith

end SolidHyperboloidBranchHelpers

section SolidHyperboloidWeightsAndSymmetries

/-- Repaired Chebyshev weight on ${}_\varrho\mathbb{X}^{d+1}$:
$W_{0,0}^\varrho(x, t) = |t| / (\sqrt{1 + \varrho^2 - t^2}\sqrt{t^2 - \varrho^2 - \|x\|^2})$. -/
def solidHyperboloidChebyshevWeight (d : ℕ) (ϱ : ℝ) (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  |p.2| / (Real.sqrt (1 + ϱ ^ 2 - p.2 ^ 2) * Real.sqrt (p.2 ^ 2 - ϱ ^ 2 - ‖p.1‖ ^ 2))

theorem solidHyperboloidChebyshevWeight_def (d : ℕ) (ϱ : ℝ) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    solidHyperboloidChebyshevWeight d ϱ p =
      |p.2| / (Real.sqrt (1 + ϱ ^ 2 - p.2 ^ 2) *
        Real.sqrt (p.2 ^ 2 - ϱ ^ 2 - ‖p.1‖ ^ 2)) := by rfl

@[simp, grind =]
theorem solidHyperboloidChebyshevWeight_apply (d : ℕ) (ϱ : ℝ) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    solidHyperboloidChebyshevWeight d ϱ p =
      |p.2| / (Real.sqrt (1 + ϱ ^ 2 - p.2 ^ 2) *
        Real.sqrt (p.2 ^ 2 - ϱ ^ 2 - ‖p.1‖ ^ 2)) := by rfl

theorem paperChebyshevWeight_neg_radicand_witness (d : ℕ) :
    ((0 : EuclideanSpace ℝ (Fin d)), (2 : ℝ)) ∈ solidHyperboloid d 2 ∧ (1 - (2 : ℝ) ^ 2 < 0) :=
  ⟨⟨by simp, by norm_num,
      by rw [abs_of_nonneg (by norm_num)]; exact Real.le_sqrt_of_sq_le (by norm_num)⟩,
    by norm_num⟩

theorem eval_snoc_neg_eq_of_even_last {d : ℕ} {P : MvPolynomial (Fin (d + 1)) ℝ}
    (heP : ∀ s ∈ P.support, Even (s (Fin.last d))) (x : Fin d → ℝ) (z : ℝ) :
    MvPolynomial.eval (Fin.snoc x (-z)) P = MvPolynomial.eval (Fin.snoc x z) P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
  obtain ⟨k, hk⟩ := heP s hs
  rw [hk, show k + k = 2 * k by omega, pow_mul, pow_mul, neg_sq]

theorem bool_sign_sq (b : Bool) : (if b then (-1 : ℝ) else 1) ^ 2 = 1 := by
  cases b <;> norm_num

/-- Coordinate reflection linear isometry flipping coordinate `k` in `ℝ^{d+2}`. -/
def flipCoordLinearIsometry (d : ℕ) (k : Fin (d + 2)) :
    EuclideanSpace ℝ (Fin (d + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 2)) where
  toFun v := WithLp.toLp 2 (fun i ↦ if i = k then -v i else v i)
  invFun v := WithLp.toLp 2 (fun i ↦ if i = k then -v i else v i)
  left_inv v := by
    ext i; change (if i = k then -(if i = k then -v i else v i) else
      (if i = k then -v i else v i)) = v i; split_ifs <;> ring
  right_inv v := by
    ext i; change (if i = k then -(if i = k then -v i else v i) else
      (if i = k then -v i else v i)) = v i; split_ifs <;> ring
  map_add' u v := by
    ext i; change (if i = k then -(u i + v i) else u i + v i) =
      (if i = k then -u i else u i) + (if i = k then -v i else v i); split_ifs <;> ring
  map_smul' c v := by
    ext i; change (if i = k then -(c * v i) else c * v i) = c * (if i = k then -v i else v i)
    split_ifs <;> ring
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change |if i = k then -v i else v i| ^ 2 = |v i| ^ 2; split_ifs <;> simp

@[simp]
theorem flipCoord_apply (d : ℕ) (k : Fin (d + 2)) (v : EuclideanSpace ℝ (Fin (d + 2)))
    (i : Fin (d + 2)) : (flipCoordLinearIsometry d k v).ofLp i = if i = k then -v i else v i := by
  rfl

/-- Repaired 4-fold reflection reproducing kernel $\mathsf{P}_n^E(W_{0,0}^\varrho; p, q)$. -/
def solidHyperboloidEvenReprodKernel (d n : ℕ) (ϱ : ℝ) (p q : solidHyperboloid d ϱ) : ℝ :=
  (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool, solidHyperboloidBranchKernel d n ϱ s₁ s₂ p q

@[simp, grind =]
theorem solidHyperboloidEvenReprodKernel_apply (d n : ℕ) (ϱ : ℝ) (p q : solidHyperboloid d ϱ) :
    solidHyperboloidEvenReprodKernel d n ϱ p q =
      (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool, solidHyperboloidBranchKernel d n ϱ s₁ s₂ p q := by rfl

theorem solidHyperboloidEvenReprodKernel_symm (d n : ℕ) (ϱ : ℝ) (p q : solidHyperboloid d ϱ) :
    solidHyperboloidEvenReprodKernel d n ϱ p q = solidHyperboloidEvenReprodKernel d n ϱ q p := by
  rw [solidHyperboloidEvenReprodKernel_apply, solidHyperboloidEvenReprodKernel_apply]
  congr 1; refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
  rw [solidHyperboloidBranchKernel_apply, solidHyperboloidBranchKernel_apply, real_inner_comm,
    mul_comm (Real.sqrt (p.1.2 ^ 2 - ϱ ^ 2 - ‖p.1.1‖ ^ 2)),
    mul_comm (Real.sqrt (1 + ϱ ^ 2 - p.1.2 ^ 2))]

/-- Submodule $\mathcal{P}_n^E({}_\varrho\mathbb{X}^{d+1})$ of $t$-even polynomials of total
degree at most `n` restricted to ${}_\varrho\mathbb{X}^{d+1}$. -/
def solidHyperboloidEvenPolySubmodule (d n : ℕ) (ϱ : ℝ) :
    Submodule ℝ (solidHyperboloid d ϱ → ℝ) where
  carrier := {Q | ∃ P : MvPolynomial (Fin (d + 1)) ℝ, P.totalDegree ≤ n ∧
    (∀ s ∈ P.support, Even (s (Fin.last d))) ∧
    ∀ p : solidHyperboloid d ϱ,
      Q p = MvPolynomial.eval (Fin.snoc (fun i : Fin d ↦ p.1.1 i) p.1.2) P}
  zero_mem' := ⟨0, by simp, fun _ hs ↦ by simp at hs, fun _ ↦ by simp⟩
  add_mem' := by
    rintro Q₁ Q₂ ⟨P₁, h1, he1, hQ1⟩ ⟨P₂, h2, he2, hQ2⟩
    refine ⟨P₁ + P₂, (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2), fun s hs ↦
      (Finset.mem_union.mp (MvPolynomial.support_add hs)).elim (he1 s) (he2 s), fun p ↦ ?_⟩
    change Q₁ p + Q₂ p = _; rw [hQ1 p, hQ2 p, map_add]
  smul_mem' := by
    rintro c Q ⟨P, hP, heP, hPQ⟩
    refine ⟨c • P, (MvPolynomial.totalDegree_smul_le _ _).trans hP,
      fun s hs ↦ heP s (MvPolynomial.support_smul hs), fun p ↦ ?_⟩
    change c * Q p = _; rw [hPQ p]; simp

@[simp, grind =]
theorem mem_solidHyperboloidEvenPolySubmodule_iff {d n : ℕ} {ϱ : ℝ}
    {Q : solidHyperboloid d ϱ → ℝ} :
    Q ∈ solidHyperboloidEvenPolySubmodule d n ϱ ↔
      ∃ P : MvPolynomial (Fin (d + 1)) ℝ, P.totalDegree ≤ n ∧
        (∀ s ∈ P.support, Even (s (Fin.last d))) ∧
        ∀ p : solidHyperboloid d ϱ,
          Q p = MvPolynomial.eval (Fin.snoc (fun i : Fin d ↦ p.1.1 i) p.1.2) P := by rfl

theorem continuous_of_mem_solidHyperboloidEvenPoly {d n : ℕ} {ϱ : ℝ}
    {Q : solidHyperboloid d ϱ → ℝ} (hQ : Q ∈ solidHyperboloidEvenPolySubmodule d n ϱ) :
    Continuous Q := by
  obtain ⟨P, _, _, hPQ⟩ := hQ; rw [funext hPQ]
  refine (continuous_mvPolynomial_eval_pi P).comp (continuous_pi fun i ↦ ?_)
  exact Fin.lastCases ((continuous_snd.comp continuous_subtype_val).congr
    (fun _ ↦ by simp [Fin.snoc_last])) (fun j ↦ ((PiLp.continuous_apply 2
      (fun _ : Fin d ↦ ℝ) j).comp (continuous_fst.comp continuous_subtype_val)).congr
      (fun _ ↦ by simp [Fin.snoc_castSucc])) i

theorem even_of_mem_solidHyperboloidEvenPoly {d n : ℕ} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    {Q : solidHyperboloid d ϱ → ℝ} (hQ : Q ∈ solidHyperboloidEvenPolySubmodule d n ϱ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1) :
    Q (sphereToSolidHyperboloid d hϱ (-1) (by norm_num) ξ) =
      Q (sphereToSolidHyperboloid d hϱ 1 (by norm_num) ξ) := by
  obtain ⟨P, _, heP, hPQ⟩ := hQ; rw [hPQ, hPQ]
  have h2 : (sphereToSolidHyperboloid d hϱ (-1) (by norm_num) ξ).1.2 =
      -(sphereToSolidHyperboloid d hϱ 1 (by norm_num) ξ).1.2 := by
    rw [sphereToSolidHyperboloid_snd, sphereToSolidHyperboloid_snd]; ring
  rw [show (fun i : Fin d ↦ (sphereToSolidHyperboloid d hϱ (-1) (by norm_num) ξ).1.1 i) =
      fun i : Fin d ↦ (sphereToSolidHyperboloid d hϱ 1 (by norm_num) ξ).1.1 i from
      funext fun i ↦ by simp only [sphereToSolidHyperboloid_fst_apply], h2]
  exact eval_snoc_neg_eq_of_even_last heP _ _

/-- **Single-branch non-polynomiality**: the $(+, +)$-branch kernel
`solidHyperboloidBranchKernel d 1 ϱ false false` fails to lie in `solidHyperboloidEvenPolySubmodule`
for every `1 ≤ d` and `0 ≤ ϱ`. -/
theorem solidHyperboloidBranchPlusPlus_one_notMem_evenPolySubmodule {d : ℕ} (hd : 1 ≤ d)
    {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    ∃ q : solidHyperboloid d ϱ,
      (fun p ↦ solidHyperboloidBranchKernel d 1 ϱ false false p q) ∉
        solidHyperboloidEvenPolySubmodule d 1 ϱ := by
  have htq_sq : (Real.sqrt (ϱ ^ 2 + 1 / 2)) ^ 2 = ϱ ^ 2 + 1 / 2 := Real.sq_sqrt (by positivity)
  have hmem_q : ((0 : EuclideanSpace ℝ (Fin d)), Real.sqrt (ϱ ^ 2 + 1 / 2)) ∈
      solidHyperboloid d ϱ := ⟨by simp,
    by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.le_sqrt_of_sq_le (by linarith),
    by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (by linarith)⟩
  let q : solidHyperboloid d ϱ := ⟨(0, Real.sqrt (ϱ ^ 2 + 1 / 2)), hmem_q⟩
  refine ⟨q, fun hmem ↦ ?_⟩
  obtain ⟨P, hP_deg, heP, hP_ev⟩ := mem_solidHyperboloidEvenPolySubmodule_iff.mp hmem
  have hconst (t₁ t₂ : ℝ) (h1 : (0, t₁) ∈ solidHyperboloid d ϱ)
      (h2 : (0, t₂) ∈ solidHyperboloid d ϱ) :
      solidHyperboloidBranchKernel d 1 ϱ false false ⟨(0, t₁), h1⟩ q =
        solidHyperboloidBranchKernel d 1 ϱ false false ⟨(0, t₂), h2⟩ q := by
    rw [hP_ev ⟨(0, t₁), h1⟩, hP_ev ⟨(0, t₂), h2⟩, MvPolynomial.eval_eq', MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_last0 : s (Fin.last d) = 0 := by
      have hs_le : s (Fin.last d) ≤ 1 := by
        have hsum : s.sum (fun _ e ↦ e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_castSucc] at hsum; omega
      rcases heP s hs with ⟨k, hk⟩; omega
    have hprod (t : ℝ) : (∏ i : Fin (d + 1),
        (Fin.snoc (fun i : Fin d ↦ (0 : EuclideanSpace ℝ (Fin d)) i) t) i ^ s i) =
        ∏ i : Fin d, (0 : ℝ) ^ s (Fin.castSucc i) := by
      rw [Fin.prod_univ_castSucc, Fin.snoc_last, hs_last0, pow_zero, mul_one]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [Fin.snoc_castSucc]
    change P.coeff s * _ = P.coeff s * _; rw [hprod t₁, hprod t₂]
  have hmem_bot : ((0 : EuclideanSpace ℝ (Fin d)), ϱ) ∈ solidHyperboloid d ϱ :=
    ⟨by simp, by rw [abs_of_nonneg hϱ],
      by rw [abs_of_nonneg hϱ]; exact Real.le_sqrt_of_sq_le (by linarith)⟩
  have hkeq := hconst ϱ (Real.sqrt (ϱ ^ 2 + 1 / 2)) hmem_bot q.2
  have hZ1 (x : ℝ) : (scaledGegenbauerPoly ℝ ((d : ℝ) / 2) 1).eval x = (d + 2 : ℝ) * x := by
    rw [eval_scaledGegenbauerPoly, Polynomial.gegenbauerPoly_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Nat.cast_one]
    field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0)]; ring
  rw [solidHyperboloidBranchKernel_apply, solidHyperboloidBranchKernel_apply, hZ1, hZ1] at hkeq
  have hr1q : Real.sqrt (q.1.2 ^ 2 - ϱ ^ 2 - ‖q.1.1‖ ^ 2) = Real.sqrt (1 / 2) := by
    change Real.sqrt ((Real.sqrt (ϱ ^ 2 + 1 / 2)) ^ 2 - ϱ ^ 2 -
      ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2) = _; rw [htq_sq]; simp
  have hr2q : Real.sqrt (1 + ϱ ^ 2 - q.1.2 ^ 2) = Real.sqrt (1 / 2) := by
    change Real.sqrt (1 + ϱ ^ 2 - (Real.sqrt (ϱ ^ 2 + 1 / 2)) ^ 2) = _
    rw [htq_sq]; congr 1; ring
  have hv_bot : ⟪(0 : EuclideanSpace ℝ (Fin d)), q.1.1⟫ +
      1 * (Real.sqrt (ϱ ^ 2 - ϱ ^ 2 - ‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2) *
        Real.sqrt (q.1.2 ^ 2 - ϱ ^ 2 - ‖q.1.1‖ ^ 2)) +
      1 * (Real.sqrt (1 + ϱ ^ 2 - ϱ ^ 2) * Real.sqrt (1 + ϱ ^ 2 - q.1.2 ^ 2)) =
      Real.sqrt (1 / 2) := by rw [hr2q]; simp
  have hv_mid : ⟪q.1.1, q.1.1⟫ +
      1 * (Real.sqrt (q.1.2 ^ 2 - ϱ ^ 2 - ‖q.1.1‖ ^ 2) *
        Real.sqrt (q.1.2 ^ 2 - ϱ ^ 2 - ‖q.1.1‖ ^ 2)) +
      1 * (Real.sqrt (1 + ϱ ^ 2 - q.1.2 ^ 2) * Real.sqrt (1 + ϱ ^ 2 - q.1.2 ^ 2)) = 1 := by
    rw [hr1q, hr2q, show q.1.1 = 0 from rfl, inner_zero_left, zero_add,
      Real.mul_self_sqrt (by norm_num)]; norm_num
  change ((d : ℝ) + 2) * _ = ((d : ℝ) + 2) * _ at hkeq
  simp only [Bool.false_eq_true, ↓reduceIte] at hkeq
  rw [hv_bot, hv_mid] at hkeq
  have hsq1 : Real.sqrt (1 / 2 : ℝ) = 1 :=
    mul_left_cancel₀ (by positivity : (0 : ℝ) < (d : ℝ) + 2).ne' hkeq
  have hsq2 := congrArg (· ^ 2) hsq1
  rw [Real.sq_sqrt (by norm_num), one_pow] at hsq2; norm_num at hsq2

end SolidHyperboloidWeightsAndSymmetries

end Papers.arxiv_2204_05696

end
