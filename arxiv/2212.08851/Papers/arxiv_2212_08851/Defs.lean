module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Nikolay D. Dimitrov, and
   Jagan Mohan Jonnalagadda, "Green's Functions and Existence of Solutions of Nonlinear Fractional
   Implicit Difference Equations with Dirichlet Boundary Conditions", arXiv:2212.08851 (v1),
   https://arxiv.org/abs/2212.08851. Original paper copyright (c) 2022 Alberto Cabada, Nikolay D.
   Dimitrov, and Jagan Mohan Jonnalagadda, licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteFractional.DeltaLaplace
public import PaperLib.Analysis.DiscreteFractional.DeltaMittagLeffler

/-!
# Implicit Fractional Dirichlet Difference Equations, Green's Function, and Operators

This module sets up the grids, boundary value problem predicates, Green's function, Banach space,
and fixed-point operators for the implicit fractional Dirichlet difference problem of Cabada,
Dimitrov, and Jonnalagadda (`arXiv:2212.08851v1`, `main.tex`) under
standard Lean axioms:

1. **Grids and domains**: the Dirichlet boundary-value domain `dirichletDomain υ b`
   (`[\upsilon - 2, \upsilon + b + 1]_{\mathbb{N}_{\upsilon - 2}}`), the interior summation grid
   `interiorGrid υ b` (`[\upsilon - 1, \upsilon + b]_{\mathbb{N}_{\upsilon - 1}}`), and the
   Green's function triangular index sets `greenLowerTri υ b` (`I_1`) and
   `greenUpperTri υ b` (`I_2`).
2. **Linear and nonlinear boundary value problems**: the shift congruence lemma
   `deltaRLDiff_shift_eq`, the linear implicit Dirichlet problem predicate
   `IsLinearImplicitDirichletSol`, and the nonlinear problem predicate
   `IsNonlinearImplicitDirichletSol` with non-vanishing under `f(t + υ - 1, 0) ≠ 0`.
3. **Green's function and Banach space**: `implicitDirichletGreen`, row absolute sums
   `implicitDirichletGreenSum`, maximum row sum `implicitDirichletMaxRowSum`, reciprocal
   threshold `implicitDirichletBoundConst` (`d`) with positivity `implicitDirichletBoundConst_pos`,
   and the finite-dimensional sup-norm Banach space `ImplicitDirichletSpace υ b` with
   `extendByZero` and `restrictToDirichlet`.
4. **Nonlinear and linear summation operators**: `implicitDirichletOp` (`F`) with continuity
   `continuous_implicitDirichletOp` and compactness of closures of bounded images
   `isCompact_closure_image_implicitDirichletOp_of_isBounded`, and the bounded linear operator
   `implicitDirichletLinearOp` (`A`).

## Main declarations

* `dirichletDomain`, `interiorGrid`, `greenLowerTri`, `greenUpperTri`, `sum_interiorGrid_eq_raySum`,
  `disjoint_greenLowerTri_greenUpperTri`, `mem_greenLowerTri_or_greenUpperTri`: full Dirichlet grid,
  interior summation grid, and triangular Green's function index sets `I_1`, `I_2`.
* `deltaRLDiff_shift_eq`, `IsLinearImplicitDirichletSol`, `IsNonlinearImplicitDirichletSol`,
  `IsNonlinearImplicitDirichletSol.not_equiv_zero_of_exists_f_zero_ne_zero`: shift congruence and
  linear/nonlinear implicit fractional Dirichlet boundary value problem predicates.
* `implicitDirichletGreen`, `implicitDirichletGreen_left_boundary`,
  `implicitDirichletGreen_right_boundary`, `implicitDirichletGreenSum`,
  `implicitDirichletMaxRowSum`, `implicitDirichletBoundConst`, `implicitDirichletBoundConst_pos`:
  Green's function `G(t, s)`, homogeneous Dirichlet boundary values, and positive threshold `d`.
* `ImplicitDirichletSpace`, `extendByZero`, `restrictToDirichlet`,
  `norm_implicitDirichletSpace_eq_sup'`, `implicitDirichletOp`, `continuous_implicitDirichletOp`,
  `isCompact_closure_image_implicitDirichletOp_of_isBounded`, `implicitDirichletLinearOp`:
  sup-norm Banach space `X` and nonlinear/linear operators `F`, `A`.

## Source correspondence

* `main.tex` (`arXiv:2212.08851v1`):
  - Section 1 (`\eqref{LDE 1}`, `\eqref{e-Dirichlet}`): `IsLinearImplicitDirichletSol`.
  - Section 2 (`\eqref{Greens}`): `greenLowerTri`, `greenUpperTri`, `implicitDirichletGreen`,
    `implicitDirichletGreen_left_boundary`, `implicitDirichletGreen_right_boundary`.
  - Section 3 (`\eqref{LDE NL}`, `\eqref{X}`, `\eqref{N}`, `\eqref{F}`, `\eqref{LDE L 1}`,
    `\eqref{AA}`, Theorem `\ref{KZ 1}`): `IsNonlinearImplicitDirichletSol`,
    `ImplicitDirichletSpace`, `implicitDirichletOp`, `implicitDirichletLinearOp`,
    `implicitDirichletBoundConst`, `implicitDirichletBoundConst_pos`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_08851

open DiscreteFractional

section GridsAndTriangles

/-- Full finite Dirichlet grid `[\upsilon - 2, \upsilon + b + 1]_{\mathbb{N}_{\upsilon - 2}}`. -/
noncomputable def dirichletDomain (υ : ℝ) (b : ℕ) : Finset ℝ :=
  (Finset.range (b + 4)).image (fun i : ℕ ↦ υ - 2 + (i : ℝ))

/-- Unfolding identity for `dirichletDomain`. -/
theorem dirichletDomain_def (υ : ℝ) (b : ℕ) :
    dirichletDomain υ b = (Finset.range (b + 4)).image (fun i : ℕ ↦ υ - 2 + (i : ℝ)) := by
  rfl

/-- `dirichletDomain υ b` is always nonempty because it contains `υ - 2`. -/
theorem nonempty_dirichletDomain (υ : ℝ) (b : ℕ) : (dirichletDomain υ b).Nonempty :=
  ⟨υ - 2, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩⟩

/-- Membership characterization for `dirichletDomain υ b`. -/
@[simp, grind =]
theorem mem_dirichletDomain_iff {υ : ℝ} {b : ℕ} {t : ℝ} :
    t ∈ dirichletDomain υ b ↔ ∃ i : ℕ, i < b + 4 ∧ υ - 2 + (i : ℝ) = t := by
  classical
  rw [dirichletDomain_def, Finset.mem_image]
  simp only [Finset.mem_range]

/-- Discrete-ray interval characterization for `dirichletDomain υ b`. -/
theorem mem_dirichletDomain_iff_ray {υ : ℝ} {b : ℕ} {t : ℝ} :
    t ∈ dirichletDomain υ b ↔ t ∈ discreteRay (υ - 2) ∧ t ≤ υ + (b : ℝ) + 1 := by
  rw [mem_dirichletDomain_iff, mem_discreteRay_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, rfl⟩, ?_⟩
    have hi' : (i : ℝ) ≤ (b : ℝ) + 3 := by
      have hle : i ≤ b + 3 := Nat.lt_succ_iff.mp hi
      exact_mod_cast hle
    linarith
  · rintro ⟨⟨i, rfl⟩, hle⟩
    refine ⟨i, ?_, rfl⟩
    have hi' : (i : ℝ) < ((b + 4 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hi'

/-- The left boundary point `υ - 2` belongs to `dirichletDomain υ b`. -/
theorem left_mem_dirichletDomain (υ : ℝ) (b : ℕ) : υ - 2 ∈ dirichletDomain υ b :=
  mem_dirichletDomain_iff.mpr ⟨0, by omega, by simp⟩

/-- The right boundary point `υ + b + 1` belongs to `dirichletDomain υ b`. -/
theorem right_mem_dirichletDomain (υ : ℝ) (b : ℕ) :
    υ + (b : ℝ) + 1 ∈ dirichletDomain υ b :=
  mem_dirichletDomain_iff.mpr ⟨b + 3, by omega, by push_cast; ring⟩

/-- Interior summation grid `[\upsilon - 1, \upsilon + b]_{\mathbb{N}_{\upsilon - 1}}`. -/
noncomputable def interiorGrid (υ : ℝ) (b : ℕ) : Finset ℝ :=
  (Finset.range (b + 2)).image (fun i : ℕ ↦ υ - 1 + (i : ℝ))

/-- Unfolding identity for `interiorGrid`. -/
theorem interiorGrid_def (υ : ℝ) (b : ℕ) :
    interiorGrid υ b = (Finset.range (b + 2)).image (fun i : ℕ ↦ υ - 1 + (i : ℝ)) := by
  rfl

/-- `interiorGrid υ b` is always nonempty because it contains `υ - 1`. -/
theorem nonempty_interiorGrid (υ : ℝ) (b : ℕ) : (interiorGrid υ b).Nonempty :=
  ⟨υ - 1, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩⟩

/-- Membership characterization for `interiorGrid υ b`. -/
@[simp, grind =]
theorem mem_interiorGrid_iff {υ : ℝ} {b : ℕ} {s : ℝ} :
    s ∈ interiorGrid υ b ↔ ∃ i : ℕ, i < b + 2 ∧ υ - 1 + (i : ℝ) = s := by
  classical
  rw [interiorGrid_def, Finset.mem_image]
  simp only [Finset.mem_range]

/-- Discrete-ray interval characterization for `interiorGrid υ b`. -/
theorem mem_interiorGrid_iff_ray {υ : ℝ} {b : ℕ} {s : ℝ} :
    s ∈ interiorGrid υ b ↔ s ∈ discreteRay (υ - 1) ∧ s ≤ υ + (b : ℝ) := by
  rw [mem_interiorGrid_iff, mem_discreteRay_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, rfl⟩, ?_⟩
    have hi' : (i : ℝ) ≤ (b : ℝ) + 1 := by
      have hle : i ≤ b + 1 := Nat.lt_succ_iff.mp hi
      exact_mod_cast hle
    linarith
  · rintro ⟨⟨i, rfl⟩, hle⟩
    refine ⟨i, ?_, rfl⟩
    have hi' : (i : ℝ) < ((b + 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hi'

/-- Every point of `interiorGrid υ b` lies in `dirichletDomain υ b`. -/
theorem interiorGrid_subset_dirichletDomain (υ : ℝ) (b : ℕ) :
    interiorGrid υ b ⊆ dirichletDomain υ b := by
  intro s hs
  rw [mem_interiorGrid_iff] at hs
  obtain ⟨i, hi, rfl⟩ := hs
  exact mem_dirichletDomain_iff.mpr ⟨i + 1, by omega, by push_cast; ring⟩

/-- Summing a function over `interiorGrid υ b` equals its `raySum` from `υ - 1` to `υ + b`. -/
theorem sum_interiorGrid_eq_raySum (υ : ℝ) (b : ℕ) (g : ℝ → ℝ) :
    ∑ s ∈ interiorGrid υ b, g s = raySum (υ - 1) (υ + (b : ℝ)) g := by
  classical
  rw [interiorGrid_def, Finset.sum_image]
  · rw [show υ + (b : ℝ) = (υ - 1) + ((b + 1 : ℕ) : ℝ) by push_cast; ring, raySum_add_natCast]
  · intro i _ j _ hij
    exact_mod_cast (by linarith : (i : ℝ) = j)

/-- Lower triangular Green's function index set
`{(t, s) : t ∈ dirichletDomain υ b, s ∈ interiorGrid υ b, s ≤ t}`. -/
def greenLowerTri (υ : ℝ) (b : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ dirichletDomain υ b ∧ p.2 ∈ interiorGrid υ b ∧ p.2 ≤ p.1}

/-- Upper triangular Green's function index set
`{(t, s) : t ∈ dirichletDomain υ b, s ∈ interiorGrid υ b, t + 1 ≤ s}`. -/
def greenUpperTri (υ : ℝ) (b : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ dirichletDomain υ b ∧ p.2 ∈ interiorGrid υ b ∧ p.1 + 1 ≤ p.2}

/-- Unfolding identity for `greenLowerTri`. -/
theorem greenLowerTri_def (υ : ℝ) (b : ℕ) :
    greenLowerTri υ b =
      {p | p.1 ∈ dirichletDomain υ b ∧ p.2 ∈ interiorGrid υ b ∧ p.2 ≤ p.1} := by
  rfl

/-- Unfolding identity for `greenUpperTri`. -/
theorem greenUpperTri_def (υ : ℝ) (b : ℕ) :
    greenUpperTri υ b =
      {p | p.1 ∈ dirichletDomain υ b ∧ p.2 ∈ interiorGrid υ b ∧ p.1 + 1 ≤ p.2} := by
  rfl

/-- Membership characterization for `greenLowerTri υ b`. -/
@[simp]
theorem mem_greenLowerTri_iff {υ : ℝ} {b : ℕ} {p : ℝ × ℝ} :
    p ∈ greenLowerTri υ b ↔ p.1 ∈ dirichletDomain υ b ∧ p.2 ∈ interiorGrid υ b ∧ p.2 ≤ p.1 := by
  rfl

/-- Membership characterization for `greenUpperTri υ b`. -/
@[simp]
theorem mem_greenUpperTri_iff {υ : ℝ} {b : ℕ} {p : ℝ × ℝ} :
    p ∈ greenUpperTri υ b ↔
      p.1 ∈ dirichletDomain υ b ∧ p.2 ∈ interiorGrid υ b ∧ p.1 + 1 ≤ p.2 := by
  rfl

/-- `greenLowerTri υ b` and `greenUpperTri υ b` are disjoint. -/
theorem disjoint_greenLowerTri_greenUpperTri (υ : ℝ) (b : ℕ) :
    Disjoint (greenLowerTri υ b) (greenUpperTri υ b) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  rw [mem_greenLowerTri_iff] at hp1
  rw [mem_greenUpperTri_iff] at hp2
  linarith

/-- On `dirichletDomain υ b × interiorGrid υ b`, every pair lies in `greenLowerTri υ b` or
`greenUpperTri υ b`. -/
theorem mem_greenLowerTri_or_greenUpperTri {υ : ℝ} {b : ℕ} {t s : ℝ}
    (ht : t ∈ dirichletDomain υ b) (hs : s ∈ interiorGrid υ b) :
    (t, s) ∈ greenLowerTri υ b ∨ (t, s) ∈ greenUpperTri υ b := by
  obtain ⟨i, _, rfl⟩ := mem_dirichletDomain_iff.mp ht
  obtain ⟨j, _, rfl⟩ := mem_interiorGrid_iff.mp hs
  by_cases hij : j + 1 ≤ i
  · left
    refine ⟨ht, hs, ?_⟩
    have hij' : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hij
    push_cast at hij'
    linarith
  · right
    refine ⟨ht, hs, ?_⟩
    have hji : i ≤ j := by omega
    have hji' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hji
    linarith

/-- No pair in `greenLowerTri υ b` belongs to `greenUpperTri υ b`. -/
theorem not_mem_greenUpperTri_of_mem_greenLowerTri {υ : ℝ} {b : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ greenLowerTri υ b) : p ∉ greenUpperTri υ b :=
  Set.disjoint_left.mp (disjoint_greenLowerTri_greenUpperTri υ b) hp

end GridsAndTriangles

section BoundaryValueProblems

/-- Shift congruence for the order-`μ` delta Riemann--Liouville difference (`0 < μ < 1`). -/
theorem deltaRLDiff_shift_eq {υ μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (t : ℝ) (y : ℝ → ℝ) :
    deltaRLDiff (μ - 1) μ (fun s ↦ y (s + υ - μ)) t = deltaRLDiff (υ - 1) μ y (t + υ - μ) := by
  rw [deltaRLDiff_eq_fwdDiff_deltaFracSum hμ0.le hμ1,
    deltaRLDiff_eq_fwdDiff_deltaFracSum hμ0.le hμ1, fwdDiff, fwdDiff]
  have hterm : ∀ x : ℝ,
      deltaFracSum (μ - 1) (1 - μ) (fun s ↦ y (s + υ - μ)) x =
        deltaFracSum (υ - 1) (1 - μ) y (x + υ - μ) := by
    intro x
    rw [deltaFracSum_def, deltaFracSum_def]
    congr 1
    rw [show υ - 1 = (μ - 1) + (υ - μ) by ring,
      show x + υ - μ - (1 - μ) = (x - (1 - μ)) + (υ - μ) by ring, raySum_shift]
    refine raySum_congr fun r _ _ ↦ ?_
    rw [show x + υ - μ - (r + (υ - μ) + 1) = x - (r + 1) by ring,
      show r + (υ - μ) = r + υ - μ by ring]
  rw [hterm (t + 1), hterm t, show t + 1 + υ - μ = (t + υ - μ) + 1 by ring]

/-- Solution predicate for the linear implicit fractional Dirichlet boundary value problem
`-Δ^υ_{υ - 2} y(t) + α Δ^μ_{υ - 1} y(t + υ - μ) = h(t + υ - 1)` for `t ∈ {0, ..., b + 1}` with
homogeneous boundary conditions `y(υ - 2) = 0` and `y(υ + b + 1) = 0`. -/
def IsLinearImplicitDirichletSol (υ μ α : ℝ) (b : ℕ) (h y : ℝ → ℝ) : Prop :=
  (∀ t ∈ Finset.range (b + 2),
      -deltaRLDiff (υ - 2) υ y t + α * deltaRLDiff (υ - 1) μ y (t + υ - μ) = h (t + υ - 1)) ∧
    y (υ - 2) = 0 ∧ y (υ + (b : ℝ) + 1) = 0

/-- Unfolding identity for `IsLinearImplicitDirichletSol`. -/
theorem isLinearImplicitDirichletSol_def (υ μ α : ℝ) (b : ℕ) (h y : ℝ → ℝ) :
    IsLinearImplicitDirichletSol υ μ α b h y =
      ((∀ t ∈ Finset.range (b + 2),
          -deltaRLDiff (υ - 2) υ y t + α * deltaRLDiff (υ - 1) μ y (t + υ - μ) = h (t + υ - 1)) ∧
        y (υ - 2) = 0 ∧ y (υ + (b : ℝ) + 1) = 0) := by
  rfl

/-- Characterization equivalence for `IsLinearImplicitDirichletSol`. -/
@[simp]
theorem isLinearImplicitDirichletSol_iff (υ μ α : ℝ) (b : ℕ) (h y : ℝ → ℝ) :
    IsLinearImplicitDirichletSol υ μ α b h y ↔
      (∀ t ∈ Finset.range (b + 2),
          -deltaRLDiff (υ - 2) υ y t + α * deltaRLDiff (υ - 1) μ y (t + υ - μ) = h (t + υ - 1)) ∧
        y (υ - 2) = 0 ∧ y (υ + (b : ℝ) + 1) = 0 := by
  rfl

private lemma deltaRLDiff_congr_on_dirichletDomain {υ μ : ℝ} {b : ℕ} (hυ1 : 1 < υ) (hυ2 : υ < 2)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) {y₁ y₂ : ℝ → ℝ}
    (hy : ∀ t ∈ dirichletDomain υ b, y₁ t = y₂ t) {t : ℕ} (ht : t ∈ Finset.range (b + 2)) :
    deltaRLDiff (υ - 2) υ y₁ (t : ℝ) = deltaRLDiff (υ - 2) υ y₂ (t : ℝ) ∧
      deltaRLDiff (υ - 1) μ y₁ ((t : ℝ) + υ - μ) =
        deltaRLDiff (υ - 1) μ y₂ ((t : ℝ) + υ - μ) := by
  have htlt : t < b + 2 := Finset.mem_range.mp ht
  have hy' : ∀ j ∈ Finset.range (b + 4), y₁ (υ - 2 + (j : ℝ)) = y₂ (υ - 2 + (j : ℝ)) :=
    fun j hj ↦ hy _ (mem_dirichletDomain_iff.mpr ⟨j, Finset.mem_range.mp hj, rfl⟩)
  have h1 : deltaRLDiff (υ - 2) υ y₁ (t : ℝ) = deltaRLDiff (υ - 2) υ y₂ (t : ℝ) := by
    have hmc1 := deltaRLDiff_eq_sum_multichoose (α := υ) (n := 2) (by omega)
      (by norm_num; exact hυ1) (by norm_num; exact hυ2) y₁ t
    have hmc2 := deltaRLDiff_eq_sum_multichoose (α := υ) (n := 2) (by omega)
      (by norm_num; exact hυ1) (by norm_num; exact hυ2) y₂ t
    rw [show υ - ((2 : ℕ) : ℝ) = υ - 2 by norm_num] at hmc1 hmc2
    rw [hmc1, hmc2]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < t + 2 + 1 := Finset.mem_range.mp hj
    rw [hy' j (Finset.mem_range.mpr (by omega))]
  have h2 : deltaRLDiff (υ - 1) μ y₁ ((t : ℝ) + υ - μ) =
      deltaRLDiff (υ - 1) μ y₂ ((t : ℝ) + υ - μ) := by
    rw [← deltaRLDiff_shift_eq hμ0 hμ1 (t : ℝ) y₁,
      ← deltaRLDiff_shift_eq hμ0 hμ1 (t : ℝ) y₂]
    have hmc1 := deltaRLDiff_eq_sum_multichoose (α := μ) (n := 1) (by omega)
      (by norm_num; exact hμ0) (by norm_num; exact hμ1) (fun s ↦ y₁ (s + υ - μ)) t
    have hmc2 := deltaRLDiff_eq_sum_multichoose (α := μ) (n := 1) (by omega)
      (by norm_num; exact hμ0) (by norm_num; exact hμ1) (fun s ↦ y₂ (s + υ - μ)) t
    rw [show μ - ((1 : ℕ) : ℝ) = μ - 1 by norm_num] at hmc1 hmc2
    rw [hmc1, hmc2]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < t + 1 + 1 := Finset.mem_range.mp hj
    have hj0 := hy' (j + 1) (Finset.mem_range.mpr (by omega))
    rw [show μ - 1 + (j : ℝ) + υ - μ = υ - 2 + ((j + 1 : ℕ) : ℝ) by push_cast; ring, hj0]
  exact ⟨h1, h2⟩

/-- Congruence on `dirichletDomain υ b` for `IsLinearImplicitDirichletSol`. -/
theorem IsLinearImplicitDirichletSol.congr {υ μ α : ℝ} {b : ℕ}
    (hυ1 : 1 < υ) (hυ2 : υ < 2) (hμ0 : 0 < μ) (hμ1 : μ < 1) {h₁ h₂ y₁ y₂ : ℝ → ℝ}
    (hsol : IsLinearImplicitDirichletSol υ μ α b h₁ y₁)
    (hh : ∀ s ∈ interiorGrid υ b, h₁ s = h₂ s)
    (hy : ∀ t ∈ dirichletDomain υ b, y₁ t = y₂ t) :
    IsLinearImplicitDirichletSol υ μ α b h₂ y₂ := by
  rw [isLinearImplicitDirichletSol_iff] at hsol ⊢
  refine ⟨fun t ht ↦ ?_, ?_, ?_⟩
  · obtain ⟨hdiff1, hdiff2⟩ := deltaRLDiff_congr_on_dirichletDomain hυ1 hυ2 hμ0 hμ1 hy ht
    have hs_mem : (t : ℝ) + υ - 1 ∈ interiorGrid υ b :=
      mem_interiorGrid_iff.mpr ⟨t, Finset.mem_range.mp ht, by ring⟩
    rw [← hdiff1, ← hdiff2, ← hh _ hs_mem]
    exact hsol.1 t ht
  · rw [← hy _ (left_mem_dirichletDomain υ b)]
    exact hsol.2.1
  · rw [← hy _ (right_mem_dirichletDomain υ b)]
    exact hsol.2.2

/-- Solution predicate for the nonlinear implicit fractional Dirichlet boundary value problem
`-Δ^υ_{υ - 2} y(t) + α Δ^μ_{υ - 1} y(t + υ - μ) = f(t + υ - 1, y(t + υ - 1))` for
`t ∈ {0, ..., b + 1}` with homogeneous boundary conditions `y(υ - 2) = 0` and
`y(υ + b + 1) = 0`. -/
def IsNonlinearImplicitDirichletSol (υ μ α : ℝ) (b : ℕ) (f : ℝ → ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  IsLinearImplicitDirichletSol υ μ α b (fun s ↦ f s (y s)) y

/-- Unfolding identity for `IsNonlinearImplicitDirichletSol`. -/
theorem isNonlinearImplicitDirichletSol_def (υ μ α : ℝ) (b : ℕ) (f : ℝ → ℝ → ℝ) (y : ℝ → ℝ) :
    IsNonlinearImplicitDirichletSol υ μ α b f y =
      IsLinearImplicitDirichletSol υ μ α b (fun s ↦ f s (y s)) y := by
  rfl

/-- Characterization equivalence for `IsNonlinearImplicitDirichletSol`. -/
@[simp]
theorem isNonlinearImplicitDirichletSol_iff (υ μ α : ℝ) (b : ℕ) (f : ℝ → ℝ → ℝ) (y : ℝ → ℝ) :
    IsNonlinearImplicitDirichletSol υ μ α b f y ↔
      (∀ t ∈ Finset.range (b + 2),
          -deltaRLDiff (υ - 2) υ y t + α * deltaRLDiff (υ - 1) μ y (t + υ - μ) =
            f (t + υ - 1) (y (t + υ - 1))) ∧
        y (υ - 2) = 0 ∧ y (υ + (b : ℝ) + 1) = 0 := by
  rw [isNonlinearImplicitDirichletSol_def, isLinearImplicitDirichletSol_iff]

/-- Congruence on `dirichletDomain υ b` for `IsNonlinearImplicitDirichletSol`. -/
theorem IsNonlinearImplicitDirichletSol.congr {υ μ α : ℝ} {b : ℕ}
    (hυ1 : 1 < υ) (hυ2 : υ < 2) (hμ0 : 0 < μ) (hμ1 : μ < 1) {f : ℝ → ℝ → ℝ} {y₁ y₂ : ℝ → ℝ}
    (hsol : IsNonlinearImplicitDirichletSol υ μ α b f y₁)
    (hy : ∀ t ∈ dirichletDomain υ b, y₁ t = y₂ t) :
    IsNonlinearImplicitDirichletSol υ μ α b f y₂ := by
  rw [isNonlinearImplicitDirichletSol_def] at hsol ⊢
  refine IsLinearImplicitDirichletSol.congr hυ1 hυ2 hμ0 hμ1 hsol (fun s hs ↦ ?_) hy
  rw [hy s (interiorGrid_subset_dirichletDomain υ b hs)]

/-- If `f (t + υ - 1) 0 ≠ 0` for some `t < b + 2`, then no solution of the nonlinear implicit
Dirichlet problem can vanish identically on `dirichletDomain υ b`. -/
theorem IsNonlinearImplicitDirichletSol.not_equiv_zero_of_exists_f_zero_ne_zero
    {υ μ α : ℝ} {b : ℕ} (hυ1 : 1 < υ) (hυ2 : υ < 2) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} (hsol : IsNonlinearImplicitDirichletSol υ μ α b f y)
    (hf0 : ∃ t ∈ Finset.range (b + 2), f (t + υ - 1) 0 ≠ 0) :
    ¬ ∀ t ∈ dirichletDomain υ b, y t = 0 := by
  intro hy0
  obtain ⟨t, ht, hne⟩ := hf0
  rw [isNonlinearImplicitDirichletSol_iff] at hsol
  have heq := hsol.1 t ht
  obtain ⟨hdiff1, hdiff2⟩ :=
    deltaRLDiff_congr_on_dirichletDomain hυ1 hυ2 hμ0 hμ1 (y₂ := fun _ ↦ 0) hy0 ht
  have hzero1 : deltaRLDiff (υ - 2) υ (fun _ ↦ 0) (t : ℝ) = 0 := by
    have hmc := deltaRLDiff_eq_sum_multichoose (α := υ) (n := 2) (by omega)
      (by norm_num; exact hυ1) (by norm_num; exact hυ2) (fun _ ↦ 0) t
    rw [show υ - ((2 : ℕ) : ℝ) = υ - 2 by norm_num] at hmc
    rw [hmc]
    simp
  have hzero2 : deltaRLDiff (υ - 1) μ (fun _ ↦ 0) ((t : ℝ) + υ - μ) = 0 := by
    rw [← deltaRLDiff_shift_eq hμ0 hμ1 (t : ℝ) (fun _ ↦ 0)]
    have hmc := deltaRLDiff_eq_sum_multichoose (α := μ) (n := 1) (by omega)
      (by norm_num; exact hμ0) (by norm_num; exact hμ1) (fun _ ↦ 0) t
    rw [show μ - ((1 : ℕ) : ℝ) = μ - 1 by norm_num] at hmc
    rw [hmc]
    simp
  have hyt : y ((t : ℝ) + υ - 1) = 0 :=
    hy0 _ (interiorGrid_subset_dirichletDomain υ b
      (mem_interiorGrid_iff.mpr ⟨t, Finset.mem_range.mp ht, by ring⟩))
  rw [hdiff1, hdiff2, hzero1, hzero2, neg_zero, mul_zero, add_zero, hyt] at heq
  exact hne heq.symm

end BoundaryValueProblems

section GreensFunctionAndBanachSpace

/-- Green's function `G(t, s)` for the linear implicit fractional Dirichlet problem, expressed in
terms of the discrete delta Mittag-Leffler kernel `Real.discreteDeltaML (υ - μ) υ α`. -/
noncomputable def implicitDirichletGreen (υ μ α : ℝ) (b : ℕ) (t s : ℝ) : ℝ :=
  let ker := Real.discreteDeltaML (υ - μ) υ α
  let base := ker (t - υ + 1) / ker ((b + 2 : ℕ) : ℝ) * ker (υ + (b : ℝ) - s)
  if s ≤ t then base - ker (t - s - 1) else base

/-- Unfolding identity for `implicitDirichletGreen`. -/
theorem implicitDirichletGreen_def (υ μ α : ℝ) (b : ℕ) (t s : ℝ) :
    implicitDirichletGreen υ μ α b t s =
      let ker := Real.discreteDeltaML (υ - μ) υ α
      let base := ker (t - υ + 1) / ker ((b + 2 : ℕ) : ℝ) * ker (υ + (b : ℝ) - s)
      if s ≤ t then base - ker (t - s - 1) else base := by
  rfl

/-- Evaluation of `implicitDirichletGreen` on the lower triangle `greenLowerTri υ b`. -/
theorem implicitDirichletGreen_of_mem_greenLowerTri {υ μ α : ℝ} {b : ℕ} {t s : ℝ}
    (hmem : (t, s) ∈ greenLowerTri υ b) :
    implicitDirichletGreen υ μ α b t s =
      Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) /
          Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) *
          Real.discreteDeltaML (υ - μ) υ α (υ + (b : ℝ) - s) -
        Real.discreteDeltaML (υ - μ) υ α (t - s - 1) := by
  rw [implicitDirichletGreen_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_greenLowerTri_iff.mp hmem).2.2 h

/-- Evaluation of `implicitDirichletGreen` on the upper triangle `greenUpperTri υ b`. -/
theorem implicitDirichletGreen_of_mem_greenUpperTri {υ μ α : ℝ} {b : ℕ} {t s : ℝ}
    (hmem : (t, s) ∈ greenUpperTri υ b) :
    implicitDirichletGreen υ μ α b t s =
      Real.discreteDeltaML (υ - μ) υ α (t - υ + 1) /
          Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) *
          Real.discreteDeltaML (υ - μ) υ α (υ + (b : ℝ) - s) := by
  rw [implicitDirichletGreen_def]
  have hlt : ¬ s ≤ t := by
    have hle := (mem_greenUpperTri_iff.mp hmem).2.2
    linarith
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt

/-- Left Dirichlet boundary condition `G(υ - 2, s) = 0` for `s ∈ interiorGrid υ b`. -/
theorem implicitDirichletGreen_left_boundary (υ μ α : ℝ) (b : ℕ) {s : ℝ}
    (hs : s ∈ interiorGrid υ b) :
    implicitDirichletGreen υ μ α b (υ - 2) s = 0 := by
  have hup : (υ - 2, s) ∈ greenUpperTri υ b := by
    refine ⟨left_mem_dirichletDomain υ b, hs, ?_⟩
    have hray := (mem_interiorGrid_iff_ray.mp hs).1
    have hle := le_of_mem_discreteRay hray
    linarith
  rw [implicitDirichletGreen_of_mem_greenUpperTri hup,
    show (υ - 2) - υ + 1 = (-1 : ℝ) by ring, Real.discreteDeltaML_at_neg_one, zero_div, zero_mul]

/-- Right Dirichlet boundary condition `G(υ + b + 1, s) = 0` for `s ∈ interiorGrid υ b` when
the denominator `e_{υ - μ, υ}(α, b + 2) ≠ 0`. -/
theorem implicitDirichletGreen_right_boundary {υ μ α : ℝ} {b : ℕ}
    (hdenom : Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0)
    {s : ℝ} (hs : s ∈ interiorGrid υ b) :
    implicitDirichletGreen υ μ α b (υ + (b : ℝ) + 1) s = 0 := by
  have hlo : (υ + (b : ℝ) + 1, s) ∈ greenLowerTri υ b :=
    ⟨right_mem_dirichletDomain υ b, hs, (mem_interiorGrid_iff_ray.mp hs).2.trans (by linarith)⟩
  rw [implicitDirichletGreen_of_mem_greenLowerTri hlo,
    show (υ + (b : ℝ) + 1) - υ + 1 = ((b + 2 : ℕ) : ℝ) by push_cast; ring,
    div_self hdenom, one_mul, show (υ + (b : ℝ) + 1) - s - 1 = υ + (b : ℝ) - s by ring, sub_self]

/-- Row sum of absolute values `∑_{s = υ - 1}^{υ + b} |G(t, s)|`. -/
noncomputable def implicitDirichletGreenSum (υ μ α : ℝ) (b : ℕ) (t : ℝ) : ℝ :=
  ∑ s ∈ interiorGrid υ b, |implicitDirichletGreen υ μ α b t s|

/-- Unfolding identity for `implicitDirichletGreenSum`. -/
theorem implicitDirichletGreenSum_def (υ μ α : ℝ) (b : ℕ) (t : ℝ) :
    implicitDirichletGreenSum υ μ α b t =
      ∑ s ∈ interiorGrid υ b, |implicitDirichletGreen υ μ α b t s| := by
  rfl

/-- Maximum absolute row sum `max_{t ∈ dirichletDomain υ b} ∑_{s = υ - 1}^{υ + b} |G(t, s)|`. -/
noncomputable def implicitDirichletMaxRowSum (υ μ α : ℝ) (b : ℕ) : ℝ :=
  (dirichletDomain υ b).sup' (nonempty_dirichletDomain υ b) (implicitDirichletGreenSum υ μ α b)

/-- Unfolding identity for `implicitDirichletMaxRowSum`. -/
theorem implicitDirichletMaxRowSum_def (υ μ α : ℝ) (b : ℕ) :
    implicitDirichletMaxRowSum υ μ α b =
      (dirichletDomain υ b).sup' (nonempty_dirichletDomain υ b)
        (implicitDirichletGreenSum υ μ α b) := by
  rfl

/-- Reciprocal row-sum threshold `d = (max_{t ∈ dirichletDomain υ b} ∑_s |G(t, s)|)⁻¹`. -/
noncomputable def implicitDirichletBoundConst (υ μ α : ℝ) (b : ℕ) : ℝ :=
  1 / implicitDirichletMaxRowSum υ μ α b

/-- Unfolding identity for `implicitDirichletBoundConst`. -/
theorem implicitDirichletBoundConst_def (υ μ α : ℝ) (b : ℕ) :
    implicitDirichletBoundConst υ μ α b = 1 / implicitDirichletMaxRowSum υ μ α b := by
  rfl

/-- Positivity of the maximum absolute row sum `implicitDirichletMaxRowSum` under `1 < υ`,
`0 < μ < 1`, `|α| < 1`, and nonvanishing denominator `e_{υ - μ, υ}(α, b + 2) ≠ 0`. -/
theorem implicitDirichletMaxRowSum_pos {υ μ α : ℝ} {b : ℕ}
    (hυ : 1 < υ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : |α| < 1)
    (hdenom : Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0) :
    0 < implicitDirichletMaxRowSum υ μ α b := by
  have ht : υ - 1 ∈ dirichletDomain υ b :=
    mem_dirichletDomain_iff.mpr ⟨1, by omega, by push_cast; ring⟩
  have hs : υ + (b : ℝ) ∈ interiorGrid υ b :=
    mem_interiorGrid_iff.mpr ⟨b + 1, by omega, by push_cast; ring⟩
  have hup : (υ - 1, υ + (b : ℝ)) ∈ greenUpperTri υ b := by
    refine ⟨ht, hs, ?_⟩
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    linarith
  have hGne : implicitDirichletGreen υ μ α b (υ - 1) (υ + (b : ℝ)) ≠ 0 := by
    rw [implicitDirichletGreen_of_mem_greenUpperTri hup,
      show (υ - 1) - υ + 1 = 0 by ring,
      show υ + (b : ℝ) - (υ + (b : ℝ)) = 0 by ring,
      Real.discreteDeltaML_at_zero (by linarith) (by linarith) hα]
    have hinv : (1 - α)⁻¹ ≠ 0 := by
      refine inv_ne_zero ?_
      have hlt := (abs_lt.mp hα).2
      linarith
    exact mul_ne_zero (div_ne_zero hinv hdenom) hinv
  have hterm_pos : 0 < |implicitDirichletGreen υ μ α b (υ - 1) (υ + (b : ℝ))| :=
    abs_pos.mpr hGne
  have hsum_pos : 0 < implicitDirichletGreenSum υ μ α b (υ - 1) := by
    rw [implicitDirichletGreenSum_def]
    refine lt_of_lt_of_le hterm_pos ?_
    exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (implicitDirichletGreen υ μ α b (υ - 1) x)) hs
  rw [implicitDirichletMaxRowSum_def]
  exact lt_of_lt_of_le hsum_pos (Finset.le_sup' (implicitDirichletGreenSum υ μ α b) ht)

/-- Positivity of `implicitDirichletBoundConst υ μ α b` under `1 < υ`, `0 < μ < 1`, `|α| < 1`,
and `e_{υ - μ, υ}(α, b + 2) ≠ 0`. -/
theorem implicitDirichletBoundConst_pos {υ μ α : ℝ} {b : ℕ}
    (hυ : 1 < υ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : |α| < 1)
    (hdenom : Real.discreteDeltaML (υ - μ) υ α ((b + 2 : ℕ) : ℝ) ≠ 0) :
    0 < implicitDirichletBoundConst υ μ α b := by
  rw [implicitDirichletBoundConst_def]
  exact one_div_pos.mpr (implicitDirichletMaxRowSum_pos hυ hμ0 hμ1 hα hdenom)

/-- Finite-dimensional sup-norm Banach space `↥(dirichletDomain υ b) → ℝ` of real-valued functions
on the discrete Dirichlet grid `[\upsilon - 2, \upsilon + b + 1]_{\mathbb{N}_{\upsilon - 2}}`. -/
abbrev ImplicitDirichletSpace (υ : ℝ) (b : ℕ) :=
  ↥(dirichletDomain υ b) → ℝ

/-- Extend a function on `dirichletDomain υ b` by `0` outside `dirichletDomain υ b`. -/
noncomputable def extendByZero (υ : ℝ) (b : ℕ) (y : ImplicitDirichletSpace υ b) (t : ℝ) : ℝ :=
  if ht : t ∈ dirichletDomain υ b then y ⟨t, ht⟩ else 0

/-- Unfolding identity for `extendByZero`. -/
theorem extendByZero_def (υ : ℝ) (b : ℕ) (y : ImplicitDirichletSpace υ b) (t : ℝ) :
    extendByZero υ b y t = if ht : t ∈ dirichletDomain υ b then y ⟨t, ht⟩ else 0 := by
  rfl

/-- Evaluation of `extendByZero` at a point inside `dirichletDomain υ b`. -/
@[simp]
theorem extendByZero_of_mem {υ : ℝ} {b : ℕ} (y : ImplicitDirichletSpace υ b)
    {t : ℝ} (ht : t ∈ dirichletDomain υ b) :
    extendByZero υ b y t = y ⟨t, ht⟩ := by
  rw [extendByZero_def]
  exact dite_eq_left_of_eq_true (eq_true ht)

/-- Evaluation of `extendByZero` at a point outside `dirichletDomain υ b`. -/
@[simp]
theorem extendByZero_of_not_mem {υ : ℝ} {b : ℕ} (y : ImplicitDirichletSpace υ b)
    {t : ℝ} (ht : t ∉ dirichletDomain υ b) :
    extendByZero υ b y t = 0 := by
  rw [extendByZero_def]
  exact dite_eq_right_of_eq_false (eq_false ht)

/-- Restrict a real-valued function to `dirichletDomain υ b`. -/
def restrictToDirichlet (υ : ℝ) (b : ℕ) (y : ℝ → ℝ) : ImplicitDirichletSpace υ b :=
  fun t ↦ y t.1

/-- Unfolding identity for `restrictToDirichlet`. -/
theorem restrictToDirichlet_def (υ : ℝ) (b : ℕ) (y : ℝ → ℝ) :
    restrictToDirichlet υ b y = fun t ↦ y t.1 := by
  rfl

/-- Evaluation of `restrictToDirichlet` on a grid point. -/
@[simp]
theorem restrictToDirichlet_apply (υ : ℝ) (b : ℕ) (y : ℝ → ℝ) (t : ↥(dirichletDomain υ b)) :
    restrictToDirichlet υ b y t = y t.1 := by
  rfl

/-- `extendByZero` after `restrictToDirichlet` agrees with the original function on
`dirichletDomain υ b`. -/
theorem extendByZero_restrictToDirichlet_eqOn (υ : ℝ) (b : ℕ) (y : ℝ → ℝ) :
    ∀ t ∈ dirichletDomain υ b, extendByZero υ b (restrictToDirichlet υ b y) t = y t := by
  intro t ht
  simp [ht]

/-- The sup norm on `ImplicitDirichletSpace υ b` equals the `Finset.sup'` of pointwise absolute
values over `dirichletDomain υ b`. -/
theorem norm_implicitDirichletSpace_eq_sup' (υ : ℝ) (b : ℕ) (y : ImplicitDirichletSpace υ b) :
    ‖y‖ = (dirichletDomain υ b).sup' (nonempty_dirichletDomain υ b)
      (fun t ↦ |extendByZero υ b y t|) := by
  classical
  have : Nonempty ↥(dirichletDomain υ b) :=
    Finset.Nonempty.coe_sort (nonempty_dirichletDomain υ b)
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonempty]
    intro t
    rw [Real.norm_eq_abs]
    have hmem : |extendByZero υ b y t.1| ≤
        (dirichletDomain υ b).sup' (nonempty_dirichletDomain υ b)
          (fun s ↦ |extendByZero υ b y s|) :=
      Finset.le_sup' (fun s ↦ |extendByZero υ b y s|) t.2
    simpa only [extendByZero_of_mem y t.2] using hmem
  · rw [Finset.sup'_le_iff]
    intro t ht
    simp only [extendByZero_of_mem y ht, ← Real.norm_eq_abs]
    exact norm_le_pi_norm y ⟨t, ht⟩

/-- Componentwise bound `|y t| ≤ ‖y‖` for `t ∈ dirichletDomain υ b`. -/
theorem abs_le_norm_of_mem {υ : ℝ} {b : ℕ} (y : ImplicitDirichletSpace υ b)
    {t : ℝ} (ht : t ∈ dirichletDomain υ b) :
    |y ⟨t, ht⟩| ≤ ‖y‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm y ⟨t, ht⟩

/-- Every element of `ImplicitDirichletSpace υ b` attains its norm at some grid point. -/
theorem exists_mem_abs_eq_norm (υ : ℝ) (b : ℕ) (y : ImplicitDirichletSpace υ b) :
    ∃ t : ↥(dirichletDomain υ b), |y t| = ‖y‖ := by
  classical
  have : Nonempty ↥(dirichletDomain υ b) :=
    Finset.Nonempty.coe_sort (nonempty_dirichletDomain υ b)
  obtain ⟨t, ht, hmax⟩ := Finset.exists_mem_eq_sup' (nonempty_dirichletDomain υ b)
    (fun s ↦ |extendByZero υ b y s|)
  refine ⟨⟨t, ht⟩, ?_⟩
  rw [norm_implicitDirichletSpace_eq_sup', hmax, extendByZero_of_mem y ht]

end GreensFunctionAndBanachSpace

section Operators

/-- Nonlinear fixed-point summation operator `F : X → X` defined by
`(F y)(t) = ∑_{s ∈ interiorGrid υ b} G(t, s) f(s, y(s))`. -/
noncomputable def implicitDirichletOp (υ μ α : ℝ) (b : ℕ) (f : ℝ → ℝ → ℝ)
    (y : ImplicitDirichletSpace υ b) : ImplicitDirichletSpace υ b :=
  fun t ↦ ∑ s ∈ interiorGrid υ b, implicitDirichletGreen υ μ α b t.1 s * f s (extendByZero υ b y s)

/-- Unfolding identity for `implicitDirichletOp`. -/
theorem implicitDirichletOp_def (υ μ α : ℝ) (b : ℕ) (f : ℝ → ℝ → ℝ)
    (y : ImplicitDirichletSpace υ b) (t : ↥(dirichletDomain υ b)) :
    implicitDirichletOp υ μ α b f y t =
      ∑ s ∈ interiorGrid υ b,
        implicitDirichletGreen υ μ α b t.1 s * f s (extendByZero υ b y s) := by
  rfl

/-- Continuity of `implicitDirichletOp υ μ α b f` whenever `f s` is continuous for every
`s ∈ interiorGrid υ b`. -/
theorem continuous_implicitDirichletOp {υ μ α : ℝ} {b : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ∀ s ∈ interiorGrid υ b, Continuous (f s)) :
    Continuous (implicitDirichletOp υ μ α b f) := by
  refine continuous_pi fun t ↦ ?_
  classical
  have hsum : ∀ s' : Finset ℝ, (∀ x ∈ s', Continuous (f x)) →
      Continuous (fun y : ImplicitDirichletSpace υ b ↦
        ∑ x ∈ s', implicitDirichletGreen υ μ α b t.1 x * f x (extendByZero υ b y x)) := by
    intro s'
    refine Finset.induction_on s' ?_ ?_
    · intro _
      simp [continuous_const]
    · intro x s'' hx ih hfx
      simp only [Finset.sum_insert hx]
      refine Continuous.add ?_ (ih fun z hz ↦ hfx z (Finset.mem_insert_of_mem hz))
      refine Continuous.mul continuous_const ?_
      by_cases hxd : x ∈ dirichletDomain υ b
      · have hcongr : (fun y : ImplicitDirichletSpace υ b ↦ f x (extendByZero υ b y x)) =
            fun y ↦ f x (y ⟨x, hxd⟩) := by
          ext y
          rw [extendByZero_of_mem y hxd]
        rw [hcongr]
        have hcont : Continuous (fun y : ImplicitDirichletSpace υ b ↦
            y (⟨x, hxd⟩ : ↥(dirichletDomain υ b))) :=
          continuous_apply (⟨x, hxd⟩ : ↥(dirichletDomain υ b))
        exact (hfx x (Finset.mem_insert_self x s'')).comp hcont
      · have hcongr : (fun y : ImplicitDirichletSpace υ b ↦ f x (extendByZero υ b y x)) =
            fun _ ↦ f x 0 := by
          ext y
          rw [extendByZero_of_not_mem y hxd]
        rw [hcongr]
        exact continuous_const
  exact hsum (interiorGrid υ b) hf

/-- Compactness of the closure of the image of any bounded set under `implicitDirichletOp` when
`f s` is continuous for every `s ∈ interiorGrid υ b` (via `ProperSpace` on the finite-dimensional
Banach space `ImplicitDirichletSpace υ b`). -/
theorem isCompact_closure_image_implicitDirichletOp_of_isBounded {υ μ α : ℝ} {b : ℕ}
    {f : ℝ → ℝ → ℝ} (hf : ∀ s ∈ interiorGrid υ b, Continuous (f s))
    {S : Set (ImplicitDirichletSpace υ b)} (hS : Bornology.IsBounded S) :
    IsCompact (closure (implicitDirichletOp υ μ α b f '' S)) := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : ImplicitDirichletSpace υ b)
  have hcomp : IsCompact (implicitDirichletOp υ μ α b f '' Metric.closedBall 0 R) :=
    (isCompact_closedBall (0 : ImplicitDirichletSpace υ b) R).image
      (continuous_implicitDirichletOp hf)
  exact hcomp.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.image_mono hR) hcomp.isClosed)

/-- Continuous linear operator `A : X →L[ℝ] X` defined by
`(A y)(t) = m ∑_{s ∈ interiorGrid υ b} G(t, s) y(s)`. -/
noncomputable def implicitDirichletLinearOp (υ μ α m : ℝ) (b : ℕ) :
    ImplicitDirichletSpace υ b →L[ℝ] ImplicitDirichletSpace υ b :=
  let lm : ImplicitDirichletSpace υ b →ₗ[ℝ] ImplicitDirichletSpace υ b :=
    { toFun := fun y t ↦
        m * ∑ s ∈ interiorGrid υ b, implicitDirichletGreen υ μ α b t.1 s * extendByZero υ b y s
      map_add' := fun x y ↦ by
        ext t
        simp only [Pi.add_apply]
        have hsum : (∑ s ∈ interiorGrid υ b,
            implicitDirichletGreen υ μ α b t.1 s * extendByZero υ b (x + y) s) =
            (∑ s ∈ interiorGrid υ b,
              implicitDirichletGreen υ μ α b t.1 s * extendByZero υ b x s) +
            (∑ s ∈ interiorGrid υ b,
              implicitDirichletGreen υ μ α b t.1 s * extendByZero υ b y s) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsd := interiorGrid_subset_dirichletDomain υ b hs
          simp only [extendByZero_of_mem _ hsd, Pi.add_apply]
          ring
        rw [hsum, mul_add]
      map_smul' := fun c x ↦ by
        ext t
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : (∑ s ∈ interiorGrid υ b,
            implicitDirichletGreen υ μ α b t.1 s * extendByZero υ b (c • x) s) =
            c * ∑ s ∈ interiorGrid υ b,
              implicitDirichletGreen υ μ α b t.1 s * extendByZero υ b x s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsd := interiorGrid_subset_dirichletDomain υ b hs
          simp only [extendByZero_of_mem _ hsd, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hsum]
        ring }
  lm.toContinuousLinearMap

/-- Pointwise evaluation formula for `implicitDirichletLinearOp`. -/
@[simp]
theorem implicitDirichletLinearOp_apply (υ μ α m : ℝ) (b : ℕ)
    (y : ImplicitDirichletSpace υ b) (t : ↥(dirichletDomain υ b)) :
    implicitDirichletLinearOp υ μ α m b y t =
      m * ∑ s ∈ interiorGrid υ b,
        implicitDirichletGreen υ μ α b t.1 s * extendByZero υ b y s := by
  rfl

end Operators

end Papers.arxiv_2212_08851
