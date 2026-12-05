module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Niu, Hui Zhang, Youzhou Zhou,
   "Confluent Vandermonde with Arnoldi", arXiv:2207.01852, https://arxiv.org/abs/2207.01852v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01852.HarmonicSloshing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuous Square-Cup Sloshing Eigenvalue Problem and Analytic Modes

Continuous mixed Neumann--Steklov formulation and exact analytic eigenmodes for Section 7
(Example 6, `vand.tex` lines 406--415) of Qiang Niu, Hui Zhang, and Youzhou Zhou,
*Confluent Vandermonde with Arnoldi* (`arXiv:2207.01852v1`), identifying
$\mathbb{R}^2 \cong \mathbb{C}$ via $(x, y) \leftrightarrow z = x + \mathrm{i} y$:
- **Domain and open sides**: Open unit square `unitSquare` $= (0, 1)^2$, the four open boundary
  sides `squareLeftSide`, `squareRightSide`, `squareBottomSide`, `squareTopSide`, their union
  `squareOpenSides`, outward unit normal `squareCupNormal`, and piecewise boundary weight
  operator `squareCupBoundaryWeight`.
- **Continuous sloshing eigenproblem**: `IsSquareCupSloshingEigenpair` encoding
  $-\Delta u = 0$ on $(0, 1)^2$, $\partial_{\boldsymbol\nu} u = 0$ on the left, right, and
  bottom sides, and $\partial_{\boldsymbol\nu} u = \lambda u$ on the top side, together with
  eigenvalues `sloshingEigenvalue` $\lambda_n = n\pi \tanh(n\pi)$.
- **Source formula refutation and repaired eigenmodes**: Counterexample proof
  `not_isSquareCupSloshingEigenpair_paperSloshingFormula` showing that the printed formula
  `paperSloshingFormula` $u_n^{\mathrm{printed}}(x, y) = \cos(n\pi x)\sinh(n\pi y)$ fails the
  non-triviality, bottom Neumann, and top Steklov conditions, and verification
  `isSquareCupSloshingEigenpair_sloshingMode` for the repaired modes `sloshingMode`
  $u_n(x, y) = \cos(n\pi x)\cosh(n\pi y) = \mathrm{Re}(\cos(n\pi z))$.
-/

public section

open scoped Polynomial Topology
open Function

namespace Papers.arxiv_2207_01852

/-! ### Open Unit Square, Boundary Sides, Outward Normal, and Boundary Weight -/

/-- Open unit square $\Omega = (0, 1)^2 \subset \mathbb{C}$ (`vand.tex` line 408). -/
def unitSquare : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im ∈ Set.Ioo (0 : ℝ) 1}

/-- Unfolding lemma for `unitSquare`. -/
theorem unitSquare_def :
    unitSquare = {z : ℂ | z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im ∈ Set.Ioo (0 : ℝ) 1} := by rfl

/-- Membership characterization for `unitSquare`. -/
@[simp, grind =]
theorem mem_unitSquare (z : ℂ) :
    z ∈ unitSquare ↔ z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im ∈ Set.Ioo (0 : ℝ) 1 := by rfl

/-- `unitSquare` is an open subset of $\mathbb{C}$. -/
theorem isOpen_unitSquare : IsOpen unitSquare := by
  have heq : unitSquare =
      (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1) ∩ (Complex.im ⁻¹' Set.Ioo (0 : ℝ) 1) := by
    ext z; simp [mem_unitSquare]
  rw [heq]
  exact (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

/-- `unitSquare` is nonempty (witnessed by $1/2 + \mathrm{i}/2$). -/
theorem unitSquare_nonempty : unitSquare.Nonempty :=
  ⟨1 / 2 + Complex.I / 2, by simp [mem_unitSquare]; norm_num⟩

/-- Open left side $\{0\} \times (0, 1)$ of the unit square. -/
def squareLeftSide : Set ℂ :=
  {z : ℂ | z.re = 0 ∧ z.im ∈ Set.Ioo (0 : ℝ) 1}

/-- Unfolding lemma for `squareLeftSide`. -/
theorem squareLeftSide_def :
    squareLeftSide = {z : ℂ | z.re = 0 ∧ z.im ∈ Set.Ioo (0 : ℝ) 1} := by rfl

/-- Membership characterization for `squareLeftSide`. -/
@[simp, grind =]
theorem mem_squareLeftSide (z : ℂ) :
    z ∈ squareLeftSide ↔ z.re = 0 ∧ z.im ∈ Set.Ioo (0 : ℝ) 1 := by rfl

/-- Open right side $\{1\} \times (0, 1)$ of the unit square. -/
def squareRightSide : Set ℂ :=
  {z : ℂ | z.re = 1 ∧ z.im ∈ Set.Ioo (0 : ℝ) 1}

/-- Unfolding lemma for `squareRightSide`. -/
theorem squareRightSide_def :
    squareRightSide = {z : ℂ | z.re = 1 ∧ z.im ∈ Set.Ioo (0 : ℝ) 1} := by rfl

/-- Membership characterization for `squareRightSide`. -/
@[simp, grind =]
theorem mem_squareRightSide (z : ℂ) :
    z ∈ squareRightSide ↔ z.re = 1 ∧ z.im ∈ Set.Ioo (0 : ℝ) 1 := by rfl

/-- Open bottom side $(0, 1) \times \{0\}$ of the unit square. -/
def squareBottomSide : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im = 0}

/-- Unfolding lemma for `squareBottomSide`. -/
theorem squareBottomSide_def :
    squareBottomSide = {z : ℂ | z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im = 0} := by rfl

/-- Membership characterization for `squareBottomSide`. -/
@[simp, grind =]
theorem mem_squareBottomSide (z : ℂ) :
    z ∈ squareBottomSide ↔ z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im = 0 := by rfl

/-- Open top side $(0, 1) \times \{1\}$ of the unit square. -/
def squareTopSide : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im = 1}

/-- Unfolding lemma for `squareTopSide`. -/
theorem squareTopSide_def :
    squareTopSide = {z : ℂ | z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im = 1} := by rfl

/-- Membership characterization for `squareTopSide`. -/
@[simp, grind =]
theorem mem_squareTopSide (z : ℂ) :
    z ∈ squareTopSide ↔ z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im = 1 := by rfl

/-- Union of the four open boundary sides of the unit square. -/
def squareOpenSides : Set ℂ :=
  squareLeftSide ∪ (squareRightSide ∪ (squareBottomSide ∪ squareTopSide))

/-- Unfolding lemma for `squareOpenSides`. -/
theorem squareOpenSides_def :
    squareOpenSides = squareLeftSide ∪ (squareRightSide ∪ (squareBottomSide ∪ squareTopSide)) := by
  rfl

/-- Membership characterization for `squareOpenSides`. -/
@[simp, grind =]
theorem mem_squareOpenSides (z : ℂ) :
    z ∈ squareOpenSides ↔
      z ∈ squareLeftSide ∨ z ∈ squareRightSide ∨ z ∈ squareBottomSide ∨ z ∈ squareTopSide := by
  rfl

/-- The open left and right sides of the unit square are disjoint. -/
theorem disjoint_squareLeftSide_squareRightSide : Disjoint squareLeftSide squareRightSide := by
  rw [Set.disjoint_left]; intro z hL hR; linarith [hL.1, hR.1]

/-- The open left and bottom sides of the unit square are disjoint. -/
theorem disjoint_squareLeftSide_squareBottomSide : Disjoint squareLeftSide squareBottomSide := by
  rw [Set.disjoint_left]; intro z hL hB; linarith [hL.1, hB.1.1]

/-- The open left and top sides of the unit square are disjoint. -/
theorem disjoint_squareLeftSide_squareTopSide : Disjoint squareLeftSide squareTopSide := by
  rw [Set.disjoint_left]; intro z hL hT; linarith [hL.1, hT.1.1]

/-- The open right and bottom sides of the unit square are disjoint. -/
theorem disjoint_squareRightSide_squareBottomSide : Disjoint squareRightSide squareBottomSide := by
  rw [Set.disjoint_left]; intro z hR hB; linarith [hR.1, hB.1.2]

/-- The open right and top sides of the unit square are disjoint. -/
theorem disjoint_squareRightSide_squareTopSide : Disjoint squareRightSide squareTopSide := by
  rw [Set.disjoint_left]; intro z hR hT; linarith [hR.1, hT.1.2]

/-- The open bottom and top sides of the unit square are disjoint. -/
theorem disjoint_squareBottomSide_squareTopSide : Disjoint squareBottomSide squareTopSide := by
  rw [Set.disjoint_left]; intro z hB hT; linarith [hB.2, hT.2]

/-- The four open sides of the unit square are pairwise disjoint. -/
theorem pairwise_disjoint_squareSides :
    Pairwise (Disjoint on (![squareLeftSide, squareRightSide, squareBottomSide, squareTopSide] :
      Fin 4 → Set ℂ)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact disjoint_squareLeftSide_squareRightSide
    | exact disjoint_squareLeftSide_squareBottomSide
    | exact disjoint_squareLeftSide_squareTopSide
    | exact disjoint_squareLeftSide_squareRightSide.symm
    | exact disjoint_squareRightSide_squareBottomSide
    | exact disjoint_squareRightSide_squareTopSide
    | exact disjoint_squareLeftSide_squareBottomSide.symm
    | exact disjoint_squareRightSide_squareBottomSide.symm
    | exact disjoint_squareBottomSide_squareTopSide
    | exact disjoint_squareLeftSide_squareTopSide.symm
    | exact disjoint_squareRightSide_squareTopSide.symm
    | exact disjoint_squareBottomSide_squareTopSide.symm

/-- The open unit square is disjoint from its four open boundary sides. -/
theorem disjoint_unitSquare_squareOpenSides : Disjoint unitSquare squareOpenSides := by
  rw [Set.disjoint_left]; intro z hz hside
  rcases mem_squareOpenSides z |>.mp hside with hL | hR | hB | hT
  · linarith [hz.1.1, hL.1]
  · linarith [hz.1.2, hR.1]
  · linarith [hz.2.1, hB.2]
  · linarith [hz.2.2, hT.2]

/-- Outward unit normal vector $\nu(z) \in \mathbb{C}$ on the four open sides of $(0, 1)^2$
($-1$ on left, $1$ on right, $-\mathrm{i}$ on bottom, $\mathrm{i}$ on top, $0$ elsewhere). -/
noncomputable def squareCupNormal (z : ℂ) : ℂ :=
  if z.re = 0 then -1
  else if z.re = 1 then 1
  else if z.im = 0 then -Complex.I
  else if z.im = 1 then Complex.I
  else 0

/-- Unfolding lemma for `squareCupNormal`. -/
theorem squareCupNormal_def (z : ℂ) :
    squareCupNormal z =
      if z.re = 0 then -1
      else if z.re = 1 then 1
      else if z.im = 0 then -Complex.I
      else if z.im = 1 then Complex.I
      else 0 := by rfl

/-- On the open left side, the outward unit normal is $-1$. -/
theorem squareCupNormal_of_mem_left {z : ℂ} (hz : z ∈ squareLeftSide) :
    squareCupNormal z = -1 := by
  simp [squareCupNormal_def, hz.1]

/-- On the open right side, the outward unit normal is $1$. -/
theorem squareCupNormal_of_mem_right {z : ℂ} (hz : z ∈ squareRightSide) :
    squareCupNormal z = 1 := by
  simp [squareCupNormal_def, hz.1]

/-- On the open bottom side, the outward unit normal is $-\mathrm{i}$. -/
theorem squareCupNormal_of_mem_bottom {z : ℂ} (hz : z ∈ squareBottomSide) :
    squareCupNormal z = -Complex.I := by
  have h0 : z.re ≠ 0 := ne_of_gt hz.1.1
  have h1 : z.re ≠ 1 := ne_of_lt hz.1.2
  simp [squareCupNormal_def, h0, h1, hz.2]

/-- On the open top side, the outward unit normal is $\mathrm{i}$. -/
theorem squareCupNormal_of_mem_top {z : ℂ} (hz : z ∈ squareTopSide) :
    squareCupNormal z = Complex.I := by
  have h0 : z.re ≠ 0 := ne_of_gt hz.1.1
  have h1 : z.re ≠ 1 := ne_of_lt hz.1.2
  simp [squareCupNormal_def, h0, h1, hz.2]

/-- `squareCupNormal z` has unit Euclidean norm on every open boundary side. -/
theorem norm_squareCupNormal {z : ℂ} (hz : z ∈ squareOpenSides) :
    ‖squareCupNormal z‖ = 1 := by
  rcases mem_squareOpenSides z |>.mp hz with hL | hR | hB | hT
  · simp [squareCupNormal_of_mem_left hL]
  · simp [squareCupNormal_of_mem_right hR]
  · simp [squareCupNormal_of_mem_bottom hB]
  · simp [squareCupNormal_of_mem_top hT]

/-- Piecewise boundary weight operator $B$ (`vand.tex` lines 411--415): $1$ on the top side
($\mathrm{Im}\,z = 1$) and $0$ elsewhere. -/
noncomputable def squareCupBoundaryWeight (z : ℂ) : ℝ :=
  if z.im = 1 then 1 else 0

/-- Unfolding lemma for `squareCupBoundaryWeight`. -/
theorem squareCupBoundaryWeight_def (z : ℂ) :
    squareCupBoundaryWeight z = if z.im = 1 then 1 else 0 := by rfl

/-- On the open top side, the boundary weight operator equals $1$. -/
theorem squareCupBoundaryWeight_of_mem_top {z : ℂ} (hz : z ∈ squareTopSide) :
    squareCupBoundaryWeight z = 1 := by
  simp [squareCupBoundaryWeight_def, hz.2]

/-- On the open left side, the boundary weight operator equals $0$. -/
theorem squareCupBoundaryWeight_of_mem_left {z : ℂ} (hz : z ∈ squareLeftSide) :
    squareCupBoundaryWeight z = 0 := by
  have hne : z.im ≠ 1 := ne_of_lt hz.2.2
  simp [squareCupBoundaryWeight_def, hne]

/-- On the open right side, the boundary weight operator equals $0$. -/
theorem squareCupBoundaryWeight_of_mem_right {z : ℂ} (hz : z ∈ squareRightSide) :
    squareCupBoundaryWeight z = 0 := by
  have hne : z.im ≠ 1 := ne_of_lt hz.2.2
  simp [squareCupBoundaryWeight_def, hne]

/-- On the open bottom side, the boundary weight operator equals $0$. -/
theorem squareCupBoundaryWeight_of_mem_bottom {z : ℂ} (hz : z ∈ squareBottomSide) :
    squareCupBoundaryWeight z = 0 := by
  simp [squareCupBoundaryWeight_def, hz.2]

/-! ### Continuous Square-Cup Sloshing Eigenproblem and Eigenvalues -/

/-- Continuous square-cup sloshing eigenpair $(u, \lambda)$ on $\Omega = (0, 1)^2$
(`vand.tex` lines 408--415): $u$ is harmonic on a neighborhood of $(0, 1)^2$, non-identically-zero
on $(0, 1)^2$, satisfies homogeneous Neumann conditions $\partial_{\boldsymbol\nu} u = 0$ on
the left, right, and bottom open sides, and satisfies $\partial_{\boldsymbol\nu} u = \lambda u$
on the top open side. -/
def IsSquareCupSloshingEigenpair (u : ℂ → ℝ) (lam : ℝ) : Prop :=
  InnerProductSpace.HarmonicOnNhd u unitSquare ∧ (∃ z ∈ unitSquare, u z ≠ 0) ∧
    (∀ z ∈ squareLeftSide, normalDeriv u (-1) z = 0) ∧
    (∀ z ∈ squareRightSide, normalDeriv u 1 z = 0) ∧
    (∀ z ∈ squareBottomSide, normalDeriv u (-Complex.I) z = 0) ∧
    (∀ z ∈ squareTopSide, normalDeriv u Complex.I z = lam * u z)

/-- Unfolding lemma for `IsSquareCupSloshingEigenpair`. -/
theorem isSquareCupSloshingEigenpair_def (u : ℂ → ℝ) (lam : ℝ) :
    IsSquareCupSloshingEigenpair u lam =
      (InnerProductSpace.HarmonicOnNhd u unitSquare ∧ (∃ z ∈ unitSquare, u z ≠ 0) ∧
        (∀ z ∈ squareLeftSide, normalDeriv u (-1) z = 0) ∧
        (∀ z ∈ squareRightSide, normalDeriv u 1 z = 0) ∧
        (∀ z ∈ squareBottomSide, normalDeriv u (-Complex.I) z = 0) ∧
        (∀ z ∈ squareTopSide, normalDeriv u Complex.I z = lam * u z)) := by rfl

/-- Harmonicity on a neighborhood of the open set `unitSquare` is equivalent to $C^2$ smoothness
together with $-\Delta u = 0$ on `unitSquare`. -/
theorem harmonicOnNhd_unitSquare_iff (u : ℂ → ℝ) :
    InnerProductSpace.HarmonicOnNhd u unitSquare ↔
      ContDiffOn ℝ 2 u unitSquare ∧ ∀ z ∈ unitSquare, -Laplacian.laplacian u z = 0 := by
  refine ⟨fun h ↦ ⟨fun z hz ↦ (h z hz).1.contDiffWithinAt, fun z hz ↦ ?_⟩, ?_⟩
  · simp [(h z hz).2.self_of_nhds]
  · rintro ⟨hc, hlap⟩ z hz
    have hnhd : unitSquare ∈ 𝓝 z := isOpen_unitSquare.mem_nhds hz
    refine ⟨hc.contDiffAt hnhd, Filter.eventuallyEq_of_mem hnhd fun w hw ↦ ?_⟩
    exact neg_eq_zero.mp (hlap w hw)

/-- Characterization of `IsSquareCupSloshingEigenpair`. -/
@[simp, grind =]
theorem isSquareCupSloshingEigenpair_iff (u : ℂ → ℝ) (lam : ℝ) :
    IsSquareCupSloshingEigenpair u lam ↔
      InnerProductSpace.HarmonicOnNhd u unitSquare ∧ (∃ z ∈ unitSquare, u z ≠ 0) ∧
        (∀ z ∈ squareLeftSide, normalDeriv u (-1) z = 0) ∧
        (∀ z ∈ squareRightSide, normalDeriv u 1 z = 0) ∧
        (∀ z ∈ squareBottomSide, normalDeriv u (-Complex.I) z = 0) ∧
        (∀ z ∈ squareTopSide, normalDeriv u Complex.I z = lam * u z) := by rfl

/-- PDE characterization of `IsSquareCupSloshingEigenpair` in terms of $C^2$ regularity and
$-\Delta u = 0$ on `unitSquare`. -/
theorem isSquareCupSloshingEigenpair_iff_neg_laplacian (u : ℂ → ℝ) (lam : ℝ) :
    IsSquareCupSloshingEigenpair u lam ↔
      ContDiffOn ℝ 2 u unitSquare ∧
        (∀ z ∈ unitSquare, -Laplacian.laplacian u z = 0) ∧
        (∃ z ∈ unitSquare, u z ≠ 0) ∧
        (∀ z ∈ squareLeftSide, normalDeriv u (-1) z = 0) ∧
        (∀ z ∈ squareRightSide, normalDeriv u 1 z = 0) ∧
        (∀ z ∈ squareBottomSide, normalDeriv u (-Complex.I) z = 0) ∧
        (∀ z ∈ squareTopSide, normalDeriv u Complex.I z = lam * u z) := by
  rw [isSquareCupSloshingEigenpair_iff, harmonicOnNhd_unitSquare_iff, and_assoc]

/-- Analytic sloshing eigenvalues $\lambda_n = n \pi \tanh(n \pi)$ for $n \in \mathbb{N}$
(`vand.tex` line 411). -/
noncomputable def sloshingEigenvalue (n : ℕ) : ℝ :=
  (n : ℝ) * Real.pi * Real.tanh ((n : ℝ) * Real.pi)

/-- Unfolding lemma for `sloshingEigenvalue`. -/
theorem sloshingEigenvalue_def (n : ℕ) :
    sloshingEigenvalue n = (n : ℝ) * Real.pi * Real.tanh ((n : ℝ) * Real.pi) := by rfl

/-- Evaluation simp lemma for `sloshingEigenvalue`. -/
@[simp, grind =]
theorem sloshingEigenvalue_apply (n : ℕ) :
    sloshingEigenvalue n = (n : ℝ) * Real.pi * Real.tanh ((n : ℝ) * Real.pi) := by rfl

/-- The zeroth sloshing eigenvalue is $\lambda_0 = 0$. -/
@[grind =]
theorem sloshingEigenvalue_zero : sloshingEigenvalue 0 = 0 := by simp

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma strictMono_tanh : StrictMono Real.tanh := by
  intro x y hxy
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos x) (Real.cosh_pos y)]
  have hsub : 0 < Real.sinh (y - x) := Real.sinh_pos_iff.mpr (sub_pos.mpr hxy)
  rw [Real.sinh_sub] at hsub
  linarith

/-- For every $n \ge 1$, the sloshing eigenvalue $\lambda_n = n\pi\tanh(n\pi)$ is strictly
positive. -/
theorem sloshingEigenvalue_pos {n : ℕ} (hn : 0 < n) : 0 < sloshingEigenvalue n := by
  rw [sloshingEigenvalue_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have harg : 0 < (n : ℝ) * Real.pi := mul_pos hn_pos Real.pi_pos
  exact mul_pos harg (tanh_pos_of_pos harg)

/-- Every sloshing eigenvalue $\lambda_n$ ($n \in \mathbb{N}$) is nonnegative. -/
theorem sloshingEigenvalue_nonneg (n : ℕ) : 0 ≤ sloshingEigenvalue n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (sloshingEigenvalue_pos hn).le

/-- The sequence of sloshing eigenvalues $n \mapsto n\pi\tanh(n\pi)$ is strictly increasing. -/
theorem strictMono_sloshingEigenvalue : StrictMono sloshingEigenvalue := by
  intro m n hmn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [sloshingEigenvalue_zero]
    exact sloshingEigenvalue_pos hmn
  · rw [sloshingEigenvalue_def, sloshingEigenvalue_def]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hmn_real : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    have ha_pos : 0 < (m : ℝ) * Real.pi := mul_pos hm_pos Real.pi_pos
    have hab : (m : ℝ) * Real.pi < (n : ℝ) * Real.pi :=
      mul_lt_mul_of_pos_right hmn_real Real.pi_pos
    exact mul_lt_mul'' hab (strictMono_tanh hab) ha_pos.le (tanh_pos_of_pos ha_pos).le

/-! ### Printed `sinh` Formula Counterexample (`vand.tex` Line 411) -/

private lemma mul_pi_mul_re (n : ℕ) (z : ℂ) :
    ((n : ℝ) * (Real.pi : ℂ) * z).re = (n : ℝ) * Real.pi * z.re := by
  have heq : (n : ℝ) * (Real.pi : ℂ) * z = (((n : ℝ) * Real.pi : ℝ) : ℂ) * z := by
    push_cast; ring
  rw [heq, Complex.re_ofReal_mul]

private lemma mul_pi_mul_im (n : ℕ) (z : ℂ) :
    ((n : ℝ) * (Real.pi : ℂ) * z).im = (n : ℝ) * Real.pi * z.im := by
  have heq : (n : ℝ) * (Real.pi : ℂ) * z = (((n : ℝ) * Real.pi : ℝ) : ℂ) * z := by
    push_cast; ring
  rw [heq, Complex.im_ofReal_mul]

private lemma mul_pi_mul_eq_add_mul_I (n : ℕ) (z : ℂ) :
    (n : ℝ) * (Real.pi : ℂ) * z =
      (((n : ℝ) * Real.pi * z.re : ℝ) : ℂ) +
        (((n : ℝ) * Real.pi * z.im : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · rw [mul_pi_mul_re]; simp
  · rw [mul_pi_mul_im]; simp

private lemma sin_mul_pi_mul (n : ℕ) (z : ℂ) :
    Complex.sin ((n : ℝ) * (Real.pi : ℂ) * z) =
      ((Real.sin ((n : ℝ) * Real.pi * z.re) * Real.cosh ((n : ℝ) * Real.pi * z.im) : ℝ) : ℂ) +
        ((Real.cos ((n : ℝ) * Real.pi * z.re) * Real.sinh ((n : ℝ) * Real.pi * z.im) : ℝ) : ℂ) *
          Complex.I := by
  rw [mul_pi_mul_eq_add_mul_I, Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_mul, ← Complex.ofReal_mul]

private lemma cos_mul_pi_mul (n : ℕ) (z : ℂ) :
    Complex.cos ((n : ℝ) * (Real.pi : ℂ) * z) =
      ((Real.cos ((n : ℝ) * Real.pi * z.re) * Real.cosh ((n : ℝ) * Real.pi * z.im) : ℝ) : ℂ) -
        ((Real.sin ((n : ℝ) * Real.pi * z.re) * Real.sinh ((n : ℝ) * Real.pi * z.im) : ℝ) : ℂ) *
          Complex.I := by
  rw [mul_pi_mul_eq_add_mul_I, Complex.cos_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_mul, ← Complex.ofReal_mul]

/-- Printed formula $u_n^{\mathrm{printed}}(x, y) = \cos(n\pi x)\sinh(n\pi y)$ in `vand.tex`
line 411 (which satisfies $\partial_{\boldsymbol\nu} u = 0$ on the top side $y = 1$ rather than
the bottom side $y = 0$, and therefore fails to be a square-cup sloshing eigenfunction). -/
noncomputable def paperSloshingFormula (n : ℕ) (z : ℂ) : ℝ :=
  Real.cos ((n : ℝ) * Real.pi * z.re) * Real.sinh ((n : ℝ) * Real.pi * z.im)

/-- Unfolding lemma for `paperSloshingFormula`. -/
theorem paperSloshingFormula_def (n : ℕ) (z : ℂ) :
    paperSloshingFormula n z =
      Real.cos ((n : ℝ) * Real.pi * z.re) * Real.sinh ((n : ℝ) * Real.pi * z.im) := by rfl

/-- Evaluation simp lemma for `paperSloshingFormula`. -/
@[simp, grind =]
theorem paperSloshingFormula_apply (n : ℕ) (z : ℂ) :
    paperSloshingFormula n z =
      Real.cos ((n : ℝ) * Real.pi * z.re) * Real.sinh ((n : ℝ) * Real.pi * z.im) := by rfl

/-- At $n = 0$, `paperSloshingFormula 0` vanishes identically. -/
@[grind =]
theorem paperSloshingFormula_zero (z : ℂ) : paperSloshingFormula 0 z = 0 := by simp

/-- Complex representation $u_n^{\mathrm{printed}}(z) = \mathrm{Im}(\sin(n\pi z))$. -/
theorem paperSloshingFormula_eq_im_sin (n : ℕ) (z : ℂ) :
    paperSloshingFormula n z = (Complex.sin ((n : ℝ) * Real.pi * z)).im := by
  rw [paperSloshingFormula_def, sin_mul_pi_mul]
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh, -Complex.ofReal_cosh]

/-- Real-part holomorphic representation
$u_n^{\mathrm{printed}}(z) = \mathrm{Re}(-\mathrm{i}\sin(n\pi z))$. -/
theorem paperSloshingFormula_eq_re_neg_I_mul_sin (n : ℕ) (z : ℂ) :
    paperSloshingFormula n z = (-Complex.I * Complex.sin ((n : ℝ) * Real.pi * z)).re := by
  rw [paperSloshingFormula_eq_im_sin]; simp

private lemma hasDerivAt_neg_I_mul_sin_mul_pi (n : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ -Complex.I * Complex.sin ((n : ℝ) * Real.pi * w))
      (-Complex.I * ((n : ℝ) * Real.pi * Complex.cos ((n : ℝ) * Real.pi * z))) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ (n : ℝ) * (Real.pi : ℂ) * w)
      ((n : ℝ) * (Real.pi : ℂ)) z := by
    simpa using (hasDerivAt_id z).const_mul ((n : ℝ) * (Real.pi : ℂ))
  convert (hlin.csin.const_mul (-Complex.I)) using 1
  ring

/-- `paperSloshingFormula n` is harmonic on a neighborhood of every set $\Omega \subseteq
\mathbb{C}$. -/
theorem harmonicOnNhd_paperSloshingFormula (n : ℕ) (Ω : Set ℂ) :
    InnerProductSpace.HarmonicOnNhd (paperSloshingFormula n) Ω := by
  have heq : paperSloshingFormula n =
      fun w : ℂ ↦ (-Complex.I * Complex.sin ((n : ℝ) * Real.pi * w)).re :=
    funext (paperSloshingFormula_eq_re_neg_I_mul_sin n)
  rw [heq]
  refine harmonicOnNhd_re_of_analyticOnNhd fun z _ ↦ ?_
  have hlin : AnalyticAt ℂ (fun w : ℂ ↦ (n : ℝ) * (Real.pi : ℂ) * w) z := by fun_prop
  exact analyticAt_const.mul (Complex.differentiable_sin.analyticAt _ |>.comp hlin)

/-- Exact directional derivative of `paperSloshingFormula n` in direction $\nu \in \mathbb{C}$. -/
theorem normalDeriv_paperSloshingFormula (n : ℕ) (ν z : ℂ) :
    normalDeriv (paperSloshingFormula n) ν z =
      (ν * (-Complex.I * ((n : ℝ) * Real.pi * Complex.cos ((n : ℝ) * Real.pi * z)))).re := by
  have heq : paperSloshingFormula n =
      fun w : ℂ ↦ (-Complex.I * Complex.sin ((n : ℝ) * Real.pi * w)).re :=
    funext (paperSloshingFormula_eq_re_neg_I_mul_sin n)
  rw [heq]
  have hd := hasDerivAt_neg_I_mul_sin_mul_pi n z
  rw [normalDeriv_re_eq hd.differentiableAt, hd.deriv]

/-- For every $n \ge 1$, `paperSloshingFormula n` violates the homogeneous Neumann condition
$\partial_{\boldsymbol\nu} u = 0$ on the open bottom side $y = 0$. -/
theorem paperSloshingFormula_bottom_normalDeriv_ne_zero {n : ℕ} (hn : 0 < n) :
    ∃ z ∈ squareBottomSide, normalDeriv (paperSloshingFormula n) (-Complex.I) z ≠ 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  refine ⟨((1 / (4 * (n : ℝ)) : ℝ) : ℂ), ?_, ?_⟩
  · simp only [mem_squareBottomSide, Complex.ofReal_re, Complex.ofReal_im, Set.mem_Ioo, and_true]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]; linarith
  · rw [normalDeriv_paperSloshingFormula]
    have harg : (n : ℝ) * (Real.pi : ℂ) * ((1 / (4 * (n : ℝ)) : ℝ) : ℂ) =
        ((Real.pi / 4 : ℝ) : ℂ) := by
      have hreal : (n : ℝ) * Real.pi * (1 / (4 * (n : ℝ))) = Real.pi / 4 := by
        field_simp [hn_ne]
      exact_mod_cast hreal
    rw [harg, ← Complex.ofReal_cos, Real.cos_pi_div_four]
    have hre : (-Complex.I * (-Complex.I * ((n : ℝ) * (Real.pi : ℂ) *
        ((Real.sqrt 2 / 2 : ℝ) : ℂ)))).re =
        -((n : ℝ) * Real.pi * (Real.sqrt 2 / 2)) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    exact neg_ne_zero.mpr (by positivity)

/-- For every $n \ge 1$, `paperSloshingFormula n` violates the Steklov condition
$\partial_{\boldsymbol\nu} u = \lambda_n u$ on the open top side $y = 1$. -/
theorem paperSloshingFormula_top_steklov_ne {n : ℕ} (hn : 0 < n) :
    ∃ z ∈ squareTopSide,
      normalDeriv (paperSloshingFormula n) Complex.I z ≠
        sloshingEigenvalue n * paperSloshingFormula n z := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  let z₀ : ℂ := ((1 / (4 * (n : ℝ)) : ℝ) : ℂ) + Complex.I
  refine ⟨z₀, ?_, ?_⟩
  · simp only [z₀, mem_squareTopSide, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
      Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, Set.mem_Ioo, and_true]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]; linarith
  · rw [normalDeriv_paperSloshingFormula, cos_mul_pi_mul, paperSloshingFormula_def,
      sloshingEigenvalue_def]
    have hre_arg : (n : ℝ) * Real.pi * z₀.re = Real.pi / 4 := by
      simp only [z₀, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
      field_simp [hn_ne]
    have him_arg : (n : ℝ) * Real.pi * z₀.im = (n : ℝ) * Real.pi := by
      simp [z₀]
    rw [hre_arg, him_arg, Real.cos_pi_div_four]
    have hre : (Complex.I * (-Complex.I * ((n : ℝ) * (Real.pi : ℂ) *
        (((Real.sqrt 2 / 2 * Real.cosh ((n : ℝ) * Real.pi) : ℝ) : ℂ) -
          ((Real.sin (Real.pi / 4) * Real.sinh ((n : ℝ) * Real.pi) : ℝ) : ℂ) *
            Complex.I)))).re =
        (n : ℝ) * Real.pi * (Real.sqrt 2 / 2) * Real.cosh ((n : ℝ) * Real.pi) := by
      simp [-Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh, -Complex.ofReal_cosh,
        Complex.mul_re, Complex.mul_im]; ring
    rw [hre, Real.tanh_eq_sinh_div_cosh]
    intro heq
    have hcosh_pos : 0 < Real.cosh ((n : ℝ) * Real.pi) := Real.cosh_pos _
    have hcosh_ne : Real.cosh ((n : ℝ) * Real.pi) ≠ 0 := hcosh_pos.ne'
    have hmul := congr_arg (· * Real.cosh ((n : ℝ) * Real.pi)) heq
    rw [show (n : ℝ) * Real.pi * (Real.sinh ((n : ℝ) * Real.pi) / Real.cosh ((n : ℝ) * Real.pi)) *
        (Real.sqrt 2 / 2 * Real.sinh ((n : ℝ) * Real.pi)) * Real.cosh ((n : ℝ) * Real.pi) =
        (n : ℝ) * Real.pi * (Real.sqrt 2 / 2) * Real.sinh ((n : ℝ) * Real.pi) ^ 2 by
      field_simp [hcosh_ne]] at hmul
    have hid : (n : ℝ) * Real.pi * (Real.sqrt 2 / 2) *
        (Real.cosh ((n : ℝ) * Real.pi) ^ 2 - Real.sinh ((n : ℝ) * Real.pi) ^ 2) = 0 := by
      linear_combination hmul
    rw [Real.cosh_sq_sub_sinh_sq, mul_one] at hid
    have hpos : 0 < (n : ℝ) * Real.pi * (Real.sqrt 2 / 2) := by positivity
    linarith

/-- For every $n \ge 1$, `(paperSloshingFormula n, sloshingEigenvalue n)` is not a square-cup
sloshing eigenpair. -/
theorem not_isSquareCupSloshingEigenpair_paperSloshingFormula_of_pos {n : ℕ} (hn : 0 < n) :
    ¬ IsSquareCupSloshingEigenpair (paperSloshingFormula n) (sloshingEigenvalue n) := by
  intro heig
  obtain ⟨z, hzB, hne⟩ := paperSloshingFormula_bottom_normalDeriv_ne_zero hn
  exact hne ((isSquareCupSloshingEigenpair_iff _ _).mp heig |>.2.2.2.2.1 z hzB)

/-- For every $n \in \mathbb{N}$, `(paperSloshingFormula n, sloshingEigenvalue n)` fails
`IsSquareCupSloshingEigenpair` (at $n = 0$ it vanishes identically; for $n \ge 1$ it fails the
bottom Neumann and top Steklov conditions). -/
theorem not_isSquareCupSloshingEigenpair_paperSloshingFormula (n : ℕ) :
    ¬ IsSquareCupSloshingEigenpair (paperSloshingFormula n) (sloshingEigenvalue n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro heig
    obtain ⟨z, _, hne⟩ := (isSquareCupSloshingEigenpair_iff _ _).mp heig |>.2.1
    simp at hne
  · exact not_isSquareCupSloshingEigenpair_paperSloshingFormula_of_pos hn

/-! ### Repaired Analytic Square-Cup Sloshing Eigenmodes -/

/-- Repaired $n$-th analytic square-cup sloshing eigenmode
$u_n(x, y) = \cos(n\pi x)\cosh(n\pi y)$ on $\Omega = (0, 1)^2$. -/
noncomputable def sloshingMode (n : ℕ) (z : ℂ) : ℝ :=
  Real.cos ((n : ℝ) * Real.pi * z.re) * Real.cosh ((n : ℝ) * Real.pi * z.im)

/-- Unfolding lemma for `sloshingMode`. -/
theorem sloshingMode_def (n : ℕ) (z : ℂ) :
    sloshingMode n z =
      Real.cos ((n : ℝ) * Real.pi * z.re) * Real.cosh ((n : ℝ) * Real.pi * z.im) := by rfl

/-- Evaluation simp lemma for `sloshingMode`. -/
@[simp, grind =]
theorem sloshingMode_apply (n : ℕ) (z : ℂ) :
    sloshingMode n z =
      Real.cos ((n : ℝ) * Real.pi * z.re) * Real.cosh ((n : ℝ) * Real.pi * z.im) := by rfl

/-- The zeroth sloshing mode is the constant function $u_0 \equiv 1$. -/
@[grind =]
theorem sloshingMode_zero (z : ℂ) : sloshingMode 0 z = 1 := by simp

/-- Complex holomorphic representation $u_n(z) = \mathrm{Re}(\cos(n\pi z))$. -/
theorem sloshingMode_eq_re_cos (n : ℕ) (z : ℂ) :
    sloshingMode n z = (Complex.cos ((n : ℝ) * Real.pi * z)).re := by
  rw [sloshingMode_def, cos_mul_pi_mul]
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh, -Complex.ofReal_cosh]

private lemma hasDerivAt_cos_mul_pi (n : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.cos ((n : ℝ) * Real.pi * w))
      (-((n : ℝ) * Real.pi) * Complex.sin ((n : ℝ) * Real.pi * z)) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ (n : ℝ) * (Real.pi : ℂ) * w)
      ((n : ℝ) * (Real.pi : ℂ)) z := by
    simpa using (hasDerivAt_id z).const_mul ((n : ℝ) * (Real.pi : ℂ))
  convert hlin.ccos using 1
  ring

/-- `sloshingMode n` is harmonic at every point $z \in \mathbb{C}$. -/
theorem harmonicAt_sloshingMode (n : ℕ) (z : ℂ) :
    InnerProductSpace.HarmonicAt (sloshingMode n) z := by
  have heq : sloshingMode n = fun w : ℂ ↦ (Complex.cos ((n : ℝ) * Real.pi * w)).re :=
    funext (sloshingMode_eq_re_cos n)
  rw [heq]
  refine harmonicAt_re_of_analyticAt_complex ?_
  have hlin : AnalyticAt ℂ (fun w : ℂ ↦ (n : ℝ) * (Real.pi : ℂ) * w) z := by fun_prop
  exact Complex.differentiable_cos.analyticAt _ |>.comp hlin

/-- `sloshingMode n` is harmonic on a neighborhood of every set $\Omega \subseteq \mathbb{C}$. -/
theorem harmonicOnNhd_sloshingMode (n : ℕ) (Ω : Set ℂ) :
    InnerProductSpace.HarmonicOnNhd (sloshingMode n) Ω :=
  fun z _ ↦ harmonicAt_sloshingMode n z

/-- `sloshingMode n` satisfies $-\Delta u_n = 0$ everywhere on $\mathbb{C}$. -/
theorem neg_laplacian_sloshingMode (n : ℕ) (z : ℂ) :
    -Laplacian.laplacian (sloshingMode n) z = 0 := by
  simp [(harmonicAt_sloshingMode n z).2.self_of_nhds]

/-- Exact directional derivative of `sloshingMode n` in direction $\nu \in \mathbb{C}$. -/
theorem normalDeriv_sloshingMode (n : ℕ) (ν z : ℂ) :
    normalDeriv (sloshingMode n) ν z =
      (ν * (-((n : ℝ) * Real.pi) * Complex.sin ((n : ℝ) * Real.pi * z))).re := by
  have heq : sloshingMode n = fun w : ℂ ↦ (Complex.cos ((n : ℝ) * Real.pi * w)).re :=
    funext (sloshingMode_eq_re_cos n)
  rw [heq]
  have hd := hasDerivAt_cos_mul_pi n z
  rw [normalDeriv_re_eq hd.differentiableAt, hd.deriv]

/-- `sloshingMode n` satisfies the homogeneous Neumann condition $\partial_{\boldsymbol\nu} u_n = 0$
on the open left side $x = 0$. -/
theorem normalDeriv_sloshingMode_left (n : ℕ) {z : ℂ} (hz : z ∈ squareLeftSide) :
    normalDeriv (sloshingMode n) (-1) z = 0 := by
  rw [normalDeriv_sloshingMode, sin_mul_pi_mul, hz.1]
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh, -Complex.ofReal_cosh,
    Complex.mul_re, Complex.mul_im]

/-- `sloshingMode n` satisfies the homogeneous Neumann condition $\partial_{\boldsymbol\nu} u_n = 0$
on the open right side $x = 1$. -/
theorem normalDeriv_sloshingMode_right (n : ℕ) {z : ℂ} (hz : z ∈ squareRightSide) :
    normalDeriv (sloshingMode n) 1 z = 0 := by
  rw [normalDeriv_sloshingMode, sin_mul_pi_mul, hz.1, mul_one, Real.sin_nat_mul_pi]
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh, -Complex.ofReal_cosh,
    Complex.mul_re, Complex.mul_im]

/-- `sloshingMode n` satisfies the homogeneous Neumann condition $\partial_{\boldsymbol\nu} u_n = 0$
on the open bottom side $y = 0$. -/
theorem normalDeriv_sloshingMode_bottom (n : ℕ) {z : ℂ} (hz : z ∈ squareBottomSide) :
    normalDeriv (sloshingMode n) (-Complex.I) z = 0 := by
  rw [normalDeriv_sloshingMode, sin_mul_pi_mul, hz.2]
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh, -Complex.ofReal_cosh,
    Complex.mul_re, Complex.mul_im]

/-- `sloshingMode n` satisfies the Steklov boundary condition
$\partial_{\boldsymbol\nu} u_n = \lambda_n u_n$ on the open top side $y = 1$. -/
theorem normalDeriv_sloshingMode_top (n : ℕ) {z : ℂ} (hz : z ∈ squareTopSide) :
    normalDeriv (sloshingMode n) Complex.I z = sloshingEigenvalue n * sloshingMode n z := by
  rw [normalDeriv_sloshingMode, sin_mul_pi_mul, hz.2, mul_one, sloshingEigenvalue_def,
    sloshingMode_def, hz.2, mul_one, Real.tanh_eq_sinh_div_cosh]
  have hre : (Complex.I * (-((n : ℝ) * (Real.pi : ℂ)) *
      (((Real.sin ((n : ℝ) * Real.pi * z.re) * Real.cosh ((n : ℝ) * Real.pi) : ℝ) : ℂ) +
        ((Real.cos ((n : ℝ) * Real.pi * z.re) * Real.sinh ((n : ℝ) * Real.pi) : ℝ) : ℂ) *
          Complex.I))).re =
      (n : ℝ) * Real.pi * Real.cos ((n : ℝ) * Real.pi * z.re) * Real.sinh ((n : ℝ) * Real.pi) := by
    simp [-Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh, -Complex.ofReal_cosh,
      Complex.mul_re, Complex.mul_im]; ring
  rw [hre]
  have hcosh_ne : Real.cosh ((n : ℝ) * Real.pi) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hcosh_ne]

/-- Every sloshing mode `sloshingMode n` ($n \in \mathbb{N}$) is non-identically-zero on the
open unit square $(0, 1)^2$. -/
theorem exists_mem_unitSquare_sloshingMode_ne_zero (n : ℕ) :
    ∃ z ∈ unitSquare, sloshingMode n z ≠ 0 := by
  refine ⟨((1 / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) + Complex.I / 2, ?_, ?_⟩
  · simp only [mem_unitSquare, Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re,
      Complex.I_re, zero_div, add_zero, Complex.add_im, Complex.ofReal_im, Complex.div_ofNat_im,
      Complex.I_im, zero_add, Set.mem_Ioo]
    refine ⟨⟨by positivity, ?_⟩, by norm_num, by norm_num⟩
    rw [div_lt_one (by positivity)]; linarith
  · rw [sloshingMode_def]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.I_re, zero_div,
      add_zero]
    have hcos_pos : 0 < Real.cos ((n : ℝ) * Real.pi * (1 / (2 * ((n : ℝ) + 1)))) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have : 0 ≤ (n : ℝ) * Real.pi * (1 / (2 * ((n : ℝ) + 1))) := by positivity
        linarith [Real.pi_pos]
      · have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [show (n : ℝ) * Real.pi * (1 / (2 * ((n : ℝ) + 1))) =
            ((n : ℝ) / ((n : ℝ) + 1)) * (Real.pi / 2) by field_simp]
        have hfrac : (n : ℝ) / ((n : ℝ) + 1) < 1 := by
          rw [div_lt_one hpos1]; linarith
        nlinarith [Real.pi_pos]
    exact (mul_pos hcos_pos (Real.cosh_pos _)).ne'

/-- For every $n \in \mathbb{N}$, `(sloshingMode n, sloshingEigenvalue n)` is a continuous
square-cup sloshing eigenpair on $(0, 1)^2$. -/
theorem isSquareCupSloshingEigenpair_sloshingMode (n : ℕ) :
    IsSquareCupSloshingEigenpair (sloshingMode n) (sloshingEigenvalue n) :=
  ⟨harmonicOnNhd_sloshingMode n unitSquare,
   exists_mem_unitSquare_sloshingMode_ne_zero n,
   fun _ hz ↦ normalDeriv_sloshingMode_left n hz,
   fun _ hz ↦ normalDeriv_sloshingMode_right n hz,
   fun _ hz ↦ normalDeriv_sloshingMode_bottom n hz,
   fun _ hz ↦ normalDeriv_sloshingMode_top n hz⟩

end Papers.arxiv_2207_01852
