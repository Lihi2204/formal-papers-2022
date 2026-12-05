module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Linero Bas, Daniel Nieves Roldán,
   "On the relationship between Lozi maps and max-type difference equations", arXiv:2209.03582
   (v1), https://arxiv.org/abs/2209.03582, DOI: https://doi.org/10.1080/10236198.2022.2120393.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Homeomorph.Conjugacy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Lozi Maps and Max-Type Difference Equations

Shared definitions and elementary API lemmas for the formalization of
Antonio Linero Bas and Daniel Nieves Roldán, *On the relationship between Lozi maps and
max-type difference equations* (`arXiv:2209.03582v1`).

## Main declarations

- `loziSystem1`, `loziSystem2`, `loziSystem3`, `loziSystem3Printed`: the three two-dimensional
  formulations of the Lozi map from Section 2 (plus the printed Eq. (2.4) without `b`).
- `genLoziMap`: the two-dimensional map associated to the generalized Lozi equation
  $y_{n+1} = \alpha |y_n| + \beta y_n + \gamma y_{n-1} + \delta$.
- `maxTypeStep`, `maxTypeMap`: the companion map on $(0, \infty)^2$ associated to the max-type
  difference equation $z_{n+1} = (\max\{z_n^k, C\} / (z_n^l z_{n-1}^m)) \cdot D$.
- `loziDiagMap`, `loziHalfMap`, `loziNegHalfMap`: the diagonal Lozi family ($a = b$) and the
  boundary cases $a = 1/2$ and $a = -1/2$.
- `IsSecondOrderSol`: scalar solution predicate for second-order difference equations.
- `IsAsymptoticallyTwoPeriodic`: convergence of even and odd iterates to a 2-periodic orbit,
  with invariance under topological conjugacy and forward shifts.
- `upperHalfPlane`, `lowerHalfPlane`, `lowerTri`, `upperTri`, `gridSquare`, `gridRegion`,
  `gridShell`, `eigenRay1`, `eigenRay2`: geometric regions used in Section 4.

## Source correspondence

Definitions correspond to Sections 2–4 (Equations (2.1), (2.3), (2.4), (2.5), (2.12), (4.1), (4.2),
and (4.6)) of `Linero_Nieves_Lozi_max_eq.tex` (`arXiv:2209.03582v1`). See
`README.md#formalization-notes` for notes on intermediate results.
-/

namespace Papers.arxiv_2209_03582

open Filter Function Set Topology

public section

/-! ### Lozi and max-type dynamical systems -/

/-- First two-dimensional formulation of the Lozi map:
$F_1(x, y) = (1 - a|x| + y, b x)$. -/
def loziSystem1 (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - a * |p.1| + p.2, b * p.1)

/-- Second two-dimensional formulation of the Lozi map:
$F_2(x, y) = (1 - a|x| + b y, x)$. -/
def loziSystem2 (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 - a * |p.1| + b * p.2, p.1)

/-- Third two-dimensional formulation of the Lozi map:
$F_3(x, y) = (y, 1 - a|y| + b x)$. -/
def loziSystem3 (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, 1 - a * |p.2| + b * p.1)

/-- Printed variant of the third Lozi formulation omitting the parameter `b` before `x`:
$(x, y) \mapsto (y, 1 - a|y| + x)$. -/
def loziSystem3Printed (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, 1 - a * |p.2| + p.1)

/-- Companion map on $\mathbb{R}^2$ associated to the generalized Lozi equation
$y_{n+1} = \alpha |y_n| + \beta y_n + \gamma y_{n-1} + \delta$. -/
def genLoziMap (α β γ δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, α * |p.2| + β * p.2 + γ * p.1 + δ)

/-- Scalar step function for the max-type difference equation
$z_{n+1} = (\max\{z_n^k, C\} / (z_n^l z_{n-1}^m)) \cdot D$. -/
noncomputable def maxTypeStep (k l m C D : ℝ) (x y : ℝ) : ℝ :=
  max (y ^ k) C / (y ^ l * x ^ m) * D

/-- Positivity of `maxTypeStep` on positive arguments when `0 < C` and `0 < D`. -/
lemma maxTypeStep_pos {k l m C D x y : ℝ} (hC : 0 < C) (hD : 0 < D) (hx : 0 < x) (hy : 0 < y) :
    0 < maxTypeStep k l m C D x y := by
  unfold maxTypeStep
  have hmax : 0 < max (y ^ k) C := lt_of_lt_of_le hC (le_max_right _ _)
  have hden : 0 < y ^ l * x ^ m := mul_pos (Real.rpow_pos_of_pos hy l) (Real.rpow_pos_of_pos hx m)
  exact mul_pos (div_pos hmax hden) hD

/-- Companion map on $(0, \infty)^2$ associated to the max-type difference equation
$z_{n+1} = (\max\{z_n^k, C\} / (z_n^l z_{n-1}^m)) \cdot D$. -/
noncomputable def maxTypeMap (k l m C D : ℝ) (hC : 0 < C) (hD : 0 < D)
    (p : Ioi (0 : ℝ) × Ioi (0 : ℝ)) : Ioi (0 : ℝ) × Ioi (0 : ℝ) :=
  (p.2, ⟨maxTypeStep k l m C D p.1.1 p.2.1, maxTypeStep_pos hC hD p.1.2 p.2.2⟩)

/-- Companion map on $\mathbb{R}^2$ for the diagonal Lozi family ($a = b$):
$F_a(x, y) = (y, 1 - a|y| + a x)$. -/
def loziDiagMap (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, 1 - a * |p.2| + a * p.1)

/-- Companion map on $\mathbb{R}^2$ for the boundary Lozi equation $a = b = 1/2$:
$F(x, y) = (y, 1 - \frac{1}{2}|y| + \frac{1}{2} x)$. -/
noncomputable def loziHalfMap (p : ℝ × ℝ) : ℝ × ℝ :=
  loziDiagMap (1 / 2) p

/-- Companion map on $\mathbb{R}^2$ for the boundary Lozi equation $a = b = -1/2$:
$F_{-1/2}(x, y) = (y, 1 + \frac{1}{2}|y| - \frac{1}{2} x)$. -/
noncomputable def loziNegHalfMap (p : ℝ × ℝ) : ℝ × ℝ :=
  loziDiagMap (-(1 / 2)) p

/-! ### Evaluation and relation lemmas -/

lemma loziSystem1_def (a b : ℝ) :
    loziSystem1 a b = fun p ↦ (1 - a * |p.1| + p.2, b * p.1) := by rfl

@[simp] lemma loziSystem1_apply (a b x y : ℝ) :
    loziSystem1 a b (x, y) = (1 - a * |x| + y, b * x) := by rfl

lemma loziSystem2_def (a b : ℝ) :
    loziSystem2 a b = fun p ↦ (1 - a * |p.1| + b * p.2, p.1) := by rfl

@[simp] lemma loziSystem2_apply (a b x y : ℝ) :
    loziSystem2 a b (x, y) = (1 - a * |x| + b * y, x) := by rfl

lemma loziSystem3_def (a b : ℝ) :
    loziSystem3 a b = fun p ↦ (p.2, 1 - a * |p.2| + b * p.1) := by rfl

@[simp] lemma loziSystem3_apply (a b x y : ℝ) :
    loziSystem3 a b (x, y) = (y, 1 - a * |y| + b * x) := by rfl

lemma loziSystem3Printed_def (a : ℝ) :
    loziSystem3Printed a = fun p ↦ (p.2, 1 - a * |p.2| + p.1) := by rfl

@[simp] lemma loziSystem3Printed_apply (a x y : ℝ) :
    loziSystem3Printed a (x, y) = (y, 1 - a * |y| + x) := by rfl

lemma genLoziMap_def (α β γ δ : ℝ) :
    genLoziMap α β γ δ = fun p ↦ (p.2, α * |p.2| + β * p.2 + γ * p.1 + δ) := by rfl

@[simp] lemma genLoziMap_apply (α β γ δ x y : ℝ) :
    genLoziMap α β γ δ (x, y) = (y, α * |y| + β * y + γ * x + δ) := by rfl

lemma maxTypeStep_def (k l m C D x y : ℝ) :
    maxTypeStep k l m C D x y = max (y ^ k) C / (y ^ l * x ^ m) * D := by rfl

@[simp] lemma maxTypeMap_fst (k l m C D : ℝ) (hC : 0 < C) (hD : 0 < D)
    (p : Ioi (0 : ℝ) × Ioi (0 : ℝ)) :
    (maxTypeMap k l m C D hC hD p).1 = p.2 := by rfl

@[simp] lemma maxTypeMap_snd_val (k l m C D : ℝ) (hC : 0 < C) (hD : 0 < D)
    (p : Ioi (0 : ℝ) × Ioi (0 : ℝ)) :
    ((maxTypeMap k l m C D hC hD p).2 : ℝ) = maxTypeStep k l m C D p.1.1 p.2.1 := by rfl

lemma loziDiagMap_def (a : ℝ) :
    loziDiagMap a = fun p ↦ (p.2, 1 - a * |p.2| + a * p.1) := by rfl

@[simp] lemma loziDiagMap_apply (a x y : ℝ) :
    loziDiagMap a (x, y) = (y, 1 - a * |y| + a * x) := by rfl

lemma loziDiagMap_eq_loziSystem3 (a : ℝ) : loziDiagMap a = loziSystem3 a a := by rfl

lemma loziDiagMap_eq_genLoziMap (a : ℝ) : loziDiagMap a = genLoziMap (-a) 0 a 1 := by
  ext ⟨x, y⟩
  · simp [loziDiagMap, genLoziMap]
  · simp [loziDiagMap, genLoziMap]; ring

lemma loziHalfMap_def : loziHalfMap = loziDiagMap (1 / 2) := by rfl

@[simp] lemma loziHalfMap_apply (x y : ℝ) :
    loziHalfMap (x, y) = (y, 1 - 1 / 2 * |y| + 1 / 2 * x) := by rfl

lemma loziNegHalfMap_def : loziNegHalfMap = loziDiagMap (-(1 / 2)) := by rfl

@[simp] lemma loziNegHalfMap_apply (x y : ℝ) :
    loziNegHalfMap (x, y) = (y, 1 + 1 / 2 * |y| - 1 / 2 * x) := by
  simp [loziNegHalfMap, loziDiagMap]
  ring

/-! ### Second-order solutions and asymptotic 2-periodicity -/

/-- A sequence `u : ℕ → X` (indexing $u(0) = x_{-1}, u(1) = x_0, \dots$) solves the second-order
difference equation $x_{n+1} = \mathrm{step}(x_{n-1}, x_n)$. -/
def IsSecondOrderSol {X : Type*} (step : X → X → X) (u : ℕ → X) : Prop :=
  ∀ n : ℕ, u (n + 2) = step (u n) (u (n + 1))

lemma isSecondOrderSol_iff {X : Type*} {step : X → X → X} {u : ℕ → X} :
    IsSecondOrderSol step u ↔ ∀ n : ℕ, u (n + 2) = step (u n) (u (n + 1)) := by rfl

/-- Iterates of a second-order companion map track consecutive terms of a solution sequence. -/
theorem iterate_companion_eq_pair {X : Type*} {step : X → X → X} {u : ℕ → X}
    (hu : IsSecondOrderSol step u) (n : ℕ) :
    (fun p : X × X ↦ (p.2, step p.1 p.2))^[n] (u 0, u 1) = (u n, u (n + 1)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    exact Prod.ext rfl (hu k).symm

/-- First coordinates of iterates of a second-order companion map form a solution sequence. -/
theorem isSecondOrderSol_fst_iterate {X : Type*} (step : X → X → X) (x y : X) :
    IsSecondOrderSol step (fun n ↦ ((fun p : X × X ↦ (p.2, step p.1 p.2))^[n] (x, y)).1) := by
  intro n
  simp [iterate_succ_apply']

/-- A point `p` is asymptotically 2-periodic to `q` under `F` if `q` has period dividing 2
(`F^[2] q = q`) and the even and odd iterates of `p` converge to `q` and `F q`, respectively. -/
def IsAsymptoticallyTwoPeriodic {X : Type*} [TopologicalSpace X] (F : X → X) (p q : X) : Prop :=
  IsPeriodicPt F 2 q ∧
    Tendsto (fun n ↦ F^[2 * n] p) atTop (𝓝 q) ∧
    Tendsto (fun n ↦ F^[2 * n + 1] p) atTop (𝓝 (F q))

lemma isAsymptoticallyTwoPeriodic_iff {X : Type*} [TopologicalSpace X] {F : X → X} {p q : X} :
    IsAsymptoticallyTwoPeriodic F p q ↔
      IsPeriodicPt F 2 q ∧
        Tendsto (fun n ↦ F^[2 * n] p) atTop (𝓝 q) ∧
        Tendsto (fun n ↦ F^[2 * n + 1] p) atTop (𝓝 (F q)) := by rfl

/-- Asymptotic 2-periodicity is preserved by topological conjugacy. -/
theorem isAsymptoticallyTwoPeriodic_of_conjugacy {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hh : h.IsTopologicalConjugacy f g) {p q : X}
    (hpq : IsAsymptoticallyTwoPeriodic f p q) :
    IsAsymptoticallyTwoPeriodic g (h p) (h q) := by
  rcases hpq with ⟨hper, heven, hodd⟩
  refine ⟨hh.isPeriodicPt_iff.mp hper, ?_, ?_⟩
  · have hcomp : (fun n ↦ g^[2 * n] (h p)) = fun n ↦ h (f^[2 * n] p) := by
      ext n
      exact ((hh.iterate (2 * n)).eq p).symm
    rw [hcomp]
    exact (h.continuous.tendsto q).comp heven
  · have hcomp : (fun n ↦ g^[2 * n + 1] (h p)) = fun n ↦ h (f^[2 * n + 1] p) := by
      ext n
      exact ((hh.iterate (2 * n + 1)).eq p).symm
    rw [hcomp, ← hh.eq q]
    exact (h.continuous.tendsto (f q)).comp hodd

/-- Asymptotic 2-periodicity transfers backwards from a single forward step `F p`. -/
theorem isAsymptoticallyTwoPeriodic_of_step {X : Type*} [TopologicalSpace X] {F : X → X}
    {p q : X} (h : IsAsymptoticallyTwoPeriodic F (F p) q) :
    IsAsymptoticallyTwoPeriodic F p (F q) := by
  rcases h with ⟨hper, heven, hodd⟩
  have hq2 : F (F q) = q := by
    simpa [IsPeriodicPt, IsFixedPt, iterate_succ_apply'] using hper
  refine ⟨?_, ?_, ?_⟩
  · simp [IsPeriodicPt, IsFixedPt, iterate_succ_apply', hq2]
  · have hshift : Tendsto (fun n ↦ F^[2 * n + 1] (F p)) atTop (𝓝 (F q)) := hodd
    have hEq : (fun n ↦ F^[2 * (n + 1)] p) = fun n ↦ F^[2 * n + 1] (F p) := by
      ext n
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, iterate_succ_apply]
    exact (tendsto_add_atTop_iff_nat 1).mp (by simpa [hEq] using hshift)
  · rw [hq2]
    have hEq : (fun n ↦ F^[2 * n + 1] p) = fun n ↦ F^[2 * n] (F p) := by
      ext n
      rw [iterate_succ_apply]
    simpa [hEq] using heven

/-- If some forward iterate `F^[k] p` is asymptotically 2-periodic to `q`, then `p` is
asymptotically 2-periodic to either `q` or `F q`. -/
theorem isAsymptoticallyTwoPeriodic_of_iterate {X : Type*} [TopologicalSpace X] {F : X → X}
    {p q : X} {k : ℕ} (h : IsAsymptoticallyTwoPeriodic F (F^[k] p) q) :
    IsAsymptoticallyTwoPeriodic F p q ∨ IsAsymptoticallyTwoPeriodic F p (F q) := by
  induction k generalizing p with
  | zero => exact Or.inl h
  | succ k ih =>
    have h' : IsAsymptoticallyTwoPeriodic F (F^[k] (F p)) q := by
      simpa [iterate_succ_apply] using h
    rcases ih h' with h1 | h2
    · exact Or.inr (isAsymptoticallyTwoPeriodic_of_step h1)
    · have hq2 : F (F q) = q := by
        simpa [IsPeriodicPt, IsFixedPt, iterate_succ_apply'] using h.1
      left
      simpa [hq2] using isAsymptoticallyTwoPeriodic_of_step h2

/-! ### Geometric regions for Section 4 -/

/-- Closed upper half-plane $H_u = \{(x, y) \in \mathbb{R}^2 : y \ge 0\}$. -/
def upperHalfPlane : Set (ℝ × ℝ) := {p | 0 ≤ p.2}

/-- Closed lower half-plane $H_\ell = \{(x, y) \in \mathbb{R}^2 : y \le 0\}$. -/
def lowerHalfPlane : Set (ℝ × ℝ) := {p | p.2 ≤ 0}

/-- Lower invariant triangle $\Delta_\ell = \{(x, y) : 0 \le x, y \le 2,\; x + y \le 2\}$. -/
def lowerTri : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 ∧ p.1 + p.2 ≤ 2}

/-- Upper invariant triangle $\Delta_u = \{(x, y) : 0 \le x, y \le 2,\; x + y \ge 2\}$. -/
def upperTri : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 ∧ 2 ≤ p.1 + p.2}

/-- Grid square $C_{m, n} = [2m, 2m + 2] \times [2n, 2n + 2]$ for $m, n \in \mathbb{Z}$. -/
def gridSquare (m n : ℤ) : Set (ℝ × ℝ) :=
  Icc (2 * (m : ℝ)) (2 * (m : ℝ) + 2) ×ˢ Icc (2 * (n : ℝ)) (2 * (n : ℝ) + 2)

/-- Square region $R_t = \bigcup_{-t \le i, j \le t} C_{i, j} = [-2t, 2t + 2]^2$. -/
def gridRegion (t : ℕ) : Set (ℝ × ℝ) :=
  ⋃ i ∈ Icc (-(t : ℤ)) (t : ℤ), ⋃ j ∈ Icc (-(t : ℤ)) (t : ℤ), gridSquare i j

/-- Boundary shell of level $m$:
$\bigcup_{-m \le j \le m} (C_{j, m} \cup C_{m, j} \cup C_{j, -m} \cup C_{-m, j})$. -/
def gridShell (m : ℕ) : Set (ℝ × ℝ) :=
  ⋃ j ∈ Icc (-(m : ℤ)) (m : ℤ),
    gridSquare j (m : ℤ) ∪ gridSquare (m : ℤ) j ∪
      gridSquare j (-(m : ℤ)) ∪ gridSquare (-(m : ℤ)) j

/-- First non-entering eigenray at $(2, 0)$: $E_1 = \{(2 + 2t, t) : t > 0\}$. -/
def eigenRay1 : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.1 = 2 + 2 * p.2}

/-- Second non-entering eigenray at $(0, 2)$: $E_2 = \{(t, 2 + t/2) : t > 0\}$. -/
def eigenRay2 : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 = 2 + p.1 / 2}

@[simp] lemma mem_upperHalfPlane_iff {p : ℝ × ℝ} : p ∈ upperHalfPlane ↔ 0 ≤ p.2 := by rfl

@[simp] lemma mem_lowerHalfPlane_iff {p : ℝ × ℝ} : p ∈ lowerHalfPlane ↔ p.2 ≤ 0 := by rfl

@[simp] lemma mem_lowerTri_iff {p : ℝ × ℝ} :
    p ∈ lowerTri ↔ 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 ∧ p.1 + p.2 ≤ 2 := by rfl

@[simp] lemma mem_upperTri_iff {p : ℝ × ℝ} :
    p ∈ upperTri ↔ 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 ∧ 2 ≤ p.1 + p.2 := by rfl

@[simp] lemma mem_gridSquare_iff {m n : ℤ} {p : ℝ × ℝ} :
    p ∈ gridSquare m n ↔
      2 * (m : ℝ) ≤ p.1 ∧ p.1 ≤ 2 * (m : ℝ) + 2 ∧
      2 * (n : ℝ) ≤ p.2 ∧ p.2 ≤ 2 * (n : ℝ) + 2 := by
  simp only [gridSquare, mem_prod, mem_Icc, and_assoc]

@[simp] lemma mem_eigenRay1_iff {p : ℝ × ℝ} :
    p ∈ eigenRay1 ↔ 0 < p.2 ∧ p.1 = 2 + 2 * p.2 := by rfl

@[simp] lemma mem_eigenRay2_iff {p : ℝ × ℝ} :
    p ∈ eigenRay2 ↔ 0 < p.1 ∧ p.2 = 2 + p.1 / 2 := by rfl

/-- The union of $\Delta_\ell$ and $\Delta_u$ equals the fundamental square $C_{0,0}$. -/
lemma lowerTri_union_upperTri : lowerTri ∪ upperTri = gridSquare 0 0 := by
  ext ⟨x, y⟩
  simp only [mem_union, mem_lowerTri_iff, mem_upperTri_iff, mem_gridSquare_iff, Int.cast_zero,
    mul_zero, zero_add]
  constructor
  · rintro (⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4, _⟩) <;> exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rcases le_total (x + y) 2 with h | h
    · exact Or.inl ⟨h1, h2, h3, h4, h⟩
    · exact Or.inr ⟨h1, h2, h3, h4, h⟩

/-- Characterization of `gridRegion t` as the closed square $[-2t, 2t + 2]^2$. -/
lemma mem_gridRegion_iff {t : ℕ} {p : ℝ × ℝ} :
    p ∈ gridRegion t ↔
      -(2 * (t : ℝ)) ≤ p.1 ∧ p.1 ≤ 2 * (t : ℝ) + 2 ∧
      -(2 * (t : ℝ)) ≤ p.2 ∧ p.2 ≤ 2 * (t : ℝ) + 2 := by
  constructor
  · intro hp
    simp only [gridRegion, mem_iUnion, mem_Icc, mem_gridSquare_iff] at hp
    rcases hp with ⟨i, ⟨hi1, hi2⟩, j, ⟨hj1, hj2⟩, hx1, hx2, hy1, hy2⟩
    have hi1' : -(t : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    have hi2' : (i : ℝ) ≤ (t : ℝ) := by exact_mod_cast hi2
    have hj1' : -(t : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hj2' : (j : ℝ) ≤ (t : ℝ) := by exact_mod_cast hj2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    have hex : ∀ z : ℝ, -(2 * (t : ℝ)) ≤ z → z ≤ 2 * (t : ℝ) + 2 →
        ∃ k : ℤ, (-(t : ℤ) ≤ k ∧ k ≤ (t : ℤ)) ∧ 2 * (k : ℝ) ≤ z ∧ z ≤ 2 * (k : ℝ) + 2 := by
      intro z hz1 hz2
      by_cases htop : z = 2 * (t : ℝ) + 2
      · refine ⟨(t : ℤ), ⟨by omega, le_rfl⟩, ?_, ?_⟩ <;> simp [htop]
      · refine ⟨⌊z / 2⌋, ⟨?_, ?_⟩, ?_, ?_⟩
        · have hle : ((-(t : ℤ) : ℤ) : ℝ) ≤ z / 2 := by push_cast; linarith
          exact Int.le_floor.mpr hle
        · have : ⌊z / 2⌋ < (t : ℤ) + 1 := by
            rw [Int.floor_lt]
            push_cast
            have hlt : z < 2 * (t : ℝ) + 2 := lt_of_le_of_ne hz2 htop
            linarith
          omega
        · have := Int.floor_le (z / 2)
          linarith
        · have := Int.lt_floor_add_one (z / 2)
          linarith
    rcases hex p.1 hx1 hx2 with ⟨i, hi, hix1, hix2⟩
    rcases hex p.2 hy1 hy2 with ⟨j, hj, hjy1, hjy2⟩
    simp only [gridRegion, mem_iUnion, mem_Icc, mem_gridSquare_iff]
    exact ⟨i, hi, j, hj, hix1, hix2, hjy1, hjy2⟩

/-- `gridRegion 0` equals the fundamental square `gridSquare 0 0`. -/
lemma gridRegion_zero : gridRegion 0 = gridSquare 0 0 := by
  ext ⟨x, y⟩
  simp [mem_gridRegion_iff, mem_gridSquare_iff]

/-- Every `gridSquare i j` with `-t ≤ i, j ≤ t` lies in `gridRegion t`. -/
lemma gridSquare_subset_gridRegion {t : ℕ} {i j : ℤ}
    (hi : -(t : ℤ) ≤ i ∧ i ≤ (t : ℤ)) (hj : -(t : ℤ) ≤ j ∧ j ≤ (t : ℤ)) :
    gridSquare i j ⊆ gridRegion t := by
  intro p hp
  simp only [gridRegion, mem_iUnion, mem_Icc]
  exact ⟨i, hi, j, hj, hp⟩

/-- Monotonicity of `gridRegion` in `t`. -/
lemma gridRegion_mono {s t : ℕ} (hst : s ≤ t) : gridRegion s ⊆ gridRegion t := by
  intro p hp
  rw [mem_gridRegion_iff] at hp ⊢
  have hst' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Membership in `gridShell m`. -/
lemma mem_gridShell_iff {m : ℕ} {p : ℝ × ℝ} :
    p ∈ gridShell m ↔
      ∃ j : ℤ, -(m : ℤ) ≤ j ∧ j ≤ (m : ℤ) ∧
        (p ∈ gridSquare j (m : ℤ) ∨ p ∈ gridSquare (m : ℤ) j ∨
          p ∈ gridSquare j (-(m : ℤ)) ∨ p ∈ gridSquare (-(m : ℤ)) j) := by
  simp only [gridShell, mem_iUnion, mem_Icc, mem_union, exists_prop, and_assoc, or_assoc]

/-- Every square $C_{m, n}$ lies in the upper half-plane when $n \ge 0$. -/
lemma gridSquare_subset_upperHalfPlane {m n : ℤ} (hn : 0 ≤ n) :
    gridSquare m n ⊆ upperHalfPlane := by
  intro p hp
  rw [mem_gridSquare_iff] at hp
  have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [mem_upperHalfPlane_iff]
  linarith

/-- Every square $C_{m, n}$ lies in the lower half-plane when $n \le -1$. -/
lemma gridSquare_subset_lowerHalfPlane {m n : ℤ} (hn : n ≤ -1) :
    gridSquare m n ⊆ lowerHalfPlane := by
  intro p hp
  rw [mem_gridSquare_iff] at hp
  have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast hn
  rw [mem_lowerHalfPlane_iff]
  linarith

end

end Papers.arxiv_2209_03582
