module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Silva Botelho, "An approximate
   proximal numerical procedure concerning the generalized method of lines", arXiv:2205.15910
   (v1), https://arxiv.org/abs/2205.15910. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Bornology.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Proximal Numerical Procedure for the Generalized Method of Lines

Formalization of Sections 1–3 of Fabio Silva Botelho, "An approximate proximal numerical procedure
concerning the generalized method of lines", `arXiv:2205.15910v1`:

1. **Planar domain and Ginzburg–Landau operator** (`closedDomain`, `openDomain`,
   `openDomain_isOpen`, `openDomain_isBounded`, `ginzburgLandauOp`, `IsWeakGinzburgLandau`):
   planar strip-bounded domains bounded by continuous graphs `y₁, y₂ : ℝ → ℝ` over `[a, b]`, the
   weak/distributional Ginzburg–Landau equation in `W₀^{1,2}(Ω)` with `f ∈ L²(Ω)`, and the
   classical pointwise scalar Ginzburg–Landau differential operator.
2. **Vertical-line discretization and proximal system** (`gridStep`, `gridPoint`, `lineNonlinearOp`,
   `augmentedForcing`, `proximalSystem_iff_recurrence`): uniform `x`-grid partition, line-wise
   partial finite-difference operator `T(uₙ)`, augmented proximal forcing `f̃ₙ`, and algebraic
   equivalence between the proximal partial finite-difference PDE system and the three-term
   line recurrence.
3. **Forward-sweep recurrences, sharp coefficient bounds, and exact elimination** (`coeffA`,
   `coeffB`, `coeffC`, `errorTerm`, `coeffA_pos`, `coeffA_lt_inv`, `coeffA_lt_one`,
   `coeffDenom_gt_one`, `coeffB_pos`, `coeffB_lt_bound`, `coeffB_mul_stepSq_div_eps_lt`,
   `coeffB_mul_stepSq_lt`, `exact_elimination_identity`, `errorTerm_closedForm`,
   `errorTerm_abs_le`): forward Thomas-like sweep coefficients `aₙ, bₙ, cₙ`, inductive residual
   `Eₙ`, exact elimination identity `uₙ = aₙ uₙ₊₁ + bₙ T(uₙ₊₁) + cₙ + Eₙ`, closed-form product-sum
   representation of `Eₙ`, and the quantitative `O(1 / K)` error estimate.
4. **Approximate backward line-by-line ODE sweep and Dirichlet BVP uniqueness**
   (`IsApproxBackwardSweep`, `lineBVP_unique_of_dirichlet`, `exact_vs_approx_residual`):
   decoupled second-order linear ODE boundary-value problems solved backward from `N - 1` down to
   `1`, classical uniqueness on `[yₐ, yᵦ]` via the interior-extremum second-derivative test, and
   exact residual decomposition between exact and approximate line sweeps, together with cubic
   equilibrium benchmark properties for Section 3.

## Main declarations

* `Papers.arxiv_2205_15910.closedDomain`, `Papers.arxiv_2205_15910.openDomain`
* `Papers.arxiv_2205_15910.openDomain_isOpen`, `Papers.arxiv_2205_15910.openDomain_isBounded`
* `Papers.arxiv_2205_15910.ginzburgLandauOp`, `Papers.arxiv_2205_15910.IsWeakGinzburgLandau`
* `Papers.arxiv_2205_15910.gridStep`, `Papers.arxiv_2205_15910.gridPoint`
* `Papers.arxiv_2205_15910.lineNonlinearOp`, `Papers.arxiv_2205_15910.augmentedForcing`
* `Papers.arxiv_2205_15910.proximalSystem_iff_recurrence`
* `Papers.arxiv_2205_15910.coeffA`, `Papers.arxiv_2205_15910.coeffB`,
  `Papers.arxiv_2205_15910.coeffC`, `Papers.arxiv_2205_15910.errorTerm`
* `Papers.arxiv_2205_15910.coeffA_lt_inv`, `Papers.arxiv_2205_15910.coeffB_lt_bound`,
  `Papers.arxiv_2205_15910.coeffB_mul_stepSq_div_eps_lt`,
  `Papers.arxiv_2205_15910.coeffB_mul_stepSq_lt`
* `Papers.arxiv_2205_15910.exact_elimination_identity`
* `Papers.arxiv_2205_15910.errorTerm_closedForm`, `Papers.arxiv_2205_15910.errorTerm_abs_le`
* `Papers.arxiv_2205_15910.IsApproxBackwardSweep`,
  `Papers.arxiv_2205_15910.lineBVP_unique_of_dirichlet`,
  `Papers.arxiv_2205_15910.exact_vs_approx_residual`

## Source correspondence

* Section 1 (`Numerical-LG-May-2022.tex`, lines 39–54): `closedDomain`, `openDomain`,
  `openDomain_isOpen`, `openDomain_isBounded`, `IsWeakGinzburgLandau`, `ginzburgLandauOp`.
* Section 2 (`Numerical-LG-May-2022.tex`, lines 55–126): `gridStep`, `gridPoint`,
  `lineNonlinearOp`, `augmentedForcing`, `proximalSystem_iff_recurrence`, `coeffA`, `coeffB`,
  `coeffC`, `errorTerm`, `exact_elimination_identity`, `errorTerm_closedForm`, `errorTerm_abs_le`,
  `IsApproxBackwardSweep`, `lineBVP_unique_of_dirichlet`, `exact_vs_approx_residual`.
* Section 3 (`Numerical-LG-May-2022.tex`, lines 127–148): `singularLimitCubic`,
  `singularLimitCubic_strictMonoOn`, `exists_singularLimitRoot_Ioo`.

## Formalization Notes

* In Section 1 (line 41), the display writes non-strict inequalities
  `Ω = {(x, y) ∈ ℝ² : y₁(x) ≤ y ≤ y₂(x), a ≤ x ≤ b}` immediately after stating that `Ω ⊂ ℝ²` is
  open; we provide both the literal closed region `closedDomain` and its interior strip
  `openDomain` with strict inequalities, proving openness of `openDomain` and boundedness of both.
* In Section 2 (line 98), the inductive display contains a typographical subscript `T(uₙ)` on the
  right-hand side (`uₙ = aₙ uₙ₊₁ + bₙ T(uₙ) + cₙ + Eₙ`) whereas adding and subtracting
  `bₙ T(uₙ₊₁)` via `Eₙ = aₙ Eₙ₋₁ + bₙ (T(uₙ) - T(uₙ₊₁))` (line 104, and subsequently used in lines
  109 and 118) yields the exact identity `uₙ = aₙ uₙ₊₁ + bₙ T(uₙ₊₁) + cₙ + Eₙ`.
* In Section 2 (line 114), the right boundary condition for `u_{N-1}` contains a typographical
  subscript `u_{N-2}(y₂(x_{N-1})) = 0` in place of `u_{N-1}(y₂(x_{N-1})) = 0` (compare line 121).
-/

public section

namespace Papers.arxiv_2205_15910

open Set Filter Topology MeasureTheory
open scoped Distributions InnerProductSpace

/-! ### 1. Planar Domain and Scalar Ginzburg–Landau Differential Operator -/

/-- Closed planar region `{ (x, y) ∈ ℝ² | a ≤ x ≤ b ∧ y₁(x) ≤ y ≤ y₂(x) }` bounded between the
graphs of `y₁` and `y₂` over `[a, b]`. -/
@[expose] def closedDomain (y1 y2 : ℝ → ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ y1 p.1 ≤ p.2 ∧ p.2 ≤ y2 p.1}

theorem closedDomain_def (y1 y2 : ℝ → ℝ) (a b : ℝ) :
    closedDomain y1 y2 a b = {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ y1 p.1 ≤ p.2 ∧ p.2 ≤ y2 p.1} :=
  rfl

@[simp]
theorem mem_closedDomain_iff (y1 y2 : ℝ → ℝ) (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ closedDomain y1 y2 a b ↔ a ≤ p.1 ∧ p.1 ≤ b ∧ y1 p.1 ≤ p.2 ∧ p.2 ≤ y2 p.1 :=
  Iff.rfl

/-- Open planar region `{ (x, y) ∈ ℝ² | a < x < b ∧ y₁(x) < y < y₂(x) }` bounded strictly between
the graphs of `y₁` and `y₂` over `(a, b)`. -/
@[expose] def openDomain (y1 y2 : ℝ → ℝ) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | a < p.1 ∧ p.1 < b ∧ y1 p.1 < p.2 ∧ p.2 < y2 p.1}

theorem openDomain_def (y1 y2 : ℝ → ℝ) (a b : ℝ) :
    openDomain y1 y2 a b = {p : ℝ × ℝ | a < p.1 ∧ p.1 < b ∧ y1 p.1 < p.2 ∧ p.2 < y2 p.1} :=
  rfl

@[simp]
theorem mem_openDomain_iff (y1 y2 : ℝ → ℝ) (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ openDomain y1 y2 a b ↔ a < p.1 ∧ p.1 < b ∧ y1 p.1 < p.2 ∧ p.2 < y2 p.1 :=
  Iff.rfl

/-- Every point of `openDomain` lies in `closedDomain`. -/
theorem openDomain_subset_closedDomain (y1 y2 : ℝ → ℝ) (a b : ℝ) :
    openDomain y1 y2 a b ⊆ closedDomain y1 y2 a b := fun _ hp ↦
  ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩

/-- For continuous boundary graphs `y₁, y₂ : ℝ → ℝ`, `openDomain y1 y2 a b` is open in `ℝ × ℝ`. -/
theorem openDomain_isOpen {y1 y2 : ℝ → ℝ} (hy1 : Continuous y1) (hy2 : Continuous y2)
    (a b : ℝ) : IsOpen (openDomain y1 y2 a b) := by
  have h1 : IsOpen {p : ℝ × ℝ | a < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | p.1 < b} := isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen {p : ℝ × ℝ | y1 p.1 < p.2} := isOpen_lt (hy1.comp continuous_fst) continuous_snd
  have h4 : IsOpen {p : ℝ × ℝ | p.2 < y2 p.1} := isOpen_lt continuous_snd (hy2.comp continuous_fst)
  exact h1.inter (h2.inter (h3.inter h4))

/-- For boundary graphs `y₁, y₂` continuous on `[a, b]`, `closedDomain y1 y2 a b` is bounded in
`ℝ × ℝ`. -/
theorem closedDomain_isBounded {y1 y2 : ℝ → ℝ} {a b : ℝ}
    (hy1 : ContinuousOn y1 (Icc a b)) (hy2 : ContinuousOn y2 (Icc a b)) :
    Bornology.IsBounded (closedDomain y1 y2 a b) := by
  obtain ⟨C1, hC1⟩ :=
    isBounded_iff_forall_norm_le.mp (isCompact_Icc.image_of_continuousOn hy1).isBounded
  obtain ⟨C2, hC2⟩ :=
    isBounded_iff_forall_norm_le.mp (isCompact_Icc.image_of_continuousOn hy2).isBounded
  rw [isBounded_iff_forall_norm_le]
  refine ⟨max (max |a| |b|) (max C1 C2), ?_⟩
  rintro ⟨x, y⟩ ⟨hxa, hxb, hy1x, hy2x⟩
  have hx_mem : x ∈ Icc a b := ⟨hxa, hxb⟩
  have hx_abs : |x| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
     by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  have hy1_norm : |y1 x| ≤ C1 := by
    simpa [Real.norm_eq_abs] using hC1 (y1 x) ⟨x, hx_mem, rfl⟩
  have hy2_norm : |y2 x| ≤ C2 := by
    simpa [Real.norm_eq_abs] using hC2 (y2 x) ⟨x, hx_mem, rfl⟩
  have hy_abs : |y| ≤ max C1 C2 := abs_le.mpr
    ⟨by linarith [neg_abs_le (y1 x), le_max_left C1 C2],
     by linarith [le_abs_self (y2 x), le_max_right C1 C2]⟩
  rw [Prod.norm_def]
  exact max_le (hx_abs.trans (le_max_left _ _)) (hy_abs.trans (le_max_right _ _))

/-- For boundary graphs `y₁, y₂` continuous on `[a, b]`, `openDomain y1 y2 a b` is bounded in
`ℝ × ℝ`. -/
theorem openDomain_isBounded {y1 y2 : ℝ → ℝ} {a b : ℝ}
    (hy1 : ContinuousOn y1 (Icc a b)) (hy2 : ContinuousOn y2 (Icc a b)) :
    Bornology.IsBounded (openDomain y1 y2 a b) :=
  (closedDomain_isBounded hy1 hy2).subset (openDomain_subset_closedDomain y1 y2 a b)

/-- Pointwise classical scalar Ginzburg–Landau operator
`-ε (∂²u/∂x² + ∂²u/∂y²) + α u(p)³ - β u(p)` on `ℝ × ℝ`. -/
@[expose] noncomputable def ginzburgLandauOp (ε α β : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -ε * (iteratedDeriv 2 (fun x ↦ u (x, p.2)) p.1 +
        iteratedDeriv 2 (fun y ↦ u (p.1, y)) p.2) +
    α * (u p) ^ 3 - β * u p

theorem ginzburgLandauOp_def (ε α β : ℝ) (u : ℝ × ℝ → ℝ) :
    ginzburgLandauOp ε α β u = fun p ↦
      -ε * (iteratedDeriv 2 (fun x ↦ u (x, p.2)) p.1 +
            iteratedDeriv 2 (fun y ↦ u (p.1, y)) p.2) +
        α * (u p) ^ 3 - β * u p :=
  rfl

@[simp]
theorem ginzburgLandauOp_apply (ε α β : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    ginzburgLandauOp ε α β u p =
      -ε * (iteratedDeriv 2 (fun x ↦ u (x, p.2)) p.1 +
            iteratedDeriv 2 (fun y ↦ u (p.1, y)) p.2) +
        α * (u p) ^ 3 - β * u p :=
  rfl

/-- Weak / distributional Ginzburg–Landau equation `-ε Δu + α u³ - β u = f` on an open planar
domain `Ω ⊆ ℝ²` for `u ∈ W₀^{1,2}(Ω)` and `f ∈ L²(Ω)` tested against `φ ∈ C_c^∞(Ω)`
(Section 1, lines 46–53). -/
@[expose] def IsWeakGinzburgLandau (ε α β : ℝ)
    (Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (u : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 2))) Omega 2) : Prop :=
  ∀ φ : 𝓓(Omega, ℝ),
    ∫ x in Omega,
      (ε * fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2) x) +
        (α * (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x) ^ 3 -
          β * TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x) * φ x) =
      ∫ x in Omega, f x * φ x

/-! ### 2. Grid Partition and Proximal Partial Finite-Difference System -/

/-- Uniform horizontal mesh spacing `d = (b - a) / N` on `[a, b]`. -/
@[expose] noncomputable def gridStep (a b : ℝ) (N : ℕ) : ℝ :=
  (b - a) / (N : ℝ)

theorem gridStep_def (a b : ℝ) (N : ℕ) : gridStep a b N = (b - a) / (N : ℝ) := rfl

@[simp]
theorem gridStep_pos {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 0 < N) :
    0 < gridStep a b N := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact div_pos (sub_pos.mpr hab) hNr

/-- Horizontal partition node `xₙ = a + n d`. -/
@[expose] noncomputable def gridPoint (a b : ℝ) (N n : ℕ) : ℝ :=
  a + (n : ℝ) * gridStep a b N

theorem gridPoint_def (a b : ℝ) (N n : ℕ) :
    gridPoint a b N n = a + (n : ℝ) * gridStep a b N :=
  rfl

@[simp]
theorem gridPoint_zero (a b : ℝ) (N : ℕ) : gridPoint a b N 0 = a := by
  simp [gridPoint_def]

/-- Right endpoint identity `x_N = b` when `N ≠ 0`. -/
theorem gridPoint_self (a b : ℝ) {N : ℕ} (hN : N ≠ 0) : gridPoint a b N N = b := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [gridPoint_def, gridStep_def, mul_div_cancel₀ _ hNr]
  ring

/-- Line-wise differential-algebraic operator
`T(v)(y) = (-α v(y)³ + β v(y)) (d² / ε) + v''(y) d²`. -/
@[expose] noncomputable def lineNonlinearOp (ε α β d : ℝ) (v : ℝ → ℝ) (y : ℝ) : ℝ :=
  (-α * (v y) ^ 3 + β * v y) * (d ^ 2 / ε) + iteratedDeriv 2 v y * d ^ 2

theorem lineNonlinearOp_def (ε α β d : ℝ) (v : ℝ → ℝ) :
    lineNonlinearOp ε α β d v = fun y ↦
      (-α * (v y) ^ 3 + β * v y) * (d ^ 2 / ε) + iteratedDeriv 2 v y * d ^ 2 :=
  rfl

@[simp]
theorem lineNonlinearOp_apply (ε α β d : ℝ) (v : ℝ → ℝ) (y : ℝ) :
    lineNonlinearOp ε α β d v y =
      (-α * (v y) ^ 3 + β * v y) * (d ^ 2 / ε) + iteratedDeriv 2 v y * d ^ 2 :=
  rfl

theorem lineNonlinearOp_zero (ε α β d : ℝ) (y : ℝ) :
    lineNonlinearOp ε α β d (fun _ ↦ 0) y = 0 := by
  simp [lineNonlinearOp_apply]

/-- Proximal-augmented forcing term `f̃ₙ(y) = K (u₀)ₙ(y) + fₙ(y)`. -/
@[expose] def augmentedForcing (K : ℝ) (u0 f : ℕ → ℝ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  K * u0 n y + f n y

theorem augmentedForcing_def (K : ℝ) (u0 f : ℕ → ℝ → ℝ) :
    augmentedForcing K u0 f = fun n y ↦ K * u0 n y + f n y :=
  rfl

@[simp]
theorem augmentedForcing_apply (K : ℝ) (u0 f : ℕ → ℝ → ℝ) (n : ℕ) (y : ℝ) :
    augmentedForcing K u0 f n y = K * u0 n y + f n y :=
  rfl

/-- Algebraic equivalence between the proximal partial finite-difference PDE on line `n` and the
normalized three-term recurrence when `ε ≠ 0` and `d ≠ 0`. -/
theorem proximalSystem_iff_recurrence {ε α β K d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0)
    (u u0 f : ℕ → ℝ → ℝ) (n : ℕ) (y : ℝ) :
    (-ε * ((u (n + 1) y - 2 * u n y + u (n - 1) y) / d ^ 2 + iteratedDeriv 2 (u n) y) +
        α * (u n y) ^ 3 - β * u n y + K * u n y - K * u0 n y = f n y) ↔
      (u (n + 1) y - (2 + K * d ^ 2 / ε) * u n y + u (n - 1) y +
        lineNonlinearOp ε α β d (u n) y + augmentedForcing K u0 f n y * (d ^ 2 / ε) = 0) := by
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  rw [lineNonlinearOp_apply, augmentedForcing_apply]
  constructor <;> intro h
  · have hsub :
        -ε * ((u (n + 1) y - 2 * u n y + u (n - 1) y) / d ^ 2 + iteratedDeriv 2 (u n) y) +
          α * (u n y) ^ 3 - β * u n y + K * u n y - K * u0 n y - f n y = 0 :=
      sub_eq_zero.mpr h
    have hmul :
        -(d ^ 2 / ε) *
          (-ε * ((u (n + 1) y - 2 * u n y + u (n - 1) y) / d ^ 2 + iteratedDeriv 2 (u n) y) +
            α * (u n y) ^ 3 - β * u n y + K * u n y - K * u0 n y - f n y) = 0 := by
      rw [hsub, mul_zero]
    calc
      u (n + 1) y - (2 + K * d ^ 2 / ε) * u n y + u (n - 1) y +
          ((-α * u n y ^ 3 + β * u n y) * (d ^ 2 / ε) + iteratedDeriv 2 (u n) y * d ^ 2) +
          (K * u0 n y + f n y) * (d ^ 2 / ε)
        = -(d ^ 2 / ε) *
            (-ε * ((u (n + 1) y - 2 * u n y + u (n - 1) y) / d ^ 2 + iteratedDeriv 2 (u n) y) +
              α * (u n y) ^ 3 - β * u n y + K * u n y - K * u0 n y - f n y) := by
          field_simp [hε, hd2]
          ring
      _ = 0 := hmul
  · apply sub_eq_zero.mp
    have hmul :
        -(ε / d ^ 2) *
          (u (n + 1) y - (2 + K * d ^ 2 / ε) * u n y + u (n - 1) y +
            ((-α * u n y ^ 3 + β * u n y) * (d ^ 2 / ε) + iteratedDeriv 2 (u n) y * d ^ 2) +
            (K * u0 n y + f n y) * (d ^ 2 / ε)) = 0 := by
      rw [h, mul_zero]
    calc
      -ε * ((u (n + 1) y - 2 * u n y + u (n - 1) y) / d ^ 2 + iteratedDeriv 2 (u n) y) +
          α * u n y ^ 3 - β * u n y + K * u n y - K * u0 n y - f n y
        = -(ε / d ^ 2) *
            (u (n + 1) y - (2 + K * d ^ 2 / ε) * u n y + u (n - 1) y +
              ((-α * u n y ^ 3 + β * u n y) * (d ^ 2 / ε) + iteratedDeriv 2 (u n) y * d ^ 2) +
              (K * u0 n y + f n y) * (d ^ 2 / ε)) := by
          field_simp [hε, hd2]
          ring
      _ = 0 := hmul

/-! ### 3. Forward-Sweep Recurrences and Sharp Coefficient Bounds -/

/-- Forward-sweep scalar sequence `aₙ` with `a₀ = 0` and
`aₙ = 1 / (2 + K d² / ε - aₙ₋₁)` for `n ≥ 1`. -/
@[expose] noncomputable def coeffA (K d ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 / (2 + K * d ^ 2 / ε - coeffA K d ε n)

@[simp]
theorem coeffA_zero (K d ε : ℝ) : coeffA K d ε 0 = 0 := rfl

@[simp]
theorem coeffA_succ (K d ε : ℝ) (n : ℕ) :
    coeffA K d ε (n + 1) = 1 / (2 + K * d ^ 2 / ε - coeffA K d ε n) :=
  rfl

theorem coeffA_one (K d ε : ℝ) : coeffA K d ε 1 = 1 / (2 + K * d ^ 2 / ε) := by
  simp

/-- Forward-sweep scalar sequence `bₙ` with `b₀ = 0` and `bₙ = aₙ (bₙ₋₁ + 1)` for `n ≥ 1`. -/
@[expose] noncomputable def coeffB (K d ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => coeffA K d ε (n + 1) * (coeffB K d ε n + 1)

@[simp]
theorem coeffB_zero (K d ε : ℝ) : coeffB K d ε 0 = 0 := rfl

@[simp]
theorem coeffB_succ (K d ε : ℝ) (n : ℕ) :
    coeffB K d ε (n + 1) = coeffA K d ε (n + 1) * (coeffB K d ε n + 1) :=
  rfl

theorem coeffB_one (K d ε : ℝ) : coeffB K d ε 1 = coeffA K d ε 1 := by
  simp

/-- Forward-sweep forcing sequence `cₙ(y)` with `c₀(y) = 0` and
`cₙ(y) = aₙ (cₙ₋₁(y) + f̃ₙ(y) d² / ε)` for `n ≥ 1`. -/
@[expose] noncomputable def coeffC (K d ε : ℝ) (u0 f : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 => fun y ↦
      coeffA K d ε (n + 1) *
        (coeffC K d ε u0 f n y + augmentedForcing K u0 f (n + 1) y * (d ^ 2 / ε))

@[simp]
theorem coeffC_zero (K d ε : ℝ) (u0 f : ℕ → ℝ → ℝ) (y : ℝ) :
    coeffC K d ε u0 f 0 y = 0 :=
  rfl

@[simp]
theorem coeffC_succ (K d ε : ℝ) (u0 f : ℕ → ℝ → ℝ) (n : ℕ) (y : ℝ) :
    coeffC K d ε u0 f (n + 1) y =
      coeffA K d ε (n + 1) *
        (coeffC K d ε u0 f n y + augmentedForcing K u0 f (n + 1) y * (d ^ 2 / ε)) :=
  rfl

theorem coeffC_one (K d ε : ℝ) (u0 f : ℕ → ℝ → ℝ) (y : ℝ) :
    coeffC K d ε u0 f 1 y = coeffA K d ε 1 * augmentedForcing K u0 f 1 y * (d ^ 2 / ε) := by
  simp [mul_assoc]

/-- Forward-sweep residual error sequence `Eₙ(y)` with `E₀(y) = 0` and
`Eₙ(y) = aₙ Eₙ₋₁(y) + bₙ (T(uₙ)(y) - T(uₙ₊₁)(y))` for `n ≥ 1`. -/
@[expose] noncomputable def errorTerm (ε α β K d : ℝ) (u : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 => fun y ↦
      coeffA K d ε (n + 1) * errorTerm ε α β K d u n y +
        coeffB K d ε (n + 1) *
          (lineNonlinearOp ε α β d (u (n + 1)) y - lineNonlinearOp ε α β d (u (n + 2)) y)

@[simp]
theorem errorTerm_zero (ε α β K d : ℝ) (u : ℕ → ℝ → ℝ) (y : ℝ) :
    errorTerm ε α β K d u 0 y = 0 :=
  rfl

@[simp]
theorem errorTerm_succ (ε α β K d : ℝ) (u : ℕ → ℝ → ℝ) (n : ℕ) (y : ℝ) :
    errorTerm ε α β K d u (n + 1) y =
      coeffA K d ε (n + 1) * errorTerm ε α β K d u n y +
        coeffB K d ε (n + 1) *
          (lineNonlinearOp ε α β d (u (n + 1)) y - lineNonlinearOp ε α β d (u (n + 2)) y) :=
  rfl

theorem errorTerm_one (ε α β K d : ℝ) (u : ℕ → ℝ → ℝ) (y : ℝ) :
    errorTerm ε α β K d u 1 y =
      coeffB K d ε 1 * (lineNonlinearOp ε α β d (u 1) y - lineNonlinearOp ε α β d (u 2) y) := by
  simp

private lemma coeffA_pos_and_lt_inv {K d ε : ℝ} (hK : 0 < K) (hd : 0 < d) (hε : 0 < ε) :
    ∀ n : ℕ, 1 ≤ n → 0 < coeffA K d ε n ∧ coeffA K d ε n < 1 / (1 + K * d ^ 2 / ε) := by
  have hγ : 0 < K * d ^ 2 / ε := by positivity
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | k
    · rw [coeffA_one]
      refine ⟨by positivity, ?_⟩
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
    · obtain ⟨hpos, hlt⟩ := ih (Nat.succ_le_succ (Nat.zero_le k))
      have hlt_one : coeffA K d ε (k + 1) < 1 :=
        hlt.trans (div_lt_one (by linarith) |>.mpr (by linarith))
      rw [coeffA_succ]
      refine ⟨one_div_pos.mpr (by linarith), ?_⟩
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- Every forward-sweep coefficient `aₙ` (`n ≥ 1`) is strictly positive. -/
theorem coeffA_pos {K d ε : ℝ} (hK : 0 < K) (hd : 0 < d) (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    0 < coeffA K d ε n :=
  (coeffA_pos_and_lt_inv hK hd hε n hn).1

/-- Sharp upper bound `aₙ < 1 / (1 + K d² / ε)` for all `n ≥ 1`. -/
theorem coeffA_lt_inv {K d ε : ℝ} (hK : 0 < K) (hd : 0 < d) (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    coeffA K d ε n < 1 / (1 + K * d ^ 2 / ε) :=
  (coeffA_pos_and_lt_inv hK hd hε n hn).2

/-- Every forward-sweep coefficient `aₙ` (`n ≥ 1`) satisfies `aₙ < 1`. -/
theorem coeffA_lt_one {K d ε : ℝ} (hK : 0 < K) (hd : 0 < d) (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    coeffA K d ε n < 1 := by
  have hγ : 0 < K * d ^ 2 / ε := by positivity
  exact (coeffA_lt_inv hK hd hε hn).trans ((div_lt_one (by linarith)).mpr (by linarith))

/-- Nonnegativity `0 ≤ aₙ` for all `n : ℕ` (including `n = 0`). -/
theorem coeffA_nonneg {K d ε : ℝ} (hK : 0 < K) (hd : 0 < d) (hε : 0 < ε) (n : ℕ) :
    0 ≤ coeffA K d ε n := by
  rcases n with _ | m
  · simp
  · exact (coeffA_pos hK hd hε (Nat.succ_le_succ (Nat.zero_le m))).le

/-- Upper bound `aₙ < 1` for all `n : ℕ` (including `n = 0`). -/
theorem coeffA_lt_one_all {K d ε : ℝ} (hK : 0 < K) (hd : 0 < d) (hε : 0 < ε) (n : ℕ) :
    coeffA K d ε n < 1 := by
  rcases n with _ | m
  · norm_num
  · exact coeffA_lt_one hK hd hε (Nat.succ_le_succ (Nat.zero_le m))

/-- The forward-sweep denominator `2 + K d² / ε - aₙ` is strictly greater than `1 + K d² / ε > 1`
for all `n : ℕ`. -/
theorem coeffDenom_gt_one {K d ε : ℝ} (hK : 0 < K) (hd : 0 < d) (hε : 0 < ε) (n : ℕ) :
    1 < 2 + K * d ^ 2 / ε - coeffA K d ε n := by
  have hγ : 0 < K * d ^ 2 / ε := by positivity
  have hlt := coeffA_lt_one_all hK hd hε n
  linarith

/-- Every forward-sweep coefficient `bₙ` (`n ≥ 1`) is strictly positive. -/
theorem coeffB_pos {K d ε : ℝ} (hK : 0 < K) (hd : 0 < d) (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    0 < coeffB K d ε n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [coeffB_succ]
    have ha := coeffA_pos hK hd hε (Nat.succ_le_succ (Nat.zero_le m))
    rcases m with _ | k
    · simp only [coeffB_zero, zero_add, mul_one]
      exact ha
    · have hb := ih (Nat.succ_le_succ (Nat.zero_le k))
      positivity

/-- Uniform upper bound `bₙ < ε / (K d²)` for all `n ≥ 1`, yielding the `O(1 / K)` scaling of the
proximal elimination error. -/
theorem coeffB_lt_bound {K d ε : ℝ} (hK : 0 < K) (hd : 0 < d) (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    coeffB K d ε n < ε / (K * d ^ 2) := by
  have hγ : 0 < K * d ^ 2 / ε := by positivity
  have hKd2 : 0 < K * d ^ 2 := by positivity
  induction n with
  | zero => omega
  | succ m ih =>
    rw [coeffB_succ]
    have ha_lt := coeffA_lt_inv hK hd hε (Nat.succ_le_succ (Nat.zero_le m))
    have hprev : coeffB K d ε m ≤ ε / (K * d ^ 2) := by
      rcases m with _ | k
      · simp only [coeffB_zero]
        positivity
      · exact (ih (Nat.succ_le_succ (Nat.zero_le k))).le
    have hb1_pos : 0 < coeffB K d ε m + 1 := by
      rcases m with _ | k
      · simp
      · linarith [coeffB_pos hK hd hε (Nat.succ_le_succ (Nat.zero_le k))]
    have hstep1 :
        coeffA K d ε (m + 1) * (coeffB K d ε m + 1) <
          (1 / (1 + K * d ^ 2 / ε)) * (coeffB K d ε m + 1) :=
      mul_lt_mul_of_pos_right ha_lt hb1_pos
    have hstep2 :
        (1 / (1 + K * d ^ 2 / ε)) * (coeffB K d ε m + 1) ≤
          (1 / (1 + K * d ^ 2 / ε)) * (ε / (K * d ^ 2) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hident : (1 / (1 + K * d ^ 2 / ε)) * (ε / (K * d ^ 2) + 1) = ε / (K * d ^ 2) := by
      have hden : ε + K * d ^ 2 ≠ 0 := by positivity
      field_simp [hε.ne', hKd2.ne', hden]
    exact hstep1.trans_le (hstep2.trans_eq hident)

/-- Scaled bound `bₙ (d² / ε) < 1 / K` for all `n ≥ 1`. -/
theorem coeffB_mul_stepSq_div_eps_lt {K d ε : ℝ} (hK : 0 < K) (hd : 0 < d) (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) : coeffB K d ε n * (d ^ 2 / ε) < 1 / K := by
  have hd2_eps : 0 < d ^ 2 / ε := by positivity
  have h := mul_lt_mul_of_pos_right (coeffB_lt_bound hK hd hε hn) hd2_eps
  have hident : ε / (K * d ^ 2) * (d ^ 2 / ε) = 1 / K := by
    have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd.ne'
    field_simp [hK.ne', hd2, hε.ne']
  exact h.trans_eq hident

/-- Scaled bound `bₙ d² < ε / K` for all `n ≥ 1`. -/
theorem coeffB_mul_stepSq_lt {K d ε : ℝ} (hK : 0 < K) (hd : 0 < d) (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) : coeffB K d ε n * d ^ 2 < ε / K := by
  have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd
  have h := mul_lt_mul_of_pos_right (coeffB_lt_bound hK hd hε hn) hd2
  have hident : ε / (K * d ^ 2) * d ^ 2 = ε / K := by
    field_simp [hK.ne', hd2.ne']
  exact h.trans_eq hident

/-! ### 4. Exact Forward-Sweep Elimination Theorem and Quantitative `O(1 / K)` Error Bound -/

/-- Exact forward-sweep elimination theorem (Section 2, lines 79–105): if `u 0 ≡ 0` and `u`
satisfies the proximal three-term recurrence for all `1 ≤ k ≤ n`, then on every line `1 ≤ k ≤ n`,
`u k y = aₖ u (k + 1) y + bₖ T(u (k + 1))(y) + cₖ(y) + Eₖ(y)`. -/
theorem exact_elimination_identity {ε α β K d : ℝ} (hK : 0 < K) (hd : 0 < d) (hε : 0 < ε)
    {u u0 f : ℕ → ℝ → ℝ} {N : ℕ}
    (hu0 : ∀ y : ℝ, u 0 y = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n → n ≤ N - 1 → ∀ y : ℝ,
      u (n + 1) y - (2 + K * d ^ 2 / ε) * u n y + u (n - 1) y +
        lineNonlinearOp ε α β d (u n) y + augmentedForcing K u0 f n y * (d ^ 2 / ε) = 0) :
    ∀ n : ℕ, 1 ≤ n → n ≤ N - 1 → ∀ y : ℝ,
      u n y = coeffA K d ε n * u (n + 1) y +
        coeffB K d ε n * lineNonlinearOp ε α β d (u (n + 1)) y +
        coeffC K d ε u0 f n y + errorTerm ε α β K d u n y := by
  intro n hn1 hnN y
  induction n with
  | zero => omega
  | succ m ih =>
    have hdenom_pos : 0 < 2 + K * d ^ 2 / ε - coeffA K d ε m := by
      linarith [coeffDenom_gt_one hK hd hε m]
    have hdenom_ne : 2 + K * d ^ 2 / ε - coeffA K d ε m ≠ 0 := hdenom_pos.ne'
    have hprev :
        u m y = coeffA K d ε m * u (m + 1) y +
          coeffB K d ε m * lineNonlinearOp ε α β d (u (m + 1)) y +
          coeffC K d ε u0 f m y + errorTerm ε α β K d u m y := by
      rcases m with _ | k
      · simp [hu0 y]
      · exact ih (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_of_succ_le hnN)
    have hline := hrec (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hnN y
    simp only [Nat.add_sub_cancel] at hline
    have hsub :
        (2 + K * d ^ 2 / ε - coeffA K d ε m) * u (m + 1) y =
          u (m + 2) y + (coeffB K d ε m + 1) * lineNonlinearOp ε α β d (u (m + 1)) y +
            (coeffC K d ε u0 f m y + augmentedForcing K u0 f (m + 1) y * (d ^ 2 / ε)) +
            errorTerm ε α β K d u m y := by
      linarith
    have ha_mul : coeffA K d ε (m + 1) * (2 + K * d ^ 2 / ε - coeffA K d ε m) = 1 := by
      rw [coeffA_succ, one_div_mul_cancel hdenom_ne]
    calc
      u (m + 1) y
        = coeffA K d ε (m + 1) * ((2 + K * d ^ 2 / ε - coeffA K d ε m) * u (m + 1) y) := by
          rw [← mul_assoc, ha_mul, one_mul]
      _ = coeffA K d ε (m + 1) *
            (u (m + 2) y + (coeffB K d ε m + 1) * lineNonlinearOp ε α β d (u (m + 1)) y +
              (coeffC K d ε u0 f m y + augmentedForcing K u0 f (m + 1) y * (d ^ 2 / ε)) +
              errorTerm ε α β K d u m y) := by
          rw [hsub]
      _ = coeffA K d ε (m + 1) * u (m + 2) y +
            (coeffA K d ε (m + 1) * (coeffB K d ε m + 1)) *
              lineNonlinearOp ε α β d (u (m + 2)) y +
            coeffA K d ε (m + 1) *
              (coeffC K d ε u0 f m y + augmentedForcing K u0 f (m + 1) y * (d ^ 2 / ε)) +
            (coeffA K d ε (m + 1) * errorTerm ε α β K d u m y +
              (coeffA K d ε (m + 1) * (coeffB K d ε m + 1)) *
                (lineNonlinearOp ε α β d (u (m + 1)) y -
                  lineNonlinearOp ε α β d (u (m + 2)) y)) := by
          ring
      _ = coeffA K d ε (m + 1) * u (m + 2) y +
            coeffB K d ε (m + 1) * lineNonlinearOp ε α β d (u (m + 2)) y +
            coeffC K d ε u0 f (m + 1) y + errorTerm ε α β K d u (m + 1) y := by
          simp only [coeffB_succ, coeffC_succ, errorTerm_succ]

/-- Closed-form representation of the forward-sweep residual `Eₙ(y)` as a weighted sum of line
operator increments `T(uₖ)(y) - T(uₖ₊₁)(y)` with product weights `∏_{j=k+1}^n aⱼ`. -/
theorem errorTerm_closedForm (ε α β K d : ℝ) (u : ℕ → ℝ → ℝ) (n : ℕ) (y : ℝ) :
    errorTerm ε α β K d u n y =
      ∑ k ∈ Finset.Icc 1 n,
        (∏ j ∈ Finset.Icc (k + 1) n, coeffA K d ε j) * coeffB K d ε k *
          (lineNonlinearOp ε α β d (u k) y - lineNonlinearOp ε α β d (u (k + 1)) y) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [errorTerm_succ, ih, Finset.mul_sum]
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have htop : Finset.Icc (m + 1 + 1) (m + 1) = ∅ := by
      ext j
      simp
    rw [htop, Finset.prod_empty, one_mul]
    have hsum_eq :
        (∑ k ∈ Finset.Icc 1 m,
          coeffA K d ε (m + 1) *
            ((∏ j ∈ Finset.Icc (k + 1) m, coeffA K d ε j) * coeffB K d ε k *
              (lineNonlinearOp ε α β d (u k) y - lineNonlinearOp ε α β d (u (k + 1)) y))) =
        ∑ k ∈ Finset.Icc 1 m,
          (∏ j ∈ Finset.Icc (k + 1) (m + 1), coeffA K d ε j) * coeffB K d ε k *
            (lineNonlinearOp ε α β d (u k) y - lineNonlinearOp ε α β d (u (k + 1)) y) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      have hprod_split :
          Finset.Icc (k + 1) (m + 1) = insert (m + 1) (Finset.Icc (k + 1) m) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hj_notmem : m + 1 ∉ Finset.Icc (k + 1) m := by simp
      rw [hprod_split, Finset.prod_insert hj_notmem]
      ring
    rw [hsum_eq, add_comm]

/-- Geometric bound on the partial sums of forward-sweep product weights:
`∑_{k=1}^n (∏_{j=k+1}^n aⱼ) ≤ 1 + ε / (K d²)`. -/
private lemma sum_prod_coeffA_le {K d ε : ℝ} (hK : 0 < K) (hd : 0 < d) (hε : 0 < ε) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc (k + 1) n, coeffA K d ε j) ≤
      1 + ε / (K * d ^ 2) := by
  have hKd2 : 0 < K * d ^ 2 := by positivity
  induction n with
  | zero =>
    have h0 : Finset.Icc 1 0 = ∅ := rfl
    rw [h0, Finset.sum_empty]
    positivity
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have htop : Finset.Icc (m + 1 + 1) (m + 1) = ∅ := by
      ext j
      simp
    rw [htop, Finset.prod_empty]
    have hsum_factor :
        (∑ k ∈ Finset.Icc 1 m, ∏ j ∈ Finset.Icc (k + 1) (m + 1), coeffA K d ε j) =
          coeffA K d ε (m + 1) *
            ∑ k ∈ Finset.Icc 1 m, ∏ j ∈ Finset.Icc (k + 1) m, coeffA K d ε j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      have hprod_split :
          Finset.Icc (k + 1) (m + 1) = insert (m + 1) (Finset.Icc (k + 1) m) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hj_notmem : m + 1 ∉ Finset.Icc (k + 1) m := by simp
      rw [hprod_split, Finset.prod_insert hj_notmem]
    rw [hsum_factor]
    have ha_pos := coeffA_pos hK hd hε (Nat.succ_le_succ (Nat.zero_le m))
    have ha_lt := coeffA_lt_inv hK hd hε (Nat.succ_le_succ (Nat.zero_le m))
    have hstep1 :
        1 + coeffA K d ε (m + 1) *
            (∑ k ∈ Finset.Icc 1 m, ∏ j ∈ Finset.Icc (k + 1) m, coeffA K d ε j) ≤
          1 + (1 / (1 + K * d ^ 2 / ε)) * (1 + ε / (K * d ^ 2)) := by
      have hnonneg :
          0 ≤ ∑ k ∈ Finset.Icc 1 m, ∏ j ∈ Finset.Icc (k + 1) m, coeffA K d ε j :=
        Finset.sum_nonneg fun k _ ↦ Finset.prod_nonneg fun j _ ↦ coeffA_nonneg hK hd hε j
      have h1 :
          coeffA K d ε (m + 1) *
              (∑ k ∈ Finset.Icc 1 m, ∏ j ∈ Finset.Icc (k + 1) m, coeffA K d ε j) ≤
            (1 / (1 + K * d ^ 2 / ε)) *
              (∑ k ∈ Finset.Icc 1 m, ∏ j ∈ Finset.Icc (k + 1) m, coeffA K d ε j) :=
        mul_le_mul_of_nonneg_right ha_lt.le hnonneg
      have h2 :
          (1 / (1 + K * d ^ 2 / ε)) *
              (∑ k ∈ Finset.Icc 1 m, ∏ j ∈ Finset.Icc (k + 1) m, coeffA K d ε j) ≤
            (1 / (1 + K * d ^ 2 / ε)) * (1 + ε / (K * d ^ 2)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      linarith
    have hident : 1 + (1 / (1 + K * d ^ 2 / ε)) * (1 + ε / (K * d ^ 2)) = 1 + ε / (K * d ^ 2) := by
      have hden : ε + K * d ^ 2 ≠ 0 := by positivity
      field_simp [hε.ne', hKd2.ne', hden]
      ring
    exact hstep1.trans_eq hident

/-- Quantitative `O(1 / K)` bound on the forward-sweep elimination residual (Section 2, line 88):
if the unscaled line increments `(-α uₖ³ + β uₖ) - (-α uₖ₊₁³ + β uₖ₊₁) + ε (uₖ'' - uₖ₊₁'')`
are bounded in absolute value by `M` on lines `1 ≤ k ≤ n`, then
`|Eₙ(y)| ≤ (M / K) * (1 + ε / (K d²))`. -/
theorem errorTerm_abs_le {ε α β K d M : ℝ} (hK : 0 < K) (hd : 0 < d) (hε : 0 < ε)
    (hM : 0 ≤ M) {u : ℕ → ℝ → ℝ} {n : ℕ} {y : ℝ}
    (hinc : ∀ k ∈ Finset.Icc 1 n,
      |((-α * (u k y) ^ 3 + β * u k y) - (-α * (u (k + 1) y) ^ 3 + β * u (k + 1) y)) +
        ε * (iteratedDeriv 2 (u k) y - iteratedDeriv 2 (u (k + 1)) y)| ≤ M) :
    |errorTerm ε α β K d u n y| ≤ (M / K) * (1 + ε / (K * d ^ 2)) := by
  rw [errorTerm_closedForm]
  have hterm_le :
      ∀ k ∈ Finset.Icc 1 n,
        |(∏ j ∈ Finset.Icc (k + 1) n, coeffA K d ε j) * coeffB K d ε k *
            (lineNonlinearOp ε α β d (u k) y - lineNonlinearOp ε α β d (u (k + 1)) y)| ≤
          (∏ j ∈ Finset.Icc (k + 1) n, coeffA K d ε j) * (M / K) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.Icc (k + 1) n, coeffA K d ε j :=
      Finset.prod_nonneg fun j _ ↦ coeffA_nonneg hK hd hε j
    have hb_pos : 0 < coeffB K d ε k := coeffB_pos hK hd hε hk1
    have hscale :
        lineNonlinearOp ε α β d (u k) y - lineNonlinearOp ε α β d (u (k + 1)) y =
          (d ^ 2 / ε) *
            (((-α * (u k y) ^ 3 + β * u k y) - (-α * (u (k + 1) y) ^ 3 + β * u (k + 1) y)) +
              ε * (iteratedDeriv 2 (u k) y - iteratedDeriv 2 (u (k + 1)) y)) := by
      rw [lineNonlinearOp_apply, lineNonlinearOp_apply]
      field_simp [hε.ne']
      ring
    rw [hscale, abs_mul, abs_mul, abs_mul, abs_of_nonneg hprod_nonneg, abs_of_pos hb_pos,
      abs_of_pos (by positivity : 0 < d ^ 2 / ε)]
    have hb_step : coeffB K d ε k * (d ^ 2 / ε) ≤ 1 / K :=
      (coeffB_mul_stepSq_div_eps_lt hK hd hε hk1).le
    have hinc_k := hinc k hk
    have h1 :
        coeffB K d ε k *
          ((d ^ 2 / ε) *
            |((-α * (u k y) ^ 3 + β * u k y) - (-α * (u (k + 1) y) ^ 3 + β * u (k + 1) y)) +
              ε * (iteratedDeriv 2 (u k) y - iteratedDeriv 2 (u (k + 1)) y)|) ≤
          (1 / K) * M := by
      rw [← mul_assoc]
      exact mul_le_mul hb_step hinc_k (abs_nonneg _) (by positivity)
    have h2 :
        (∏ j ∈ Finset.Icc (k + 1) n, coeffA K d ε j) * coeffB K d ε k *
            ((d ^ 2 / ε) *
              |((-α * (u k y) ^ 3 + β * u k y) - (-α * (u (k + 1) y) ^ 3 + β * u (k + 1) y)) +
                ε * (iteratedDeriv 2 (u k) y - iteratedDeriv 2 (u (k + 1)) y)|) =
          (∏ j ∈ Finset.Icc (k + 1) n, coeffA K d ε j) *
            (coeffB K d ε k *
              ((d ^ 2 / ε) *
                |((-α * (u k y) ^ 3 + β * u k y) - (-α * (u (k + 1) y) ^ 3 + β * u (k + 1) y)) +
                  ε * (iteratedDeriv 2 (u k) y - iteratedDeriv 2 (u (k + 1)) y)|)) := by
      ring
    rw [h2]
    exact (mul_le_mul_of_nonneg_left h1 hprod_nonneg).trans_eq (by ring)
  calc
    |∑ k ∈ Finset.Icc 1 n,
        (∏ j ∈ Finset.Icc (k + 1) n, coeffA K d ε j) * coeffB K d ε k *
          (lineNonlinearOp ε α β d (u k) y - lineNonlinearOp ε α β d (u (k + 1)) y)|
      ≤ ∑ k ∈ Finset.Icc 1 n,
          |(∏ j ∈ Finset.Icc (k + 1) n, coeffA K d ε j) * coeffB K d ε k *
            (lineNonlinearOp ε α β d (u k) y - lineNonlinearOp ε α β d (u (k + 1)) y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 n, (∏ j ∈ Finset.Icc (k + 1) n, coeffA K d ε j) * (M / K) :=
        Finset.sum_le_sum hterm_le
    _ = (M / K) * ∑ k ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc (k + 1) n, coeffA K d ε j := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ (M / K) * (1 + ε / (K * d ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_prod_coeffA_le hK hd hε n) (div_nonneg hM hK.le)

/-! ### 5. Approximate Backward Line-by-Line ODE Sweep and Uniqueness -/

/-- Predicate characterizing an approximate backward sweep `v : ℕ → ℝ → ℝ` (Section 2,
lines 107–125): `v 0 = 0`, `v N = 0`, and for each interior vertical line `1 ≤ n ≤ N - 1`, `v n`
solves the decoupled linear second-order boundary-value problem
`vₙ(y) - bₙ d² vₙ''(y) = aₙ vₙ₊₁(y) + bₙ (-α vₙ₊₁(y)³ + β vₙ₊₁(y)) (d² / ε) + cₙ(y)` on
`(y₁(xₙ), y₂(xₙ))` with homogeneous Dirichlet boundary conditions at `y₁(xₙ)` and `y₂(xₙ)`. -/
@[expose] def IsApproxBackwardSweep (ε α β K a b : ℝ) (N : ℕ) (y1 y2 : ℝ → ℝ)
    (u0 f v : ℕ → ℝ → ℝ) : Prop :=
  let d := gridStep a b N
  (∀ y : ℝ, v 0 y = 0) ∧
  (∀ y : ℝ, v N y = 0) ∧
  ∀ n : ℕ, 1 ≤ n → n ≤ N - 1 →
    let xn := gridPoint a b N n
    v n (y1 xn) = 0 ∧
    v n (y2 xn) = 0 ∧
    ∀ y ∈ Ioo (y1 xn) (y2 xn),
      v n y - coeffB K d ε n * d ^ 2 * iteratedDeriv 2 (v n) y =
        coeffA K d ε n * v (n + 1) y +
          coeffB K d ε n * (-α * (v (n + 1) y) ^ 3 + β * v (n + 1) y) * (d ^ 2 / ε) +
          coeffC K d ε u0 f n y

theorem isApproxBackwardSweep_iff (ε α β K a b : ℝ) (N : ℕ) (y1 y2 : ℝ → ℝ)
    (u0 f v : ℕ → ℝ → ℝ) :
    IsApproxBackwardSweep ε α β K a b N y1 y2 u0 f v ↔
      (∀ y : ℝ, v 0 y = 0) ∧
      (∀ y : ℝ, v N y = 0) ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ N - 1 →
        v n (y1 (gridPoint a b N n)) = 0 ∧
        v n (y2 (gridPoint a b N n)) = 0 ∧
        ∀ y ∈ Ioo (y1 (gridPoint a b N n)) (y2 (gridPoint a b N n)),
          v n y - coeffB K (gridStep a b N) ε n * (gridStep a b N) ^ 2 *
              iteratedDeriv 2 (v n) y =
            coeffA K (gridStep a b N) ε n * v (n + 1) y +
              coeffB K (gridStep a b N) ε n *
                (-α * (v (n + 1) y) ^ 3 + β * v (n + 1) y) *
                ((gridStep a b N) ^ 2 / ε) +
              coeffC K (gridStep a b N) ε u0 f n y :=
  Iff.rfl

/-- Top interior line specialization (`n = N - 1`, lines 107–112): because `v N ≡ 0`, the right-hand
side of the backward-sweep ODE reduces to `c_{N-1}(y)`. -/
theorem approxBackwardSweep_topLine_eq {ε α β K a b : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {y1 y2 : ℝ → ℝ} {u0 f v : ℕ → ℝ → ℝ}
    (hv : IsApproxBackwardSweep ε α β K a b N y1 y2 u0 f v)
    {y : ℝ} (hy : y ∈ Ioo (y1 (gridPoint a b N (N - 1))) (y2 (gridPoint a b N (N - 1)))) :
    v (N - 1) y -
        coeffB K (gridStep a b N) ε (N - 1) * (gridStep a b N) ^ 2 *
          iteratedDeriv 2 (v (N - 1)) y =
      coeffC K (gridStep a b N) ε u0 f (N - 1) y := by
  obtain ⟨_, hvN, hlines⟩ := hv
  have h1 : 1 ≤ N - 1 := by omega
  have hEq := (hlines (N - 1) h1 le_rfl).2.2 y hy
  have hN_sub : N - 1 + 1 = N := by omega
  rw [hN_sub, hvN y] at hEq
  simpa using hEq

/-- Second-derivative test at an interior local maximum of a `C²` function on `[ya, yb]`. -/
private lemma iteratedDeriv_two_nonpos_of_isLocalMax {w : ℝ → ℝ} {ya yb y₀ : ℝ}
    (hw : ContDiffOn ℝ 2 w (Icc ya yb)) (hy₀ : y₀ ∈ Ioo ya yb) (hmax : IsLocalMax w y₀) :
    iteratedDeriv 2 w y₀ ≤ 0 := by
  have hopen : ContDiffOn ℝ 2 w (Ioo ya yb) := hw.mono Ioo_subset_Icc_self
  have hd1_cont : ContDiffOn ℝ 1 (deriv w) (Ioo ya yb) :=
    hopen.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hw_ev : ∀ᶠ y in 𝓝 y₀, HasDerivAt w (deriv w y) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hy₀] with y hy
    exact ((hopen.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds hy)).hasDerivAt
  have hdw_at : HasDerivAt (deriv w) (deriv (deriv w) y₀) y₀ :=
    ((hd1_cont.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds hy₀)).hasDerivAt
  have hzero : deriv w y₀ = 0 := hmax.hasDerivAt_eq_zero hw_ev.self_of_nhds
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  by_contra hpos
  push Not at hpos
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp (hw_ev.and hmax)
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hdw_at.tendsto_slope_zero_right (deriv (deriv w) y₀) hpos
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by positivity
  have hδ₁' : δ < δ₁ := by dsimp [δ]; linarith [min_le_left δ₁ δ₂]
  have hδ₂' : δ < δ₂ := by dsimp [δ]; linarith [min_le_right δ₁ δ₂]
  have hw_Icc : ∀ y ∈ Icc y₀ (y₀ + δ), HasDerivAt w (deriv w y) y := fun y hy ↦
    (hball₁ (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2])).1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope w (deriv w) (by linarith : y₀ < y₀ + δ)
    (fun y hy ↦ (hw_Icc y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ hw_Icc y (Ioo_subset_Icc_self hy))
  have hcd : 0 < c - y₀ := sub_pos.mpr hc.1
  have hlt := hball₂ hcd (by rw [Real.dist_eq, sub_zero, abs_of_pos hcd]; linarith [hc.2])
  rw [Real.dist_eq, smul_eq_mul, add_sub_cancel, hzero, sub_zero] at hlt
  have hdw_pos : 0 < deriv w c :=
    (mul_pos_iff_of_pos_left (inv_pos.mpr hcd)).mp (by linarith [(abs_lt.mp hlt).1])
  have hle : w (y₀ + δ) ≤ w y₀ :=
    (hball₁ (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; exact hδ₁')).2
  linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith : 0 ≤ y₀ + δ - y₀)]

/-- Nonpositivity maximum principle for `w - c w'' = 0` on `(ya, yb)` with `c > 0` and `w ≤ 0` at
`ya, yb`. -/
private lemma nonpos_of_linear_ode_zero {w : ℝ → ℝ} {c ya yb : ℝ} (hc : 0 < c)
    (hw : ContDiffOn ℝ 2 w (Icc ya yb)) (ha : w ya ≤ 0) (hb : w yb ≤ 0)
    (hode : ∀ y ∈ Ioo ya yb, w y - c * iteratedDeriv 2 w y = 0) :
    ∀ y ∈ Icc ya yb, w y ≤ 0 := by
  intro y hy
  by_contra hpos
  push Not at hpos
  obtain ⟨y₀, hy₀_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y, hy⟩ hw.continuousOn
  have hw₀_pos : 0 < w y₀ := lt_of_lt_of_le hpos (hmax hy)
  have hy₀_gt : ya < y₀ := lt_of_le_of_ne hy₀_mem.1 fun h ↦ by linarith [h ▸ ha]
  have hy₀_lt : y₀ < yb := lt_of_le_of_ne hy₀_mem.2 fun h ↦ by linarith [h ▸ hb]
  have hy₀_Ioo : y₀ ∈ Ioo ya yb := ⟨hy₀_gt, hy₀_lt⟩
  have hloc : IsLocalMax w y₀ :=
    hmax.isLocalMax (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy₀_Ioo) Ioo_subset_Icc_self)
  have hd2_nonpos : iteratedDeriv 2 w y₀ ≤ 0 :=
    iteratedDeriv_two_nonpos_of_isLocalMax hw hy₀_Ioo hloc
  have heq := hode y₀ hy₀_Ioo
  have hprod_nonpos : c * iteratedDeriv 2 w y₀ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc.le hd2_nonpos
  linarith

/-- Classical uniqueness for each decoupled 1D elliptic line boundary-value problem in the backward
sweep (`v - bₙ d² v'' = g` on `(ya, yb)` with matching Dirichlet boundary values at `ya` and `yb`),
proved via the interior-extremum second-derivative test. -/
theorem lineBVP_unique_of_dirichlet {K d ε ya yb : ℝ} {n : ℕ}
    (hK : 0 < K) (hd : 0 < d) (hε : 0 < ε) (hn : 1 ≤ n)
    {v₁ v₂ g : ℝ → ℝ}
    (hv₁ : ContDiffOn ℝ 2 v₁ (Icc ya yb)) (hv₂ : ContDiffOn ℝ 2 v₂ (Icc ya yb))
    (ha : v₁ ya = v₂ ya) (hb : v₁ yb = v₂ yb)
    (hode₁ : ∀ y ∈ Ioo ya yb, v₁ y - coeffB K d ε n * d ^ 2 * iteratedDeriv 2 v₁ y = g y)
    (hode₂ : ∀ y ∈ Ioo ya yb, v₂ y - coeffB K d ε n * d ^ 2 * iteratedDeriv 2 v₂ y = g y) :
    EqOn v₁ v₂ (Icc ya yb) := by
  have hc : 0 < coeffB K d ε n * d ^ 2 := mul_pos (coeffB_pos hK hd hε hn) (sq_pos_of_pos hd)
  have hdiff_sub : ∀ {f₁ f₂ : ℝ → ℝ}, ContDiffOn ℝ 2 f₁ (Icc ya yb) →
      ContDiffOn ℝ 2 f₂ (Icc ya yb) → ∀ y ∈ Ioo ya yb,
        iteratedDeriv 2 (fun t ↦ f₁ t - f₂ t) y = iteratedDeriv 2 f₁ y - iteratedDeriv 2 f₂ y := by
    intro f₁ f₂ hf₁ hf₂ y hy
    have ho₁ : ContDiffOn ℝ 2 f₁ (Ioo ya yb) := hf₁.mono Ioo_subset_Icc_self
    have ho₂ : ContDiffOn ℝ 2 f₂ (Ioo ya yb) := hf₂.mono Ioo_subset_Icc_self
    have hd1_eq : ∀ᶠ t in 𝓝 y, deriv (fun s ↦ f₁ s - f₂ s) t = deriv f₁ t - deriv f₂ t := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
      exact deriv_sub
        ((ho₁.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds ht))
        ((ho₂.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds ht))
    have hd1_f₁ : DifferentiableAt ℝ (deriv f₁) y :=
      ((ho₁.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hy)
    have hd1_f₂ : DifferentiableAt ℝ (deriv f₂) y :=
      ((ho₂.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hy)
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hd1_eq]
    exact deriv_sub hd1_f₁ hd1_f₂
  intro y hy
  have hle₁ : v₁ y - v₂ y ≤ 0 := by
    refine nonpos_of_linear_ode_zero hc (ContDiffOn.sub hv₁ hv₂)
      (sub_nonpos.mpr ha.le) (sub_nonpos.mpr hb.le) ?_ y hy
    intro t ht
    rw [hdiff_sub hv₁ hv₂ t ht]
    linarith [hode₁ t ht, hode₂ t ht]
  have hle₂ : v₂ y - v₁ y ≤ 0 := by
    refine nonpos_of_linear_ode_zero hc (ContDiffOn.sub hv₂ hv₁)
      (sub_nonpos.mpr ha.ge) (sub_nonpos.mpr hb.ge) ?_ y hy
    intro t ht
    rw [hdiff_sub hv₂ hv₁ t ht]
    linarith [hode₁ t ht, hode₂ t ht]
  linarith

/-- Exact decomposition of `(uₙ - vₙ) - bₙ d² (uₙ'' - vₙ'')` between an exact proximal
finite-difference solution `u` and an approximate backward-sweep solution `v` into next-line
propagation terms plus the truncation error `Eₙ(y) + bₙ d² (uₙ₊₁''(y) - uₙ''(y))` induced by
replacing `uₙ₊₁''` with `uₙ''` and dropping `Eₙ` in lines 109–120. -/
theorem exact_vs_approx_residual {ε α β K a b : ℝ} (hK : 0 < K) (hab : a < b) (hε : 0 < ε)
    {N : ℕ} (hN : 0 < N) {y1 y2 : ℝ → ℝ} {u u0 f v : ℕ → ℝ → ℝ}
    (hu0 : ∀ y : ℝ, u 0 y = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n → n ≤ N - 1 → ∀ y : ℝ,
      u (n + 1) y - (2 + K * (gridStep a b N) ^ 2 / ε) * u n y + u (n - 1) y +
        lineNonlinearOp ε α β (gridStep a b N) (u n) y +
        augmentedForcing K u0 f n y * ((gridStep a b N) ^ 2 / ε) = 0)
    (hv : IsApproxBackwardSweep ε α β K a b N y1 y2 u0 f v)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N - 1)
    {y : ℝ} (hy : y ∈ Ioo (y1 (gridPoint a b N n)) (y2 (gridPoint a b N n))) :
    let d := gridStep a b N
    (u n y - v n y) - coeffB K d ε n * d ^ 2 * (iteratedDeriv 2 (u n) y - iteratedDeriv 2 (v n) y) =
      coeffA K d ε n * (u (n + 1) y - v (n + 1) y) +
        coeffB K d ε n *
          ((-α * (u (n + 1) y) ^ 3 + β * u (n + 1) y) -
            (-α * (v (n + 1) y) ^ 3 + β * v (n + 1) y)) * (d ^ 2 / ε) +
        errorTerm ε α β K d u n y +
        coeffB K d ε n * d ^ 2 * (iteratedDeriv 2 (u (n + 1)) y - iteratedDeriv 2 (u n) y) := by
  intro d
  have hd : 0 < d := gridStep_pos hab hN
  have hu_eq := exact_elimination_identity hK hd hε hu0 hrec n hn1 hnN y
  have hv_eq := (hv.2.2 n hn1 hnN).2.2 y hy
  rw [lineNonlinearOp_apply] at hu_eq
  linarith

/-! ### 6. Section 3 Singular-Limit Cubic Benchmark (`u³ - u - 1 = 0`) -/

/-- Singular-limit algebraic polynomial `P(u) = u³ - u - 1` governing the interior plateau of the
Section 3 numerical example (`α = β = 1`, `f ≡ 1`, `ε → 0⁺`, Remark 3.1 line 147). -/
@[expose] def singularLimitCubic (u : ℝ) : ℝ :=
  u ^ 3 - u - 1

theorem singularLimitCubic_def : singularLimitCubic = fun u : ℝ ↦ u ^ 3 - u - 1 := rfl

@[simp]
theorem singularLimitCubic_apply (u : ℝ) : singularLimitCubic u = u ^ 3 - u - 1 := rfl

/-- `singularLimitCubic` is strictly increasing on `[1, ∞)`, ensuring uniqueness of its positive
equilibrium root. -/
theorem singularLimitCubic_strictMonoOn : StrictMonoOn singularLimitCubic (Ici 1) := by
  intro u hu v hv huv
  simp only [mem_Ici] at hu hv
  rw [singularLimitCubic_apply, singularLimitCubic_apply]
  have hdiff : v ^ 3 - v - (u ^ 3 - u) = (v - u) * (v ^ 2 + v * u + u ^ 2 - 1) := by ring
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hquad : 0 < v ^ 2 + v * u + u ^ 2 - 1 := by nlinarith
  have hprod : 0 < (v - u) * (v ^ 2 + v * u + u ^ 2 - 1) := mul_pos hvu hquad
  linarith

/-- Existence and uniqueness of the singular-limit root `u* ∈ (1.3247, 1.3248)` of
`u³ - u - 1 = 0` matching the plateau value `1.3247` reported in Remark 3.1 (line 147). -/
theorem exists_singularLimitRoot_Ioo :
    ∃! u : ℝ, u ∈ Ici (1 : ℝ) ∧ singularLimitCubic u = 0 ∧
      u ∈ Ioo (1.3247 : ℝ) (1.3248 : ℝ) := by
  have hlo : singularLimitCubic (1.3247 : ℝ) < 0 := by
    rw [singularLimitCubic_apply]
    norm_num
  have hhi : 0 < singularLimitCubic (1.3248 : ℝ) := by
    rw [singularLimitCubic_apply]
    norm_num
  have hcont : ContinuousOn singularLimitCubic (Icc (1.3247 : ℝ) (1.3248 : ℝ)) := by
    unfold singularLimitCubic
    fun_prop
  obtain ⟨u, hu_mem, hu_zero⟩ := intermediate_value_Icc (by norm_num) hcont ⟨hlo.le, hhi.le⟩
  have hu_gt : (1.3247 : ℝ) < u := lt_of_le_of_ne hu_mem.1 fun h ↦ by linarith [h ▸ hlo]
  have hu_lt : u < (1.3248 : ℝ) := lt_of_le_of_ne hu_mem.2 fun h ↦ by linarith [h ▸ hhi]
  have hu_Ici : u ∈ Ici (1 : ℝ) := by
    simp only [mem_Ici]
    linarith
  refine ⟨u, ⟨hu_Ici, hu_zero, ⟨hu_gt, hu_lt⟩⟩, ?_⟩
  rintro v ⟨hv_Ici, hv_zero, _⟩
  exact singularLimitCubic_strictMonoOn.injOn hv_Ici hu_Ici (hv_zero.trans hu_zero.symm)

end Papers.arxiv_2205_15910
