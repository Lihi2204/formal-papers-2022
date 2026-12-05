module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, Yurii
   Kolomoitsev, "Spline Representation and Redundancies of One-Dimensional ReLU Neural Network
   Models", arXiv:2207.14609, https://arxiv.org/abs/2207.14609. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.FreeKnotSpline
public import PaperLib.Topology.PL.Algebra
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Geometry.Neuromanifold.Activation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.Basic

/-!
# Continuous Piecewise Linear Spline Carriers for One-Dimensional ReLU Networks

This module defines the continuous piecewise linear (CPL) spline carriers studied in Plonka, Riebe,
and Kolomoitsev (`arXiv:2207.14609`), built on top of `FreeKnotSpline.relu`, `Matrix`,
`derivWithin`, `TauCeti.IsPiecewiseAffineOn`, `TauCeti.IsPLOn`, and
`TauCeti.Neuromanifold.reluActivation`:

1. Componentwise ReLU `reluVec`, positive/non-negative diagonal scaling identities, and affine ReLU
   decomposition `relu_affine_decomp`.
2. Truncated-power CPL splines `cplSplineEval` and spaces `cplSplineSpace N` ($\Sigma_N$ on
   $\mathbb{R}$), global piecewise-affine regularity (`TauCeti.IsPiecewiseAffineOn` and
   `TauCeti.IsPLOn`), open knot cells `knotCell`, and cumulative interval slopes `splineSlope`
   ($\mu_\nu$) and intercepts `splineIntercept` ($\eta_\nu$).
3. Intrinsic one-sided derivatives `rightSlope` ($\partial_+ f$), `leftSlope` ($\partial_- f$),
   `slopeJump`, active breakpoints `IsActiveBreakpoint` (`¬ DifferentiableAt ℝ f z`) and
   `activeBreakpointSet`, uniqueness of active spline representations, and asymptotic affine limits
   at $-\infty$.

## Main declarations

* `Papers.arxiv_2207_14609.cplSplineEval`, `Papers.arxiv_2207_14609.cplSplineSpace`,
  `Papers.arxiv_2207_14609.isPiecewiseAffineOn_cplSplineEval`,
  `Papers.arxiv_2207_14609.isPLOn_cplSplineEval`
* `Papers.arxiv_2207_14609.knotCell`, `Papers.arxiv_2207_14609.splineSlope`,
  `Papers.arxiv_2207_14609.splineIntercept`, `Papers.arxiv_2207_14609.rightSlope`,
  `Papers.arxiv_2207_14609.leftSlope`, `Papers.arxiv_2207_14609.slopeJump`
* `Papers.arxiv_2207_14609.IsActiveBreakpoint`, `Papers.arxiv_2207_14609.activeBreakpointSet`,
  `Papers.arxiv_2207_14609.cplSplineEval_active_unique`

## Source correspondence

* `Relu_spline.tex`, lines 161–208: `\label{sp}`, $\sigma$, $\Sigma_N$, and active breakpoints.
* `Relu_spline.tex`, lines 350–380, 990–996: Cell slopes $\mu_\nu$, intercepts $\eta_\nu$, and
  asymptotic affine limits at $-\infty$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_14609

open FreeKnotSpline Matrix
open scoped Topology

/-! ### Componentwise ReLU and Scaling Identities -/

/-- Componentwise ReLU activation $\sigma : \mathbb{R}^n \to \mathbb{R}^n$ via
`TauCeti.Neuromanifold.reluActivation`. -/
noncomputable def reluVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  TauCeti.Neuromanifold.reluActivation () x

theorem reluVec_def {n : ℕ} (x : Fin n → ℝ) :
    reluVec x = TauCeti.Neuromanifold.reluActivation () x := by
  rfl

@[simp]
theorem reluVec_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    reluVec x i = relu (x i) := by
  simp [reluVec, TauCeti.Neuromanifold.reluActivation_apply, relu_def]

/-- ReLU matches the paper's $\max\{t, 0\}$ convention. -/
theorem relu_eq_max_zero (t : ℝ) : relu t = max t 0 := by
  rw [relu_def, max_comm]

/-- Positive diagonal scaling commutes with componentwise ReLU:
$\sigma(\mathbf{D}\mathbf{x}) = \mathbf{D}\sigma(\mathbf{x})$ for $d_i > 0$. -/
theorem reluVec_diagonal_mulVec_of_pos {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (x : Fin n → ℝ) :
    reluVec (Matrix.diagonal d *ᵥ x) = Matrix.diagonal d *ᵥ reluVec x := by
  ext i
  simp only [reluVec_apply, Matrix.mulVec_diagonal, relu_mul_of_pos (hd i)]

/-- Non-negative diagonal scaling commutes with componentwise ReLU. -/
theorem reluVec_diagonal_mulVec_of_nonneg {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    (x : Fin n → ℝ) :
    reluVec (Matrix.diagonal d *ᵥ x) = Matrix.diagonal d *ᵥ reluVec x := by
  ext i
  simp only [reluVec_apply, Matrix.mulVec_diagonal, relu_mul_of_nonneg (hd i)]

/-- Decomposition of $\sigma(a t + b)$ into linear plus normalized truncated-power form across the
three sign regimes $a > 0$, $a = 0$, and $a < 0$. -/
theorem relu_affine_decomp (a b t : ℝ) :
    relu (a * t + b) =
      (if a < 0 then a * t + b else if a = 0 then relu b else 0) +
        |a| * relu (t + b / a) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp only [ha, ↓reduceIte, abs_of_neg ha]
    have hdiv : a * (t + b / a) = a * t + b := by
      field_simp [ne_of_lt ha]
    by_cases ht : t + b / a ≤ 0
    · have hnonneg : 0 ≤ a * t + b := by
        rw [← hdiv]
        exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt ha) ht
      rw [relu_of_nonneg hnonneg, relu_of_nonpos ht]
      ring
    · push Not at ht
      have hneg : a * t + b ≤ 0 := by
        rw [← hdiv]
        exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (le_of_lt ht)
      rw [relu_of_nonpos hneg, relu_of_nonneg (le_of_lt ht)]
      field_simp [ne_of_lt ha]
      ring
  · simp
  · simp only [not_lt_of_gt ha, ne_of_gt ha, ↓reduceIte, abs_of_pos ha, zero_add]
    have hdiv : a * (t + b / a) = a * t + b := by
      field_simp [ne_of_gt ha]
    rw [← hdiv, relu_mul_of_pos ha]

/-! ### Continuous Piecewise Linear (CPL) Splines $\Sigma_N$ on $\mathbb{R}$ -/

/-- Evaluation of a truncated-power CPL spline
$s(t) = q_1 t + q_0 + \sum_{k=1}^N \alpha_k \sigma(t - x_k)$. -/
noncomputable def cplSplineEval (q₁ q₀ : ℝ) {N : ℕ} (x α : Fin N → ℝ) (t : ℝ) : ℝ :=
  q₁ * t + q₀ + ∑ k : Fin N, α k * relu (t - x k)

theorem cplSplineEval_def (q₁ q₀ : ℝ) {N : ℕ} (x α : Fin N → ℝ) :
    cplSplineEval q₁ q₀ x α = fun t ↦ q₁ * t + q₀ + ∑ k : Fin N, α k * relu (t - x k) := by
  rfl

@[simp]
theorem cplSplineEval_apply (q₁ q₀ : ℝ) {N : ℕ} (x α : Fin N → ℝ) (t : ℝ) :
    cplSplineEval q₁ q₀ x α t = q₁ * t + q₀ + ∑ k : Fin N, α k * relu (t - x k) := by
  rfl

/-- Global continuity of any CPL spline function. -/
theorem continuous_cplSplineEval (q₁ q₀ : ℝ) {N : ℕ} (x α : Fin N → ℝ) :
    Continuous (cplSplineEval q₁ q₀ x α) := by
  rw [cplSplineEval_def]
  fun_prop [continuous_relu]

/-- The CPL spline model $\Sigma_N$ of continuous piecewise linear functions on $\mathbb{R}$ with
at most $N$ strictly ordered knots. -/
def cplSplineSpace (N : ℕ) : Set (ℝ → ℝ) :=
  {s | ∃ (q₁ q₀ : ℝ) (x α : Fin N → ℝ), StrictMono x ∧ s = cplSplineEval q₁ q₀ x α}

theorem cplSplineSpace_def (N : ℕ) :
    cplSplineSpace N =
      {s | ∃ (q₁ q₀ : ℝ) (x α : Fin N → ℝ), StrictMono x ∧ s = cplSplineEval q₁ q₀ x α} := by
  rfl

@[simp]
theorem mem_cplSplineSpace_iff {N : ℕ} {s : ℝ → ℝ} :
    s ∈ cplSplineSpace N ↔
      ∃ (q₁ q₀ : ℝ) (x α : Fin N → ℝ), StrictMono x ∧ s = cplSplineEval q₁ q₀ x α := by
  rfl

/-- Padding strictly ordered knots from $M \le N$ to $N$ with zero coefficients preserves
evaluation, showing $\Sigma_M \subseteq \Sigma_N$. -/
theorem cplSplineSpace_mono {M N : ℕ} (hMN : M ≤ N) :
    cplSplineSpace M ⊆ cplSplineSpace N := by
  rintro s ⟨q₁, q₀, x, α, hx, rfl⟩
  let base : ℝ := if hM : 0 < M then x ⟨M - 1, by omega⟩ else 0
  let x' : Fin N → ℝ := fun k ↦
    if hk : k.val < M then x ⟨k.val, hk⟩ else base + ((k.val - M + 1 : ℕ) : ℝ)
  let α' : Fin N → ℝ := fun k ↦ if hk : k.val < M then α ⟨k.val, hk⟩ else 0
  refine ⟨q₁, q₀, x', α', ?_, ?_⟩
  · intro i j hij
    change x' i < x' j
    by_cases hj : j.val < M
    · have hi : i.val < M := lt_trans hij hj
      simp only [x', hi, hj, ↓reduceDIte]
      exact hx hij
    · by_cases hi : i.val < M
      · simp only [x', hi, hj, ↓reduceDIte]
        have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hi
        have hle : x ⟨i.val, hi⟩ ≤ base := by
          simp only [base, hM, ↓reduceDIte]
          exact hx.monotone (Fin.mk_le_mk.mpr (by omega))
        have hpos : (0 : ℝ) < ((j.val - M + 1 : ℕ) : ℝ) := by positivity
        linarith
      · simp only [x', hi, hj, ↓reduceDIte]
        have hlt : i.val - M + 1 < j.val - M + 1 := by omega
        have hcast : ((i.val - M + 1 : ℕ) : ℝ) < ((j.val - M + 1 : ℕ) : ℝ) := by
          exact_mod_cast hlt
        linarith
  · ext t
    simp only [cplSplineEval_apply]
    congr 1
    have hsplit : (∑ k : Fin N, α' k * relu (t - x' k)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < M), α' k * relu (t - x' k) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N ↦ k.val < M)]
      have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k.val < M),
          α' k * relu (t - x' k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp [α', hk]
      rw [hzero, add_zero]
    rw [hsplit]
    refine Finset.sum_bij (fun (k : Fin M) _ ↦ (⟨k.val, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro k _
      simp [k.isLt]
    · intro i _ j _ hij
      exact Fin.ext (Fin.mk.inj hij)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.val, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro k _
      simp [α', x', k.isLt]

/-! ### Open Knot Cells and Interval Slope/Intercept Formulas -/

/-- The $\nu$-th open cell $(x_\nu, x_{\nu+1})$ determined by knots $x_1 < \dots < x_N$ with
conventions $x_0 = -\infty$ and $x_{N+1} = +\infty$. -/
def knotCell {N : ℕ} (x : Fin N → ℝ) (ν : Fin (N + 1)) : Set ℝ :=
  {t : ℝ | (∀ k : Fin N, k.val < ν.val → x k < t) ∧ (∀ k : Fin N, ν.val ≤ k.val → t < x k)}

theorem knotCell_def {N : ℕ} (x : Fin N → ℝ) (ν : Fin (N + 1)) :
    knotCell x ν =
      {t : ℝ | (∀ k : Fin N, k.val < ν.val → x k < t) ∧ (∀ k : Fin N, ν.val ≤ k.val → t < x k)} :=
  by rfl

@[simp]
theorem mem_knotCell_iff {N : ℕ} {x : Fin N → ℝ} {ν : Fin (N + 1)} {t : ℝ} :
    t ∈ knotCell x ν ↔
      (∀ k : Fin N, k.val < ν.val → x k < t) ∧ (∀ k : Fin N, ν.val ≤ k.val → t < x k) := by
  rfl

theorem knotCell_zero_of_pos {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ} (hx : Monotone x) :
    knotCell x 0 = Set.Iio (x ⟨0, hN⟩) := by
  ext t
  simp only [mem_knotCell_iff, Fin.val_zero, Nat.not_lt_zero, false_implies, implies_true,
    true_and, Nat.zero_le, Set.mem_Iio]
  constructor
  · intro h
    exact h ⟨0, hN⟩ trivial
  · intro ht k _
    exact lt_of_lt_of_le ht (hx (Fin.mk_le_mk.mpr (Nat.zero_le _)))

theorem knotCell_last_of_pos {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ} (hx : Monotone x) :
    knotCell x (Fin.last N) = Set.Ioi (x ⟨N - 1, by omega⟩) := by
  ext t
  simp only [mem_knotCell_iff, Fin.val_last, Set.mem_Ioi]
  constructor
  · intro h
    exact h.1 ⟨N - 1, by omega⟩ (by omega)
  · intro ht
    refine ⟨fun k _ ↦ lt_of_le_of_lt (hx (Fin.mk_le_mk.mpr (by omega))) ht, fun k hk ↦ ?_⟩
    omega

theorem knotCell_interior {N : ℕ} {x : Fin N → ℝ} (hx : Monotone x) {ν : Fin (N + 1)}
    (h0 : 0 < ν.val) (hN : ν.val < N) :
    knotCell x ν = Set.Ioo (x ⟨ν.val - 1, by omega⟩) (x ⟨ν.val, hN⟩) := by
  ext t
  simp only [mem_knotCell_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1 ⟨ν.val - 1, by omega⟩ (Nat.sub_lt h0 Nat.one_pos), h2 ⟨ν.val, hN⟩ le_rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ lt_of_lt_of_le h2 (hx (Fin.mk_le_mk.mpr hk))⟩
    exact lt_of_le_of_lt (hx (Fin.mk_le_mk.mpr (by omega))) h1

theorem knot_notMem_knotCell {N : ℕ} (x : Fin N → ℝ) (ν : Fin (N + 1)) (k : Fin N) :
    x k ∉ knotCell x ν := by
  rintro ⟨h1, h2⟩
  by_cases hk : k.val < ν.val
  · exact lt_irrefl _ (h1 k hk)
  · exact lt_irrefl _ (h2 k (Nat.not_lt.mp hk))

theorem disjoint_knotCell {N : ℕ} (x : Fin N → ℝ) {ν₁ ν₂ : Fin (N + 1)} (hne : ν₁ ≠ ν₂) :
    Disjoint (knotCell x ν₁) (knotCell x ν₂) := by
  rw [Set.disjoint_left]
  intro t ht1 ht2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hk : ν₁.val < N := lt_of_lt_of_le hlt (Nat.le_of_lt_succ ν₂.isLt)
    exact lt_asymm (ht1.2 ⟨ν₁.val, hk⟩ le_rfl) (ht2.1 ⟨ν₁.val, hk⟩ hlt)
  · have hk : ν₂.val < N := lt_of_lt_of_le hgt (Nat.le_of_lt_succ ν₁.isLt)
    exact lt_asymm (ht2.2 ⟨ν₂.val, hk⟩ le_rfl) (ht1.1 ⟨ν₂.val, hk⟩ hgt)

/-- Cumulative slope $\mu_\nu = c + \sum_{\ell=1}^\nu \alpha_\ell$ on the $\nu$-th cell. -/
def splineSlope (c : ℝ) {N : ℕ} (α : Fin N → ℝ) (ν : Fin (N + 1)) : ℝ :=
  c + ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < ν.val), α k

theorem splineSlope_def (c : ℝ) {N : ℕ} (α : Fin N → ℝ) (ν : Fin (N + 1)) :
    splineSlope c α ν = c + ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < ν.val), α k := by
  rfl

@[simp]
theorem splineSlope_zero (c : ℝ) {N : ℕ} (α : Fin N → ℝ) :
    splineSlope c α 0 = c := by
  simp [splineSlope]

@[simp]
theorem splineSlope_succ (c : ℝ) {N : ℕ} (α : Fin N → ℝ) (k : Fin N) :
    splineSlope c α k.succ = splineSlope c α k.castSucc + α k := by
  simp only [splineSlope, Fin.val_succ, Fin.val_castSucc]
  have hfilt : Finset.univ.filter (fun j : Fin N ↦ j.val < k.val + 1) =
      insert k (Finset.univ.filter (fun j : Fin N ↦ j.val < k.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp)]
  ring

/-- Cumulative intercept $\eta_\nu = b - \sum_{\ell=1}^\nu \alpha_\ell x_\ell$ on the $\nu$-th
cell. -/
def splineIntercept (b : ℝ) {N : ℕ} (x α : Fin N → ℝ) (ν : Fin (N + 1)) : ℝ :=
  b - ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < ν.val), α k * x k

theorem splineIntercept_def (b : ℝ) {N : ℕ} (x α : Fin N → ℝ) (ν : Fin (N + 1)) :
    splineIntercept b x α ν =
      b - ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < ν.val), α k * x k := by
  rfl

@[simp]
theorem splineIntercept_zero (b : ℝ) {N : ℕ} (x α : Fin N → ℝ) :
    splineIntercept b x α 0 = b := by
  simp [splineIntercept]

@[simp]
theorem splineIntercept_succ (b : ℝ) {N : ℕ} (x α : Fin N → ℝ) (k : Fin N) :
    splineIntercept b x α k.succ = splineIntercept b x α k.castSucc - α k * x k := by
  simp only [splineIntercept, Fin.val_succ, Fin.val_castSucc]
  have hfilt : Finset.univ.filter (fun j : Fin N ↦ j.val < k.val + 1) =
      insert k (Finset.univ.filter (fun j : Fin N ↦ j.val < k.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp)]
  ring

/-- Affine evaluation formula $f(t) = \mu_\nu t + \eta_\nu$ whenever $x_k \le t$ for $k < \nu$ and
$t \le x_k$ for $k \ge \nu$. -/
theorem cplSplineEval_eq_affine_of_closedCell {N : ℕ} (c b : ℝ) (x α : Fin N → ℝ)
    (ν : Fin (N + 1)) {t : ℝ}
    (hlo : ∀ k : Fin N, k.val < ν.val → x k ≤ t)
    (hhi : ∀ k : Fin N, ν.val ≤ k.val → t ≤ x k) :
    cplSplineEval c b x α t = splineSlope c α ν * t + splineIntercept b x α ν := by
  rw [cplSplineEval_apply, splineSlope_def, splineIntercept_def]
  have hsplit : (∑ k : Fin N, α k * relu (t - x k)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < ν.val), α k * (t - x k) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N ↦ k.val < ν.val)]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ k.val < ν.val),
        α k * relu (t - x k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      rw [relu_of_nonpos (sub_nonpos.mpr (hhi k hk)), mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [relu_of_nonneg (sub_nonneg.mpr (hlo k hk))]
  rw [hsplit]
  have hlin : (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < ν.val), α k * (t - x k)) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < ν.val), α k) * t -
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < ν.val), α k * x k := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [hlin]
  ring

/-- Affine evaluation formula $f(t) = \mu_\nu t + \eta_\nu$ on the open cell `knotCell x ν`. -/
theorem cplSplineEval_eq_affine_on_knotCell {N : ℕ} (c b : ℝ) (x α : Fin N → ℝ)
    (ν : Fin (N + 1)) {t : ℝ} (ht : t ∈ knotCell x ν) :
    cplSplineEval c b x α t = splineSlope c α ν * t + splineIntercept b x α ν :=
  cplSplineEval_eq_affine_of_closedCell c b x α ν
    (fun k hk ↦ le_of_lt (ht.1 k hk)) (fun k hk ↦ le_of_lt (ht.2 k hk))

/-- Knot continuity identity $\mu_{\nu+1} x_\nu + \eta_{\nu+1} = \mu_\nu x_\nu + \eta_\nu$. -/
theorem splineSlope_mul_knot_add_intercept_succ (c b : ℝ) {N : ℕ} (x α : Fin N → ℝ) (k : Fin N) :
    splineSlope c α k.succ * x k + splineIntercept b x α k.succ =
      splineSlope c α k.castSucc * x k + splineIntercept b x α k.castSucc := by
  rw [splineSlope_succ, splineIntercept_succ]
  ring

theorem cplSplineEval_knot_eq_castSucc {N : ℕ} (c b : ℝ) {x : Fin N → ℝ} (hx : Monotone x)
    (α : Fin N → ℝ) (k : Fin N) :
    cplSplineEval c b x α (x k) =
      splineSlope c α k.castSucc * x k + splineIntercept b x α k.castSucc :=
  cplSplineEval_eq_affine_of_closedCell c b x α k.castSucc
    (fun _ hj ↦ hx (Fin.mk_le_mk.mpr (le_of_lt hj)))
    (fun _ hj ↦ hx (Fin.mk_le_mk.mpr hj))

theorem cplSplineEval_knot_eq_succ {N : ℕ} (c b : ℝ) {x : Fin N → ℝ} (hx : Monotone x)
    (α : Fin N → ℝ) (k : Fin N) :
    cplSplineEval c b x α (x k) =
      splineSlope c α k.succ * x k + splineIntercept b x α k.succ := by
  rw [cplSplineEval_knot_eq_castSucc c b hx α k, splineSlope_mul_knot_add_intercept_succ]

/-! ### Intrinsic One-Sided Derivatives, Active Breakpoints, and Asymptotic Limits -/

/-- Right-hand derivative $\partial_+ f(z)$ on $(z, \infty)$. -/
noncomputable def rightSlope (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  derivWithin f (Set.Ioi z) z

theorem rightSlope_def (f : ℝ → ℝ) (z : ℝ) :
    rightSlope f z = derivWithin f (Set.Ioi z) z := by
  rfl

/-- Left-hand derivative $\partial_- f(z)$ on $(-\infty, z)$. -/
noncomputable def leftSlope (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  derivWithin f (Set.Iio z) z

theorem leftSlope_def (f : ℝ → ℝ) (z : ℝ) :
    leftSlope f z = derivWithin f (Set.Iio z) z := by
  rfl

/-- Slope jump $\partial_+ f(z) - \partial_- f(z)$ at $z \in \mathbb{R}$. -/
noncomputable def slopeJump (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  rightSlope f z - leftSlope f z

theorem slopeJump_def (f : ℝ → ℝ) (z : ℝ) :
    slopeJump f z = rightSlope f z - leftSlope f z := by
  rfl

/-- Intrinsic active-breakpoint predicate: $z \in \mathbb{R}$ is an active breakpoint of $f$ iff
$f$ is not differentiable at $z$ (proved below to coincide on $\Sigma_N$ with $\alpha_k \neq 0$,
equivalently $\partial_+ f(z) \neq \partial_- f(z)$). -/
def IsActiveBreakpoint (f : ℝ → ℝ) (z : ℝ) : Prop :=
  ¬ DifferentiableAt ℝ f z

theorem isActiveBreakpoint_def (f : ℝ → ℝ) (z : ℝ) :
    IsActiveBreakpoint f z = ¬ DifferentiableAt ℝ f z := by
  rfl

@[simp]
theorem isActiveBreakpoint_iff (f : ℝ → ℝ) (z : ℝ) :
    IsActiveBreakpoint f z ↔ ¬ DifferentiableAt ℝ f z := by
  rfl

/-- Set of active breakpoints of $f : \mathbb{R} \to \mathbb{R}$. -/
def activeBreakpointSet (f : ℝ → ℝ) : Set ℝ :=
  {z : ℝ | IsActiveBreakpoint f z}

theorem activeBreakpointSet_def (f : ℝ → ℝ) :
    activeBreakpointSet f = {z : ℝ | IsActiveBreakpoint f z} := by
  rfl

@[simp]
theorem mem_activeBreakpointSet_iff {f : ℝ → ℝ} {z : ℝ} :
    z ∈ activeBreakpointSet f ↔ IsActiveBreakpoint f z := by
  rfl

private lemma hasDerivAt_affine (a b t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ a * u + b) a t := by
  simpa [mul_one] using ((hasDerivAt_id t).const_mul a).add_const b

private lemma hasDerivWithinAt_Ioi_relu_sub (x₀ z : ℝ) :
    HasDerivWithinAt (fun t ↦ relu (t - x₀)) (if x₀ ≤ z then 1 else 0) (Set.Ioi z) z := by
  by_cases hxz : x₀ ≤ z
  · simp only [hxz, ↓reduceIte]
    have hfun : (fun t ↦ relu (t - x₀)) =ᶠ[𝓝[Set.Ioi z] z] (fun t ↦ t - x₀) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact relu_of_nonneg (by linarith [Set.mem_Ioi.mp ht])
    exact ((hasDerivAt_id z).sub_const x₀).hasDerivWithinAt.congr_of_eventuallyEq hfun
      (relu_of_nonneg (sub_nonneg.mpr hxz))
  · simp only [hxz, ↓reduceIte]
    push Not at hxz
    have hfun : (fun t ↦ relu (t - x₀)) =ᶠ[𝓝[Set.Ioi z] z] (fun _ ↦ (0 : ℝ)) := by
      have hmem : Set.Iio x₀ ∈ 𝓝[Set.Ioi z] z :=
        nhdsWithin_le_nhds (Iio_mem_nhds hxz)
      filter_upwards [hmem] with t ht
      exact relu_of_nonpos (by linarith [Set.mem_Iio.mp ht])
    exact (hasDerivWithinAt_const z (Set.Ioi z) (0 : ℝ)).congr_of_eventuallyEq hfun
      (relu_of_nonpos (by linarith))

private lemma hasDerivWithinAt_Iio_relu_sub (x₀ z : ℝ) :
    HasDerivWithinAt (fun t ↦ relu (t - x₀)) (if x₀ < z then 1 else 0) (Set.Iio z) z := by
  by_cases hxz : x₀ < z
  · simp only [hxz, ↓reduceIte]
    have hfun : (fun t ↦ relu (t - x₀)) =ᶠ[𝓝[Set.Iio z] z] (fun t ↦ t - x₀) := by
      have hmem : Set.Ioi x₀ ∈ 𝓝[Set.Iio z] z :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hxz)
      filter_upwards [hmem] with t ht
      exact relu_of_nonneg (by linarith [Set.mem_Ioi.mp ht])
    exact ((hasDerivAt_id z).sub_const x₀).hasDerivWithinAt.congr_of_eventuallyEq hfun
      (relu_of_nonneg (by linarith))
  · simp only [hxz, ↓reduceIte]
    push Not at hxz
    have hfun : (fun t ↦ relu (t - x₀)) =ᶠ[𝓝[Set.Iio z] z] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact relu_of_nonpos (by linarith [Set.mem_Iio.mp ht])
    exact (hasDerivWithinAt_const z (Set.Iio z) (0 : ℝ)).congr_of_eventuallyEq hfun
      (relu_of_nonpos (sub_nonpos.mpr hxz))

/-- Exact right-hand derivative of a CPL spline at every $z \in \mathbb{R}$. -/
theorem hasDerivWithinAt_Ioi_cplSplineEval (q₁ q₀ : ℝ) {N : ℕ} (x α : Fin N → ℝ) (z : ℝ) :
    HasDerivWithinAt (cplSplineEval q₁ q₀ x α)
      (q₁ + ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ x k ≤ z), α k) (Set.Ioi z) z := by
  have h1 : HasDerivWithinAt (fun t : ℝ ↦ q₁ * t + q₀) q₁ (Set.Ioi z) z :=
    (hasDerivAt_affine q₁ q₀ z).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun t : ℝ ↦ ∑ k ∈ (Finset.univ : Finset (Fin N)),
      α k * relu (t - x k))
      (∑ k ∈ (Finset.univ : Finset (Fin N)), α k * (if x k ≤ z then 1 else 0)) (Set.Ioi z) z :=
    HasDerivWithinAt.fun_sum fun k _ ↦ (hasDerivWithinAt_Ioi_relu_sub (x k) z).const_mul (α k)
  have hsum : (∑ k : Fin N, α k * (if x k ≤ z then 1 else 0)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ x k ≤ z), α k := by
    simp [Finset.sum_filter]
  rw [cplSplineEval_def, ← hsum]
  exact h1.fun_add h2

/-- Exact left-hand derivative of a CPL spline at every $z \in \mathbb{R}$. -/
theorem hasDerivWithinAt_Iio_cplSplineEval (q₁ q₀ : ℝ) {N : ℕ} (x α : Fin N → ℝ) (z : ℝ) :
    HasDerivWithinAt (cplSplineEval q₁ q₀ x α)
      (q₁ + ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ x k < z), α k) (Set.Iio z) z := by
  have h1 : HasDerivWithinAt (fun t : ℝ ↦ q₁ * t + q₀) q₁ (Set.Iio z) z :=
    (hasDerivAt_affine q₁ q₀ z).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun t : ℝ ↦ ∑ k ∈ (Finset.univ : Finset (Fin N)),
      α k * relu (t - x k))
      (∑ k ∈ (Finset.univ : Finset (Fin N)), α k * (if x k < z then 1 else 0)) (Set.Iio z) z :=
    HasDerivWithinAt.fun_sum fun k _ ↦ (hasDerivWithinAt_Iio_relu_sub (x k) z).const_mul (α k)
  have hsum : (∑ k : Fin N, α k * (if x k < z then 1 else 0)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ x k < z), α k := by
    simp [Finset.sum_filter]
  rw [cplSplineEval_def, ← hsum]
  exact h1.fun_add h2

theorem rightSlope_cplSplineEval (q₁ q₀ : ℝ) {N : ℕ} (x α : Fin N → ℝ) (z : ℝ) :
    rightSlope (cplSplineEval q₁ q₀ x α) z =
      q₁ + ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ x k ≤ z), α k :=
  (hasDerivWithinAt_Ioi_cplSplineEval q₁ q₀ x α z).derivWithin (uniqueDiffWithinAt_Ioi z)

theorem leftSlope_cplSplineEval (q₁ q₀ : ℝ) {N : ℕ} (x α : Fin N → ℝ) (z : ℝ) :
    leftSlope (cplSplineEval q₁ q₀ x α) z =
      q₁ + ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ x k < z), α k :=
  (hasDerivWithinAt_Iio_cplSplineEval q₁ q₀ x α z).derivWithin (uniqueDiffWithinAt_Iio z)

/-- The slope jump of any sum of truncated powers at $z$ equals the sum of weights of knots equal
to $z$. -/
theorem slopeJump_cplSplineEval (q₁ q₀ : ℝ) {N : ℕ} (x α : Fin N → ℝ) (z : ℝ) :
    slopeJump (cplSplineEval q₁ q₀ x α) z =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ x k = z), α k := by
  rw [slopeJump_def, rightSlope_cplSplineEval, leftSlope_cplSplineEval]
  have hpart : Finset.univ.filter (fun k : Fin N ↦ x k ≤ z) =
      Finset.univ.filter (fun k : Fin N ↦ x k < z) ∪
        Finset.univ.filter (fun k : Fin N ↦ x k = z) := by
    ext k
    simp [le_iff_lt_or_eq]
  have hdisj : Disjoint (Finset.univ.filter (fun k : Fin N ↦ x k < z))
      (Finset.univ.filter (fun k : Fin N ↦ x k = z)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    exact ne_of_lt hk1 hk2
  rw [hpart, Finset.sum_union hdisj]
  ring

/-- For pairwise distinct knots, the slope jump at knot $x_k$ is $\alpha_k$. -/
@[simp]
theorem slopeJump_cplSplineEval_knot (q₁ q₀ : ℝ) {N : ℕ} {x : Fin N → ℝ}
    (hx : Function.Injective x) (α : Fin N → ℝ) (k : Fin N) :
    slopeJump (cplSplineEval q₁ q₀ x α) (x k) = α k := by
  rw [slopeJump_cplSplineEval]
  have hfilt : Finset.univ.filter (fun j : Fin N ↦ x j = x k) = {k} := by
    ext j
    simp [hx.eq_iff]
  rw [hfilt, Finset.sum_singleton]

theorem rightSlope_cplSplineEval_knot (q₁ q₀ : ℝ) {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x)
    (α : Fin N → ℝ) (k : Fin N) :
    rightSlope (cplSplineEval q₁ q₀ x α) (x k) = splineSlope q₁ α k.succ := by
  rw [rightSlope_cplSplineEval, splineSlope_def]
  congr 1
  have hfilt : Finset.univ.filter (fun j : Fin N ↦ x j ≤ x k) =
      Finset.univ.filter (fun j : Fin N ↦ j.val < (k.succ).val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx.le_iff_le, Fin.val_succ,
      Fin.le_iff_val_le_val]
    omega
  rw [hfilt]

theorem leftSlope_cplSplineEval_knot (q₁ q₀ : ℝ) {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x)
    (α : Fin N → ℝ) (k : Fin N) :
    leftSlope (cplSplineEval q₁ q₀ x α) (x k) = splineSlope q₁ α k.castSucc := by
  rw [leftSlope_cplSplineEval, splineSlope_def]
  congr 1
  have hfilt : Finset.univ.filter (fun j : Fin N ↦ x j < x k) =
      Finset.univ.filter (fun j : Fin N ↦ j.val < (k.castSucc).val) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx.lt_iff_lt, Fin.val_castSucc]
    exact Fin.lt_def
  rw [hfilt]

/-- A CPL spline is differentiable at $z$ if and only if its slope jump at $z$ vanishes. -/
theorem differentiableAt_cplSplineEval_iff (q₁ q₀ : ℝ) {N : ℕ} (x α : Fin N → ℝ) (z : ℝ) :
    DifferentiableAt ℝ (cplSplineEval q₁ q₀ x α) z ↔
      slopeJump (cplSplineEval q₁ q₀ x α) z = 0 := by
  constructor
  · intro hd
    have h : HasDerivAt (cplSplineEval q₁ q₀ x α) (deriv (cplSplineEval q₁ q₀ x α) z) z :=
      hd.hasDerivAt
    have hr : rightSlope (cplSplineEval q₁ q₀ x α) z = deriv (cplSplineEval q₁ q₀ x α) z :=
      (h.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ioi z)
    have hl : leftSlope (cplSplineEval q₁ q₀ x α) z = deriv (cplSplineEval q₁ q₀ x α) z :=
      (h.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Iio z)
    rw [slopeJump_def, hr, hl, sub_self]
  · intro hjump
    let Lval : ℝ := q₁ + ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ x k < z), α k
    have hr0 := hasDerivWithinAt_Ioi_cplSplineEval q₁ q₀ x α z
    have hl : HasDerivWithinAt (cplSplineEval q₁ q₀ x α) Lval (Set.Iio z) z :=
      hasDerivWithinAt_Iio_cplSplineEval q₁ q₀ x α z
    have heq : q₁ + (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ x k ≤ z), α k) = Lval := by
      have h1 := rightSlope_cplSplineEval q₁ q₀ x α z
      have h2 := leftSlope_cplSplineEval q₁ q₀ x α z
      rw [slopeJump_def, h1, h2, sub_eq_zero] at hjump
      exact hjump
    have hr : HasDerivWithinAt (cplSplineEval q₁ q₀ x α) Lval (Set.Ioi z) z := heq ▸ hr0
    have hIci : HasDerivWithinAt (cplSplineEval q₁ q₀ x α) Lval (Set.Ici z) z := hr.Ici_of_Ioi
    have hIic : HasDerivWithinAt (cplSplineEval q₁ q₀ x α) Lval (Set.Iic z) z := hl.Iic_of_Iio
    have hall : HasDerivWithinAt (cplSplineEval q₁ q₀ x α) Lval Set.univ z := by
      rw [← Set.Iic_union_Ici (a := z)]
      exact hIic.union hIci
    exact (hasDerivWithinAt_univ.mp hall).differentiableAt

/-- Intrinsic equivalence: $z$ is an active breakpoint of `cplSplineEval q₁ q₀ x α` iff its slope
jump at $z$ is nonzero. -/
theorem isActiveBreakpoint_cplSplineEval_iff_slopeJump (q₁ q₀ : ℝ) {N : ℕ} (x α : Fin N → ℝ)
    (z : ℝ) :
    IsActiveBreakpoint (cplSplineEval q₁ q₀ x α) z ↔
      slopeJump (cplSplineEval q₁ q₀ x α) z ≠ 0 := by
  rw [isActiveBreakpoint_iff, differentiableAt_cplSplineEval_iff]

/-- For pairwise distinct knots $x_k$, $z$ is an active breakpoint of `cplSplineEval q₁ q₀ x α`
iff $z = x_k$ for some $k$ with $\alpha_k \neq 0$ (matching `Relu_spline.tex` line 208). -/
theorem isActiveBreakpoint_cplSplineEval_iff {N : ℕ} (q₁ q₀ : ℝ) {x : Fin N → ℝ}
    (hx : Function.Injective x) (α : Fin N → ℝ) (z : ℝ) :
    IsActiveBreakpoint (cplSplineEval q₁ q₀ x α) z ↔ ∃ k : Fin N, x k = z ∧ α k ≠ 0 := by
  rw [isActiveBreakpoint_cplSplineEval_iff_slopeJump]
  by_cases hmem : ∃ k : Fin N, x k = z
  · rcases hmem with ⟨k, rfl⟩
    rw [slopeJump_cplSplineEval_knot q₁ q₀ hx α k]
    constructor
    · intro hne
      exact ⟨k, rfl, hne⟩
    · rintro ⟨j, hj, hne⟩
      rcases hx hj with rfl
      exact hne
  · push Not at hmem
    rw [slopeJump_cplSplineEval]
    have hempty : Finset.univ.filter (fun k : Fin N ↦ x k = z) = ∅ := by
      ext k
      simp [hmem k]
    rw [hempty, Finset.sum_empty]
    simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
    intro k hk
    exact False.elim (hmem k hk)

/-- The active breakpoint set of `cplSplineEval q₁ q₀ x α` with injective knots equals the image of
the nonzero-weight indices. -/
theorem activeBreakpointSet_cplSplineEval {N : ℕ} (q₁ q₀ : ℝ) {x : Fin N → ℝ}
    (hx : Function.Injective x) (α : Fin N → ℝ) :
    activeBreakpointSet (cplSplineEval q₁ q₀ x α) = x '' {k : Fin N | α k ≠ 0} := by
  ext z
  simp only [mem_activeBreakpointSet_iff, isActiveBreakpoint_cplSplineEval_iff q₁ q₀ hx α z,
    Set.mem_image, Set.mem_ofPred_eq]
  tauto

/-- Every function in $\Sigma_N$ has finite active breakpoint set of cardinality at most $N$. -/
theorem natCard_activeBreakpointSet_le_of_mem_cplSplineSpace {N : ℕ} {f : ℝ → ℝ}
    (hf : f ∈ cplSplineSpace N) :
    (activeBreakpointSet f).Finite ∧ Set.ncard (activeBreakpointSet f) ≤ N := by
  rcases hf with ⟨q₁, q₀, x, α, hx, rfl⟩
  rw [activeBreakpointSet_cplSplineEval q₁ q₀ hx.injective α]
  refine ⟨Set.toFinite _, ?_⟩
  calc
    Set.ncard (x '' {k : Fin N | α k ≠ 0}) ≤ Set.ncard {k : Fin N | α k ≠ 0} :=
      Set.ncard_image_le (Set.toFinite _)
    _ ≤ Set.ncard (Set.univ : Set (Fin N)) := Set.ncard_le_ncard (Set.subset_univ _)
    _ = N := by simp

/-- On $(-\infty, x_0]$, `cplSplineEval q₁ q₀ x α` reduces to $q_1 t + q_0$. -/
theorem cplSplineEval_eq_affine_below {N : ℕ} (q₁ q₀ : ℝ) (x α : Fin N → ℝ) {t : ℝ}
    (ht : ∀ k : Fin N, t ≤ x k) :
    cplSplineEval q₁ q₀ x α t = q₁ * t + q₀ := by
  simpa using cplSplineEval_eq_affine_of_closedCell q₁ q₀ x α 0
    (fun k hk ↦ by simp at hk) (fun k _ ↦ ht k)

/-- Asymptotic slope formula $q_1 = \lim_{t \to -\infty} f'(t)$ (`\label{theo4.1}`, line 994). -/
theorem tendsto_deriv_cplSplineEval_atBot (q₁ q₀ : ℝ) {N : ℕ} (x α : Fin N → ℝ) :
    Filter.Tendsto (deriv (cplSplineEval q₁ q₀ x α)) Filter.atBot (𝓝 q₁) := by
  by_cases hN : N = 0
  · subst hN
    have hder : deriv (cplSplineEval q₁ q₀ x α) = fun _ ↦ q₁ := by
      ext t
      rw [show cplSplineEval q₁ q₀ x α = fun u ↦ q₁ * u + q₀ by ext u; simp [cplSplineEval]]
      exact (hasDerivAt_affine q₁ q₀ t).deriv
    exact hder ▸ tendsto_const_nhds
  · let B : ℝ := (Finset.univ.image x).min'
      ((Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩).image x)
    have hB : ∀ k : Fin N, B ≤ x k := fun k ↦
      Finset.min'_le _ _ (Finset.mem_image_of_mem x (Finset.mem_univ k))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_lt_atBot B] with t ht
    have hloc : cplSplineEval q₁ q₀ x α =ᶠ[𝓝 t] (fun u : ℝ ↦ q₁ * u + q₀) := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      exact cplSplineEval_eq_affine_below q₁ q₀ x α fun k ↦ le_of_lt (lt_of_lt_of_le hu (hB k))
    exact ((hasDerivAt_affine q₁ q₀ t).congr_of_eventuallyEq hloc).deriv.symm

/-- Asymptotic intercept formula $q_0 = \lim_{t \to -\infty} (f(t) - q_1 t)$
(`\label{theo4.1}`, line 994). -/
theorem tendsto_sub_mul_cplSplineEval_atBot (q₁ q₀ : ℝ) {N : ℕ} (x α : Fin N → ℝ) :
    Filter.Tendsto (fun t ↦ cplSplineEval q₁ q₀ x α t - q₁ * t) Filter.atBot (𝓝 q₀) := by
  by_cases hN : N = 0
  · subst hN
    have hfun : (fun t ↦ cplSplineEval q₁ q₀ x α t - q₁ * t) = fun _ ↦ q₀ := by
      ext t; simp [cplSplineEval]
    exact hfun ▸ tendsto_const_nhds
  · let B : ℝ := (Finset.univ.image x).min'
      ((Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩).image x)
    have hB : ∀ k : Fin N, B ≤ x k := fun k ↦
      Finset.min'_le _ _ (Finset.mem_image_of_mem x (Finset.mem_univ k))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_lt_atBot B] with t ht
    rw [cplSplineEval_eq_affine_below q₁ q₀ x α fun k ↦ le_of_lt (lt_of_lt_of_le ht (hB k))]
    ring

/-- Uniqueness of active CPL spline representations: two CPL splines with strictly ordered knots
and nonzero weights represent the same function iff their knot count, $q_1$, $q_0$, knots, and
weights all coincide. -/
theorem cplSplineEval_active_unique {M N : ℕ} {q₁ q₀ r₁ r₀ : ℝ} {x α : Fin M → ℝ}
    {y β : Fin N → ℝ} (hx : StrictMono x) (hy : StrictMono y) (hα : ∀ k, α k ≠ 0)
    (hβ : ∀ k, β k ≠ 0) (heq : cplSplineEval q₁ q₀ x α = cplSplineEval r₁ r₀ y β) :
    M = N ∧ q₁ = r₁ ∧ q₀ = r₀ ∧
      (∀ i : Fin M, ∀ j : Fin N, i.val = j.val → x i = y j ∧ α i = β j) := by
  have hq₁ : q₁ = r₁ := tendsto_nhds_unique
    (heq ▸ tendsto_deriv_cplSplineEval_atBot q₁ q₀ x α)
    (tendsto_deriv_cplSplineEval_atBot r₁ r₀ y β)
  have hq₀ : q₀ = r₀ := by
    have h1 := tendsto_sub_mul_cplSplineEval_atBot q₁ q₀ x α
    rw [heq, hq₁] at h1
    exact tendsto_nhds_unique h1 (tendsto_sub_mul_cplSplineEval_atBot r₁ r₀ y β)
  have hset : Set.range x = Set.range y := by
    have hA := activeBreakpointSet_cplSplineEval q₁ q₀ hx.injective α
    have hB := activeBreakpointSet_cplSplineEval r₁ r₀ hy.injective β
    have hunivA : {k : Fin M | α k ≠ 0} = Set.univ := by ext k; simp [hα k]
    have hunivB : {k : Fin N | β k ≠ 0} = Set.univ := by ext k; simp [hβ k]
    rw [hunivA, Set.image_univ] at hA; rw [hunivB, Set.image_univ] at hB
    rw [← hA, heq, hB]
  have hMN : M = N := by
    have hc1 : Set.ncard (Set.range x) = M := by
      rw [Set.ncard_range_of_injective hx.injective, Nat.card_fin]
    have hc2 : Set.ncard (Set.range y) = N := by
      rw [Set.ncard_range_of_injective hy.injective, Nat.card_fin]
    exact (hset ▸ hc1).symm.trans hc2
  subst hMN
  have hxy : x = y := (hx.range_inj_of_wellFoundedLT hy).mp hset
  subst hxy
  refine ⟨rfl, hq₁, hq₀, fun i j hij ↦ ?_⟩
  rcases Fin.ext hij with rfl
  refine ⟨rfl, ?_⟩
  have hj1 := slopeJump_cplSplineEval_knot q₁ q₀ hx.injective α i
  have hj2 := slopeJump_cplSplineEval_knot r₁ r₀ hx.injective β i
  exact (heq ▸ hj1).symm.trans hj2

private lemma isPiecewiseAffineOn_relu_sub (x₀ : ℝ) :
    TauCeti.IsPiecewiseAffineOn (fun t : ℝ ↦ relu (t - x₀)) Set.univ := by
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := Bool)
    (C := fun b ↦ if b then Set.Ici x₀ else Set.Iic x₀)
    (A := fun b ↦ if b then
        ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ x₀
      else ContinuousAffineMap.const ℝ ℝ 0)
    (fun b ↦ Bool.rec (TauCeti.isConvexPolyhedron_Iic x₀) (TauCeti.isConvexPolyhedron_Ici x₀) b)
    (fun t _ ↦ Set.mem_iUnion.mpr <| (le_total t x₀).elim
      (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)) ?_
  rintro (_ | _) t ⟨_, ht⟩
  · exact relu_of_nonpos (sub_nonpos.mpr ht)
  · exact relu_of_nonneg (sub_nonneg.mpr ht)

/-- Global `TauCeti.IsPiecewiseAffineOn` regularity of any CPL spline on $\mathbb{R}$. -/
theorem isPiecewiseAffineOn_cplSplineEval (q₁ q₀ : ℝ) {N : ℕ} (x α : Fin N → ℝ) :
    TauCeti.IsPiecewiseAffineOn (cplSplineEval q₁ q₀ x α) Set.univ := by
  have hid : TauCeti.IsPiecewiseAffineOn (fun t : ℝ ↦ t) Set.univ :=
    (ContinuousLinearMap.id ℝ ℝ).isPiecewiseAffineOn Set.univ
  have hlin : TauCeti.IsPiecewiseAffineOn (fun t : ℝ ↦ q₁ * t + q₀) Set.univ :=
    (hid.const_smul q₁).add TauCeti.isPiecewiseAffineOn_const
  have hsum : TauCeti.IsPiecewiseAffineOn
      (fun t : ℝ ↦ ∑ k ∈ (Finset.univ : Finset (Fin N)), α k * relu (t - x k)) Set.univ :=
    TauCeti.IsPiecewiseAffineOn.sum fun k _ ↦
      (isPiecewiseAffineOn_relu_sub (x k)).const_smul (α k)
  exact (hlin.add hsum).congr fun t _ ↦ rfl

/-- Global `TauCeti.IsPLOn` regularity of any CPL spline on $\mathbb{R}$. -/
theorem isPLOn_cplSplineEval (q₁ q₀ : ℝ) {N : ℕ} (x α : Fin N → ℝ) :
    TauCeti.IsPLOn (cplSplineEval q₁ q₀ x α) Set.univ :=
  (isPiecewiseAffineOn_cplSplineEval q₁ q₀ x α).isPLOn

end Papers.arxiv_2207_14609
