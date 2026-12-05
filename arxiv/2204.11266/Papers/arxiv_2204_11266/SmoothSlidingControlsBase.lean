module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "On differential
   inclusions arising from some discontinuous systems", arXiv:2204.11266v2,
   https://arxiv.org/abs/2204.11266. Copyright © 2022–2023 Alexander Fominyh, licensed under CC
   BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PiecewiseSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2204_11266.Basic
public import Papers.arxiv_2204_11266.VariationalReduction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Sliding-Mode Controls and Variational Problem 2

First part of the formalization of Section 7 of Alexander Fominyh, *"On differential inclusions
arising from some discontinuous systems"* (`arXiv:2204.11266v2`, `sl_m.tex`) under standard Lean
axioms.

## Main declarations

* **Hyperplane sliding surfaces and matrix equivalences**: `cRow`, `cRow_def`, `cRow_apply`,
  `hyperplaneSurface`, `hyperplaneSurface_def`, `hyperplaneSurface_apply`, `toMatrix`, `ofMatrix`,
  `matrixEquiv`, `matrixLinearEquiv`.
* **Smooth sliding-mode feedback profiles and controls**: `smoothProfile1`, `smoothProfile1_def`,
  `hasDerivAt_smoothProfile1`, `deriv_smoothProfile1`, `contDiff_smoothProfile1`,
  `smoothProfile2`, `smoothProfile2_def`, `smoothProfile2Deriv`, `smoothProfile2Deriv_def`,
  `hasDerivAt_smoothProfile2`, `deriv_smoothProfile2`, `contDiff_smoothProfile2`,
  `exists_smoothProfile2_c1_params`, `controlOfProfile`, `controlOfProfile_def`, `control1`,
  `control1_def`, `control1_eq`, `control2`, `control2_def`.
* **Residuals, variational functionals, and Problem 2 equivalence**: `hSmoothCoord`,
  `hSmooth1Coord`, `hSmooth2Coord`, `hUnswitchedCoord`, `phiSmooth`, `phiSmooth1`, `phiSmooth2`,
  `totalSmoothFunctional`, `totalSmoothFunctional1`, `totalSmoothFunctional2`, `IsProblem2Sol`,
  `IsProblem2Sol1`, `IsProblem2Sol2`, `totalSmoothFunctional_eq_zero_iff_isProblem2Sol`,
  `totalSmoothFunctional1_eq_zero_iff_isProblem2Sol1`,
  `totalSmoothFunctional2_eq_zero_iff_isProblem2Sol2`,
  `isGlobalMin_totalSmoothFunctional_iff_eq_zero`,
  `isGlobalMin_totalSmoothFunctional_iff_isProblem2Sol`.

## Source correspondence

* Section 7 (`arXiv:2204.11266v2`): hyperplane surface $s(x) = Cx - b$, smooth controls
  $u_i^{[1]}$ (`(7.1)`: `control1`) and $u_i^{[2]}$ (`(7.2)`: `control2`), $C^1$ parameter
  matching (`exists_smoothProfile2_c1_params`), Problem 2 (`IsProblem2Sol`), functionals
  $\varphi^{[1],[2]}$ and $I^{[1],[2]}$ (`(7.4)`: `totalSmoothFunctional`), and variational
  equivalence (`totalSmoothFunctional_eq_zero_iff_isProblem2Sol`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2204_11266

/-! ### 1. Hyperplane Surfaces, Matrix Equivalences, and Smooth Controls -/

section HyperplaneAndControls

/-- $i$-th row of a matrix $C \in \mathbb{R}^{m \times n}$ represented in
`EuclideanSpace ℝ (Fin m × Fin n)`, viewed as a vector in $\mathbb{R}^n$. -/
def cRow {m n : ℕ} (C : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ C (i, j))

/-- Definitional unfolding of `cRow`. -/
theorem cRow_def {m n : ℕ} (C : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin m) :
    cRow C i = WithLp.toLp 2 (fun j ↦ C (i, j)) := rfl

/-- Coordinate evaluation of `cRow`. -/
@[simp, grind =]
theorem cRow_apply {m n : ℕ} (C : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin m) (j : Fin n) :
    cRow C i j = C (i, j) := rfl

@[simp] theorem cRow_zero {m n : ℕ} (i : Fin m) :
    cRow (0 : EuclideanSpace ℝ (Fin m × Fin n)) i = 0 := rfl

@[simp] theorem cRow_add {m n : ℕ} (C₁ C₂ : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin m) :
    cRow (C₁ + C₂) i = cRow C₁ i + cRow C₂ i := rfl

@[simp] theorem cRow_sub {m n : ℕ} (C₁ C₂ : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin m) :
    cRow (C₁ - C₂) i = cRow C₁ i - cRow C₂ i := rfl

@[simp] theorem cRow_neg {m n : ℕ} (C : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin m) :
    cRow (-C) i = -cRow C i := rfl

@[simp] theorem cRow_smul {m n : ℕ} (r : ℝ) (C : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin m) :
    cRow (r • C) i = r • cRow C i := rfl

/-- Hyperplane sliding-surface map $s(x) = Cx - b \in \mathbb{R}^m$ with $i$-th component
$\langle C_i, x \rangle - b_i$. -/
noncomputable def hyperplaneSurface {m n : ℕ} (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ inner ℝ (cRow C i) x - b i)

/-- Definitional unfolding of `hyperplaneSurface`. -/
theorem hyperplaneSurface_def {m n : ℕ} (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    hyperplaneSurface C b x = WithLp.toLp 2 (fun i ↦ inner ℝ (cRow C i) x - b i) := rfl

/-- Coordinate evaluation of `hyperplaneSurface`. -/
@[simp, grind =]
theorem hyperplaneSurface_apply {m n : ℕ} (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    hyperplaneSurface C b x i = inner ℝ (cRow C i) x - b i := rfl

/-- Conversion from `EuclideanSpace ℝ (Fin m × Fin n)` to `Matrix (Fin m) (Fin n) ℝ`. -/
def toMatrix {m n : ℕ} (C : EuclideanSpace ℝ (Fin m × Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ C (i, j)

/-- Conversion from `Matrix (Fin m) (Fin n) ℝ` to `EuclideanSpace ℝ (Fin m × Fin n)`. -/
def ofMatrix {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) : EuclideanSpace ℝ (Fin m × Fin n) :=
  WithLp.toLp 2 fun p ↦ C p.1 p.2

/-- Definitional unfolding of `toMatrix`. -/
theorem toMatrix_def {m n : ℕ} (C : EuclideanSpace ℝ (Fin m × Fin n)) :
    toMatrix C = Matrix.of fun i j ↦ C (i, j) := rfl

/-- Definitional unfolding of `ofMatrix`. -/
theorem ofMatrix_def {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    ofMatrix C = WithLp.toLp 2 fun p ↦ C p.1 p.2 := rfl

/-- Entry evaluation of `toMatrix`. -/
@[simp, grind =]
theorem toMatrix_apply {m n : ℕ} (C : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin m) (j : Fin n) :
    toMatrix C i j = C (i, j) := rfl

/-- Entry evaluation of `ofMatrix`. -/
@[simp, grind =]
theorem ofMatrix_apply {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) (p : Fin m × Fin n) :
    ofMatrix C p = C p.1 p.2 := rfl

/-- Left inverse between `toMatrix` and `ofMatrix`. -/
@[simp] theorem toMatrix_ofMatrix {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    toMatrix (ofMatrix C) = C := by ext i j; simp

/-- Right inverse between `toMatrix` and `ofMatrix`. -/
@[simp] theorem ofMatrix_toMatrix {m n : ℕ} (C : EuclideanSpace ℝ (Fin m × Fin n)) :
    ofMatrix (toMatrix C) = C := by ext ⟨i, j⟩; simp

/-- Equivalence between `EuclideanSpace ℝ (Fin m × Fin n)` and `Matrix (Fin m) (Fin n) ℝ`. -/
def matrixEquiv (m n : ℕ) : EuclideanSpace ℝ (Fin m × Fin n) ≃ Matrix (Fin m) (Fin n) ℝ where
  toFun := toMatrix; invFun := ofMatrix
  left_inv := ofMatrix_toMatrix; right_inv := toMatrix_ofMatrix

/-- $\mathbb{R}$-linear equivalence between `EuclideanSpace ℝ (Fin m × Fin n)` and
`Matrix (Fin m) (Fin n) ℝ`. -/
def matrixLinearEquiv (m n : ℕ) :
    EuclideanSpace ℝ (Fin m × Fin n) ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun := toMatrix; invFun := ofMatrix
  left_inv := ofMatrix_toMatrix; right_inv := toMatrix_ofMatrix
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp

/-- Smooth scalar profile $\phi_1(s) = s \exp(-|s|)$ used in the exponential sliding-mode control.
-/
noncomputable def smoothProfile1 (s : ℝ) : ℝ := s * Real.exp (-|s|)

/-- Definitional unfolding of `smoothProfile1`. -/
theorem smoothProfile1_def (s : ℝ) : smoothProfile1 s = s * Real.exp (-|s|) := rfl

/-- Value of `smoothProfile1` at `0`. -/
@[simp] theorem smoothProfile1_zero : smoothProfile1 0 = 0 := by simp [smoothProfile1_def]

/-- Odd symmetry of `smoothProfile1`. -/
theorem smoothProfile1_neg (s : ℝ) : smoothProfile1 (-s) = -smoothProfile1 s := by
  simp [smoothProfile1_def, abs_neg]

/-- Derivative of `smoothProfile1` at every $s \in \mathbb{R}$. -/
theorem hasDerivAt_smoothProfile1 (s : ℝ) :
    HasDerivAt smoothProfile1 ((1 - |s|) * Real.exp (-|s|)) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hd : HasDerivAt (fun t : ℝ ↦ t * Real.exp t) (1 * Real.exp s + s * Real.exp s) s :=
      (hasDerivAt_id s).mul (Real.hasDerivAt_exp s)
    refine hd.congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hs] with t (ht : t < 0)
      rw [smoothProfile1_def, abs_of_neg ht, neg_neg]) |>.congr_deriv ?_
    rw [abs_of_neg hs, neg_neg]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, smoothProfile1_zero, sub_zero, smul_eq_mul, abs_zero, neg_zero,
      Real.exp_zero, mul_one]
    have hcont : ContinuousAt (fun t : ℝ ↦ Real.exp (-|t|)) 0 := by fun_prop
    refine (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ ↦ Real.exp (-|t|)) (𝓝[≠] 0) (𝓝 1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rw [smoothProfile1_def, inv_mul_cancel_left₀ ht]
  · have hd : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t))
        (1 * Real.exp (-s) + s * (-Real.exp (-s))) s :=
      (hasDerivAt_id s).mul (by simpa using (hasDerivAt_neg s).exp)
    refine hd.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hs] with t (ht : 0 < t)
      rw [smoothProfile1_def, abs_of_pos ht]) |>.congr_deriv ?_
    rw [abs_of_pos hs]; ring

/-- Explicit formula for `deriv smoothProfile1 s`. -/
theorem deriv_smoothProfile1 (s : ℝ) :
    deriv smoothProfile1 s = (1 - |s|) * Real.exp (-|s|) := (hasDerivAt_smoothProfile1 s).deriv

/-- Continuity of `smoothProfile1`. -/
theorem continuous_smoothProfile1 : Continuous smoothProfile1 := by
  rw [show smoothProfile1 = fun s : ℝ ↦ s * Real.exp (-|s|) from funext smoothProfile1_def]
  fun_prop

/-- Continuous differentiability ($C^1$) of `smoothProfile1` on $\mathbb{R}$. -/
theorem contDiff_smoothProfile1 : ContDiff ℝ 1 smoothProfile1 := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_smoothProfile1 s).differentiableAt, ?_⟩
  rw [show deriv smoothProfile1 = fun s : ℝ ↦ (1 - |s|) * Real.exp (-|s|) from
    funext deriv_smoothProfile1]
  fun_prop

/-- Piecewise polynomial/square-root scalar profile $\phi_2(\delta, k, e, f, s)$ used in the
second smooth sliding-mode control. -/
noncomputable def smoothProfile2 (δ k e f s : ℝ) : ℝ :=
  if s ≤ -δ then -k * Real.sqrt (-s)
  else if s ≤ δ then e * s ^ 3 + f * s else k * Real.sqrt s

/-- Definitional unfolding of `smoothProfile2`. -/
theorem smoothProfile2_def (δ k e f s : ℝ) :
    smoothProfile2 δ k e f s =
      if s ≤ -δ then -k * Real.sqrt (-s)
      else if s ≤ δ then e * s ^ 3 + f * s else k * Real.sqrt s := rfl

/-- Left branch of `smoothProfile2` for $s \le -\delta$. -/
theorem smoothProfile2_of_le_neg {δ k e f s : ℝ} (hs : s ≤ -δ) :
    smoothProfile2 δ k e f s = -k * Real.sqrt (-s) := by rw [smoothProfile2_def, ite_eq_left hs]

/-- Interior branch of `smoothProfile2` on $[-\delta, \delta]$ under $C^0$ boundary matching. -/
theorem smoothProfile2_of_Icc {δ k e f s : ℝ}
    (hval : e * δ ^ 3 + f * δ = k * Real.sqrt δ) (hs : s ∈ Set.Icc (-δ) δ) :
    smoothProfile2 δ k e f s = e * s ^ 3 + f * s := by
  rw [smoothProfile2_def]; split_ifs with h1 h2
  · rw [le_antisymm h1 hs.1]
    calc -k * Real.sqrt (- -δ) = -(k * Real.sqrt δ) := by rw [neg_neg]; ring
      _ = -(e * δ ^ 3 + f * δ) := by rw [hval]
      _ = e * (-δ) ^ 3 + f * (-δ) := by ring
  · rfl
  · exact absurd hs.2 h2

/-- Right branch of `smoothProfile2` for $\delta \le s$ under $C^0$ boundary matching. -/
theorem smoothProfile2_of_ge {δ k e f s : ℝ} (hδ : 0 < δ)
    (hval : e * δ ^ 3 + f * δ = k * Real.sqrt δ) (hs : δ ≤ s) :
    smoothProfile2 δ k e f s = k * Real.sqrt s := by
  rw [smoothProfile2_def]; split_ifs with h1 h2
  · linarith
  · rw [le_antisymm h2 hs]; exact hval
  · rfl

/-- Explicit derivative formula for `smoothProfile2`. -/
noncomputable def smoothProfile2Deriv (δ k e f s : ℝ) : ℝ :=
  if s ≤ -δ then k / (2 * Real.sqrt (-s))
  else if s ≤ δ then 3 * e * s ^ 2 + f else k / (2 * Real.sqrt s)

/-- Definitional unfolding of `smoothProfile2Deriv`. -/
theorem smoothProfile2Deriv_def (δ k e f s : ℝ) :
    smoothProfile2Deriv δ k e f s =
      if s ≤ -δ then k / (2 * Real.sqrt (-s))
      else if s ≤ δ then 3 * e * s ^ 2 + f else k / (2 * Real.sqrt s) := rfl

private lemma hasDerivAt_real_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * x ^ ((1 / 2 : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  rw [show (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) = Real.sqrt from
    funext fun t ↦ (Real.sqrt_eq_rpow t).symm] at hd
  refine hd.congr_deriv ?_
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  ring

private lemma hasDerivAt_neg_k_sqrt_neg {k s : ℝ} (hs : s < 0) :
    HasDerivAt (fun t : ℝ ↦ -k * Real.sqrt (-t)) (k / (2 * Real.sqrt (-s))) s := by
  refine (((hasDerivAt_real_sqrt (neg_pos.mpr hs)).comp s (hasDerivAt_neg s)).const_mul
    (-k)).congr_deriv ?_
  have hne : Real.sqrt (-s) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hs)).ne'
  field_simp [hne]

private lemma hasDerivAt_k_sqrt {k s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ k * Real.sqrt t) (k / (2 * Real.sqrt s)) s := by
  refine ((hasDerivAt_real_sqrt hs).const_mul k).congr_deriv ?_
  have hne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  field_simp [hne]

private lemma hasDerivAt_cubic_linear (e f s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ e * t ^ 3 + f * t) (3 * e * s ^ 2 + f) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ e * t ^ 3) (e * (3 * s ^ 2)) s := by
    simpa using (hasDerivAt_pow 3 s).const_mul e
  refine (h1.add ((hasDerivAt_id s).const_mul f)).congr_deriv ?_; ring

/-- Everywhere differentiability of `smoothProfile2` under the $C^1$ matching conditions. -/
theorem hasDerivAt_smoothProfile2 {δ k e f : ℝ} (hδ : 0 < δ)
    (hval : e * δ ^ 3 + f * δ = k * Real.sqrt δ)
    (hder : 3 * e * δ ^ 2 + f = k / (2 * Real.sqrt δ)) (s : ℝ) :
    HasDerivAt (smoothProfile2 δ k e f) (smoothProfile2Deriv δ k e f s) s := by
  rcases lt_trichotomy s (-δ) with hlt_neg | hs_neg | hgt_neg
  · rw [smoothProfile2Deriv_def, ite_eq_left hlt_neg.le]
    exact (hasDerivAt_neg_k_sqrt_neg (lt_trans hlt_neg (neg_lt_zero.mpr hδ))).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hlt_neg] with t (ht : t < -δ)
          exact smoothProfile2_of_le_neg ht.le)
  · rw [hs_neg, smoothProfile2Deriv_def, ite_eq_left le_rfl,
      ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := -δ)]
    refine HasDerivWithinAt.union
      ((hasDerivAt_neg_k_sqrt_neg (neg_lt_zero.mpr hδ)).hasDerivWithinAt.congr
        (fun t ht ↦ smoothProfile2_of_le_neg ht) (smoothProfile2_of_le_neg le_rfl)) ?_
    have hpoly := (hasDerivAt_cubic_linear e f (-δ)).hasDerivWithinAt (s := Ici (-δ) ∩ Iio δ)
    rw [show 3 * e * (-δ) ^ 2 + f = k / (2 * Real.sqrt (- -δ)) by
      rw [neg_neg, neg_sq]; exact hder] at hpoly
    exact (hpoly.congr (fun t ht ↦ smoothProfile2_of_Icc hval ⟨ht.1, ht.2.le⟩)
      (smoothProfile2_of_Icc hval ⟨le_rfl, (neg_lt_self_iff.mpr hδ).le⟩)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin (Ici (-δ)) (Iio_mem_nhds (neg_lt_self_iff.mpr hδ)))
  · rcases lt_trichotomy s δ with hlt_pos | hs_pos | hgt_pos
    · rw [smoothProfile2Deriv_def, ite_eq_right (not_le.mpr hgt_neg), ite_eq_left hlt_pos.le]
      exact (hasDerivAt_cubic_linear e f s).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hgt_neg hlt_pos] with t ht
        exact smoothProfile2_of_Icc hval ⟨ht.1.le, ht.2.le⟩)
    · rw [hs_pos] at hgt_neg ⊢
      rw [smoothProfile2Deriv_def, ite_eq_right (not_le.mpr hgt_neg), ite_eq_left le_rfl,
        ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := δ)]
      refine HasDerivWithinAt.union
        ((((hasDerivAt_cubic_linear e f δ).hasDerivWithinAt (s := Iic δ ∩ Ioi (-δ))).congr
          (fun t ht ↦ smoothProfile2_of_Icc hval ⟨ht.2.le, ht.1⟩)
          (smoothProfile2_of_Icc hval ⟨hgt_neg.le, le_rfl⟩)).mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin (Iic δ) (Ioi_mem_nhds hgt_neg))) ?_
      have hsq := (hasDerivAt_k_sqrt (k := k) hδ).hasDerivWithinAt (s := Ici δ)
      rw [← hder] at hsq
      exact hsq.congr (fun t ht ↦ smoothProfile2_of_ge hδ hval ht)
        (smoothProfile2_of_ge hδ hval le_rfl)
    · rw [smoothProfile2Deriv_def, ite_eq_right (not_le.mpr hgt_neg),
        ite_eq_right (not_le.mpr hgt_pos)]
      exact (hasDerivAt_k_sqrt (lt_trans hδ hgt_pos)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hgt_pos] with t (ht : δ < t)
        exact smoothProfile2_of_ge hδ hval ht.le)

/-- Explicit formula for `deriv (smoothProfile2 δ k e f) s` under the $C^1$ matching conditions.
-/
theorem deriv_smoothProfile2 {δ k e f : ℝ} (hδ : 0 < δ)
    (hval : e * δ ^ 3 + f * δ = k * Real.sqrt δ)
    (hder : 3 * e * δ ^ 2 + f = k / (2 * Real.sqrt δ)) (s : ℝ) :
    deriv (smoothProfile2 δ k e f) s = smoothProfile2Deriv δ k e f s :=
  (hasDerivAt_smoothProfile2 hδ hval hder s).deriv

/-- Continuity of `smoothProfile2Deriv δ k e f` under the $C^1$ derivative-matching condition. -/
theorem continuous_smoothProfile2Deriv {δ k e f : ℝ} (hδ : 0 < δ)
    (hder : 3 * e * δ ^ 2 + f = k / (2 * Real.sqrt δ)) :
    Continuous (smoothProfile2Deriv δ k e f) := by
  have hc_left : ContinuousOn (smoothProfile2Deriv δ k e f) (Iic (-δ)) :=
    ((continuousOn_const (c := k)).div
      ((continuousOn_const (c := (2 : ℝ))).mul (continuous_neg.continuousOn.sqrt))
      fun s (hs : s ≤ -δ) ↦ mul_ne_zero two_ne_zero
        (Real.sqrt_pos.mpr (neg_pos.mpr (lt_of_le_of_lt hs (neg_lt_zero.mpr hδ)))).ne').congr
      fun s (hs : s ≤ -δ) ↦ by
        change smoothProfile2Deriv δ k e f s = k / (2 * Real.sqrt (-s))
        rw [smoothProfile2Deriv_def, ite_eq_left hs]
  have hc_mid : ContinuousOn (smoothProfile2Deriv δ k e f) (Icc (-δ) δ) := by
    refine (by fun_prop : ContinuousOn (fun s : ℝ ↦ 3 * e * s ^ 2 + f) (Icc (-δ) δ)).congr
      fun s hs ↦ ?_
    rw [smoothProfile2Deriv_def]; split_ifs with h1 h2
    · rw [le_antisymm h1 hs.1]; dsimp only; rw [neg_neg, neg_sq]; exact hder.symm
    · rfl
    · exact absurd hs.2 h2
  have hc_right : ContinuousOn (smoothProfile2Deriv δ k e f) (Ici δ) := by
    refine ((continuousOn_const (c := k)).div
      ((continuousOn_const (c := (2 : ℝ))).mul continuous_id.continuousOn.sqrt)
      fun s (hs : δ ≤ s) ↦ mul_ne_zero two_ne_zero
        (Real.sqrt_pos.mpr (lt_of_lt_of_le hδ hs)).ne').congr
      fun s (hs : δ ≤ s) ↦ by
        change smoothProfile2Deriv δ k e f s = k / (2 * Real.sqrt s)
        rw [smoothProfile2Deriv_def]; split_ifs with h1 h2
        · linarith
        · rw [le_antisymm h2 hs]; exact hder
        · rfl
  rw [continuous_iff_continuousAt]; intro s
  rcases lt_trichotomy s (-δ) with h1 | hs_neg | h1
  · exact hc_left.continuousAt (Iic_mem_nhds h1)
  · rw [hs_neg, ← continuousWithinAt_univ, ← Iic_union_Ici]
    exact ContinuousWithinAt.union (hc_left (-δ) self_mem_Iic)
      ((hc_mid (-δ) (left_mem_Icc.mpr (neg_lt_self_iff.mpr hδ).le)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE (neg_lt_self_iff.mpr hδ)))
  · rcases lt_trichotomy s δ with h2 | hs_pos | h2
    · exact hc_mid.continuousAt (Icc_mem_nhds h1 h2)
    · rw [hs_pos] at h1 ⊢; rw [← continuousWithinAt_univ, ← Iic_union_Ici]
      exact ContinuousWithinAt.union
        ((hc_mid δ (right_mem_Icc.mpr h1.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE h1))
        (hc_right δ self_mem_Ici)
    · exact hc_right.continuousAt (Ici_mem_nhds h2)

/-- Continuous differentiability ($C^1$) of `smoothProfile2` on $\mathbb{R}$ under the $C^1$
matching conditions. -/
theorem contDiff_smoothProfile2 {δ k e f : ℝ} (hδ : 0 < δ)
    (hval : e * δ ^ 3 + f * δ = k * Real.sqrt δ)
    (hder : 3 * e * δ ^ 2 + f = k / (2 * Real.sqrt δ)) :
    ContDiff ℝ 1 (smoothProfile2 δ k e f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_smoothProfile2 hδ hval hder s).differentiableAt, ?_⟩
  rw [show deriv (smoothProfile2 δ k e f) = smoothProfile2Deriv δ k e f from
    funext (deriv_smoothProfile2 hδ hval hder)]
  exact continuous_smoothProfile2Deriv hδ hder

/-- Explicit parameters $(e, f)$ realizing the $C^1$ matching conditions of `smoothProfile2` for
any $\delta > 0$ and $k \in \mathbb{R}$. -/
theorem exists_smoothProfile2_c1_params {δ : ℝ} (hδ : 0 < δ) (k : ℝ) :
    let e : ℝ := -k / (4 * δ ^ 2 * Real.sqrt δ)
    let f : ℝ := 5 * k / (4 * Real.sqrt δ)
    e * δ ^ 3 + f * δ = k * Real.sqrt δ ∧ 3 * e * δ ^ 2 + f = k / (2 * Real.sqrt δ) := by
  intro e f
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have hsq_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  constructor
  · dsimp [e, f]; field_simp [hδ_ne, hsq_ne]; rw [Real.sq_sqrt hδ.le]; ring
  · dsimp [e, f]; field_simp [hδ_ne, hsq_ne]; ring

/-- Continuous differentiability ($C^1$) of `smoothProfile2` with canonical matched parameters. -/
theorem contDiff_smoothProfile2_canonical {δ : ℝ} (hδ : 0 < δ) (k : ℝ) :
    ContDiff ℝ 1 (smoothProfile2 δ k
      (-k / (4 * δ ^ 2 * Real.sqrt δ)) (5 * k / (4 * Real.sqrt δ))) :=
  have h := exists_smoothProfile2_c1_params hδ k
  contDiff_smoothProfile2 hδ h.1 h.2

/-- General sliding-mode feedback control $u_i(x, C, b) = -\alpha_i |x| \varphi(s_i(x))$ induced
by a scalar profile $\varphi : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def controlOfProfile {n m : ℕ} (α : Fin m → ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) : ℝ :=
  -α i * l1Norm x * φ (hyperplaneSurface C b x i)

/-- Definitional unfolding of `controlOfProfile`. -/
theorem controlOfProfile_def {n m : ℕ} (α : Fin m → ℝ) (φ : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    controlOfProfile α φ x C b i = -α i * l1Norm x * φ (hyperplaneSurface C b x i) := rfl

/-- First smooth sliding-mode feedback control
$u_i^{[1]}(x, C, b) = -\alpha_i |x| \phi_1(\langle C_i, x \rangle - b_i)$. -/
noncomputable def control1 {n m : ℕ} (α : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) : ℝ :=
  controlOfProfile α smoothProfile1 x C b i

/-- Definitional unfolding of `control1`. -/
theorem control1_def {n m : ℕ} (α : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    control1 α x C b i = controlOfProfile α smoothProfile1 x C b i := rfl

/-- Expanded formula for `control1`. -/
theorem control1_eq {n m : ℕ} (α : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    control1 α x C b i =
      -α i * l1Norm x * (inner ℝ (cRow C i) x - b i) *
        Real.exp (-|inner ℝ (cRow C i) x - b i|) := by
  rw [control1_def, controlOfProfile_def, smoothProfile1_def, hyperplaneSurface_apply]; ring

/-- Second smooth sliding-mode feedback control
$u_i^{[2]}(x, C, b) = -\alpha_i |x| \phi_2(\delta, k, e, f, \langle C_i, x \rangle - b_i)$. -/
noncomputable def control2 {n m : ℕ} (α : Fin m → ℝ) (δ k e f : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) : ℝ :=
  controlOfProfile α (smoothProfile2 δ k e f) x C b i

/-- Definitional unfolding of `control2`. -/
theorem control2_def {n m : ℕ} (α : Fin m → ℝ) (δ k e f : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    control2 α δ k e f x C b i = controlOfProfile α (smoothProfile2 δ k e f) x C b i := rfl

/-- Outer negative branch of `control2` when $s_i(x) \le -\delta$. -/
theorem control2_of_le_neg {n m : ℕ} (α : Fin m → ℝ) {δ k e f : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (i : Fin m) (hs : hyperplaneSurface C b x i ≤ -δ) :
    control2 α δ k e f x C b i =
      α i * l1Norm x * k * Real.sqrt (-hyperplaneSurface C b x i) := by
  rw [control2_def, controlOfProfile_def, smoothProfile2_of_le_neg hs]; ring

/-- Boundary-layer branch of `control2` when $-\delta \le s_i(x) \le \delta$. -/
theorem control2_of_Icc {n m : ℕ} (α : Fin m → ℝ) {δ k e f : ℝ}
    (hval : e * δ ^ 3 + f * δ = k * Real.sqrt δ) (x : EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) (i : Fin m)
    (hs : hyperplaneSurface C b x i ∈ Set.Icc (-δ) δ) :
    control2 α δ k e f x C b i =
      -α i * l1Norm x *
        (e * hyperplaneSurface C b x i ^ 3 + f * hyperplaneSurface C b x i) := by
  rw [control2_def, controlOfProfile_def, smoothProfile2_of_Icc hval hs]

/-- Outer positive branch of `control2` when $\delta \le s_i(x)$. -/
theorem control2_of_ge {n m : ℕ} (α : Fin m → ℝ) {δ k e f : ℝ} (hδ : 0 < δ)
    (hval : e * δ ^ 3 + f * δ = k * Real.sqrt δ) (x : EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) (i : Fin m)
    (hs : δ ≤ hyperplaneSurface C b x i) :
    control2 α δ k e f x C b i =
      -α i * l1Norm x * k * Real.sqrt (hyperplaneSurface C b x i) := by
  rw [control2_def, controlOfProfile_def, smoothProfile2_of_ge hδ hval hs]; ring

end HyperplaneAndControls

/-! ### 2. Problem 2, Residuals, and Variational Equivalence -/

section Problem2AndFunctionals

private lemma eq_zero_on_Icc_of_int_eq_zero {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t) (hf_int : IntervalIntegrable f volume 0 T)
    (hf_right : ∀ t ∈ Set.Ico 0 T, ContinuousWithinAt f (Set.Ico t T) t)
    (hf_left : ContinuousWithinAt f (Set.Ioc 0 T) T) (hf_zero : ∫ t in (0 : ℝ)..T, f t = 0) :
    ∀ t ∈ Set.Icc 0 T, f t = 0 := by
  have hae : ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 T)), f τ = 0 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
      (ae_restrict_of_forall_mem measurableSet_Ioc
        fun t ht ↦ hf_nn t (Set.Ioc_subset_Icc_self ht)) hf_int).mp hf_zero
  have hex_zero : ∀ a b : ℝ, a < b → Set.Ioo a b ⊆ Set.Icc 0 T → ∃ τ ∈ Set.Ioo a b, f τ = 0 := by
    intro a b hab hsub; by_contra hnone; push Not at hnone
    have hle := measure_mono (s := Set.Ioo a b) (t := {t | f t ≠ 0})
      (μ := volume.restrict (Set.Icc 0 T)) fun τ hτ ↦ hnone τ hτ
    rw [ae_iff.mp hae, nonpos_iff_eq_zero, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left hsub] at hle
    exact (Real.volume_Ioo ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hle
  intro t ht; by_contra hne
  have hpos : 0 < f t := lt_of_le_of_ne (hf_nn t ht) (Ne.symm hne)
  rcases eq_or_lt_of_le ht.2 with htT | htlt
  · rw [htT] at hne hpos
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hf_left (f T) hpos
    obtain ⟨τ, hτ, hfτ⟩ := hex_zero (max 0 (T - δ)) T (max_lt hT (sub_lt_self T hδ))
      (fun τ hτ ↦ ⟨(le_max_left 0 _).trans hτ.1.le, hτ.2.le⟩)
    have hlt := hball ⟨lt_of_le_of_lt (le_max_left 0 _) hτ.1, hτ.2.le⟩
      (abs_sub_lt_iff.mpr ⟨by linarith [hτ.2], by linarith [le_max_right 0 (T - δ), hτ.1]⟩)
    rw [hfτ, dist_zero_left, Real.norm_eq_abs, abs_of_pos hpos] at hlt; exact lt_irrefl _ hlt
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp
      (hf_right t ⟨ht.1, htlt⟩) (f t) hpos
    obtain ⟨τ, hτ, hfτ⟩ := hex_zero t (min T (t + δ)) (lt_min htlt (lt_add_of_pos_right t hδ))
      (fun τ hτ ↦ ⟨ht.1.trans hτ.1.le, hτ.2.le.trans (min_le_left T _)⟩)
    have hlt := hball ⟨hτ.1.le, lt_of_lt_of_le hτ.2 (min_le_left T _)⟩
      (abs_sub_lt_iff.mpr ⟨by linarith [hτ.2, min_le_right T (t + δ)], by linarith [hτ.1]⟩)
    rw [hfτ, dist_zero_left, Real.norm_eq_abs, abs_of_pos hpos] at hlt; exact lt_irrefl _ hlt

/-- Switched-coordinate residual
$h_i(x, z, C, b) = z_i - \langle A_i, x \rangle - u_i(x, C, b)$ for $i < m$. -/
noncomputable def hSmoothCoord {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (i : Fin m) (x z : EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  z (Fin.castLE hm i) - inner ℝ (rowVec A (Fin.castLE hm i)) x -
    controlOfProfile α φ x C b i

/-- Definitional unfolding of `hSmoothCoord`. -/
theorem hSmoothCoord_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (i : Fin m) (x z : EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    hSmoothCoord hm A α φ i x z C b =
      z (Fin.castLE hm i) - inner ℝ (rowVec A (Fin.castLE hm i)) x -
        controlOfProfile α φ x C b i := rfl

/-- Switched-coordinate residual $h_i^{[1]}(x, z, C, b)$ for the exponential sliding-mode
control. -/
noncomputable def hSmooth1Coord {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (i : Fin m) (x z : EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  hSmoothCoord hm A α smoothProfile1 i x z C b

/-- Definitional unfolding of `hSmooth1Coord`. -/
theorem hSmooth1Coord_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (i : Fin m) (x z : EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    hSmooth1Coord hm A α i x z C b = hSmoothCoord hm A α smoothProfile1 i x z C b := rfl

/-- Switched-coordinate residual $h_i^{[2]}(x, z, C, b)$ for the polynomial/square-root
sliding-mode control. -/
noncomputable def hSmooth2Coord {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (δ k e f : ℝ) (i : Fin m) (x z : EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  hSmoothCoord hm A α (smoothProfile2 δ k e f) i x z C b

/-- Definitional unfolding of `hSmooth2Coord`. -/
theorem hSmooth2Coord_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (δ k e f : ℝ) (i : Fin m) (x z : EuclideanSpace ℝ (Fin n))
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    hSmooth2Coord hm A α δ k e f i x z C b =
      hSmoothCoord hm A α (smoothProfile2 δ k e f) i x z C b := rfl

/-- Unswitched-coordinate residual $h_i(x, z) = z_i - \langle A_i, x \rangle$ for $m \le i$. -/
noncomputable def hUnswitchedCoord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  z i - inner ℝ (rowVec A i) x

/-- Definitional unfolding of `hUnswitchedCoord`. -/
theorem hUnswitchedCoord_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x z : EuclideanSpace ℝ (Fin n)) :
    hUnswitchedCoord A i x z = z i - inner ℝ (rowVec A i) x := rfl

/-- Smooth-control ODE residual functional
$\varphi(z, C, b) = \frac{1}{2} \sum_{i < m} \int_0^T h_i(x(t), z(t), C, b)^2\,dt +
\frac{1}{2} \sum_{m \le i} \int_0^T h_i(x(t), z(t))^2\,dt$. -/
noncomputable def phiSmooth {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin m, ∫ t in (0 : ℝ)..T,
      hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b ^ 2) +
    (1 / 2 : ℝ) * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)),
      ∫ t in (0 : ℝ)..T, hUnswitchedCoord A i (trajectory x₀ z t) (z t) ^ 2)

/-- Definitional unfolding of `phiSmooth`. -/
theorem phiSmooth_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    phiSmooth hm A α φ x₀ T z C b =
      (1 / 2 : ℝ) * (∑ i : Fin m, ∫ t in (0 : ℝ)..T,
          hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b ^ 2) +
        (1 / 2 : ℝ) * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ (i : ℕ)),
          ∫ t in (0 : ℝ)..T, hUnswitchedCoord A i (trajectory x₀ z t) (z t) ^ 2) := rfl

/-- ODE residual functional $\varphi^{[1]}(z, C, b)$ for the first smooth control. -/
noncomputable def phiSmooth1 {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (z : PiecewiseContOn n T)
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  phiSmooth hm A α smoothProfile1 x₀ T z C b

/-- Definitional unfolding of `phiSmooth1`. -/
theorem phiSmooth1_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ) (z : PiecewiseContOn n T)
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    phiSmooth1 hm A α x₀ T z C b = phiSmooth hm A α smoothProfile1 x₀ T z C b := rfl

/-- ODE residual functional $\varphi^{[2]}(z, C, b)$ for the second smooth control. -/
noncomputable def phiSmooth2 {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (δ k e f : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  phiSmooth hm A α (smoothProfile2 δ k e f) x₀ T z C b

/-- Definitional unfolding of `phiSmooth2`. -/
theorem phiSmooth2_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (δ k e f : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    phiSmooth2 hm A α δ k e f x₀ T z C b =
      phiSmooth hm A α (smoothProfile2 δ k e f) x₀ T z C b := rfl

/-- Nonnegativity of `phiSmooth` when $0 \le T$. -/
theorem phiSmooth_nonneg {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℝ} (hT : 0 ≤ T)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : 0 ≤ phiSmooth hm A α φ x₀ T z C b := by
  rw [phiSmooth_def]
  exact add_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _))

/-- Total smooth-control boundary-value functional
$I(z, C, b) = \varphi(z, C, b) + \chi(z)$ on $P_n[0, T] \times \mathbb{R}^{m \times n} \times
\mathbb{R}^m$. -/
noncomputable def totalSmoothFunctional {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (T : ℝ) (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  phiSmooth hm A α φ x₀ T z C b + chiFunctional x₀ xT J T z

/-- Definitional unfolding of `totalSmoothFunctional`. -/
theorem totalSmoothFunctional_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (T : ℝ) (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    totalSmoothFunctional hm A α φ x₀ xT J T z C b =
      phiSmooth hm A α φ x₀ T z C b + chiFunctional x₀ xT J T z := rfl

/-- Total functional $I^{[1]}(z, C, b)$ for the first smooth control. -/
noncomputable def totalSmoothFunctional1 {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  totalSmoothFunctional hm A α smoothProfile1 x₀ xT J T z C b

/-- Definitional unfolding of `totalSmoothFunctional1`. -/
theorem totalSmoothFunctional1_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) (T : ℝ)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    totalSmoothFunctional1 hm A α x₀ xT J T z C b =
      totalSmoothFunctional hm A α smoothProfile1 x₀ xT J T z C b := rfl

/-- Total functional $I^{[2]}(z, C, b)$ for the second smooth control. -/
noncomputable def totalSmoothFunctional2 {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (δ k e f : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (T : ℝ) (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : ℝ :=
  totalSmoothFunctional hm A α (smoothProfile2 δ k e f) x₀ xT J T z C b

/-- Definitional unfolding of `totalSmoothFunctional2`. -/
theorem totalSmoothFunctional2_def {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (δ k e f : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (T : ℝ) (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    totalSmoothFunctional2 hm A α δ k e f x₀ xT J T z C b =
      totalSmoothFunctional hm A α (smoothProfile2 δ k e f) x₀ xT J T z C b := rfl

/-- Nonnegativity of `totalSmoothFunctional` when $0 \le T$. -/
theorem totalSmoothFunctional_nonneg {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    {T : ℝ} (hT : 0 ≤ T) (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    0 ≤ totalSmoothFunctional hm A α φ x₀ xT J T z C b :=
  add_nonneg (phiSmooth_nonneg hm A α φ x₀ hT z C b) (chiFunctional_nonneg x₀ xT J T z)

/-- Decomposition of `totalSmoothFunctional` vanishing into `phiSmooth` and `chiFunctional`
vanishing when $0 \le T$. -/
theorem totalSmoothFunctional_eq_zero_iff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    {T : ℝ} (hT : 0 ≤ T) (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    totalSmoothFunctional hm A α φ x₀ xT J T z C b = 0 ↔
      phiSmooth hm A α φ x₀ T z C b = 0 ∧ chiFunctional x₀ xT J T z = 0 :=
  add_eq_zero_iff_of_nonneg
    (phiSmooth_nonneg hm A α φ x₀ hT z C b) (chiFunctional_nonneg x₀ xT J T z)

/-- Solution predicate for the closed-loop smooth-control boundary-value ODE problem on $[0, T]$:
$x \in C_n[0, T]$, $x(0) = x_0$, $x_j(T) = x_{T, j}$ for $j \in J$, and $x$ admits a piecewise
continuous derivative $z \in P_n[0, T]$ satisfying $\dot{x}_i = \langle A_i, x \rangle +
u_i(x, C, b)$ ($i < m$) and $\dot{x}_i = \langle A_i, x \rangle$ ($m \le i$). -/
def IsProblem2Sol {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsContOnInterval T x ∧ x 0 = x₀ ∧ (∀ j ∈ J, x T j = xT j) ∧
  ∃ z : PiecewiseContOn n T,
    (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt x (z t) (Set.Ico t T) t) ∧
    HasDerivWithinAt x (z T) (Set.Ioc 0 T) T ∧
    (∀ t ∈ Set.Icc 0 T, ∀ i : Fin m,
      z t (Fin.castLE hm i) =
        inner ℝ (rowVec A (Fin.castLE hm i)) (x t) + controlOfProfile α φ (x t) C b i) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ i : Fin n, m ≤ (i : ℕ) → z t i = inner ℝ (rowVec A i) (x t))

/-- Characterization of `IsProblem2Sol`. -/
@[simp, grind =]
theorem isProblem2Sol_iff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (φ : ℝ → ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    IsProblem2Sol hm A α φ x₀ xT J T x C b ↔
      IsContOnInterval T x ∧ x 0 = x₀ ∧ (∀ j ∈ J, x T j = xT j) ∧
      ∃ z : PiecewiseContOn n T,
        (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt x (z t) (Set.Ico t T) t) ∧
        HasDerivWithinAt x (z T) (Set.Ioc 0 T) T ∧
        (∀ t ∈ Set.Icc 0 T, ∀ i : Fin m,
          z t (Fin.castLE hm i) =
            inner ℝ (rowVec A (Fin.castLE hm i)) (x t) + controlOfProfile α φ (x t) C b i) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ i : Fin n, m ≤ (i : ℕ) → z t i = inner ℝ (rowVec A i) (x t)) :=
  Iff.rfl

/-- Closed-loop boundary-value solution predicate for `control1`. -/
def IsProblem2Sol1 {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsProblem2Sol hm A α smoothProfile1 x₀ xT J T x C b

/-- Characterization of `IsProblem2Sol1`. -/
@[simp, grind =]
theorem isProblem2Sol1_iff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    IsProblem2Sol1 hm A α x₀ xT J T x C b ↔
      IsProblem2Sol hm A α smoothProfile1 x₀ xT J T x C b := Iff.rfl

/-- Closed-loop boundary-value solution predicate for `control2`. -/
def IsProblem2Sol2 {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (δ k e f : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsProblem2Sol hm A α (smoothProfile2 δ k e f) x₀ xT J T x C b

/-- Characterization of `IsProblem2Sol2`. -/
@[simp, grind =]
theorem isProblem2Sol2_iff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) (δ k e f : ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n))
    (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    IsProblem2Sol2 hm A α δ k e f x₀ xT J T x C b ↔
      IsProblem2Sol hm A α (smoothProfile2 δ k e f) x₀ xT J T x C b := Iff.rfl

private lemma piecewiseContOn_aesm {n : ℕ} {T : ℝ} (z : PiecewiseContOn n T) :
    AEStronglyMeasurable z volume := by
  obtain ⟨D, hD⟩ := z.exists_finset_continuousOn
  have h_ae : (Set.Icc 0 T \ (D : Set ℝ)) =ᵐ[volume] Set.Icc 0 T := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨?_, measure_mono_null (fun t ht ↦ by simp_all)
      (D.finite_toSet.countable.measure_zero volume)⟩
    have hemp : (Set.Icc 0 T \ (D : Set ℝ)) \ Set.Icc 0 T = ∅ := by
      ext t; simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun ht ↦ ht.1
    simp [hemp]
  have hz_icc : AEStronglyMeasurable z (volume.restrict (Set.Icc 0 T)) := by
    rw [← Measure.restrict_congr_set h_ae]
    exact hD.aestronglyMeasurable (measurableSet_Icc.diff D.finite_toSet.measurableSet)
  have hind : Set.indicator (Set.Icc 0 T) z = z := by
    funext t; by_cases ht : t ∈ Set.Icc 0 T
    · exact Set.indicator_of_mem ht _
    · rw [Set.indicator_of_notMem ht]; exact (z.eq_zero_of_notMem t ht).symm
  rw [← hind]
  exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr hz_icc

private lemma intervalIntegrable_comp_traj {n : ℕ} {T : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : PiecewiseContOn n T)
    {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Continuous F) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ F (trajectory x₀ z t, z t)) volume a b := by
  have hmeas : AEStronglyMeasurable (fun t ↦ F (trajectory x₀ z t, z t)) volume :=
    hF.comp_aestronglyMeasurable
      ((continuous_trajectory x₀ z).aestronglyMeasurable.prodMk (piecewiseContOn_aesm z))
  obtain ⟨Cx, hCx⟩ := (isCompact_uIcc.image (continuous_trajectory x₀ z)).isBounded.exists_norm_le
  obtain ⟨Cz, hCz⟩ := z.exists_norm_le
  obtain ⟨M, hM⟩ := ((isCompact_closedBall 0 (max Cx 0)).prod
    (isCompact_closedBall 0 (max Cz 0)) |>.image hF).isBounded.exists_norm_le
  refine ⟨IntegrableOn.of_bound measure_Ioc_lt_top hmeas.restrict M
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦ hM _
        ⟨(trajectory x₀ z t, z t), ⟨by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hCx _ ⟨t, Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc ht, rfl⟩).trans
            (le_max_left _ _), by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hCz t).trans (le_max_left _ _)⟩, rfl⟩)),
    IntegrableOn.of_bound measure_Ioc_lt_top hmeas.restrict M
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦ hM _
        ⟨(trajectory x₀ z t, z t), ⟨by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hCx _ ⟨t, Set.Ioc_subset_Icc_self.trans Set.Icc_subset_uIcc' ht, rfl⟩).trans
            (le_max_left _ _), by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hCz t).trans (le_max_left _ _)⟩, rfl⟩))⟩

private lemma continuous_hSmoothCoord_pair {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (i : Fin m) (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hSmoothCoord hm A α φ i p.1 p.2 C b) := by
  simp only [hSmoothCoord_def, controlOfProfile_def, hyperplaneSurface_apply]
  exact (((PiLp.continuous_apply 2 _ _).comp continuous_snd).sub
    (continuous_const.inner continuous_fst)).sub
    ((continuous_const.mul (continuous_l1Norm.comp continuous_fst)).mul
      (hφ.comp ((continuous_const.inner continuous_fst).sub continuous_const)))

private lemma continuous_hUnswitchedCoord_pair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hUnswitchedCoord A i p.1 p.2) := by
  simp only [hUnswitchedCoord_def]
  exact ((PiLp.continuous_apply 2 _ i).comp continuous_snd).sub
    (continuous_const.inner continuous_fst)

private lemma integral_sq_traj_eq_zero_iff {n : ℕ} {T : ℝ} (hT : 0 < T)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : PiecewiseContOn n T)
    {F : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hF : Continuous F) :
    (∫ t in (0 : ℝ)..T, F (trajectory x₀ z t, z t) ^ 2) = 0 ↔
      ∀ t ∈ Set.Icc 0 T, F (trajectory x₀ z t, z t) = 0 := by
  have hx := continuous_trajectory x₀ z
  constructor
  · intro hint t ht
    exact sq_eq_zero_iff.mp (eq_zero_on_Icc_of_int_eq_zero hT (fun _ _ ↦ sq_nonneg _)
      (intervalIntegrable_comp_traj x₀ z (hF.pow 2) 0 T)
      (fun τ hτ ↦ (hF.pow 2).continuousAt.comp_continuousWithinAt
        (hx.continuousWithinAt.prodMk (z.continuousWithinAt_right τ hτ)))
      ((hF.pow 2).continuousAt.comp_continuousWithinAt
        (hx.continuousWithinAt.prodMk z.continuousWithinAt_left)) hint t ht)
  · intro heq
    rw [intervalIntegral.integral_congr_ae (by
      rw [Set.uIoc_of_le hT.le]
      exact Eventually.of_forall fun t ht ↦ by rw [heq t (Set.Ioc_subset_Icc_self ht)])]
    simp

/-- Vanishing characterization for `phiSmooth` when $0 < T$ and $\varphi$ is continuous. -/
theorem phiSmooth_eq_zero_iff {n m : ℕ} (hm : m ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin m → ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) (x₀ : EuclideanSpace ℝ (Fin n))
    {T : ℝ} (hT : 0 < T) (z : PiecewiseContOn n T)
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    phiSmooth hm A α φ x₀ T z C b = 0 ↔
      (∀ t ∈ Set.Icc 0 T, ∀ i : Fin m,
        z t (Fin.castLE hm i) =
          inner ℝ (rowVec A (Fin.castLE hm i)) (trajectory x₀ z t) +
            controlOfProfile α φ (trajectory x₀ z t) C b i) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ i : Fin n, m ≤ (i : ℕ) →
        z t i = inner ℝ (rowVec A i) (trajectory x₀ z t)) := by
  have h1_nn : ∀ i : Fin m,
      0 ≤ ∫ t in (0 : ℝ)..T, hSmoothCoord hm A α φ i (trajectory x₀ z t) (z t) C b ^ 2 :=
    fun i ↦ intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have h2_nn : ∀ i : Fin n,
      0 ≤ ∫ t in (0 : ℝ)..T, hUnswitchedCoord A i (trajectory x₀ z t) (z t) ^ 2 :=
    fun i ↦ intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  rw [phiSmooth_def, add_eq_zero_iff_of_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ h1_nn i))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ h2_nn i)),
    mul_eq_zero, or_iff_right (by norm_num), mul_eq_zero, or_iff_right (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ h1_nn i),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ h2_nn i)]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht i ↦ ?_, fun t ht i hi ↦ ?_⟩
    · have hsub := (integral_sq_traj_eq_zero_iff hT x₀ z
        (continuous_hSmoothCoord_pair hm A α hφ i C b)).mp (h1 i (Finset.mem_univ i)) t ht
      rw [hSmoothCoord_def] at hsub; linarith
    · have hsub := (integral_sq_traj_eq_zero_iff hT x₀ z
        (continuous_hUnswitchedCoord_pair A i)).mp
        (h2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)) t ht
      rw [hUnswitchedCoord_def] at hsub; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun i _ ↦ (integral_sq_traj_eq_zero_iff hT x₀ z
        (continuous_hSmoothCoord_pair hm A α hφ i C b)).mpr fun t ht ↦ ?_,
      fun i hi ↦ (integral_sq_traj_eq_zero_iff hT x₀ z
        (continuous_hUnswitchedCoord_pair A i)).mpr fun t ht ↦ ?_⟩
    · rw [hSmoothCoord_def, h1 t ht i]; ring
    · rw [hUnswitchedCoord_def, h2 t ht i (Finset.mem_filter.mp hi).2]; ring

/-- Recovery of a piecewise continuous derivative $z \in P_n[0, T]$ with $I(z, C, b) = 0$ from
any solution `(x, C, b)` of `IsProblem2Sol` ($0 < T$). -/
theorem exists_piecewiseContOn_of_isProblem2Sol {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) {T : ℝ} (hT : 0 < T)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {C : EuclideanSpace ℝ (Fin m × Fin n)}
    {b : EuclideanSpace ℝ (Fin m)} (hsol : IsProblem2Sol hm A α φ x₀ xT J T x C b) :
    ∃ z : PiecewiseContOn n T,
      (∀ t ∈ Set.Icc 0 T, x t = trajectory x₀ z t) ∧
      totalSmoothFunctional hm A α φ x₀ xT J T z C b = 0 := by
  obtain ⟨hx_cont, hx0, hxT, z, hz_right, _, hz_sw, hz_un⟩ := hsol
  have hx_eq : ∀ t ∈ Set.Icc 0 T, x t = trajectory x₀ z t := fun t ht ↦ by
    have h :=
      eq_trajectory_of_piecewiseContOn ((isContOnInterval_iff T x).mp hx_cont) z hz_right t ht
    rwa [hx0] at h
  refine ⟨z, hx_eq, (totalSmoothFunctional_eq_zero_iff hm A α φ x₀ xT J hT.le z C b).mpr
    ⟨(phiSmooth_eq_zero_iff hm A α hφ x₀ hT z C b).mpr ⟨fun t ht i ↦ ?_, fun t ht i hi ↦ ?_⟩,
     (chiFunctional_eq_zero_iff x₀ xT J T z).mpr fun j hj ↦ ?_⟩⟩
  · rw [← hx_eq t ht]; exact hz_sw t ht i
  · rw [← hx_eq t ht]; exact hz_un t ht i hi
  · rw [← hx_eq T ⟨hT.le, le_rfl⟩]; exact hxT j hj

/-- Fundamental variational equivalence for the general smooth-control boundary-value problem
($0 < T$): $I(z, C, b) = 0 \iff (\mathrm{trajectory}(x_0, z), C, b)$ solves `IsProblem2Sol`. -/
theorem totalSmoothFunctional_eq_zero_iff_isProblem2Sol {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) {T : ℝ} (hT : 0 < T)
    (z : PiecewiseContOn n T) (C : EuclideanSpace ℝ (Fin m × Fin n))
    (b : EuclideanSpace ℝ (Fin m)) :
    totalSmoothFunctional hm A α φ x₀ xT J T z C b = 0 ↔
      IsProblem2Sol hm A α φ x₀ xT J T (trajectory x₀ z) C b := by
  constructor
  · intro hI
    obtain ⟨hphi, hchi⟩ :=
      (totalSmoothFunctional_eq_zero_iff hm A α φ x₀ xT J hT.le z C b).mp hI
    obtain ⟨hsw, hun⟩ := (phiSmooth_eq_zero_iff hm A α hφ x₀ hT z C b).mp hphi
    exact ⟨isContOnInterval_trajectory x₀ z, trajectory_zero x₀ z,
      (chiFunctional_eq_zero_iff x₀ xT J T z).mp hchi, z,
      fun t ht ↦ hasDerivWithinAt_right_trajectory x₀ z ht,
      hasDerivWithinAt_left_trajectory x₀ z hT, hsw, hun⟩
  · rintro ⟨_, _, hJ, z', hz'_right, hz'_left, hz'_sw, hz'_un⟩
    have hz_eq : ∀ t ∈ Set.Icc 0 T, z t = z' t := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with htT | hlt
      · rw [htT]
        have hu : UniqueDiffWithinAt ℝ (Set.Ioc 0 T) T := by
          rw [show Set.Ioc 0 T = Set.Iic T ∩ Set.Ioi 0 by
            ext τ
            simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
            exact and_comm]
          exact (uniqueDiffWithinAt_Iic T).inter (Ioi_mem_nhds hT)
        exact ((hasDerivWithinAt_left_trajectory x₀ z hT).derivWithin hu).symm.trans
          (hz'_left.derivWithin hu)
      · have ht_ico : t ∈ Set.Ico 0 T := ⟨ht.1, hlt⟩
        have hu : UniqueDiffWithinAt ℝ (Set.Ico t T) t := by
          rw [show Set.Ico t T = Set.Ici t ∩ Set.Iio T by ext τ; simp]
          exact (uniqueDiffWithinAt_Ici t).inter (Iio_mem_nhds hlt)
        exact ((hasDerivWithinAt_right_trajectory x₀ z ht_ico).derivWithin hu).symm.trans
          ((hz'_right t ht_ico).derivWithin hu)
    refine (totalSmoothFunctional_eq_zero_iff hm A α φ x₀ xT J hT.le z C b).mpr
      ⟨(phiSmooth_eq_zero_iff hm A α hφ x₀ hT z C b).mpr ⟨fun t ht i ↦ ?_, fun t ht i hi ↦ ?_⟩,
       (chiFunctional_eq_zero_iff x₀ xT J T z).mpr hJ⟩
    · rw [hz_eq t ht]; exact hz'_sw t ht i
    · rw [hz_eq t ht]; exact hz'_un t ht i hi

/-- Variational equivalence for `control1` ($0 < T$). -/
theorem totalSmoothFunctional1_eq_zero_iff_isProblem2Sol1 {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ) (x₀ xT : EuclideanSpace ℝ (Fin n))
    (J : Finset (Fin n)) {T : ℝ} (hT : 0 < T) (z : PiecewiseContOn n T)
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    totalSmoothFunctional1 hm A α x₀ xT J T z C b = 0 ↔
      IsProblem2Sol1 hm A α x₀ xT J T (trajectory x₀ z) C b :=
  totalSmoothFunctional_eq_zero_iff_isProblem2Sol hm A α continuous_smoothProfile1
    x₀ xT J hT z C b

/-- Variational equivalence for `control2` ($0 < T$) under the $C^1$ matching conditions. -/
theorem totalSmoothFunctional2_eq_zero_iff_isProblem2Sol2 {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ) {δ k e f : ℝ} (hδ : 0 < δ)
    (hval : e * δ ^ 3 + f * δ = k * Real.sqrt δ)
    (hder : 3 * e * δ ^ 2 + f = k / (2 * Real.sqrt δ)) (x₀ xT : EuclideanSpace ℝ (Fin n))
    (J : Finset (Fin n)) {T : ℝ} (hT : 0 < T) (z : PiecewiseContOn n T)
    (C : EuclideanSpace ℝ (Fin m × Fin n)) (b : EuclideanSpace ℝ (Fin m)) :
    totalSmoothFunctional2 hm A α δ k e f x₀ xT J T z C b = 0 ↔
      IsProblem2Sol2 hm A α δ k e f x₀ xT J T (trajectory x₀ z) C b :=
  totalSmoothFunctional_eq_zero_iff_isProblem2Sol hm A α
    (contDiff_smoothProfile2 hδ hval hder).continuous x₀ xT J hT z C b

/-- Global minimum characterization for `totalSmoothFunctional` when a solution exists ($0 < T$).
-/
theorem isGlobalMin_totalSmoothFunctional_iff_eq_zero {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) {T : ℝ} (hT : 0 < T)
    (hex : ∃ x C b, IsProblem2Sol hm A α φ x₀ xT J T x C b) (zStar : PiecewiseContOn n T)
    (CStar : EuclideanSpace ℝ (Fin m × Fin n)) (bStar : EuclideanSpace ℝ (Fin m)) :
    (∀ z C b, totalSmoothFunctional hm A α φ x₀ xT J T zStar CStar bStar ≤
      totalSmoothFunctional hm A α φ x₀ xT J T z C b) ↔
      totalSmoothFunctional hm A α φ x₀ xT J T zStar CStar bStar = 0 := by
  constructor
  · intro hmin
    obtain ⟨_, C₁, b₁, hsol₁⟩ := hex
    obtain ⟨z₁, _, hz₁⟩ := exists_piecewiseContOn_of_isProblem2Sol hm A α hφ x₀ xT J hT hsol₁
    exact le_antisymm (hz₁ ▸ hmin z₁ C₁ b₁)
      (totalSmoothFunctional_nonneg hm A α φ x₀ xT J hT.le zStar CStar bStar)
  · intro hzero z C b; rw [hzero]
    exact totalSmoothFunctional_nonneg hm A α φ x₀ xT J hT.le z C b

/-- Equivalence between global minimizers of `totalSmoothFunctional` and solutions of
`IsProblem2Sol` ($0 < T$). -/
theorem isGlobalMin_totalSmoothFunctional_iff_isProblem2Sol {n m : ℕ} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (α : Fin m → ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (x₀ xT : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin n)) {T : ℝ} (hT : 0 < T)
    (hex : ∃ x C b, IsProblem2Sol hm A α φ x₀ xT J T x C b) (zStar : PiecewiseContOn n T)
    (CStar : EuclideanSpace ℝ (Fin m × Fin n)) (bStar : EuclideanSpace ℝ (Fin m)) :
    (∀ z C b, totalSmoothFunctional hm A α φ x₀ xT J T zStar CStar bStar ≤
      totalSmoothFunctional hm A α φ x₀ xT J T z C b) ↔
      IsProblem2Sol hm A α φ x₀ xT J T (trajectory x₀ zStar) CStar bStar := by
  rw [isGlobalMin_totalSmoothFunctional_iff_eq_zero hm A α hφ x₀ xT J hT hex zStar CStar bStar,
    totalSmoothFunctional_eq_zero_iff_isProblem2Sol hm A α hφ x₀ xT J hT zStar CStar bStar]

end Problem2AndFunctionals

end Papers.arxiv_2204_11266
