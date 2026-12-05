module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Kanduc, "Isoparametric singularity
   extraction technique for 3D potential problems in BEM", arXiv:2203.11538,
   https://arxiv.org/abs/2203.11538, DOI: https://doi.org/10.1016/j.cma.2022.115271. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.TorusGelfond.Basic
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Core Definitions for Isoparametric 3D BEM Singularity Extraction

Core mathematical definitions and APIs for Kanduč's singularity extraction technique for 3D
boundary element method (BEM) potential problems (`arXiv:2203.11538`).

## Main declarations

- `mkVec2`: Coordinate constructor in `EuclideanSpace ℝ (Fin 2)`.
- `IsPosDefForm`, `quadR2`, `quadR`, `formSwap`, `triShiftForm`, `formPoly`: Positive-definiteness
  predicate and square-root functions `R(x, y)` on `TauCeti.BinaryQuadraticForm ℝ`, together with
  variable swap and triangular affine shift.
- `surfaceFirstForm`: Bridge mapping `ParametricSurface.firstFundForm σ s` of a parametric surface
  `σ : ℝ² → ℝ³` to `TauCeti.BinaryQuadraticForm ℝ`.
- `monomialTerm`, `zetaParam`, `puncturedDisk`: Basis functions `R^p x^q y^r`, regularity
  parameter `ζ(R^p x^q y^r) = p + q + r`, and punctured Euclidean disk `D_ε`.
- `SingularKernelSeries`: General singular kernel series expansion `𝒦_s`, its `n`-term truncation
  `𝒦_{s,n}`, tail `τ_n`, subtraction regularization `𝒦_s - 𝒦_{s,n}`, and division regularization
  `𝒦_s / 𝒦_{s,n}` using `MvPolynomial.eval` and `MvPolynomial.l1Norm`.
-/

public section

namespace Papers.arxiv_2203_11538

/-- Construct a vector in `EuclideanSpace ℝ (Fin 2)` from its two coordinates `(x, y)`. -/
def mkVec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

lemma mkVec2_def (x y : ℝ) : mkVec2 x y = WithLp.toLp 2 ![x, y] := by rfl

@[simp]
lemma mkVec2_apply_zero (x y : ℝ) : mkVec2 x y 0 = x := by rfl

@[simp]
lemma mkVec2_apply_one (x y : ℝ) : mkVec2 x y 1 = y := by rfl

@[simp]
lemma mkVec2_eta (z : EuclideanSpace ℝ (Fin 2)) : mkVec2 (z 0) (z 1) = z := by
  ext i
  fin_cases i <;> rfl

lemma mkVec2_zero : mkVec2 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

lemma norm_sq_eq_coords (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma abs_coord_le_norm (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |z i| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i

lemma ne_zero_iff_coords (z : EuclideanSpace ℝ (Fin 2)) :
    z ≠ 0 ↔ z 0 ≠ 0 ∨ z 1 ≠ 0 := by
  constructor
  · intro hz
    by_contra h
    push Not at h
    apply hz
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  · rintro (h | h) hz
    · exact h (by rw [hz]; rfl)
    · exact h (by rw [hz]; rfl)

/-- Positive-definiteness condition (`a > 0`, `c > 0`, `discrim = b² - 4 a c < 0`) on
`TauCeti.BinaryQuadraticForm ℝ`. -/
def IsPosDefForm (Q : TauCeti.BinaryQuadraticForm ℝ) : Prop :=
  0 < Q.a ∧ 0 < Q.c ∧ Q.discrim < 0

lemma isPosDefForm_def (Q : TauCeti.BinaryQuadraticForm ℝ) :
    IsPosDefForm Q ↔ 0 < Q.a ∧ 0 < Q.c ∧ Q.discrim < 0 := by rfl

@[simp, grind =]
lemma isPosDefForm_iff (Q : TauCeti.BinaryQuadraticForm ℝ) :
    IsPosDefForm Q ↔ 0 < Q.a ∧ 0 < Q.c ∧ Q.discrim < 0 := by rfl

lemma IsPosDefForm.a_pos {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q) : 0 < Q.a :=
  hQ.1

lemma IsPosDefForm.c_pos {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q) : 0 < Q.c :=
  hQ.2.1

lemma IsPosDefForm.discrim_neg {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q) :
    Q.discrim < 0 :=
  hQ.2.2

/-- Strict positivity of `4 a c - b²` for a positive-definite binary quadratic form. -/
lemma IsPosDefForm.four_a_c_sub_b_sq_pos {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) : 0 < 4 * Q.a * Q.c - Q.b ^ 2 := by
  have hd : Q.discrim < 0 := hQ.discrim_neg
  rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim] at hd
  linarith

/-- Positive-definiteness follows already from `0 < Q.a` and `Q.discrim < 0`. -/
lemma isPosDefForm_of_a_pos_discrim_neg {Q : TauCeti.BinaryQuadraticForm ℝ} (ha : 0 < Q.a)
    (hd : Q.discrim < 0) : IsPosDefForm Q := by
  have hdisc : Q.b ^ 2 - 4 * Q.a * Q.c < 0 := by
    simpa [TauCeti.BinaryQuadraticForm.discrim_def, discrim] using hd
  have hc : 0 < Q.c := by
    have h4ac : 0 < 4 * Q.a * Q.c := by linarith [sq_nonneg Q.b]
    nlinarith
  rw [isPosDefForm_iff]
  exact ⟨ha, hc, hd⟩

/-- Completing the square identity in `x`:
`4 a (a x² + b x y + c y²) = (2 a x + b y)² + (4 a c - b²) y²`. -/
lemma quad_four_a_mul (Q : TauCeti.BinaryQuadraticForm ℝ) (x y : ℝ) :
    4 * Q.a * Q.eval x y = (2 * Q.a * x + Q.b * y) ^ 2 + (4 * Q.a * Q.c - Q.b ^ 2) * y ^ 2 := by
  rw [TauCeti.BinaryQuadraticForm.eval_def]
  ring

/-- Completing the square identity in `y`:
`4 c (a x² + b x y + c y²) = (b x + 2 c y)² + (4 a c - b²) x²`. -/
lemma quad_four_c_mul (Q : TauCeti.BinaryQuadraticForm ℝ) (x y : ℝ) :
    4 * Q.c * Q.eval x y = (Q.b * x + 2 * Q.c * y) ^ 2 + (4 * Q.a * Q.c - Q.b ^ 2) * x ^ 2 := by
  rw [TauCeti.BinaryQuadraticForm.eval_def]
  ring

lemma IsPosDefForm.eval_nonneg {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (x y : ℝ) : 0 ≤ Q.eval x y := by
  have h1 : 0 ≤ 4 * Q.a * Q.eval x y := by
    rw [quad_four_a_mul]
    have hd : 0 ≤ (4 * Q.a * Q.c - Q.b ^ 2) * y ^ 2 :=
      mul_nonneg hQ.four_a_c_sub_b_sq_pos.le (sq_nonneg y)
    linarith [sq_nonneg (2 * Q.a * x + Q.b * y)]
  have h4a : 0 < 4 * Q.a := by linarith [hQ.a_pos]
  nlinarith

lemma IsPosDefForm.eval_pos {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : 0 < Q.eval x y := by
  have hdisc := hQ.four_a_c_sub_b_sq_pos
  rcases h with hx | hy
  · have h4c : 0 < 4 * Q.c := by linarith [hQ.c_pos]
    have h1 : 0 < 4 * Q.c * Q.eval x y := by
      rw [quad_four_c_mul]
      have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      have hd : 0 < (4 * Q.a * Q.c - Q.b ^ 2) * x ^ 2 := mul_pos hdisc hx2
      linarith [sq_nonneg (Q.b * x + 2 * Q.c * y)]
    nlinarith
  · have h4a : 0 < 4 * Q.a := by linarith [hQ.a_pos]
    have h1 : 0 < 4 * Q.a * Q.eval x y := by
      rw [quad_four_a_mul]
      have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      have hd : 0 < (4 * Q.a * Q.c - Q.b ^ 2) * y ^ 2 := mul_pos hdisc hy2
      linarith [sq_nonneg (2 * Q.a * x + Q.b * y)]
    nlinarith

lemma quad_eval_smul (Q : TauCeti.BinaryQuadraticForm ℝ) (t x y : ℝ) :
    Q.eval (t * x) (t * y) = t ^ 2 * Q.eval x y := by
  rw [TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.eval_def]
  ring

/-- Two-variable square root `R(a, b, c, (x, y)) = √(a x² + b x y + c y²)`. -/
noncomputable def quadR2 (Q : TauCeti.BinaryQuadraticForm ℝ) (x y : ℝ) : ℝ :=
  Real.sqrt (Q.eval x y)

lemma quadR2_def (Q : TauCeti.BinaryQuadraticForm ℝ) (x y : ℝ) :
    quadR2 Q x y = Real.sqrt (Q.eval x y) := by rfl

lemma quadR2_nonneg (Q : TauCeti.BinaryQuadraticForm ℝ) (x y : ℝ) : 0 ≤ quadR2 Q x y := by
  rw [quadR2_def]
  exact Real.sqrt_nonneg _

lemma IsPosDefForm.quadR2_pos {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : 0 < quadR2 Q x y := by
  rw [quadR2_def]
  exact Real.sqrt_pos.mpr (hQ.eval_pos h)

lemma IsPosDefForm.quadR2_ne_zero {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {x y : ℝ} (h : x ≠ 0 ∨ y ≠ 0) : quadR2 Q x y ≠ 0 :=
  (hQ.quadR2_pos h).ne'

lemma IsPosDefForm.quadR2_sq {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (x y : ℝ) : quadR2 Q x y ^ 2 = Q.eval x y := by
  rw [quadR2_def]
  exact Real.sq_sqrt (hQ.eval_nonneg x y)

@[simp]
lemma quadR2_zero (Q : TauCeti.BinaryQuadraticForm ℝ) : quadR2 Q 0 0 = 0 := by
  rw [quadR2_def, TauCeti.BinaryQuadraticForm.eval_def]
  simp

lemma quadR2_smul (Q : TauCeti.BinaryQuadraticForm ℝ) (t x y : ℝ) :
    quadR2 Q (t * x) (t * y) = |t| * quadR2 Q x y := by
  rw [quadR2_def, quad_eval_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, quadR2_def]

/-- Square root `R(z) = √(a z₀² + b z₀ z₁ + c z₁²)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadR (Q : TauCeti.BinaryQuadraticForm ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  quadR2 Q (z 0) (z 1)

lemma quadR_def (Q : TauCeti.BinaryQuadraticForm ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    quadR Q z = quadR2 Q (z 0) (z 1) := by rfl

@[simp]
lemma quadR_mkVec2 (Q : TauCeti.BinaryQuadraticForm ℝ) (x y : ℝ) :
    quadR Q (mkVec2 x y) = quadR2 Q x y := by rfl

lemma quadR_nonneg (Q : TauCeti.BinaryQuadraticForm ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ quadR Q z :=
  quadR2_nonneg Q _ _

lemma IsPosDefForm.quadR_pos {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) : 0 < quadR Q z :=
  hQ.quadR2_pos ((ne_zero_iff_coords z).mp hz)

lemma IsPosDefForm.quadR_ne_zero {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) : quadR Q z ≠ 0 :=
  (hQ.quadR_pos hz).ne'

lemma IsPosDefForm.quadR_sq {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (z : EuclideanSpace ℝ (Fin 2)) : quadR Q z ^ 2 = Q.eval (z 0) (z 1) :=
  hQ.quadR2_sq (z 0) (z 1)

@[simp]
lemma quadR_zero (Q : TauCeti.BinaryQuadraticForm ℝ) : quadR Q 0 = 0 := by
  rw [quadR_def]
  exact quadR2_zero Q

lemma quadR_smul (Q : TauCeti.BinaryQuadraticForm ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : quadR Q (t • z) = |t| * quadR Q z := by
  rw [quadR_def]
  exact quadR2_smul Q t (z 0) (z 1)

/-- Explicit uniform equivalence between `Q.eval` and `‖z‖²` on `ℝ²`. -/
lemma IsPosDefForm.quad_norm_bounds {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ z : EuclideanSpace ℝ (Fin 2), c₁ * ‖z‖ ^ 2 ≤ Q.eval (z 0) (z 1) ∧
        Q.eval (z 0) (z 1) ≤ c₂ * ‖z‖ ^ 2 := by
  have hdisc := hQ.four_a_c_sub_b_sq_pos
  refine ⟨min ((4 * Q.a * Q.c - Q.b ^ 2) / (4 * Q.c))
      ((4 * Q.a * Q.c - Q.b ^ 2) / (4 * Q.a)) / 2, Q.a + |Q.b| + Q.c, ?_, ?_, ?_⟩
  · apply half_pos
    apply lt_min
    · exact div_pos hdisc (by linarith [hQ.c_pos])
    · exact div_pos hdisc (by linarith [hQ.a_pos])
  · linarith [hQ.a_pos, hQ.c_pos, abs_nonneg Q.b]
  · intro z
    rw [norm_sq_eq_coords]
    constructor
    · set m := min ((4 * Q.a * Q.c - Q.b ^ 2) / (4 * Q.c))
        ((4 * Q.a * Q.c - Q.b ^ 2) / (4 * Q.a))
      have hm1 : m ≤ (4 * Q.a * Q.c - Q.b ^ 2) / (4 * Q.c) := min_le_left _ _
      have hm2 : m ≤ (4 * Q.a * Q.c - Q.b ^ 2) / (4 * Q.a) := min_le_right _ _
      have h4c : 0 < 4 * Q.c := by linarith [hQ.c_pos]
      have h4a : 0 < 4 * Q.a := by linarith [hQ.a_pos]
      have hx : ((4 * Q.a * Q.c - Q.b ^ 2) / (4 * Q.c)) * (z 0) ^ 2 ≤ Q.eval (z 0) (z 1) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h4c]
        have hsq := quad_four_c_mul Q (z 0) (z 1)
        linarith [sq_nonneg (Q.b * z 0 + 2 * Q.c * z 1)]
      have hy : ((4 * Q.a * Q.c - Q.b ^ 2) / (4 * Q.a)) * (z 1) ^ 2 ≤ Q.eval (z 0) (z 1) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h4a]
        have hsq := quad_four_a_mul Q (z 0) (z 1)
        linarith [sq_nonneg (2 * Q.a * z 0 + Q.b * z 1)]
      have hx' : m * (z 0) ^ 2 ≤ Q.eval (z 0) (z 1) :=
        le_trans (mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)) hx
      have hy' : m * (z 1) ^ 2 ≤ Q.eval (z 0) (z 1) :=
        le_trans (mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)) hy
      linarith
    · rw [TauCeti.BinaryQuadraticForm.eval_def]
      have hab : Q.b * z 0 * z 1 ≤ |Q.b| * ((z 0) ^ 2 + (z 1) ^ 2) := by
        have h1 : Q.b * z 0 * z 1 ≤ |Q.b| * |z 0 * z 1| := by
          calc Q.b * z 0 * z 1 = Q.b * (z 0 * z 1) := by ring
            _ ≤ |Q.b * (z 0 * z 1)| := le_abs_self _
            _ = |Q.b| * |z 0 * z 1| := abs_mul _ _
        have h2 : |z 0 * z 1| ≤ (z 0) ^ 2 + (z 1) ^ 2 := by
          rw [abs_mul]
          nlinarith [sq_nonneg (|z 0| - |z 1|), sq_abs (z 0), sq_abs (z 1)]
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg Q.b))
      nlinarith [hQ.a_pos, hQ.c_pos, sq_nonneg (z 0), sq_nonneg (z 1)]

/-- Explicit positive constants `c₁, c₂` with `c₁ ‖z‖ ≤ quadR Q z ≤ c₂ ‖z‖` for all `z ∈ ℝ²`. -/
lemma IsPosDefForm.quadR_norm_bounds {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ z : EuclideanSpace ℝ (Fin 2), c₁ * ‖z‖ ≤ quadR Q z ∧ quadR Q z ≤ c₂ * ‖z‖ := by
  obtain ⟨k₁, k₂, hk₁, hk₂, h⟩ := hQ.quad_norm_bounds
  refine ⟨Real.sqrt k₁, Real.sqrt k₂, Real.sqrt_pos.mpr hk₁, Real.sqrt_pos.mpr hk₂, ?_⟩
  intro z
  obtain ⟨hlo, hhi⟩ := h z
  rw [quadR_def, quadR2_def]
  constructor
  · calc Real.sqrt k₁ * ‖z‖ = Real.sqrt k₁ * Real.sqrt (‖z‖ ^ 2) := by
            rw [Real.sqrt_sq (norm_nonneg z)]
      _ = Real.sqrt (k₁ * ‖z‖ ^ 2) := (Real.sqrt_mul hk₁.le _).symm
      _ ≤ Real.sqrt (Q.eval (z 0) (z 1)) := Real.sqrt_le_sqrt hlo
  · calc Real.sqrt (Q.eval (z 0) (z 1)) ≤ Real.sqrt (k₂ * ‖z‖ ^ 2) := Real.sqrt_le_sqrt hhi
      _ = Real.sqrt k₂ * Real.sqrt (‖z‖ ^ 2) := Real.sqrt_mul hk₂.le _
      _ = Real.sqrt k₂ * ‖z‖ := by rw [Real.sqrt_sq (norm_nonneg z)]

/-- Swapping `x ↔ y` exchanges parameters `a` and `c` (Remark 8 / `rmk:exchange`). -/
def formSwap (Q : TauCeti.BinaryQuadraticForm ℝ) : TauCeti.BinaryQuadraticForm ℝ :=
  ⟨Q.c, Q.b, Q.a⟩

lemma formSwap_def (Q : TauCeti.BinaryQuadraticForm ℝ) :
    formSwap Q = ⟨Q.c, Q.b, Q.a⟩ := by rfl

@[simp] lemma formSwap_a (Q : TauCeti.BinaryQuadraticForm ℝ) : (formSwap Q).a = Q.c := by rfl
@[simp] lemma formSwap_b (Q : TauCeti.BinaryQuadraticForm ℝ) : (formSwap Q).b = Q.b := by rfl
@[simp] lemma formSwap_c (Q : TauCeti.BinaryQuadraticForm ℝ) : (formSwap Q).c = Q.a := by rfl

lemma IsPosDefForm.swap {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q) :
    IsPosDefForm (formSwap Q) := by
  rw [isPosDefForm_iff]
  refine ⟨hQ.c_pos, hQ.a_pos, ?_⟩
  rw [formSwap_def, Q.discrim_swap]
  exact hQ.discrim_neg

lemma formSwap_eval (Q : TauCeti.BinaryQuadraticForm ℝ) (x y : ℝ) :
    (formSwap Q).eval x y = Q.eval y x := by
  rw [TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.eval_def,
    formSwap_a, formSwap_b, formSwap_c]
  ring

lemma formSwap_quadR2 (Q : TauCeti.BinaryQuadraticForm ℝ) (x y : ℝ) :
    quadR2 (formSwap Q) x y = quadR2 Q y x := by
  rw [quadR2_def, quadR2_def, formSwap_eval]

@[simp]
lemma formSwap_formSwap (Q : TauCeti.BinaryQuadraticForm ℝ) : formSwap (formSwap Q) = Q := by
  ext <;> simp

/-- Triangular-domain affine parameter shift `⟨a, -2a + b, a - b + c⟩` obtained from substituting
`x = 1 - y` into `a x² + b x y + c y²` (repaired Corollary 17; preserves `4 a c - b²`). -/
def triShiftForm (Q : TauCeti.BinaryQuadraticForm ℝ) : TauCeti.BinaryQuadraticForm ℝ :=
  ⟨Q.a, -2 * Q.a + Q.b, Q.a - Q.b + Q.c⟩

lemma triShiftForm_def (Q : TauCeti.BinaryQuadraticForm ℝ) :
    triShiftForm Q = ⟨Q.a, -2 * Q.a + Q.b, Q.a - Q.b + Q.c⟩ := by rfl

@[simp] lemma triShiftForm_a (Q : TauCeti.BinaryQuadraticForm ℝ) :
    (triShiftForm Q).a = Q.a := by rfl

@[simp] lemma triShiftForm_b (Q : TauCeti.BinaryQuadraticForm ℝ) :
    (triShiftForm Q).b = -2 * Q.a + Q.b := by rfl

@[simp] lemma triShiftForm_c (Q : TauCeti.BinaryQuadraticForm ℝ) :
    (triShiftForm Q).c = Q.a - Q.b + Q.c := by rfl

lemma triShiftForm_discrim (Q : TauCeti.BinaryQuadraticForm ℝ) :
    (triShiftForm Q).discrim = Q.discrim := by
  rw [TauCeti.BinaryQuadraticForm.discrim_def, TauCeti.BinaryQuadraticForm.discrim_def,
    discrim, discrim, triShiftForm_a, triShiftForm_b, triShiftForm_c]
  ring

lemma IsPosDefForm.triShift {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q) :
    IsPosDefForm (triShiftForm Q) := by
  apply isPosDefForm_of_a_pos_discrim_neg
  · rw [triShiftForm_a]
    exact hQ.a_pos
  · rw [triShiftForm_discrim]
    exact hQ.discrim_neg

lemma triShiftForm_eval (Q : TauCeti.BinaryQuadraticForm ℝ) (y : ℝ) :
    (triShiftForm Q).eval 1 y = Q.eval (1 - y) y := by
  rw [TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.eval_def,
    triShiftForm_a, triShiftForm_b, triShiftForm_c]
  ring

lemma triShiftForm_quadR2 (Q : TauCeti.BinaryQuadraticForm ℝ) (y : ℝ) :
    quadR2 (triShiftForm Q) 1 y = quadR2 Q (1 - y) y := by
  rw [quadR2_def, quadR2_def, triShiftForm_eval]

/-- The bivariate homogeneous quadratic polynomial `a X₀² + b X₀ X₁ + c X₁²` associated with
`Q : TauCeti.BinaryQuadraticForm ℝ`. -/
noncomputable def formPoly (Q : TauCeti.BinaryQuadraticForm ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C Q.a * MvPolynomial.X (0 : Fin 2) ^ 2 +
    MvPolynomial.C Q.b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
    MvPolynomial.C Q.c * MvPolynomial.X (1 : Fin 2) ^ 2

lemma formPoly_def (Q : TauCeti.BinaryQuadraticForm ℝ) :
    formPoly Q = MvPolynomial.C Q.a * MvPolynomial.X (0 : Fin 2) ^ 2 +
      MvPolynomial.C Q.b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) +
      MvPolynomial.C Q.c * MvPolynomial.X (1 : Fin 2) ^ 2 := by rfl

lemma isHomogeneous_formPoly (Q : TauCeti.BinaryQuadraticForm ℝ) :
    (formPoly Q).IsHomogeneous 2 := by
  rw [formPoly_def]
  refine MvPolynomial.IsHomogeneous.add (MvPolynomial.IsHomogeneous.add ?_ ?_) ?_
  · simpa using (MvPolynomial.isHomogeneous_C_mul_X_pow Q.a (0 : Fin 2) 2)
  · rw [mul_assoc]
    exact MvPolynomial.IsHomogeneous.C_mul
      ((MvPolynomial.isHomogeneous_X (R := ℝ) (0 : Fin 2)).mul
        (MvPolynomial.isHomogeneous_X (R := ℝ) (1 : Fin 2))) Q.b
  · simpa using (MvPolynomial.isHomogeneous_C_mul_X_pow Q.c (1 : Fin 2) 2)

@[simp]
lemma eval_formPoly (Q : TauCeti.BinaryQuadraticForm ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval (fun i ↦ z i) (formPoly Q) = Q.eval (z 0) (z 1) := by
  rw [formPoly_def, TauCeti.BinaryQuadraticForm.eval_def]
  simp

/-- Binary quadratic form induced by the first fundamental form
`ParametricSurface.firstFundForm σ s` of a parametric surface `σ : ℝ² → ℝ³` at `s`. -/
noncomputable def surfaceFirstForm
    (σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (s : EuclideanSpace ℝ (Fin 2)) : TauCeti.BinaryQuadraticForm ℝ :=
  ⟨ParametricSurface.firstFundForm σ s 0 0, 2 * ParametricSurface.firstFundForm σ s 0 1,
    ParametricSurface.firstFundForm σ s 1 1⟩

lemma surfaceFirstForm_def
    (σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (s : EuclideanSpace ℝ (Fin 2)) :
    surfaceFirstForm σ s =
      ⟨ParametricSurface.firstFundForm σ s 0 0, 2 * ParametricSurface.firstFundForm σ s 0 1,
        ParametricSurface.firstFundForm σ s 1 1⟩ := by rfl

@[simp]
lemma surfaceFirstForm_a
    (σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (s : EuclideanSpace ℝ (Fin 2)) :
    (surfaceFirstForm σ s).a = ParametricSurface.firstFundForm σ s 0 0 := by rfl

@[simp]
lemma surfaceFirstForm_b
    (σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (s : EuclideanSpace ℝ (Fin 2)) :
    (surfaceFirstForm σ s).b = 2 * ParametricSurface.firstFundForm σ s 0 1 := by rfl

@[simp]
lemma surfaceFirstForm_c
    (σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (s : EuclideanSpace ℝ (Fin 2)) :
    (surfaceFirstForm σ s).c = ParametricSurface.firstFundForm σ s 1 1 := by rfl

/-- Evaluation of `surfaceFirstForm σ s` on `z` equals `‖fderiv ℝ σ s z‖²`. -/
lemma surfaceFirstForm_eval
    (σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (s z : EuclideanSpace ℝ (Fin 2)) :
    (surfaceFirstForm σ s).eval (z 0) (z 1) = ‖fderiv ℝ σ s z‖ ^ 2 := by
  have h1 := ParametricSurface.inner_fderiv_eq_dotProduct_firstFundForm_mulVec σ s z z
  rw [real_inner_self_eq_norm_sq] at h1
  rw [h1, TauCeti.BinaryQuadraticForm.eval_def, surfaceFirstForm_a, surfaceFirstForm_b,
    surfaceFirstForm_c]
  have hsymm : ParametricSurface.firstFundForm σ s 1 0 =
      ParametricSurface.firstFundForm σ s 0 1 :=
    (ParametricSurface.firstFundForm_isSymm σ s).apply 0 1
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [hsymm]
  ring

lemma surfaceFirstForm_discrim
    (σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (s : EuclideanSpace ℝ (Fin 2)) :
    (surfaceFirstForm σ s).discrim = -4 * ‖ParametricSurface.normalCross σ s‖ ^ 2 := by
  have hdet := ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross σ s
  rw [Matrix.det_fin_two] at hdet
  have hsymm : ParametricSurface.firstFundForm σ s 1 0 =
      ParametricSurface.firstFundForm σ s 0 1 :=
    (ParametricSurface.firstFundForm_isSymm σ s).apply 0 1
  rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim, surfaceFirstForm_a, surfaceFirstForm_b,
    surfaceFirstForm_c, ← hdet, hsymm]
  ring

/-- Regularity (`normalCross σ s ≠ 0`) is equivalent to positive-definiteness of
`surfaceFirstForm σ s`. -/
lemma isPosDefForm_surfaceFirstForm_iff
    (σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (s : EuclideanSpace ℝ (Fin 2)) :
    IsPosDefForm (surfaceFirstForm σ s) ↔ ParametricSurface.normalCross σ s ≠ 0 := by
  constructor
  · intro hQ hzero
    have hd := hQ.discrim_neg
    rw [surfaceFirstForm_discrim, hzero, norm_zero] at hd
    linarith
  · intro hnc
    have hd : (surfaceFirstForm σ s).discrim < 0 := by
      rw [surfaceFirstForm_discrim]
      have hn : 0 < ‖ParametricSurface.normalCross σ s‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr hnc)
      linarith
    have ha : 0 < (surfaceFirstForm σ s).a := by
      have hpos : (ParametricSurface.firstFundForm σ s).PosDef :=
        (ParametricSurface.firstFundForm_posDef_iff_normalCross_ne_zero σ s).mpr hnc
      have h0 : 0 < ParametricSurface.firstFundForm σ s 0 0 := by
        have hdot := hpos.dotProduct_mulVec_pos (x := ![1, 0]) (by
          intro h
          have h0 := congrFun h 0
          simp at h0)
        simpa [Matrix.mulVec, dotProduct] using hdot
      simpa [surfaceFirstForm_a] using h0
    exact isPosDefForm_of_a_pos_discrim_neg ha hd

/-- Canonical basis function `R^p x^q y^r` on `EuclideanSpace ℝ (Fin 2)` (eq. (A.1)). -/
noncomputable def monomialTerm (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  quadR Q z ^ p * (z 0) ^ q * (z 1) ^ r

lemma monomialTerm_def (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    monomialTerm Q p q r z = quadR Q z ^ p * (z 0) ^ q * (z 1) ^ r := by rfl

/-- Regularity parameter `ζ(R^p x^q y^r) = p + q + r` (eq. (A.4) / `eqn:zeta`). -/
def zetaParam (p : ℤ) (q r : ℕ) : ℤ :=
  p + (q : ℤ) + (r : ℤ)

lemma zetaParam_def (p : ℤ) (q r : ℕ) : zetaParam p q r = p + (q : ℤ) + (r : ℤ) := by rfl

/-- Punctured Euclidean disk `D_ε = {z ∈ ℝ² : 0 < ‖z‖₂ ≤ ε}` (Section 2.3). -/
def puncturedDisk (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 0 < ‖z‖ ∧ ‖z‖ ≤ ε}

lemma puncturedDisk_def (ε : ℝ) :
    puncturedDisk ε = {z | 0 < ‖z‖ ∧ ‖z‖ ≤ ε} := by rfl

@[simp]
lemma mem_puncturedDisk {ε : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ puncturedDisk ε ↔ 0 < ‖z‖ ∧ ‖z‖ ≤ ε := by rfl

lemma ne_zero_of_mem_puncturedDisk {ε : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ puncturedDisk ε) : z ≠ 0 :=
  norm_pos_iff.mp hz.1

/-- Homogeneity of evaluation `P(t • z) = t^d P(z)` for homogeneous `P ∈ ℝ[X₀, X₁]`. -/
lemma eval_isHomogeneous_smul {P : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hP : P.IsHomogeneous d)
    (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval (fun i ↦ (t • z) i) P = t ^ d * MvPolynomial.eval (fun i ↦ z i) P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmdeg : ∑ i : Fin 2, m i = d := by
    have h1 : m.degree = d := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp hm) (hP.coeff_eq_zero hne)
    rw [← h1, Finsupp.degree_apply]
    exact (Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi =>
      Finsupp.notMem_support_iff.mp hi)).symm
  have hprod : (∏ i : Fin 2, ((t • z) i) ^ m i) = t ^ d * ∏ i : Fin 2, (z i) ^ m i := by
    calc ∏ i : Fin 2, ((t • z) i) ^ m i
        = ∏ i : Fin 2, (t ^ m i * (z i) ^ m i) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            simp [mul_pow]
      _ = (∏ i : Fin 2, t ^ m i) * ∏ i : Fin 2, (z i) ^ m i := Finset.prod_mul_distrib
      _ = t ^ (∑ i : Fin 2, m i) * ∏ i : Fin 2, (z i) ^ m i := by rw [Finset.prod_pow_eq_pow_sum]
      _ = t ^ d * ∏ i : Fin 2, (z i) ^ m i := by rw [hmdeg]
  rw [hprod]
  ring

lemma eval_isHomogeneous_zero {P : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hP : P.IsHomogeneous d)
    (hd : 0 < d) : MvPolynomial.eval (fun i ↦ (0 : EuclideanSpace ℝ (Fin 2)) i) P = 0 := by
  have h := eval_isHomogeneous_smul hP 0 0
  rw [zero_smul, zero_pow hd.ne', zero_mul] at h
  exact h

/-- Homogeneous polynomial evaluation bound `|P(z)| ≤ P.l1Norm * ‖z‖^d`. -/
lemma abs_eval_le_l1Norm {P : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hP : P.IsHomogeneous d)
    (z : EuclideanSpace ℝ (Fin 2)) :
    |MvPolynomial.eval (fun i ↦ z i) P| ≤ P.l1Norm * ‖z‖ ^ d := by
  rw [MvPolynomial.eval_eq', MvPolynomial.l1Norm_def, Finset.sum_mul]
  calc |∑ m ∈ P.support, P.coeff m * ∏ i : Fin 2, (z i) ^ m i|
      ≤ ∑ m ∈ P.support, |P.coeff m * ∏ i : Fin 2, (z i) ^ m i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ P.support, ‖P.coeff m‖ * ‖z‖ ^ d := by
        apply Finset.sum_le_sum
        intro m hm
        rw [abs_mul, Finset.abs_prod, ← Real.norm_eq_abs (P.coeff m)]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hmdeg : ∑ i : Fin 2, m i = d := by
          have h1 : m.degree = d := by
            by_contra hne
            exact (MvPolynomial.mem_support_iff.mp hm) (hP.coeff_eq_zero hne)
          rw [← h1, Finsupp.degree_apply]
          exact (Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi =>
            Finsupp.notMem_support_iff.mp hi)).symm
        have hprod : ∏ i : Fin 2, |(z i) ^ m i| ≤ ∏ i : Fin 2, ‖z‖ ^ m i := by
          gcongr with i _
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm z i) _
        calc ∏ i : Fin 2, |(z i) ^ m i|
            ≤ ∏ i : Fin 2, ‖z‖ ^ m i := hprod
          _ = ‖z‖ ^ (∑ i : Fin 2, m i) := Finset.prod_pow_eq_pow_sum _ _ _
          _ = ‖z‖ ^ d := by rw [hmdeg]

/-- General singular kernel series expansion (eq. (18) / `eqn:kernel`):
`𝒦_s(z) = ∑_{ℓ=1}^∞ R(z)^{-2(ℓ+m₁)+1} P_{3ℓ+m₂}^{[ℓ]}(z)` with `m₂ ≥ -3`,
`m = -2 m₁ + m₂ + 2 < 0`, and homogeneous polynomials `P^{[ℓ]}` of degree `3ℓ + m₂`. -/
structure SingularKernelSeries where
  /-- Positive-definite first fundamental form defining `R(z)`. -/
  Q : TauCeti.BinaryQuadraticForm ℝ
  /-- Proof that `Q` is positive definite. -/
  hQ : IsPosDefForm Q
  /-- Non-negative integer parameter `m₁` controlling the singularity power of `R`. -/
  m₁ : ℕ
  /-- Integer parameter `m₂ ≥ -3` controlling polynomial degrees `3ℓ + m₂`. -/
  m₂ : ℤ
  /-- Ensures `3ℓ + m₂ ≥ 0` for all `ℓ ≥ 1`. -/
  hm₂ : -3 ≤ m₂
  /-- Singularity condition `m = -2 m₁ + m₂ + 2 < 0`. -/
  hm_neg : -2 * (m₁ : ℤ) + m₂ + 2 < 0
  /-- Family of bivariate polynomials `P^{[ℓ]}` (indexed by `ℓ ≥ 1`). -/
  poly : ℕ → MvPolynomial (Fin 2) ℝ
  /-- Each `P^{[ℓ]}` (`ℓ ≥ 1`) is homogeneous of degree `3ℓ + m₂`. -/
  poly_homog : ∀ ℓ : ℕ, 1 ≤ ℓ → (poly ℓ).IsHomogeneous (3 * (ℓ : ℤ) + m₂).toNat

namespace SingularKernelSeries

/-- Leading regularity parameter `m = ζ(𝒦_s) = -2 m₁ + m₂ + 2 < 0`. -/
def order (K : SingularKernelSeries) : ℤ :=
  -2 * (K.m₁ : ℤ) + K.m₂ + 2

lemma order_def (K : SingularKernelSeries) :
    K.order = -2 * (K.m₁ : ℤ) + K.m₂ + 2 := by rfl

lemma order_neg (K : SingularKernelSeries) : K.order < 0 := K.hm_neg

/-- Degree of the `ℓ`-th homogeneous polynomial `P^{[ℓ]}` (`ℓ ≥ 1`). -/
def polyDeg (K : SingularKernelSeries) (ℓ : ℕ) : ℕ :=
  (3 * (ℓ : ℤ) + K.m₂).toNat

lemma polyDeg_def (K : SingularKernelSeries) (ℓ : ℕ) :
    K.polyDeg ℓ = (3 * (ℓ : ℤ) + K.m₂).toNat := by rfl

lemma polyDeg_coe (K : SingularKernelSeries) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (K.polyDeg ℓ : ℤ) = 3 * (ℓ : ℤ) + K.m₂ := by
  rw [polyDeg_def]
  have hnonneg : 0 ≤ 3 * (ℓ : ℤ) + K.m₂ := by linarith [K.hm₂]
  exact Int.toNat_of_nonneg hnonneg

lemma poly_isHomogeneous (K : SingularKernelSeries) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (K.poly ℓ).IsHomogeneous (K.polyDeg ℓ) :=
  K.poly_homog ℓ hℓ

/-- The `ℓ`-th summand `R(z)^{-2(ℓ+m₁)+1} P^{[ℓ]}(z)` of `𝒦_s` (`ℓ ≥ 1`). -/
noncomputable def term (K : SingularKernelSeries) (ℓ : ℕ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  quadR K.Q z ^ (-2 * ((ℓ : ℤ) + (K.m₁ : ℤ)) + 1) * MvPolynomial.eval (fun i ↦ z i) (K.poly ℓ)

lemma term_def (K : SingularKernelSeries) (ℓ : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    K.term ℓ z =
      quadR K.Q z ^ (-2 * ((ℓ : ℤ) + (K.m₁ : ℤ)) + 1) *
        MvPolynomial.eval (fun i ↦ z i) (K.poly ℓ) := by rfl

/-- Regularity index of the `ℓ`-th term equals `ℓ + m - 1`. -/
lemma term_zeta (K : SingularKernelSeries) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (-2 * ((ℓ : ℤ) + (K.m₁ : ℤ)) + 1) + (K.polyDeg ℓ : ℤ) = (ℓ : ℤ) + K.order - 1 := by
  rw [K.polyDeg_coe hℓ, order_def]
  ring

/-- `n`-term truncation `𝒦_{s,n}(z) = ∑_{ℓ=1}^n R^{-2(ℓ+m₁)+1} P^{[ℓ]}(z)` (eq. (19)). -/
noncomputable def truncKernel (K : SingularKernelSeries) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 n, K.term ℓ z

lemma truncKernel_def (K : SingularKernelSeries) (n : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    K.truncKernel n z = ∑ ℓ ∈ Finset.Icc 1 n, K.term ℓ z := by rfl

/-- Full singular kernel series `𝒦_s(z) = ∑_{ℓ=1}^∞ K.term ℓ z` (eq. (18)). -/
noncomputable def fullKernel (K : SingularKernelSeries)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑' k : ℕ, K.term (k + 1) z

lemma fullKernel_def (K : SingularKernelSeries) (z : EuclideanSpace ℝ (Fin 2)) :
    K.fullKernel z = ∑' k : ℕ, K.term (k + 1) z := by rfl

/-- Tail `τ_n(z) = ∑_{ℓ=n+1}^∞ K.term ℓ z`, extended by `0` at `z = 0`. -/
noncomputable def tailKernel (K : SingularKernelSeries) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if z = 0 then 0 else ∑' k : ℕ, K.term (n + 1 + k) z

lemma tailKernel_def (K : SingularKernelSeries) (n : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    K.tailKernel n z = if z = 0 then 0 else ∑' k : ℕ, K.term (n + 1 + k) z := by rfl

@[simp]
lemma tailKernel_zero (K : SingularKernelSeries) (n : ℕ) : K.tailKernel n 0 = 0 := by
  rw [tailKernel_def]
  simp

/-- Subtraction-regularized kernel `ρ(z) = 𝒦_s(z) - 𝒦_{s,n}(z)`, extended by `0` at `z = 0`. -/
noncomputable def subRegularized (K : SingularKernelSeries) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if z = 0 then 0 else K.fullKernel z - K.truncKernel n z

lemma subRegularized_def (K : SingularKernelSeries) (n : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    K.subRegularized n z = if z = 0 then 0 else K.fullKernel z - K.truncKernel n z := by rfl

@[simp]
lemma subRegularized_zero (K : SingularKernelSeries) (n : ℕ) : K.subRegularized n 0 = 0 := by
  rw [subRegularized_def]
  simp

/-- Division-regularized kernel `ρ(z) = 𝒦_s(z) / 𝒦_{s,n}(z)`, extended by `1` at `z = 0`. -/
noncomputable def divRegularized (K : SingularKernelSeries) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if z = 0 then 1 else K.fullKernel z / K.truncKernel n z

lemma divRegularized_def (K : SingularKernelSeries) (n : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    K.divRegularized n z = if z = 0 then 1 else K.fullKernel z / K.truncKernel n z := by rfl

@[simp]
lemma divRegularized_zero (K : SingularKernelSeries) (n : ℕ) : K.divRegularized n 0 = 1 := by
  rw [divRegularized_def]
  simp

/-- Exponential growth bound on the `ℓ¹` coefficient norms of `P^{[ℓ]}`, ensuring a positive
radius of convergence for the series `𝒦_s` and all its termwise derivatives. -/
def HasExpGrowth (K : SingularKernelSeries) : Prop :=
  ∃ M > 0, ∃ ρ > 0, ∀ ℓ : ℕ, 1 ≤ ℓ → (K.poly ℓ).l1Norm ≤ M * ρ ^ ℓ

lemma hasExpGrowth_iff (K : SingularKernelSeries) :
    K.HasExpGrowth ↔ ∃ M > 0, ∃ ρ > 0, ∀ ℓ : ℕ, 1 ≤ ℓ → (K.poly ℓ).l1Norm ≤ M * ρ ^ ℓ :=
  Iff.rfl

/-- Splitting `𝒦_s = 𝒦_{s,n} + τ_n` whenever the series converges at `z ≠ 0`. -/
lemma fullKernel_eq_truncKernel_add_tailKernel (K : SingularKernelSeries) (n : ℕ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0)
    (hsum : Summable (fun k : ℕ => K.term (k + 1) z)) :
    K.fullKernel z = K.truncKernel n z + K.tailKernel n z := by
  rw [fullKernel_def, truncKernel_def, tailKernel_def, ite_eq_right hz]
  have hsplit := hsum.sum_add_tsum_nat_add n
  rw [← hsplit]
  congr 1
  · refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ h
      omega
    · intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      exact ⟨ℓ - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      rfl
  · congr 1
    ext k
    congr 1
    omega

/-- For convergent `𝒦_s`, `subRegularized n z = tailKernel n z`. -/
lemma subRegularized_eq_tailKernel (K : SingularKernelSeries) (n : ℕ)
    {z : EuclideanSpace ℝ (Fin 2)}
    (hsum : z ≠ 0 → Summable (fun k : ℕ => K.term (k + 1) z)) :
    K.subRegularized n z = K.tailKernel n z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [subRegularized_def, ite_eq_right hz,
      K.fullKernel_eq_truncKernel_add_tailKernel n hz (hsum hz)]
    ring

/-- For convergent `𝒦_s` and nonvanishing `𝒦_{s,n}(z)`, `divRegularized n z = 1 + τ_n / 𝒦_{s,n}`. -/
lemma divRegularized_eq_one_add_tailKernel_div (K : SingularKernelSeries) (n : ℕ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ≠ 0) (htrunc : K.truncKernel n z ≠ 0)
    (hsum : Summable (fun k : ℕ => K.term (k + 1) z)) :
    K.divRegularized n z = 1 + K.tailKernel n z / K.truncKernel n z := by
  rw [divRegularized_def, ite_eq_right hz,
    K.fullKernel_eq_truncKernel_add_tailKernel n hz hsum, add_div, div_self htrunc]

end SingularKernelSeries

end Papers.arxiv_2203_11538

end
