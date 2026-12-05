module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Zhang, Jiyuan Zhang, Zhi-zhong Sun,
   "Optimal convergence rate of the explicit Euler method for convection-diffusion equations II:
   high dimensional cases", arXiv:2205.05864v1, https://arxiv.org/abs/2205.05864. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2205_05864.Diffusion3D
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 6 & Section 7: 3D Truncation Error, Theorem 2, Remark 6.3, and Example 7

Formalizes the remaining three-dimensional theory of Section 6 and the
concluding stability/convergence comparisons of Section 7 in `arXiv:2205.05864v1`
under standard Lean axioms:

* 3D local truncation errors (`constConvLocalTruncErr3D`, `localTruncErr3D`,
  `classicalLocalTruncErr3D`), fourth-order and second-order expansions (`\eqref{3D_diffu2}` and
  Remark 6.3), and the classical 3D Euler $O(\tau + h_x^2 + h_y^2 + h_z^2)$ error bound.
* Optimal global $L^\infty$ convergence for the 3D constant-convection scheme
  (`thm_convergence_3D_constConv`) and Theorem 2 (, `thm2_convergence_3D_pureDiff`).
* Remark 6.3, Figure `Stable3D.eps`, and Section 7
  (`tabConclu1`, `tabConclu2`): classical 3D Euler discrete $L^\infty$ stability
  (`apriori_estimate_3D_classical`), strict non-inclusion witnesses between the corrected cube and
  classical pyramid, equal-ratio comparison, and exact area/volume comparisons.
* Example 7 (, Table 8a) exact solution `example7ExactSol`, source
  `example7Source`, and joint non-vacuity witness `example7_joint_witness`.

## Source correspondence

* `Optimal_convergence_rate_high_dimension.tex`, Section 6 (lines 615--696: Theorem `\ref{thm2}`,
  Figure `\ref{sketch2}`, Remark `\ref{rem6.3}`), Section 6.4 Example `\ref{exam7}` (lines
  1332--1404), and Section 7 (, lines 1406--1454), `arXiv:2205.05864v1`.

## Formalization notes

See `Papers/arxiv_2205_05864/README.md` (`### Minor Typographical Notes`, Section 6).
-/

public section

namespace Papers.arxiv_2205_05864

open Set Filter
open scoped Topology ContDiff

/-! ### 1. 3D Local Truncation Error Definitions and Taylor Expansions -/

/-- Local truncation error of the 3D constant-convection corrected scheme (Remark 6.3). -/
noncomputable def constConvLocalTruncErr3D
    (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ)
    (f u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ m₃ n k : ℕ) (ijl : ℤ × ℤ × ℤ) : ℝ :=
  δtFwd (tauStep T n) (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u) k ijl -
    (constConvCorrectedScheme3DOp (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
      (gridStep L₃ R₃ m₃) (tauStep T n) κ₁ κ₂ κ₃ lam₁ lam₂ lam₃
      (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) ijl +
     source3DConstConv L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ m₁ m₂ m₃ n f k ijl)

theorem constConvLocalTruncErr3D_def
    (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ)
    (f u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ m₃ n k : ℕ) :
    constConvLocalTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ f u m₁ m₂ m₃ n k =
      fun ijl ↦
        δtFwd (tauStep T n) (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u) k ijl -
          (constConvCorrectedScheme3DOp (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
            (gridStep L₃ R₃ m₃) (tauStep T n) κ₁ κ₂ κ₃ lam₁ lam₂ lam₃
            (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) ijl +
           source3DConstConv L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃
             m₁ m₂ m₃ n f k ijl) := by rfl

@[simp]
theorem constConvLocalTruncErr3D_apply
    (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ)
    (f u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ m₃ n k : ℕ) (ijl : ℤ × ℤ × ℤ) :
    constConvLocalTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ f u m₁ m₂ m₃ n k ijl =
      δtFwd (tauStep T n) (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u) k ijl -
        (constConvCorrectedScheme3DOp (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
          (gridStep L₃ R₃ m₃) (tauStep T n) κ₁ κ₂ κ₃ lam₁ lam₂ lam₃
          (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) ijl +
         source3DConstConv L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃
           m₁ m₂ m₃ n f k ijl) := by rfl

/-- Local truncation error of the 3D pure-diffusion corrected scheme `\eqref{3D_diffu2}`. -/
noncomputable def localTruncErr3D (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ)
    (f u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ m₃ n k : ℕ) (ijl : ℤ × ℤ × ℤ) : ℝ :=
  δtFwd (tauStep T n) (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u) k ijl -
    (correctedScheme3DOp (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
      (gridStep L₃ R₃ m₃) (tauStep T n) κ₁ κ₂ κ₃
      (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) ijl +
     source3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n f k ijl)

theorem localTruncErr3D_def (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ)
    (f u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ m₃ n k : ℕ) :
    localTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ f u m₁ m₂ m₃ n k = fun ijl ↦
      δtFwd (tauStep T n) (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u) k ijl -
        (correctedScheme3DOp (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
          (gridStep L₃ R₃ m₃) (tauStep T n) κ₁ κ₂ κ₃
          (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) ijl +
         source3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n f k ijl) := by rfl

@[simp]
theorem localTruncErr3D_apply (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ)
    (f u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ m₃ n k : ℕ) (ijl : ℤ × ℤ × ℤ) :
    localTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ f u m₁ m₂ m₃ n k ijl =
      δtFwd (tauStep T n) (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u) k ijl -
        (correctedScheme3DOp (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
          (gridStep L₃ R₃ m₃) (tauStep T n) κ₁ κ₂ κ₃
          (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) ijl +
         source3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n f k ijl) := by rfl

/-- Exact reduction of `localTruncErr3D` to `constConvLocalTruncErr3D` at zero convection. -/
theorem localTruncErr3D_eq_constConv_zero (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ)
    (f u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ m₃ n k : ℕ) (ijl : ℤ × ℤ × ℤ) :
    localTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ f u m₁ m₂ m₃ n k ijl =
      constConvLocalTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ 0 0 0 f u m₁ m₂ m₃ n k ijl := by
  simp only [localTruncErr3D_apply, constConvLocalTruncErr3D_apply,
    correctedScheme3DOp_eq_constConv_zero, source3D_eq_constConv_zero]

/-- Local truncation error of the classical 3D Euler scheme `\eqref{scheme_3D_class}`. -/
noncomputable def classicalLocalTruncErr3D (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ)
    (f u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ m₃ n k : ℕ) (ijl : ℤ × ℤ × ℤ) : ℝ :=
  δtFwd (tauStep T n) (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u) k ijl -
    (classicalEuler3DOp (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
      (gridStep L₃ R₃ m₃) κ₁ κ₂ κ₃
      (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) ijl +
     f (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k))

theorem classicalLocalTruncErr3D_def (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ)
    (f u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ m₃ n k : ℕ) :
    classicalLocalTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ f u m₁ m₂ m₃ n k = fun ijl ↦
      δtFwd (tauStep T n) (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u) k ijl -
        (classicalEuler3DOp (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
          (gridStep L₃ R₃ m₃) κ₁ κ₂ κ₃
          (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) ijl +
         f (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)) := by rfl

@[simp]
theorem classicalLocalTruncErr3D_apply (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ)
    (f u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (m₁ m₂ m₃ n k : ℕ) (ijl : ℤ × ℤ × ℤ) :
    classicalLocalTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ f u m₁ m₂ m₃ n k ijl =
      δtFwd (tauStep T n) (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u) k ijl -
        (classicalEuler3DOp (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
          (gridStep L₃ R₃ m₃) κ₁ κ₂ κ₃
          (sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k) ijl +
         f (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)) := by rfl

private lemma abs_mul_le_of3 {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg y) ((abs_nonneg x).trans hx)

private lemma mul_pair_le {c err C hsum hpair : ℝ} (hC : 0 ≤ C) (hp : hpair ≤ hsum)
    (herr : |err| ≤ C * hpair) : |c * err| ≤ |c| * C * hsum := by
  calc |c * err| = |c| * |err| := abs_mul c err
    _ ≤ |c| * (C * hpair) := mul_le_mul_of_nonneg_left herr (abs_nonneg c)
    _ ≤ |c| * (C * hsum) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hC) (abs_nonneg c)
    _ = |c| * C * hsum := by ring

private lemma abs_sum3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)

private lemma abs_sum6_le (a b c d e f : ℝ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  calc |a + b + c + d + e + f|
      ≤ |a + b + c| + |d + e + f| := by
        rw [show a + b + c + d + e + f = (a + b + c) + (d + e + f) by ring]; exact abs_add_le _ _
    _ ≤ (|a| + |b| + |c|) + (|d| + |e| + |f|) := add_le_add (abs_sum3_le ..) (abs_sum3_le ..)
    _ = |a| + |b| + |c| + |d| + |e| + |f| := by ring

private lemma abs_sum3_mul_le {a₁ a₂ a₃ C₁ C₂ C₃ S : ℝ}
    (h₁ : |a₁| ≤ C₁ * S) (h₂ : |a₂| ≤ C₂ * S) (h₃ : |a₃| ≤ C₃ * S) :
    |a₁ + a₂ + a₃| ≤ (C₁ + C₂ + C₃) * S := by
  calc |a₁ + a₂ + a₃| ≤ |a₁| + |a₂| + |a₃| := abs_sum3_le a₁ a₂ a₃
    _ ≤ C₁ * S + C₂ * S + C₃ * S := add_le_add (add_le_add h₁ h₂) h₃
    _ = (C₁ + C₂ + C₃) * S := by ring

private lemma abs_sum6_mul_le {a₁ a₂ a₃ a₄ a₅ a₆ C₁ C₂ C₃ C₄ C₅ C₆ S : ℝ}
    (h₁ : |a₁| ≤ C₁ * S) (h₂ : |a₂| ≤ C₂ * S) (h₃ : |a₃| ≤ C₃ * S)
    (h₄ : |a₄| ≤ C₄ * S) (h₅ : |a₅| ≤ C₅ * S) (h₆ : |a₆| ≤ C₆ * S) :
    |a₁ + a₂ + a₃ + a₄ + a₅ + a₆| ≤ (C₁ + C₂ + C₃ + C₄ + C₅ + C₆) * S := by
  calc |a₁ + a₂ + a₃ + a₄ + a₅ + a₆|
      ≤ |a₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| := abs_sum6_le a₁ a₂ a₃ a₄ a₅ a₆
    _ ≤ C₁ * S + C₂ * S + C₃ * S + C₄ * S + C₅ * S + C₆ * S := by
      linarith only [h₁, h₂, h₃, h₄, h₅, h₆]
    _ = (C₁ + C₂ + C₃ + C₄ + C₅ + C₆) * S := by ring

private lemma am_gm_sq (τ h : ℝ) : τ * h ^ 2 ≤ (τ ^ 2 + h ^ 4) / 2 := by
  nlinarith [sq_nonneg (τ - h ^ 2)]

private lemma h4_le_sq_mul {L R Lmax : ℝ} {m : ℕ} (hL : L < R) (hm : 0 < m)
    (hRL : R - L ≤ Lmax) : gridStep L R m ^ 4 ≤ Lmax ^ 2 * gridStep L R m ^ 2 := by
  have hs := sq_le_sq' (by linarith [gridStep_pos hL hm]) ((gridStep_le_length hL.le hm).trans hRL)
  exact (by ring : gridStep L R m ^ 4 = gridStep L R m ^ 2 * gridStep L R m ^ 2) ▸
    mul_le_mul_of_nonneg_right hs (sq_nonneg _)

private lemma gridCoord_shift_pair3 {L R : ℝ} (m : ℕ) (i : ℤ) :
    gridCoord L R m (i - 1) = gridCoord L R m i - gridStep L R m ∧
      gridCoord L R m (i + 1) = gridCoord L R m i + gridStep L R m :=
  ⟨by rw [show (i - 1 : ℤ) = i + (-1 : ℤ) by ring, gridCoord_add_int]; simp; ring,
   by rw [show (i + 1 : ℤ) = i + (1 : ℤ) by ring, gridCoord_add_int]; simp⟩

private lemma gridPoint3D_mem_closedBox {L₁ R₁ L₂ R₂ L₃ R₃ : ℝ} {m₁ m₂ m₃ : ℕ}
    {ijl : ℤ × ℤ × ℤ} (h₁ : L₁ ≤ R₁) (h₂ : L₂ ≤ R₂) (h₃ : L₃ ≤ R₃)
    (hijl : ijl ∈ omega3D m₁ m₂ m₃) :
    gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl ∈ Icc L₁ R₁ ×ˢ Icc L₂ R₂ ×ˢ Icc L₃ R₃ := by
  have hb := mem_barOmega3D_iff.mp (omega3D_subset_barOmega3D m₁ m₂ m₃ hijl)
  rw [gridPoint3D_def]
  exact ⟨gridCoord_mem_Icc h₁ hb.1.1 hb.1.2, gridCoord_mem_Icc h₂ hb.2.1.1 hb.2.1.2,
    gridCoord_mem_Icc h₃ hb.2.2.1 hb.2.2.2⟩

private lemma sampleGrid3D_1d_bounds {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {u : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u) :
    ∃ M ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ k < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
      let U := sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u
      let hx := gridStep L₁ R₁ m₁; let hy := gridStep L₂ R₂ m₂; let hz := gridStep L₃ R₃ m₃
      let τ := tauStep T n; let xyz := gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl
      let t := gridTime T n k; let D := wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T
      |δtFwd τ U k ijl - (D [.t] u xyz t + (τ / 2) * D [.t, .t] u xyz t)| ≤ M * τ ^ 2 ∧
      |δxSq3D hx (U k) ijl - (D [.x, .x] u xyz t + (hx ^ 2 / 12) * D [.x, .x, .x, .x] u xyz t)| ≤
        M * hx ^ 4 ∧
      |δySq3D hy (U k) ijl - (D [.y, .y] u xyz t + (hy ^ 2 / 12) * D [.y, .y, .y, .y] u xyz t)| ≤
        M * hy ^ 4 ∧
      |δzSq3D hz (U k) ijl - (D [.z, .z] u xyz t + (hz ^ 2 / 12) * D [.z, .z, .z, .z] u xyz t)| ≤
        M * hz ^ 4 ∧
      |ΔxCentered3D hx (U k) ijl - (D [.x] u xyz t + (hx ^ 2 / 6) * D [.x, .x, .x] u xyz t)| ≤
        M * hx ^ 4 ∧
      |ΔyCentered3D hy (U k) ijl - (D [.y] u xyz t + (hy ^ 2 / 6) * D [.y, .y, .y] u xyz t)| ≤
        M * hy ^ 4 ∧
      |ΔzCentered3D hz (U k) ijl - (D [.z] u xyz t + (hz ^ 2 / 6) * D [.z, .z, .z] u xyz t)| ≤
        M * hz ^ 4 ∧
      |δxSq3D hx (U k) ijl - D [.x, .x] u xyz t| ≤ M * hx ^ 2 ∧
      |δySq3D hy (U k) ijl - D [.y, .y] u xyz t| ≤ M * hy ^ 2 ∧
      |δzSq3D hz (U k) ijl - D [.z, .z] u xyz t| ≤ M * hz ^ 2 := by
  have hu' : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 6 6 6 4 u := memC6664_iff.mp hu
  have wb := fun ds hx hy hz ht ↦ wordDeriv3D_bound hu' ds hx hy hz ht
  obtain ⟨Mt3, pt3, hMt3⟩ := wb [.t, .t, .t] (by decide) (by decide) (by decide) (by decide)
  obtain ⟨Mx6, px6, hMx6⟩ := wb [.x, .x, .x, .x, .x, .x]
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨My6, py6, hMy6⟩ := wb [.y, .y, .y, .y, .y, .y]
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨Mz6, pz6, hMz6⟩ := wb [.z, .z, .z, .z, .z, .z]
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨Mx5, px5, hMx5⟩ := wb [.x, .x, .x, .x, .x]
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨My5, py5, hMy5⟩ := wb [.y, .y, .y, .y, .y]
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨Mz5, pz5, hMz5⟩ := wb [.z, .z, .z, .z, .z]
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨Mx4, px4, hMx4⟩ := wb [.x, .x, .x, .x] (by decide) (by decide) (by decide) (by decide)
  obtain ⟨My4, py4, hMy4⟩ := wb [.y, .y, .y, .y] (by decide) (by decide) (by decide) (by decide)
  obtain ⟨Mz4, pz4, hMz4⟩ := wb [.z, .z, .z, .z] (by decide) (by decide) (by decide) (by decide)
  let M := Mt3 + Mx6 + My6 + Mz6 + Mx5 + My5 + Mz5 + Mx4 + My4 + Mz4
  refine ⟨M, by positivity, ?_⟩
  rintro m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk ⟨i, j, l⟩ hijl
  have hijl' := mem_omega3D_iff.mp hijl
  set x := gridCoord L₁ R₁ m₁ i; set y := gridCoord L₂ R₂ m₂ j; set z := gridCoord L₃ R₃ m₃ l
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂; set hz := gridStep L₃ R₃ m₃
  set τ := tauStep T n; set t := gridTime T n k
  have hhx : 0 < hx := gridStep_pos h₁ hm₁; have hhy : 0 < hy := gridStep_pos h₂ hm₂
  have hhz : 0 < hz := gridStep_pos h₃ hm₃; have hτ : 0 < τ := tauStep_pos hT hn
  obtain ⟨hxm, hx0, hxp⟩ := interior_gridCoord_triple h₁.le hijl'.1.1 hijl'.1.2
  obtain ⟨hym, hy0, hyp⟩ := interior_gridCoord_triple h₂.le hijl'.2.1.1 hijl'.2.1.2
  obtain ⟨hzm, hz0, hzp⟩ := interior_gridCoord_triple h₃.le hijl'.2.2.1 hijl'.2.2.2
  have ht0 : t ∈ Icc 0 T := gridTime_mem_Icc hT.le hn hk.le
  have ht1 : t + τ ∈ Icc 0 T := by rw [← gridTime_succ]; exact gridTime_mem_Icc hT.le hn hk
  obtain ⟨hm1, hp1⟩ := gridCoord_shift_pair3 (L := L₁) (R := R₁) m₁ i
  obtain ⟨hm2, hp2⟩ := gridCoord_shift_pair3 (L := L₂) (R := R₂) m₂ j
  obtain ⟨hm3, hp3⟩ := gridCoord_shift_pair3 (L := L₃) (R := R₃) m₃ l
  have memC : ∀ {s r w q : ℝ}, s ∈ Icc L₁ R₁ → r ∈ Icc L₂ R₂ → w ∈ Icc L₃ R₃ → q ∈ Icc 0 T →
      ((s, r, w), q) ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T :=
    fun hs hr hw hq ↦ mem_closedCylinder3D_iff.mpr ⟨⟨hs, hr, hw⟩, hq⟩
  have hst := memSmooth3D_contDiffOn_t hT hu' (ds := []) (m := 3)
    (by simp) (by simp) (by simp) (by simp) hx0 hy0 hz0
  have hsx := memSmooth3D_contDiffOn_x h₁ hu' (ds := []) (m := 6)
    (by simp) (by simp) (by simp) (by simp) hy0 hz0 ht0
  have hsy := memSmooth3D_contDiffOn_y h₂ hu' (ds := []) (m := 6)
    (by simp) (by simp) (by simp) (by simp) hx0 hz0 ht0
  have hsz := memSmooth3D_contDiffOn_z h₃ hu' (ds := []) (m := 6)
    (by simp) (by simp) (by simp) (by simp) hx0 hy0 ht0
  have hdt := forwardTimeTaylor_bound hτ ht0 ht1 hst.1 fun s hs ↦ by
    rw [hst.2 3 (by decide) s hs]; exact hMt3 ((x, y, z), s) (memC hx0 hy0 hz0 hs)
  have hdx4 := centeredSecondDiff_order4_bound hhx hxm hx0 hxp hsx.1 fun s hs ↦ by
    rw [hsx.2 6 (by decide) s hs]; exact hMx6 ((s, y, z), t) (memC hs hy0 hz0 ht0)
  have hdy4 := centeredSecondDiff_order4_bound hhy hym hy0 hyp hsy.1 fun s hs ↦ by
    rw [hsy.2 6 (by decide) s hs]; exact hMy6 ((x, s, z), t) (memC hx0 hs hz0 ht0)
  have hdz4 := centeredSecondDiff_order4_bound hhz hzm hz0 hzp hsz.1 fun s hs ↦ by
    rw [hsz.2 6 (by decide) s hs]; exact hMz6 ((x, y, s), t) (memC hx0 hy0 hs ht0)
  have hdx14 := centeredFirstDiff_order4_bound hhx hxm hx0 hxp (hsx.1.of_le (by norm_num))
    fun s hs ↦ by rw [hsx.2 5 (by decide) s hs]; exact hMx5 ((s, y, z), t) (memC hs hy0 hz0 ht0)
  have hdy14 := centeredFirstDiff_order4_bound hhy hym hy0 hyp (hsy.1.of_le (by norm_num))
    fun s hs ↦ by rw [hsy.2 5 (by decide) s hs]; exact hMy5 ((x, s, z), t) (memC hx0 hs hz0 ht0)
  have hdz14 := centeredFirstDiff_order4_bound hhz hzm hz0 hzp (hsz.1.of_le (by norm_num))
    fun s hs ↦ by rw [hsz.2 5 (by decide) s hs]; exact hMz5 ((x, y, s), t) (memC hx0 hy0 hs ht0)
  have hdx2 := centeredSecondDiff_order2_bound hhx hxm hx0 hxp (hsx.1.of_le (by norm_num))
    fun s hs ↦ by rw [hsx.2 4 (by decide) s hs]; exact hMx4 ((s, y, z), t) (memC hs hy0 hz0 ht0)
  have hdy2 := centeredSecondDiff_order2_bound hhy hym hy0 hyp (hsy.1.of_le (by norm_num))
    fun s hs ↦ by rw [hsy.2 4 (by decide) s hs]; exact hMy4 ((x, s, z), t) (memC hx0 hs hz0 ht0)
  have hdz2 := centeredSecondDiff_order2_bound hhz hzm hz0 hzp (hsz.1.of_le (by norm_num))
    fun s hs ↦ by rw [hsz.2 4 (by decide) s hs]; exact hMz4 ((x, y, s), t) (memC hx0 hy0 hs ht0)
  rw [hst.2 1 (by decide) t ht0, hst.2 2 (by decide) t ht0] at hdt
  rw [hsx.2 2 (by decide) x hx0, hsx.2 4 (by decide) x hx0] at hdx4
  rw [hsy.2 2 (by decide) y hy0, hsy.2 4 (by decide) y hy0] at hdy4
  rw [hsz.2 2 (by decide) z hz0, hsz.2 4 (by decide) z hz0] at hdz4
  rw [hsx.2 1 (by decide) x hx0, hsx.2 3 (by decide) x hx0] at hdx14
  rw [hsy.2 1 (by decide) y hy0, hsy.2 3 (by decide) y hy0] at hdy14
  rw [hsz.2 1 (by decide) z hz0, hsz.2 3 (by decide) z hz0] at hdz14
  rw [hsx.2 2 (by decide) x hx0] at hdx2; rw [hsy.2 2 (by decide) y hy0] at hdy2
  rw [hsz.2 2 (by decide) z hz0] at hdz2
  simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
    wordDeriv3D_nil] at hdt hdx4 hdy4 hdz4 hdx14 hdy14 hdz14 hdx2 hdy2 hdz2
  have hb : ∀ {c d : ℝ}, 0 ≤ c → c ≤ M → 1 ≤ d → c / d ≤ M := fun hc hcm hd ↦
    (div_le_self hc hd).trans hcm
  dsimp only
  simp only [δtFwd_apply, δxSq3D_apply, δySq3D_apply, δzSq3D_apply, ΔxCentered3D_apply,
    ΔyCentered3D_apply, ΔzCentered3D_apply, sampleGrid3D_apply, gridPoint3D_def, gridTime_succ,
    hm1, hp1, hm2, hp2, hm3, hp3]
  refine ⟨hdt.trans (mul_le_mul_of_nonneg_right (hb pt3 ?_ (by norm_num)) (by positivity)),
    hdx4.trans (mul_le_mul_of_nonneg_right (hb px6 ?_ (by norm_num)) (by positivity)),
    hdy4.trans (mul_le_mul_of_nonneg_right (hb py6 ?_ (by norm_num)) (by positivity)),
    hdz4.trans (mul_le_mul_of_nonneg_right (hb pz6 ?_ (by norm_num)) (by positivity)),
    hdx14.trans (mul_le_mul_of_nonneg_right (hb px5 ?_ (by norm_num)) (by positivity)),
    hdy14.trans (mul_le_mul_of_nonneg_right (hb py5 ?_ (by norm_num)) (by positivity)),
    hdz14.trans (mul_le_mul_of_nonneg_right (hb pz5 ?_ (by norm_num)) (by positivity)),
    hdx2.trans (mul_le_mul_of_nonneg_right (hb px4 ?_ (by norm_num)) (by positivity)),
    hdy2.trans (mul_le_mul_of_nonneg_right (hb py4 ?_ (by norm_num)) (by positivity)),
    hdz2.trans (mul_le_mul_of_nonneg_right (hb pz4 ?_ (by norm_num)) (by positivity))⟩
  all_goals dsimp only [M]; linarith only [pt3, px6, py6, pz6, px5, py5, pz5, px4, py4, pz4]

/-- Local truncation error expansion for the 3D constant-convection corrected scheme
(Section 6 and Remark 6.3). -/
theorem constConvLocalTruncErr3D_expansion
    {L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ} {f u : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u)
    (hf : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 2 2 2 1 f)
    (hpde : SatisfiesLinearPDE3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ f u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ k < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
      let hx := gridStep L₁ R₁ m₁; let hy := gridStep L₂ R₂ m₂; let hz := gridStep L₃ R₃ m₃
      let τ := tauStep T n; let rx := stepRatio κ₁ τ hx; let ry := stepRatio κ₂ τ hy
      let rz := stepRatio κ₃ τ hz; let xyz := gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl
      let t := gridTime T n k; let D := wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T
      |constConvLocalTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ f u m₁ m₂ m₃ n k ijl -
        ((κ₁ / 2) * hx ^ 2 * (rx - 1 / 6) * D [.x, .x, .x, .x] u xyz t +
         (κ₂ / 2) * hy ^ 2 * (ry - 1 / 6) * D [.y, .y, .y, .y] u xyz t +
         (κ₃ / 2) * hz ^ 2 * (rz - 1 / 6) * D [.z, .z, .z, .z] u xyz t +
         lam₁ * hx ^ 2 * (rx - 1 / 6) * D [.x, .x, .x] u xyz t +
         lam₂ * hy ^ 2 * (ry - 1 / 6) * D [.y, .y, .y] u xyz t +
         lam₃ * hz ^ 2 * (rz - 1 / 6) * D [.z, .z, .z] u xyz t)| ≤
        C * (τ ^ 2 + hx ^ 4 + hy ^ 4 + hz ^ 4) := by
  have hu' := memC6664_iff.mp hu
  obtain ⟨M, hM0, h1d⟩ := sampleGrid3D_1d_bounds h₁ h₂ h₃ hT hu
  obtain ⟨C1, hC1_0, hC1⟩ := crossDiff3D_δxSq_δySq_bound h₁ h₂ h₃ hT hu
  obtain ⟨C2, hC2_0, hC2⟩ := crossDiff3D_δySq_δzSq_bound h₁ h₂ h₃ hT hu
  obtain ⟨C3, hC3_0, hC3⟩ := crossDiff3D_δxSq_δzSq_bound h₁ h₂ h₃ hT hu
  obtain ⟨C4, hC4_0, hC4⟩ := crossDiff3D_δxSq_Δy_bound h₁ h₂ h₃ hT hu
  obtain ⟨C5, hC5_0, hC5⟩ := crossDiff3D_δxSq_Δz_bound h₁ h₂ h₃ hT hu
  obtain ⟨C6, hC6_0, hC6⟩ := crossDiff3D_δySq_Δx_bound h₁ h₂ h₃ hT hu
  obtain ⟨C7, hC7_0, hC7⟩ := crossDiff3D_δySq_Δz_bound h₁ h₂ h₃ hT hu
  obtain ⟨C8, hC8_0, hC8⟩ := crossDiff3D_δzSq_Δx_bound h₁ h₂ h₃ hT hu
  obtain ⟨C9, hC9_0, hC9⟩ := crossDiff3D_δzSq_Δy_bound h₁ h₂ h₃ hT hu
  obtain ⟨C10, hC10_0, hC10⟩ := crossDiff3D_Δx_Δy_bound h₁ h₂ h₃ hT hu
  obtain ⟨C11, hC11_0, hC11⟩ := crossDiff3D_Δy_Δz_bound h₁ h₂ h₃ hT hu
  obtain ⟨C12, hC12_0, hC12⟩ := crossDiff3D_Δx_Δz_bound h₁ h₂ h₃ hT hu
  have hf0 : ContinuousOn (Function.uncurry f) (closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T) := by
    rw [memSmooth3D_def] at hf
    simpa only [wordDeriv3D_nil] using (hf [] (by decide) (by decide) (by decide) (by decide)).1
  have hpde_cl := satisfiesLinearPDE3D_on_closedCylinder3D h₁ h₂ h₃ hT
    (memSmooth3D_mono hu' (by decide) (by decide) (by decide) (by decide)) hf0 hpde
  have hutt := wordDeriv3D_tt_linearPDE3D h₁ h₂ h₃ hT hu hf hpde
  let Ccross := |κ₁ * κ₂| * C1 + |κ₂ * κ₃| * C2 + |κ₁ * κ₃| * C3 +
    |κ₁ * lam₂| * C4 + |κ₁ * lam₃| * C5 + |κ₂ * lam₁| * C6 + |κ₂ * lam₃| * C7 +
    |κ₃ * lam₁| * C8 + |κ₃ * lam₂| * C9 + |lam₁ * lam₂| * C10 +
    |lam₂ * lam₃| * C11 + |lam₁ * lam₃| * C12
  let Kmax := (lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2) * M / 2 + Ccross
  let C₀ := M + (|κ₁| + |κ₂| + |κ₃| + |lam₁| + |lam₂| + |lam₃|) * M + Kmax
  refine ⟨3 * C₀, by positivity, fun m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk ijl hijl ↦ ?_⟩
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂; set hz := gridStep L₃ R₃ m₃
  set τ := tauStep T n; set rx := stepRatio κ₁ τ hx; set ry := stepRatio κ₂ τ hy
  set rz := stepRatio κ₃ τ hz; set xyz := gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl
  set t := gridTime T n k; set U := sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u
  have hhx : 0 < hx := gridStep_pos h₁ hm₁; have hhy : 0 < hy := gridStep_pos h₂ hm₂
  have hhz : 0 < hz := gridStep_pos h₃ hm₃; have hτ : 0 < τ := tauStep_pos hT hn
  have hq_mem : (xyz, t) ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T :=
    mem_closedCylinder3D_iff.mpr
      ⟨gridPoint3D_mem_closedBox h₁.le h₂.le h₃.le hijl, gridTime_mem_Icc hT.le hn hk.le⟩
  obtain ⟨et, exx4, eyy4, ezz4, ex4, ey4, ez4, exx2, eyy2, ezz2⟩ :=
    h1d m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk ijl hijl
  have hrx : (κ₁ / 2) * hx ^ 2 * rx = (τ / 2) * κ₁ ^ 2 := by
    dsimp only [rx]; rw [stepRatio_def]; field_simp
  have hry : (κ₂ / 2) * hy ^ 2 * ry = (τ / 2) * κ₂ ^ 2 := by
    dsimp only [ry]; rw [stepRatio_def]; field_simp
  have hrz : (κ₃ / 2) * hz ^ 2 * rz = (τ / 2) * κ₃ ^ 2 := by
    dsimp only [rz]; rw [stepRatio_def]; field_simp
  have hrl1 : lam₁ * hx ^ 2 * rx = τ * κ₁ * lam₁ := by
    dsimp only [rx]; rw [stepRatio_def]; field_simp
  have hrl2 : lam₂ * hy ^ 2 * ry = τ * κ₂ * lam₂ := by
    dsimp only [ry]; rw [stepRatio_def]; field_simp
  have hrl3 : lam₃ * hz ^ 2 * rz = τ * κ₃ * lam₃ := by
    dsimp only [rz]; rw [stepRatio_def]; field_simp
  let WD := wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T
  let Tt := δtFwd τ U k ijl - (WD [.t] u xyz t + (τ / 2) * WD [.t, .t] u xyz t)
  let E4 :=
    κ₁ * (δxSq3D hx (U k) ijl -
      (WD [.x, .x] u xyz t + (hx ^ 2 / 12) * WD [.x, .x, .x, .x] u xyz t)) +
    κ₂ * (δySq3D hy (U k) ijl -
      (WD [.y, .y] u xyz t + (hy ^ 2 / 12) * WD [.y, .y, .y, .y] u xyz t)) +
    κ₃ * (δzSq3D hz (U k) ijl -
      (WD [.z, .z] u xyz t + (hz ^ 2 / 12) * WD [.z, .z, .z, .z] u xyz t)) +
    lam₁ * (ΔxCentered3D hx (U k) ijl -
      (WD [.x] u xyz t + (hx ^ 2 / 6) * WD [.x, .x, .x] u xyz t)) +
    lam₂ * (ΔyCentered3D hy (U k) ijl -
      (WD [.y] u xyz t + (hy ^ 2 / 6) * WD [.y, .y, .y] u xyz t)) +
    lam₃ * (ΔzCentered3D hz (U k) ijl -
      (WD [.z] u xyz t + (hz ^ 2 / 6) * WD [.z, .z, .z] u xyz t))
  let Elam :=
    (τ / 2) * lam₁ ^ 2 * (δxSq3D hx (U k) ijl - WD [.x, .x] u xyz t) +
    (τ / 2) * lam₂ ^ 2 * (δySq3D hy (U k) ijl - WD [.y, .y] u xyz t) +
    (τ / 2) * lam₃ ^ 2 * (δzSq3D hz (U k) ijl - WD [.z, .z] u xyz t)
  let Ess :=
    τ * (κ₁ * κ₂ * (δxSq3D hx (fun q ↦ δySq3D hy (U k) q) ijl - WD [.y, .y, .x, .x] u xyz t) +
      κ₂ * κ₃ * (δySq3D hy (fun q ↦ δzSq3D hz (U k) q) ijl - WD [.z, .z, .y, .y] u xyz t) +
      κ₁ * κ₃ * (δxSq3D hx (fun q ↦ δzSq3D hz (U k) q) ijl - WD [.z, .z, .x, .x] u xyz t))
  let Esd :=
    τ * (κ₁ * lam₂ * (δxSq3D hx (fun q ↦ ΔyCentered3D hy (U k) q) ijl - WD [.y, .x, .x] u xyz t) +
      κ₁ * lam₃ * (δxSq3D hx (fun q ↦ ΔzCentered3D hz (U k) q) ijl - WD [.z, .x, .x] u xyz t) +
      κ₂ * lam₁ * (δySq3D hy (fun q ↦ ΔxCentered3D hx (U k) q) ijl - WD [.x, .y, .y] u xyz t) +
      κ₂ * lam₃ * (δySq3D hy (fun q ↦ ΔzCentered3D hz (U k) q) ijl - WD [.z, .y, .y] u xyz t) +
      κ₃ * lam₁ * (δzSq3D hz (fun q ↦ ΔxCentered3D hx (U k) q) ijl - WD [.x, .z, .z] u xyz t) +
      κ₃ * lam₂ * (δzSq3D hz (fun q ↦ ΔyCentered3D hy (U k) q) ijl - WD [.y, .z, .z] u xyz t))
  let Edd :=
    τ * (lam₁ * lam₂ *
        (ΔxCentered3D hx (fun q ↦ ΔyCentered3D hy (U k) q) ijl - WD [.y, .x] u xyz t) +
      lam₂ * lam₃ *
        (ΔyCentered3D hy (fun q ↦ ΔzCentered3D hz (U k) q) ijl - WD [.z, .y] u xyz t) +
      lam₁ * lam₃ *
        (ΔxCentered3D hx (fun q ↦ ΔzCentered3D hz (U k) q) ijl - WD [.z, .x] u xyz t))
  have hid : constConvLocalTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃
        f u m₁ m₂ m₃ n k ijl -
      ((κ₁ / 2) * hx ^ 2 * (rx - 1 / 6) * WD [.x, .x, .x, .x] u xyz t +
       (κ₂ / 2) * hy ^ 2 * (ry - 1 / 6) * WD [.y, .y, .y, .y] u xyz t +
       (κ₃ / 2) * hz ^ 2 * (rz - 1 / 6) * WD [.z, .z, .z, .z] u xyz t +
       lam₁ * hx ^ 2 * (rx - 1 / 6) * WD [.x, .x, .x] u xyz t +
       lam₂ * hy ^ 2 * (ry - 1 / 6) * WD [.y, .y, .y] u xyz t +
       lam₃ * hz ^ 2 * (rz - 1 / 6) * WD [.z, .z, .z] u xyz t) =
      Tt - E4 - Elam - Ess - Esd - Edd := by
    simp only [constConvLocalTruncErr3D_apply, constConvCorrectedScheme3DOp_def,
      source3DConstConv_def]
    dsimp only [Tt, E4, Elam, Ess, Esd, Edd, WD]
    have hp := hpde_cl (xyz, t) hq_mem; have htt := hutt (xyz, t) hq_mem
    dsimp only at hp htt
    have hdx1 : ∀ w, pderivX3 L₁ R₁ w xyz t = wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x] w xyz t :=
      fun w ↦ by simp only [wordDeriv3D_cons_x, wordDeriv3D_nil]
    have hdy1 : ∀ w, pderivY3 L₂ R₂ w xyz t = wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y] w xyz t :=
      fun w ↦ by simp only [wordDeriv3D_cons_y, wordDeriv3D_nil]
    have hdz1 : ∀ w, pderivZ3 L₃ R₃ w xyz t = wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z] w xyz t :=
      fun w ↦ by simp only [wordDeriv3D_cons_z, wordDeriv3D_nil]
    have hdt1 : ∀ w, pderivT3 T w xyz t = wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.t] w xyz t :=
      fun w ↦ by simp only [wordDeriv3D_cons_t, wordDeriv3D_nil]
    rw [hdx1, hdy1, hdz1, hdt1] at hp ⊢
    linear_combination (1 : ℝ) * hp + (τ / 2) * htt -
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x, .x, .x, .x] u xyz t * hrx -
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .y, .y, .y] u xyz t * hry -
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .z, .z, .z] u xyz t * hrz -
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x, .x, .x] u xyz t * hrl1 -
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .y, .y] u xyz t * hrl2 -
      wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .z, .z] u xyz t * hrl3
  have h4s : 0 ≤ hx ^ 4 ∧ 0 ≤ hy ^ 4 ∧ 0 ≤ hz ^ 4 :=
    ⟨pow_nonneg hhx.le 4, pow_nonneg hhy.le 4, pow_nonneg hhz.le 4⟩
  have h2s : hx ^ 2 ≤ hx ^ 2 + hy ^ 2 + hz ^ 2 ∧ hy ^ 2 ≤ hx ^ 2 + hy ^ 2 + hz ^ 2 ∧
      hz ^ 2 ≤ hx ^ 2 + hy ^ 2 + hz ^ 2 :=
    ⟨by linarith only [sq_nonneg hy, sq_nonneg hz], by linarith only [sq_nonneg hx, sq_nonneg hz],
      by linarith only [sq_nonneg hx, sq_nonneg hy]⟩
  have h4p : hx ^ 4 ≤ hx ^ 4 + hy ^ 4 + hz ^ 4 ∧ hy ^ 4 ≤ hx ^ 4 + hy ^ 4 + hz ^ 4 ∧
      hz ^ 4 ≤ hx ^ 4 + hy ^ 4 + hz ^ 4 :=
    ⟨by linarith only [h4s.2.1, h4s.2.2], by linarith only [h4s.1, h4s.2.2],
      by linarith only [h4s.1, h4s.2.1]⟩
  have h12 : hx ^ 2 + hy ^ 2 ≤ hx ^ 2 + hy ^ 2 + hz ^ 2 := by linarith only [sq_nonneg hz]
  have h23 : hy ^ 2 + hz ^ 2 ≤ hx ^ 2 + hy ^ 2 + hz ^ 2 := by linarith only [sq_nonneg hx]
  have h13 : hx ^ 2 + hz ^ 2 ≤ hx ^ 2 + hy ^ 2 + hz ^ 2 := by linarith only [sq_nonneg hy]
  have hE4 : |E4| ≤ (|κ₁| + |κ₂| + |κ₃| + |lam₁| + |lam₂| + |lam₃|) * M *
      (hx ^ 4 + hy ^ 4 + hz ^ 4) :=
    (abs_sum6_mul_le
      (mul_pair_le hM0 h4p.1 exx4 (c := κ₁)) (mul_pair_le hM0 h4p.2.1 eyy4 (c := κ₂))
      (mul_pair_le hM0 h4p.2.2 ezz4 (c := κ₃)) (mul_pair_le hM0 h4p.1 ex4 (c := lam₁))
      (mul_pair_le hM0 h4p.2.1 ey4 (c := lam₂))
      (mul_pair_le hM0 h4p.2.2 ez4 (c := lam₃))).trans_eq (by ring)
  have hElam : |Elam| ≤ ((lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2) * M / 2) *
      (τ * (hx ^ 2 + hy ^ 2 + hz ^ 2)) := by
    have p1 := mul_pair_le hM0 h2s.1 exx2 (c := (τ / 2) * lam₁ ^ 2)
    have p2 := mul_pair_le hM0 h2s.2.1 eyy2 (c := (τ / 2) * lam₂ ^ 2)
    have p3 := mul_pair_le hM0 h2s.2.2 ezz2 (c := (τ / 2) * lam₃ ^ 2)
    rw [abs_of_nonneg (by positivity : 0 ≤ (τ / 2) * lam₁ ^ 2)] at p1
    rw [abs_of_nonneg (by positivity : 0 ≤ (τ / 2) * lam₂ ^ 2)] at p2
    rw [abs_of_nonneg (by positivity : 0 ≤ (τ / 2) * lam₃ ^ 2)] at p3
    exact (abs_sum3_le ..).trans (by linarith only [p1, p2, p3])
  have hEss : |Ess| ≤ (|κ₁ * κ₂| * C1 + |κ₂ * κ₃| * C2 + |κ₁ * κ₃| * C3) *
      (τ * (hx ^ 2 + hy ^ 2 + hz ^ 2)) := by
    dsimp only [Ess]; rw [abs_mul, abs_of_pos hτ]
    have hbd := abs_sum3_mul_le
      (mul_pair_le hC1_0 h12 (hC1 m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk.le ijl hijl) (c := κ₁ * κ₂))
      (mul_pair_le hC2_0 h23 (hC2 m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk.le ijl hijl) (c := κ₂ * κ₃))
      (mul_pair_le hC3_0 h13 (hC3 m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk.le ijl hijl) (c := κ₁ * κ₃))
    exact (mul_le_mul_of_nonneg_left hbd hτ.le).trans_eq (by ring)
  have hEsd : |Esd| ≤ (|κ₁ * lam₂| * C4 + |κ₁ * lam₃| * C5 + |κ₂ * lam₁| * C6 +
      |κ₂ * lam₃| * C7 + |κ₃ * lam₁| * C8 + |κ₃ * lam₂| * C9) *
      (τ * (hx ^ 2 + hy ^ 2 + hz ^ 2)) := by
    dsimp only [Esd]; rw [abs_mul, abs_of_pos hτ]
    have hbd := abs_sum6_mul_le
      (mul_pair_le hC4_0 h12 (hC4 m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk.le ijl hijl) (c := κ₁ * lam₂))
      (mul_pair_le hC5_0 h13 (hC5 m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk.le ijl hijl) (c := κ₁ * lam₃))
      (mul_pair_le hC6_0 h12 (hC6 m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk.le ijl hijl) (c := κ₂ * lam₁))
      (mul_pair_le hC7_0 h23 (hC7 m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk.le ijl hijl) (c := κ₂ * lam₃))
      (mul_pair_le hC8_0 h13 (hC8 m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk.le ijl hijl) (c := κ₃ * lam₁))
      (mul_pair_le hC9_0 h23 (hC9 m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk.le ijl hijl) (c := κ₃ * lam₂))
    exact (mul_le_mul_of_nonneg_left hbd hτ.le).trans_eq (by ring)
  have hEdd : |Edd| ≤ (|lam₁ * lam₂| * C10 + |lam₂ * lam₃| * C11 + |lam₁ * lam₃| * C12) *
      (τ * (hx ^ 2 + hy ^ 2 + hz ^ 2)) := by
    dsimp only [Edd]; rw [abs_mul, abs_of_pos hτ]
    have hbd := abs_sum3_mul_le
      (mul_pair_le hC10_0 h12 (hC10 m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk.le ijl hijl)
        (c := lam₁ * lam₂))
      (mul_pair_le hC11_0 h23 (hC11 m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk.le ijl hijl)
        (c := lam₂ * lam₃))
      (mul_pair_le hC12_0 h13 (hC12 m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk.le ijl hijl)
        (c := lam₁ * lam₃))
    exact (mul_le_mul_of_nonneg_left hbd hτ.le).trans_eq (by ring)
  have htri : |Tt - E4 - Elam - Ess - Esd - Edd| ≤
      |Tt| + |E4| + |Elam| + |Ess| + |Esd| + |Edd| := by
    linarith only [abs_sub (Tt - E4 - Elam - Ess - Esd) Edd,
      abs_sub (Tt - E4 - Elam - Ess) Esd, abs_sub (Tt - E4 - Elam) Ess,
      abs_sub (Tt - E4) Elam, abs_sub Tt E4]
  have hC0 : 0 ≤ C₀ := by positivity
  have hK : |Elam| + |Ess| + |Esd| + |Edd| ≤ Kmax * (τ * (hx ^ 2 + hy ^ 2 + hz ^ 2)) := by
    dsimp only [Kmax, Ccross]; linarith only [hElam, hEss, hEsd, hEdd]
  have hsum : τ ^ 2 + (hx ^ 4 + hy ^ 4 + hz ^ 4) + τ * (hx ^ 2 + hy ^ 2 + hz ^ 2) ≤
      3 * (τ ^ 2 + hx ^ 4 + hy ^ 4 + hz ^ 4) := by
    linarith only [am_gm_sq τ hx, am_gm_sq τ hy, am_gm_sq τ hz,
      sq_nonneg τ, h4s.1, h4s.2.1, h4s.2.2]
  have hKmax0 : 0 ≤ Kmax := by dsimp only [Kmax, Ccross]; positivity
  have hmid0 : 0 ≤ (|κ₁| + |κ₂| + |κ₃| + |lam₁| + |lam₂| + |lam₃|) * M := by positivity
  have hpoly : |Tt| + |E4| + |Elam| + |Ess| + |Esd| + |Edd| ≤
      C₀ * (τ ^ 2 + (hx ^ 4 + hy ^ 4 + hz ^ 4) + τ * (hx ^ 2 + hy ^ 2 + hz ^ 2)) := by
    have c1 : M ≤ C₀ := by dsimp only [C₀]; linarith only [hmid0, hKmax0]
    have c2 : (|κ₁| + |κ₂| + |κ₃| + |lam₁| + |lam₂| + |lam₃|) * M ≤ C₀ := by
      dsimp only [C₀]; linarith only [hM0, hKmax0]
    have c3 : Kmax ≤ C₀ := by dsimp only [C₀]; linarith only [hM0, hmid0]
    have e1 := mul_le_mul_of_nonneg_right c1 (sq_nonneg τ)
    have e2 := mul_le_mul_of_nonneg_right c2 (by positivity : 0 ≤ hx ^ 4 + hy ^ 4 + hz ^ 4)
    have e3 := mul_le_mul_of_nonneg_right c3
      (by positivity : 0 ≤ τ * (hx ^ 2 + hy ^ 2 + hz ^ 2))
    linarith only [et, hE4, hK, e1, e2, e3,
      show C₀ * (τ ^ 2 + (hx ^ 4 + hy ^ 4 + hz ^ 4) + τ * (hx ^ 2 + hy ^ 2 + hz ^ 2)) =
        C₀ * τ ^ 2 + C₀ * (hx ^ 4 + hy ^ 4 + hz ^ 4) +
        C₀ * (τ * (hx ^ 2 + hy ^ 2 + hz ^ 2)) by ring]
  dsimp only; rw [hid]
  exact htri.trans (hpoly.trans ((mul_le_mul_of_nonneg_left hsum hC0).trans_eq (by ring)))

/-- Fourth-order local truncation error for the 3D constant-convection scheme when
$r_x = r_y = r_z = 1/6$. -/
theorem constConvLocalTruncErr3D_order4
    {L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ} {f u : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u)
    (hf : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 2 2 2 1 f)
    (hpde : SatisfiesLinearPDE3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ f u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      stepRatio κ₁ (tauStep T n) (gridStep L₁ R₁ m₁) = 1 / 6 →
      stepRatio κ₂ (tauStep T n) (gridStep L₂ R₂ m₂) = 1 / 6 →
      stepRatio κ₃ (tauStep T n) (gridStep L₃ R₃ m₃) = 1 / 6 →
      ∀ k < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |constConvLocalTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ f u
            m₁ m₂ m₃ n k ijl| ≤
          C * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 4 +
            gridStep L₂ R₂ m₂ ^ 4 + gridStep L₃ R₃ m₃ ^ 4) := by
  obtain ⟨C, hC0, hexp⟩ := constConvLocalTruncErr3D_expansion h₁ h₂ h₃ hT hu hf hpde
  refine ⟨C, hC0, fun m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn hrx hry hrz k hk ijl hijl ↦ ?_⟩
  have h := hexp m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk ijl hijl
  dsimp only at h
  simp only [hrx, hry, hrz, sub_self, mul_zero, zero_mul, add_zero, sub_zero] at h
  exact h

/-- Second-order local truncation error for the 3D constant-convection scheme when
$r_x, r_y, r_z \le R_{\max}$. -/
theorem constConvLocalTruncErr3D_order2
    {L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ Rmax : ℝ}
    {f u : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u)
    (hf : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 2 2 2 1 f)
    (hpde : SatisfiesLinearPDE3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ f u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      stepRatio κ₁ (tauStep T n) (gridStep L₁ R₁ m₁) ≤ Rmax →
      stepRatio κ₂ (tauStep T n) (gridStep L₂ R₂ m₂) ≤ Rmax →
      stepRatio κ₃ (tauStep T n) (gridStep L₃ R₃ m₃) ≤ Rmax →
      ∀ k < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |constConvLocalTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ f u
            m₁ m₂ m₃ n k ijl| ≤
          C * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 2 +
            gridStep L₂ R₂ m₂ ^ 2 + gridStep L₃ R₃ m₃ ^ 2) := by
  have hu' := memC6664_iff.mp hu
  obtain ⟨C0, hC0, hexp⟩ := constConvLocalTruncErr3D_expansion h₁ h₂ h₃ hT hu hf hpde
  have wb := fun ds hx hy hz ht ↦ wordDeriv3D_bound hu' ds hx hy hz ht
  obtain ⟨Mx4, px4, hMx4⟩ := wb [.x, .x, .x, .x] (by decide) (by decide) (by decide) (by decide)
  obtain ⟨My4, py4, hMy4⟩ := wb [.y, .y, .y, .y] (by decide) (by decide) (by decide) (by decide)
  obtain ⟨Mz4, pz4, hMz4⟩ := wb [.z, .z, .z, .z] (by decide) (by decide) (by decide) (by decide)
  obtain ⟨Mx3, px3, hMx3⟩ := wb [.x, .x, .x] (by decide) (by decide) (by decide) (by decide)
  obtain ⟨My3, py3, hMy3⟩ := wb [.y, .y, .y] (by decide) (by decide) (by decide) (by decide)
  obtain ⟨Mz3, pz3, hMz3⟩ := wb [.z, .z, .z] (by decide) (by decide) (by decide) (by decide)
  let R := max Rmax 0 + 1 / 6
  let L := max (R₁ - L₁) (max (R₂ - L₂) (R₃ - L₃))
  let C := C0 * (1 + L ^ 2) + R * ((κ₁ / 2) * Mx4 + (κ₂ / 2) * My4 + (κ₃ / 2) * Mz4 +
    |lam₁| * Mx3 + |lam₂| * My3 + |lam₃| * Mz3)
  refine ⟨C, by positivity, fun m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn hrx hry hrz k hk ijl hijl ↦ ?_⟩
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂; set hz := gridStep L₃ R₃ m₃
  set τ := tauStep T n; set rx := stepRatio κ₁ τ hx; set ry := stepRatio κ₂ τ hy
  set rz := stepRatio κ₃ τ hz; set xyz := gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl
  set t := gridTime T n k
  have hhx : 0 < hx := gridStep_pos h₁ hm₁; have hhy : 0 < hy := gridStep_pos h₂ hm₂
  have hhz : 0 < hz := gridStep_pos h₃ hm₃; have hτ : 0 < τ := tauStep_pos hT hn
  have hrx_a : |rx - 1 / 6| ≤ R := abs_le.mpr
    ⟨by dsimp only [R]; linarith only [stepRatio_pos hκ₁ hτ hhx, le_max_right Rmax 0],
     by dsimp only [R]; linarith only [hrx, le_max_left Rmax 0]⟩
  have hry_a : |ry - 1 / 6| ≤ R := abs_le.mpr
    ⟨by dsimp only [R]; linarith only [stepRatio_pos hκ₂ hτ hhy, le_max_right Rmax 0],
     by dsimp only [R]; linarith only [hry, le_max_left Rmax 0]⟩
  have hrz_a : |rz - 1 / 6| ≤ R := abs_le.mpr
    ⟨by dsimp only [R]; linarith only [stepRatio_pos hκ₃ hτ hhz, le_max_right Rmax 0],
     by dsimp only [R]; linarith only [hrz, le_max_left Rmax 0]⟩
  have hq_mem : (xyz, t) ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T :=
    mem_closedCylinder3D_iff.mpr
      ⟨gridPoint3D_mem_closedBox h₁.le h₂.le h₃.le hijl, gridTime_mem_Icc hT.le hn hk.le⟩
  have h := hexp m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk ijl hijl; dsimp only at h
  let A1 := (κ₁ / 2) * hx ^ 2 * (rx - 1 / 6) *
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x, .x, .x, .x] u xyz t
  let A2 := (κ₂ / 2) * hy ^ 2 * (ry - 1 / 6) *
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .y, .y, .y] u xyz t
  let A3 := (κ₃ / 2) * hz ^ 2 * (rz - 1 / 6) *
    wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .z, .z, .z] u xyz t
  let A4 := lam₁ * hx ^ 2 * (rx - 1 / 6) * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x, .x, .x] u xyz t
  let A5 := lam₂ * hy ^ 2 * (ry - 1 / 6) * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .y, .y] u xyz t
  let A6 := lam₃ * hz ^ 2 * (rz - 1 / 6) * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .z, .z] u xyz t
  have h1 : |A1| ≤ (R * ((κ₁ / 2) * Mx4)) * hx ^ 2 := by
    linarith only [abs_mul_le_of3 (abs_mul_le_of3 (le_of_eq (abs_of_pos
      (show 0 < (κ₁ / 2) * hx ^ 2 by positivity))) hrx_a) (hMx4 (xyz, t) hq_mem)]
  have h2 : |A2| ≤ (R * ((κ₂ / 2) * My4)) * hy ^ 2 := by
    linarith only [abs_mul_le_of3 (abs_mul_le_of3 (le_of_eq (abs_of_pos
      (show 0 < (κ₂ / 2) * hy ^ 2 by positivity))) hry_a) (hMy4 (xyz, t) hq_mem)]
  have h3 : |A3| ≤ (R * ((κ₃ / 2) * Mz4)) * hz ^ 2 := by
    linarith only [abs_mul_le_of3 (abs_mul_le_of3 (le_of_eq (abs_of_pos
      (show 0 < (κ₃ / 2) * hz ^ 2 by positivity))) hrz_a) (hMz4 (xyz, t) hq_mem)]
  have h4 : |A4| ≤ (R * (|lam₁| * Mx3)) * hx ^ 2 := by
    linarith only [abs_mul_le_of3 (abs_mul_le_of3 (abs_mul_le_of3 (le_refl |lam₁|)
      (le_of_eq (abs_of_pos (sq_pos_of_pos hhx)))) hrx_a) (hMx3 (xyz, t) hq_mem)]
  have h5 : |A5| ≤ (R * (|lam₂| * My3)) * hy ^ 2 := by
    linarith only [abs_mul_le_of3 (abs_mul_le_of3 (abs_mul_le_of3 (le_refl |lam₂|)
      (le_of_eq (abs_of_pos (sq_pos_of_pos hhy)))) hry_a) (hMy3 (xyz, t) hq_mem)]
  have h6 : |A6| ≤ (R * (|lam₃| * Mz3)) * hz ^ 2 := by
    linarith only [abs_mul_le_of3 (abs_mul_le_of3 (abs_mul_le_of3 (le_refl |lam₃|)
      (le_of_eq (abs_of_pos (sq_pos_of_pos hhz)))) hrz_a) (hMz3 (xyz, t) hq_mem)]
  have htri : |constConvLocalTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃
        f u m₁ m₂ m₃ n k ijl| ≤
      |constConvLocalTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃
          f u m₁ m₂ m₃ n k ijl - (A1 + A2 + A3 + A4 + A5 + A6)| +
      (|A1| + |A2| + |A3| + |A4| + |A5| + |A6|) := by
    have ha0 := abs_add_le (constConvLocalTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃
      f u m₁ m₂ m₃ n k ijl - (A1 + A2 + A3 + A4 + A5 + A6)) (A1 + A2 + A3 + A4 + A5 + A6)
    rw [sub_add_cancel] at ha0
    exact ha0.trans (add_le_add le_rfl (abs_sum6_le A1 A2 A3 A4 A5 A6))
  have hhx4 := h4_le_sq_mul (Lmax := L) h₁ hm₁ (le_max_left _ _)
  have hhy4 := h4_le_sq_mul (Lmax := L) h₂ hm₂ ((le_max_left _ _).trans (le_max_right _ _))
  have hhz4 := h4_le_sq_mul (Lmax := L) h₃ hm₃ ((le_max_right _ _).trans (le_max_right _ _))
  have hpoly : τ ^ 2 + hx ^ 4 + hy ^ 4 + hz ^ 4 ≤
      (1 + L ^ 2) * (τ ^ 2 + hx ^ 2 + hy ^ 2 + hz ^ 2) := by
    linarith only [show 0 ≤ L ^ 2 * τ ^ 2 by positivity, sq_nonneg hx, sq_nonneg hy, sq_nonneg hz,
      hhx4, hhy4, hhz4]
  have hC0p := (mul_le_mul_of_nonneg_left hpoly hC0).trans_eq (by ring :
    C0 * ((1 + L ^ 2) * (τ ^ 2 + hx ^ 2 + hy ^ 2 + hz ^ 2)) =
      C0 * (1 + L ^ 2) * (τ ^ 2 + hx ^ 2 + hy ^ 2 + hz ^ 2))
  have hR0 : 0 ≤ R := by dsimp only [R]; linarith only [le_max_right Rmax 0]
  let K1 := R * ((κ₁ / 2) * Mx4 + |lam₁| * Mx3)
  let K2 := R * ((κ₂ / 2) * My4 + |lam₂| * My3)
  let K3 := R * ((κ₃ / 2) * Mz4 + |lam₃| * Mz3)
  have hlead_le : K1 * hx ^ 2 + K2 * hy ^ 2 + K3 * hz ^ 2 ≤
      (K1 + K2 + K3) * (τ ^ 2 + hx ^ 2 + hy ^ 2 + hz ^ 2) := by
    have p1 : 0 ≤ K1 * (τ ^ 2 + hy ^ 2 + hz ^ 2) := by dsimp only [K1]; positivity
    have p2 : 0 ≤ K2 * (τ ^ 2 + hx ^ 2 + hz ^ 2) := by dsimp only [K2]; positivity
    have p3 : 0 ≤ K3 * (τ ^ 2 + hx ^ 2 + hy ^ 2) := by dsimp only [K3]; positivity
    linarith only [p1, p2, p3]
  have hfin : C0 * (1 + L ^ 2) * (τ ^ 2 + hx ^ 2 + hy ^ 2 + hz ^ 2) +
      (K1 + K2 + K3) * (τ ^ 2 + hx ^ 2 + hy ^ 2 + hz ^ 2) =
      C * (τ ^ 2 + hx ^ 2 + hy ^ 2 + hz ^ 2) := by dsimp only [C, K1, K2, K3]; ring
  dsimp only [K1, K2, K3] at hlead_le hfin
  linarith only [htri, h, hC0p, h1, h2, h3, h4, h5, h6, hlead_le, hfin]

/-- Local truncation error expansion `\eqref{3D_diffu2}` for 3D pure diffusion. -/
theorem localTruncErr3D_expansion {L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ}
    {f u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u)
    (hf : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 2 2 2 1 f)
    (hpde : SatisfiesLinearPDE3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ 0 0 0 f u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ k < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
      let hx := gridStep L₁ R₁ m₁; let hy := gridStep L₂ R₂ m₂; let hz := gridStep L₃ R₃ m₃
      let τ := tauStep T n; let rx := stepRatio κ₁ τ hx; let ry := stepRatio κ₂ τ hy
      let rz := stepRatio κ₃ τ hz; let xyz := gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl
      let t := gridTime T n k; let D := wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T
      |localTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ f u m₁ m₂ m₃ n k ijl -
        ((κ₁ / 2) * hx ^ 2 * (rx - 1 / 6) * D [.x, .x, .x, .x] u xyz t +
         (κ₂ / 2) * hy ^ 2 * (ry - 1 / 6) * D [.y, .y, .y, .y] u xyz t +
         (κ₃ / 2) * hz ^ 2 * (rz - 1 / 6) * D [.z, .z, .z, .z] u xyz t)| ≤
        C * (τ ^ 2 + hx ^ 4 + hy ^ 4 + hz ^ 4) := by
  obtain ⟨C, hC0, h⟩ := constConvLocalTruncErr3D_expansion h₁ h₂ h₃ hT hu hf hpde
  refine ⟨C, hC0, fun m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk ijl hijl ↦ ?_⟩
  have h' := h m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk ijl hijl
  dsimp only at h' ⊢; simp only [zero_mul, add_zero] at h'
  simpa only [localTruncErr3D_eq_constConv_zero] using h'

/-- Fourth-order local truncation error for `\eqref{3D_diffu2}` when $r_x = r_y = r_z = 1/6$. -/
theorem localTruncErr3D_order4 {L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ}
    {f u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u)
    (hf : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 2 2 2 1 f)
    (hpde : SatisfiesLinearPDE3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ 0 0 0 f u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      stepRatio κ₁ (tauStep T n) (gridStep L₁ R₁ m₁) = 1 / 6 →
      stepRatio κ₂ (tauStep T n) (gridStep L₂ R₂ m₂) = 1 / 6 →
      stepRatio κ₃ (tauStep T n) (gridStep L₃ R₃ m₃) = 1 / 6 →
      ∀ k < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |localTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ f u m₁ m₂ m₃ n k ijl| ≤
          C * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 4 +
            gridStep L₂ R₂ m₂ ^ 4 + gridStep L₃ R₃ m₃ ^ 4) := by
  obtain ⟨C, hC0, h⟩ := constConvLocalTruncErr3D_order4 h₁ h₂ h₃ hT hu hf hpde
  exact ⟨C, hC0, fun m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn hrx hry hrz k hk ijl hijl ↦ by
    rw [localTruncErr3D_eq_constConv_zero]
    exact h m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn hrx hry hrz k hk ijl hijl⟩

/-- Second-order local truncation error for `\eqref{3D_diffu2}` when
$r_x, r_y, r_z \le R_{\max}$. -/
theorem localTruncErr3D_order2 {L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ Rmax : ℝ}
    {f u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u)
    (hf : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 2 2 2 1 f)
    (hpde : SatisfiesLinearPDE3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ 0 0 0 f u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      stepRatio κ₁ (tauStep T n) (gridStep L₁ R₁ m₁) ≤ Rmax →
      stepRatio κ₂ (tauStep T n) (gridStep L₂ R₂ m₂) ≤ Rmax →
      stepRatio κ₃ (tauStep T n) (gridStep L₃ R₃ m₃) ≤ Rmax →
      ∀ k < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |localTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ f u m₁ m₂ m₃ n k ijl| ≤
          C * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 2 +
            gridStep L₂ R₂ m₂ ^ 2 + gridStep L₃ R₃ m₃ ^ 2) := by
  obtain ⟨C, hC0, h⟩ :=
    constConvLocalTruncErr3D_order2 (Rmax := Rmax) h₁ h₂ h₃ hT hκ₁ hκ₂ hκ₃ hu hf hpde
  exact ⟨C, hC0, fun m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn hrx hry hrz k hk ijl hijl ↦ by
    rw [localTruncErr3D_eq_constConv_zero]
    exact h m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn hrx hry hrz k hk ijl hijl⟩

/-- Global first-order in time, second-order in space local truncation error
$O(\tau + h_x^2 + h_y^2 + h_z^2)$ for the classical 3D Euler scheme `\eqref{scheme_3D_class}`. -/
theorem classicalLocalTruncErr3D_order2 {L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ}
    {f u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u)
    (hf : ContinuousOn (Function.uncurry f) (closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T))
    (hpde : SatisfiesLinearPDE3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ 0 0 0 f u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n →
      ∀ k < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |classicalLocalTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ f u m₁ m₂ m₃ n k ijl| ≤
          C * (tauStep T n + gridStep L₁ R₁ m₁ ^ 2 +
            gridStep L₂ R₂ m₂ ^ 2 + gridStep L₃ R₃ m₃ ^ 2) := by
  have hu' := memC6664_iff.mp hu
  obtain ⟨M, hM0, h1d⟩ := sampleGrid3D_1d_bounds h₁ h₂ h₃ hT hu
  obtain ⟨Mt2, hMt2_0, hMt2⟩ :=
    wordDeriv3D_bound hu' [.t, .t] (by decide) (by decide) (by decide) (by decide)
  have hpde_cl := satisfiesLinearPDE3D_on_closedCylinder3D h₁ h₂ h₃ hT
    (memSmooth3D_mono hu' (by decide) (by decide) (by decide) (by decide)) hf hpde
  let C := M * T + Mt2 / 2 + (|κ₁| + |κ₂| + |κ₃|) * M
  refine ⟨C, by positivity, fun m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk ijl hijl ↦ ?_⟩
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂; set hz := gridStep L₃ R₃ m₃
  set τ := tauStep T n; set xyz := gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl
  set t := gridTime T n k; set U := sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u
  have hhx : 0 < hx := gridStep_pos h₁ hm₁; have hhy : 0 < hy := gridStep_pos h₂ hm₂
  have hhz : 0 < hz := gridStep_pos h₃ hm₃; have hτ : 0 < τ := tauStep_pos hT hn
  have hq_mem : (xyz, t) ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T :=
    mem_closedCylinder3D_iff.mpr
      ⟨gridPoint3D_mem_closedBox h₁.le h₂.le h₃.le hijl, gridTime_mem_Icc hT.le hn hk.le⟩
  obtain ⟨et, _, _, _, _, _, _, exx2, eyy2, ezz2⟩ :=
    h1d m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn k hk ijl hijl
  have hid : classicalLocalTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ f u m₁ m₂ m₃ n k ijl =
      (δtFwd τ U k ijl - wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.t] u xyz t) -
      κ₁ * (δxSq3D hx (U k) ijl - wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.x, .x] u xyz t) -
      κ₂ * (δySq3D hy (U k) ijl - wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.y, .y] u xyz t) -
      κ₃ * (δzSq3D hz (U k) ijl - wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.z, .z] u xyz t) := by
    rw [classicalLocalTruncErr3D_apply, classicalEuler3DOp_def]
    have hp := hpde_cl (xyz, t) hq_mem; dsimp only at hp
    have hpt : wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.t] u xyz t = pderivT3 T u xyz t := by
      simp only [wordDeriv3D_cons_t, wordDeriv3D_nil]
    rw [hpt, hp]; ring
  have e0 : |δtFwd τ U k ijl - wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.t] u xyz t| ≤
      (M * T + Mt2 / 2) * τ := by
    have h1 : |δtFwd τ U k ijl - wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.t] u xyz t| ≤
        |δtFwd τ U k ijl - (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.t] u xyz t +
          (τ / 2) * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.t, .t] u xyz t)| +
        |(τ / 2) * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.t, .t] u xyz t| := by
      have ha := abs_add_le (δtFwd τ U k ijl - (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.t] u xyz t +
          (τ / 2) * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.t, .t] u xyz t))
        ((τ / 2) * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.t, .t] u xyz t)
      rwa [show δtFwd τ U k ijl - (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.t] u xyz t +
          (τ / 2) * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.t, .t] u xyz t) +
          (τ / 2) * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.t, .t] u xyz t =
        δtFwd τ U k ijl - wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.t] u xyz t by ring] at ha
    have h2 : |(τ / 2) * wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T [.t, .t] u xyz t| ≤ (Mt2 / 2) * τ := by
      have hm := abs_mul_le_of3 (le_of_eq (abs_of_nonneg (by positivity : 0 ≤ τ / 2)))
        (hMt2 (xyz, t) hq_mem)
      linarith only [hm]
    have h3 : M * τ ^ 2 ≤ M * T * τ := by
      calc M * τ ^ 2 = M * τ * τ := by ring
        _ ≤ M * T * τ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (tauStep_le_horizon hT.le hn) hM0)
            hτ.le
    linarith only [h1, et, h2, h3]
  have e1 := (abs_mul_le_of3 (le_refl |κ₁|) exx2).trans_eq (mul_assoc _ _ _).symm
  have e2 := (abs_mul_le_of3 (le_refl |κ₂|) eyy2).trans_eq (mul_assoc _ _ _).symm
  have e3 := (abs_mul_le_of3 (le_refl |κ₃|) ezz2).trans_eq (mul_assoc _ _ _).symm
  have htri : ∀ x₀ x₁ x₂ x₃ : ℝ, |x₀ - x₁ - x₂ - x₃| ≤ |x₀| + |x₁| + |x₂| + |x₃| :=
    fun x₀ x₁ x₂ x₃ ↦ by
      linarith only [abs_sub (x₀ - x₁ - x₂) x₃, abs_sub (x₀ - x₁) x₂, abs_sub x₀ x₁]
  have pA : 0 ≤ (M * T + Mt2 / 2) * (hx ^ 2 + hy ^ 2 + hz ^ 2) := by positivity
  have p1 : 0 ≤ |κ₁| * M * (τ + hy ^ 2 + hz ^ 2) := by positivity
  have p2 : 0 ≤ |κ₂| * M * (τ + hx ^ 2 + hz ^ 2) := by positivity
  have p3 : 0 ≤ |κ₃| * M * (τ + hx ^ 2 + hy ^ 2) := by positivity
  have hCeq : C * (τ + hx ^ 2 + hy ^ 2 + hz ^ 2) -
      ((M * T + Mt2 / 2) * τ + |κ₁| * M * hx ^ 2 + |κ₂| * M * hy ^ 2 + |κ₃| * M * hz ^ 2) =
      (M * T + Mt2 / 2) * (hx ^ 2 + hy ^ 2 + hz ^ 2) + |κ₁| * M * (τ + hy ^ 2 + hz ^ 2) +
        |κ₂| * M * (τ + hx ^ 2 + hz ^ 2) + |κ₃| * M * (τ + hx ^ 2 + hy ^ 2) := by
    dsimp only [C]; ring
  rw [hid]; refine (htri _ _ _ _).trans ?_
  linarith only [e0, e1, e2, e3, pA, p1, p2, p3, hCeq]

/-! ### 2. Section 6 Theorem 2 and Remark 6.3 Optimal Convergence -/

/-- Optimal global $L^\infty$ convergence for the 3D constant-convection corrected scheme under
`CFL3DConstConv`, with uniform constant $c_2$ independent of $(m_1, m_2, m_3, n, u_{\mathrm{num}},
k)$ (Remark 6.3). -/
theorem thm_convergence_3D_constConv
    {L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ : ℝ}
    {φ : (ℝ × ℝ × ℝ) → ℝ} {α f u : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u)
    (hf : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 2 2 2 1 f)
    (hibvp : SatisfiesLinearIBVP3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ φ α f u) :
    ∃ c₂ ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n → ∀ u_num,
      IsConstConvCorrectedScheme3DSol L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃
        m₁ m₂ m₃ n φ α f u_num →
      CFL3DConstConv (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂) (gridStep L₃ R₃ m₃)
        (tauStep T n) κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ →
      ∀ k ≤ n,
        gridSupNorm3D m₁ m₂ m₃
            (fun ijl ↦ sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k ijl - u_num k ijl) ≤
          if stepRatio κ₁ (tauStep T n) (gridStep L₁ R₁ m₁) = 1 / 6 ∧
              stepRatio κ₂ (tauStep T n) (gridStep L₂ R₂ m₂) = 1 / 6 ∧
              stepRatio κ₃ (tauStep T n) (gridStep L₃ R₃ m₃) = 1 / 6
          then c₂ * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 4 +
            gridStep L₂ R₂ m₂ ^ 4 + gridStep L₃ R₃ m₃ ^ 4)
          else c₂ * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 2 +
            gridStep L₂ R₂ m₂ ^ 2 + gridStep L₃ R₃ m₃ ^ 2) := by
  rw [satisfiesLinearIBVP3D_def] at hibvp
  obtain ⟨C4, hC4_0, hC4⟩ := constConvLocalTruncErr3D_order4 h₁ h₂ h₃ hT hu hf hibvp.1
  obtain ⟨C2, hC2_0, hC2⟩ := constConvLocalTruncErr3D_order2 (Rmax := 1 / 4)
    h₁ h₂ h₃ hT hκ₁ hκ₂ hκ₃ hu hf hibvp.1
  refine ⟨T * max C4 C2, mul_nonneg hT.le (le_max_of_le_left hC4_0), ?_⟩
  intro m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn u_num hu_num hcfl k hk
  rw [isConstConvCorrectedScheme3DSol_def] at hu_num
  set hx := gridStep L₁ R₁ m₁; set hy := gridStep L₂ R₂ m₂; set hz := gridStep L₃ R₃ m₃
  set τ := tauStep T n
  have hhx : 0 < hx := gridStep_pos h₁ hm₁; have hhy : 0 < hy := gridStep_pos h₂ hm₂
  have hhz : 0 < hz := gridStep_pos h₃ hm₃; have hτ : 0 < τ := tauStep_pos hT hn
  let e : ℕ → (ℤ × ℤ × ℤ) → ℝ :=
    fun l ijl ↦ sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u l ijl - u_num l ijl
  let p : ℕ → (ℤ × ℤ × ℤ) → ℝ := fun l ijl ↦
    if ijl ∈ omega3D m₁ m₂ m₃ then
      constConvLocalTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ f u m₁ m₂ m₃ n l ijl
    else 0
  have he_step : ∀ l < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
      δtFwd τ e l ijl =
        constConvCorrectedScheme3DOp hx hy hz τ κ₁ κ₂ κ₃ lam₁ lam₂ lam₃ (e l) ijl + p l ijl := by
    intro l hl ijl hijl; dsimp only [e, p]
    rw [δtFwd_sub, hu_num.1 l hl ijl hijl, constConvCorrectedScheme3DOp_sub,
      constConvLocalTruncErr3D_apply]
    simp only [hijl, ↓reduceIte]; ring
  have he_init : ∀ ijl ∈ barOmega3D m₁ m₂ m₃, e 0 ijl = 0 := by
    intro ijl hijl
    have hb := mem_barOmega3D_iff.mp hijl
    have hxyz : gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl ∈
        closure (rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃) := by
      rw [closure_rectDomain3D h₁ h₂ h₃, gridPoint3D_def]
      exact ⟨gridCoord_mem_Icc h₁.le hb.1.1 hb.1.2,
        gridCoord_mem_Icc h₂.le hb.2.1.1 hb.2.1.2,
        gridCoord_mem_Icc h₃.le hb.2.2.1 hb.2.2.2⟩
    dsimp only [e]
    rw [sampleGrid3D_apply, gridTime_zero, hibvp.2.1 _ hxyz, hu_num.2.1 ijl hijl, sub_self]
  have he_bdy : ∀ l, 1 ≤ l → l ≤ n → ∀ ijl ∈ gamma3D m₁ m₂ m₃, e l ijl = 0 := by
    intro l hl1 hln ijl hijl
    have hbar : ijl ∈ barOmega3D m₁ m₂ m₃ := (mem_gamma3D_iff.mp hijl).1
    have hfr := (mem_gamma3D_iff_gridPoint3D_mem_frontier h₁ h₂ h₃ hm₁ hm₂ hm₃ hbar).mp hijl
    have ht_mem : gridTime T n l ∈ Ioc 0 T := by
      refine ⟨?_, (gridTime_mem_Icc hT.le hn hln).2⟩
      rw [gridTime_def]; exact mul_pos (Nat.cast_pos.mpr (by omega)) hτ
    dsimp only [e]
    rw [sampleGrid3D_apply, hibvp.2.2 _ hfr _ ht_mem, hu_num.2.2 l hl1 hln ijl hijl, sub_self]
  have hest := apriori_estimate_3D_constConv hκ₁ hκ₂ hκ₃ hhx hhy hhz hτ hcfl
    he_step he_init he_bdy k hk
  simp only [gridSupNorm3D_zero, zero_add] at hest
  have hτk : τ * (k : ℝ) ≤ T := by
    calc τ * (k : ℝ) ≤ τ * (n : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hτ.le
      _ = gridTime T n n := by rw [gridTime_def]; ring
      _ = T := gridTime_end T hn
  have hbound : ∀ {C' A : ℝ}, C' ≤ max C4 C2 → 0 ≤ A →
      (∀ l < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
        |constConvLocalTruncErr3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ lam₁ lam₂ lam₃
          f u m₁ m₂ m₃ n l ijl| ≤ C' * A) →
      gridSupNorm3D m₁ m₂ m₃ (e k) ≤ T * max C4 C2 * A := by
    intro C' A hC'le hA0 hp_int
    have hp_bnd : ∀ l ∈ Finset.range k, gridSupNorm3D m₁ m₂ m₃ (p l) ≤ max C4 C2 * A := by
      intro l hl
      have hln : l < n := (Finset.mem_range.mp hl).trans_le hk
      rw [gridSupNorm3D_le_iff]; intro ijl _; dsimp only [p]
      by_cases hijl : ijl ∈ omega3D m₁ m₂ m₃
      · simp only [hijl, ↓reduceIte]
        exact (hp_int l hln ijl hijl).trans (mul_le_mul_of_nonneg_right hC'le hA0)
      · simp only [hijl, ↓reduceIte, abs_zero]
        exact mul_nonneg (le_max_of_le_left hC4_0) hA0
    calc gridSupNorm3D m₁ m₂ m₃ (e k)
        ≤ τ * ∑ l ∈ Finset.range k, gridSupNorm3D m₁ m₂ m₃ (p l) := hest
      _ ≤ τ * ∑ _l ∈ Finset.range k, max C4 C2 * A :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hp_bnd) hτ.le
      _ = (τ * (k : ℝ)) * (max C4 C2 * A) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ T * (max C4 C2 * A) :=
          mul_le_mul_of_nonneg_right hτk (mul_nonneg (le_max_of_le_left hC4_0) hA0)
      _ = T * max C4 C2 * A := by ring
  split_ifs with hratio
  · exact hbound (le_max_left _ _) (by positivity)
      (hC4 m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn hratio.1 hratio.2.1 hratio.2.2)
  · rcases cfl3DPureDiff_iff.mp (cfl3DConstConv_cfl3DPureDiff hcfl) with ⟨hrx_le, hry_le, hrz_le⟩
    exact hbound (le_max_right _ _) (by positivity)
      (hC2 m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn hrx_le hry_le hrz_le)

/-- Theorem 2 (, lines 644--660): Optimal global $L^\infty$ convergence of the 3D
corrected pure-diffusion scheme `\eqref{3D_diffu2}` under `\eqref{3d_CFL}`
($\max\{r_x, r_y, r_z\} \le 1/4$). -/
theorem thm2_convergence_3D_pureDiff
    {L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ}
    {φ : (ℝ × ℝ × ℝ) → ℝ} {α f u : (ℝ × ℝ × ℝ) → ℝ → ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hu : MemC6664 L₁ R₁ L₂ R₂ L₃ R₃ T u)
    (hf : MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T 2 2 2 1 f)
    (hibvp : SatisfiesLinearIBVP3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ 0 0 0 φ α f u) :
    ∃ c₂ ≥ 0, ∀ (m₁ m₂ m₃ n : ℕ), 0 < m₁ → 0 < m₂ → 0 < m₃ → 0 < n → ∀ u_num,
      IsCorrectedScheme3DSol L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n φ α f u_num →
      CFL3DPureDiff (stepRatio κ₁ (tauStep T n) (gridStep L₁ R₁ m₁))
        (stepRatio κ₂ (tauStep T n) (gridStep L₂ R₂ m₂))
        (stepRatio κ₃ (tauStep T n) (gridStep L₃ R₃ m₃)) →
      ∀ k ≤ n,
        gridSupNorm3D m₁ m₂ m₃
            (fun ijl ↦ sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k ijl - u_num k ijl) ≤
          if stepRatio κ₁ (tauStep T n) (gridStep L₁ R₁ m₁) = 1 / 6 ∧
              stepRatio κ₂ (tauStep T n) (gridStep L₂ R₂ m₂) = 1 / 6 ∧
              stepRatio κ₃ (tauStep T n) (gridStep L₃ R₃ m₃) = 1 / 6
          then c₂ * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 4 +
            gridStep L₂ R₂ m₂ ^ 4 + gridStep L₃ R₃ m₃ ^ 4)
          else c₂ * (tauStep T n ^ 2 + gridStep L₁ R₁ m₁ ^ 2 +
            gridStep L₂ R₂ m₂ ^ 2 + gridStep L₃ R₃ m₃ ^ 2) := by
  obtain ⟨c₂, hc₂0, h⟩ := thm_convergence_3D_constConv h₁ h₂ h₃ hT hκ₁ hκ₂ hκ₃ hu hf hibvp
  refine ⟨c₂, hc₂0, fun m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn u_num hsol hcfl k hk ↦ ?_⟩
  have hsol' : IsConstConvCorrectedScheme3DSol L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ 0 0 0
      m₁ m₂ m₃ n φ α f u_num := by
    rw [isCorrectedScheme3DSol_def] at hsol
    rw [isConstConvCorrectedScheme3DSol_def]
    refine ⟨fun l hl ijl hijl ↦ ?_, hsol.2.1, hsol.2.2⟩
    rw [hsol.1 l hl ijl hijl, correctedScheme3DOp_eq_constConv_zero, source3D_eq_constConv_zero]
  have hcfl' := cfl3DConstConv_of_pureDiff hκ₁ hκ₂ hκ₃
    (gridStep_pos h₁ hm₁) (gridStep_pos h₂ hm₂) (gridStep_pos h₃ hm₃) (tauStep_pos hT hn) hcfl
  exact h m₁ m₂ m₃ n hm₁ hm₂ hm₃ hn u_num hsol' hcfl' k hk

/-! ### 3. Classical 3D Stability, Figure `Stable3D.eps`, and Section 7 Comparisons -/

private lemma abs_list_weighted_sum_le3 {B : ℝ} (xs : List (ℝ × ℝ))
    (hw : ∀ p ∈ xs, 0 ≤ p.1) (hval : ∀ p ∈ xs, |p.2| ≤ B) :
    |(xs.map fun p ↦ p.1 * p.2).sum| ≤ (xs.map Prod.fst).sum * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha1 := hw a (by simp)
    have h1 : |a.1 * a.2| ≤ a.1 * B := by
      rw [abs_mul, abs_of_nonneg ha1]; exact mul_le_mul_of_nonneg_left (hval a (by simp)) ha1
    have h2 := ih (fun p hp ↦ hw p (by simp [hp])) (fun p hp ↦ hval p (by simp [hp]))
    linarith only [abs_add_le (a.1 * a.2) (xs.map fun p ↦ p.1 * p.2).sum, h1, h2]

/-- Discrete $L^\infty$ a priori stability estimate for the classical 3D explicit Euler scheme
`\eqref{scheme_3D_class}` under `ClassicalCFL3D` ($r_x + r_y + r_z \le 1/2$, Remark 6.3). -/
theorem apriori_estimate_3D_classical {hx hy hz τ κ₁ κ₂ κ₃ : ℝ} {m₁ m₂ m₃ n : ℕ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hhx : 0 < hx) (hhy : 0 < hy) (hhz : 0 < hz) (hτ : 0 < τ)
    (hcfl : ClassicalCFL3D (stepRatio κ₁ τ hx) (stepRatio κ₂ τ hy) (stepRatio κ₃ τ hz))
    {φ : (ℤ × ℤ × ℤ) → ℝ} {p v : ℕ → (ℤ × ℤ × ℤ) → ℝ}
    (hint : ∀ k < n, ∀ ijl ∈ omega3D m₁ m₂ m₃,
      δtFwd τ v k ijl = classicalEuler3DOp hx hy hz κ₁ κ₂ κ₃ (v k) ijl + p k ijl)
    (hinit : ∀ ijl ∈ barOmega3D m₁ m₂ m₃, v 0 ijl = φ ijl)
    (hbd : ∀ k, 1 ≤ k → k ≤ n → ∀ ijl ∈ gamma3D m₁ m₂ m₃, v k ijl = 0) :
    ∀ k ≤ n, gridSupNorm3D m₁ m₂ m₃ (v k) ≤
      gridSupNorm3D m₁ m₂ m₃ φ + τ * ∑ l ∈ Finset.range k, gridSupNorm3D m₁ m₂ m₃ (p l) := by
  rw [classicalCFL3D_def] at hcfl
  set rx := stepRatio κ₁ τ hx; set ry := stepRatio κ₂ τ hy; set rz := stepRatio κ₃ τ hz
  have hrx : 0 < rx := stepRatio_pos hκ₁ hτ hhx
  have hry : 0 < ry := stepRatio_pos hκ₂ hτ hhy
  have hrz : 0 < rz := stepRatio_pos hκ₃ hτ hhz
  have h0 : 0 ≤ 1 - 2 * rx - 2 * ry - 2 * rz := by linarith only [hcfl]
  let w7 : List (ℝ × (ℤ × ℤ × ℤ)) :=
    [(1 - 2 * rx - 2 * ry - 2 * rz, (0, 0, 0)),
     (rx, (1, 0, 0)), (rx, (-1, 0, 0)), (ry, (0, 1, 0)),
     (ry, (0, -1, 0)), (rz, (0, 0, 1)), (rz, (0, 0, -1))]
  have hw7_sum : (w7.map Prod.fst).sum = 1 := by
    simp only [w7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  have hw7_nn : ∀ q ∈ w7, 0 ≤ q.1 ∧ |q.2.1| ≤ 1 ∧ |q.2.2.1| ≤ 1 ∧ |q.2.2.2| ≤ 1 := by
    intro q hq; simp only [w7, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
    · exact h0
    all_goals linarith only [hrx, hry, hrz]
  have hw7_eq : ∀ (w : (ℤ × ℤ × ℤ) → ℝ) (i j l : ℤ),
      w (i, j, l) + τ * classicalEuler3DOp hx hy hz κ₁ κ₂ κ₃ w (i, j, l) =
        (w7.map fun q ↦ q.1 * w (i + q.2.1, j + q.2.2.1, l + q.2.2.2)).sum := by
    intro w i j l
    simp only [w7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      show ∀ a : ℤ, a + (-1 : ℤ) = a - 1 from fun _ ↦ by ring,
      classicalEuler3DOp_def, δxSq3D_apply, δySq3D_apply, δzSq3D_apply,
      rx, ry, rz, stepRatio_def]
    field_simp; ring
  intro k hk
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, gridSupNorm3D_le_iff]
    exact fun ijl hijl ↦ by rw [hinit ijl hijl]; exact abs_le_gridSupNorm3D φ hijl
  | succ k ih =>
    have hstep : gridSupNorm3D m₁ m₂ m₃ (v (k + 1)) ≤
        gridSupNorm3D m₁ m₂ m₃ (v k) + τ * gridSupNorm3D m₁ m₂ m₃ (p k) := by
      rw [gridSupNorm3D_le_iff]; intro ijl hijl
      by_cases hom : ijl ∈ omega3D m₁ m₂ m₃
      · rcases ijl with ⟨i, j, l⟩
        have heq := hint k (by omega) (i, j, l) hom; rw [δtFwd_apply, div_eq_iff hτ.ne'] at heq
        have hv1 : v (k + 1) (i, j, l) =
            (v k (i, j, l) + τ * classicalEuler3DOp hx hy hz κ₁ κ₂ κ₃ (v k) (i, j, l)) +
              τ * p k (i, j, l) := by linarith only [heq]
        rw [hv1, hw7_eq]
        have hwbound := abs_list_weighted_sum_le3
          (w7.map fun q : ℝ × (ℤ × ℤ × ℤ) ↦ (q.1, v k (i + q.2.1, j + q.2.2.1, l + q.2.2.2)))
          (fun q hq ↦ by rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩; exact (hw7_nn r hr).1)
          (fun q hq ↦ by
            rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩; have hr' := (hw7_nn r hr).2
            exact abs_le_gridSupNorm3D (v k)
              (shift_mem_barOmega3D_of_mem_omega3D hom hr'.1 hr'.2.1 hr'.2.2))
        simp only [List.map_map, Function.comp_def] at hwbound; rw [hw7_sum, one_mul] at hwbound
        have hp_le : |τ * p k (i, j, l)| ≤ τ * gridSupNorm3D m₁ m₂ m₃ (p k) := by
          rw [abs_mul, abs_of_pos hτ]
          exact mul_le_mul_of_nonneg_left (abs_le_gridSupNorm3D (p k) hijl) hτ.le
        exact (abs_add_le _ _).trans (add_le_add hwbound hp_le)
      · rw [hbd (k + 1) (Nat.succ_pos k) hk ijl (mem_gamma3D_iff.mpr ⟨hijl, hom⟩), abs_zero]
        exact add_nonneg (gridSupNorm3D_nonneg m₁ m₂ m₃ (v k))
          (mul_nonneg hτ.le (gridSupNorm3D_nonneg m₁ m₂ m₃ (p k)))
    rw [Finset.sum_range_succ, mul_add]; linarith only [hstep, ih (by omega)]

/-- The corner `(1/4, 1/4, 1/4)` of the 3D corrected CFL cube lies outside the classical 3D
stability pyramid `r_x + r_y + r_z ≤ 1/2` (Figure `Stable3D.eps`, ). -/
theorem cfl3D_cube_not_in_classical_witness :
    CFL3DPureDiff (1 / 4) (1 / 4) (1 / 4) ∧ ¬ ClassicalCFL3D (1 / 4) (1 / 4) (1 / 4) := by
  rw [cfl3DPureDiff_iff, classicalCFL3D_def]; norm_num

/-- The point `(1/3, 1/24, 1/24)` of the classical 3D stability pyramid lies outside the 3D
corrected CFL cube `\max{r_x, r_y, r_z} ≤ 1/4` (Figure `Stable3D.eps`, ). -/
theorem cfl3D_classical_not_in_cube_witness :
    ClassicalCFL3D (1 / 3) (1 / 24) (1 / 24) ∧ ¬ CFL3DPureDiff (1 / 3) (1 / 24) (1 / 24) := by
  rw [cfl3DPureDiff_iff, classicalCFL3D_def]; norm_num

/-- On the isotropic diagonal $r_x = r_y = r_z = r$, the 3D corrected scheme requires $r \le 1/4$
whereas the classical 3D Euler scheme requires $r \le 1/6$ (Table `tabConclu1`). -/
theorem cfl3D_equal_ratio_comparison (r : ℝ) :
    (CFL3DPureDiff r r r ↔ r ≤ 1 / 4) ∧ (ClassicalCFL3D r r r ↔ r ≤ 1 / 6) := by
  rw [cfl3DPureDiff_iff, classicalCFL3D_def]
  exact ⟨⟨fun h ↦ h.1, fun h ↦ ⟨h, h, h⟩⟩, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

/-- In 3D, the corrected CFL cube $[0, 1/4]^3$ has volume $1/64$, strictly smaller than the
classical CFL pyramid $\{r_x, r_y, r_z \ge 0,\ r_x + r_y + r_z \le 1/2\}$ of volume $(1/2)^3 / 6 =
1/48$ (Section 6, Figure `Stable3D.eps`). -/
theorem cfl3D_cube_volume_lt_pyramid : (1 / 4 : ℝ) ^ 3 < (1 / 2 : ℝ) ^ 3 / 6 := by norm_num

/-- In 2D, the corrected CFL square $[0, 1/2]^2$ has area $1/4$, equal to twice the classical CFL
simplex $\{r_x, r_y \ge 0,\ r_x + r_y \le 1/2\}$ of area $(1/2)^2 / 2 = 1/8$ (Section 7,
Table `tabConclu1`). -/
theorem cfl2D_square_area_eq_double_triangle : (1 / 2 : ℝ) ^ 2 = 2 * ((1 / 2 : ℝ) ^ 2 / 2) := by
  norm_num

/-! ### 4. Example 7 (, Table 8a) and Joint Non-Vacuity Witness -/

/-- Exact solution $u(x, y, z, t) = \exp\bigl(\frac{1}{2}(x + y + z) - t\bigr)$ of Example 7
(, line 1333). -/
noncomputable def example7ExactSol (xyz : ℝ × ℝ × ℝ) (t : ℝ) : ℝ :=
  Real.exp ((xyz.1 + xyz.2.1 + xyz.2.2) / 2 - t)

theorem example7ExactSol_def :
    example7ExactSol = fun xyz t ↦ Real.exp ((xyz.1 + xyz.2.1 + xyz.2.2) / 2 - t) := by rfl

@[simp]
theorem example7ExactSol_apply (xyz : ℝ × ℝ × ℝ) (t : ℝ) :
    example7ExactSol xyz t = Real.exp ((xyz.1 + xyz.2.1 + xyz.2.2) / 2 - t) := by rfl

/-- Matching PDE source term $f(x, y, z, t) = \bigl(-1 - \frac{\kappa_1 + \kappa_2 + \kappa_3}{4}
\bigr) u(x, y, z, t)$ for Example 7. -/
noncomputable def example7Source (κ₁ κ₂ κ₃ : ℝ) (xyz : ℝ × ℝ × ℝ) (t : ℝ) : ℝ :=
  (-1 - (κ₁ + κ₂ + κ₃) / 4) * example7ExactSol xyz t

theorem example7Source_def (κ₁ κ₂ κ₃ : ℝ) :
    example7Source κ₁ κ₂ κ₃ =
      fun xyz t ↦ (-1 - (κ₁ + κ₂ + κ₃) / 4) * example7ExactSol xyz t := by rfl

@[simp]
theorem example7Source_apply (κ₁ κ₂ κ₃ : ℝ) (xyz : ℝ × ℝ × ℝ) (t : ℝ) :
    example7Source κ₁ κ₂ κ₃ xyz t = (-1 - (κ₁ + κ₂ + κ₃) / 4) * example7ExactSol xyz t := by rfl

/-- Explicit time-marching construction realizing `IsCorrectedScheme3DSol`. -/
noncomputable def correctedScheme3DSol (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ)
    (m₁ m₂ m₃ n : ℕ) (φ : (ℝ × ℝ × ℝ) → ℝ) (α f : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    ℕ → (ℤ × ℤ × ℤ) → ℝ
  | 0, ijl => φ (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl)
  | k + 1, ijl =>
    if ijl ∈ omega3D m₁ m₂ m₃ then
      correctedScheme3DSol L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n φ α f k ijl +
        tauStep T n * (correctedScheme3DOp (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
          (gridStep L₃ R₃ m₃) (tauStep T n) κ₁ κ₂ κ₃
          (correctedScheme3DSol L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n φ α f k) ijl +
          source3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n f k ijl)
    else α (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n (k + 1))

theorem correctedScheme3DSol_def (L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ)
    (m₁ m₂ m₃ n : ℕ) (φ : (ℝ × ℝ × ℝ) → ℝ) (α f : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    correctedScheme3DSol L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n φ α f 0 =
      (fun ijl ↦ φ (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl)) ∧
    ∀ k, correctedScheme3DSol L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n φ α f (k + 1) =
      fun ijl ↦
        if ijl ∈ omega3D m₁ m₂ m₃ then
          correctedScheme3DSol L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n φ α f k ijl +
            tauStep T n * (correctedScheme3DOp (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
              (gridStep L₃ R₃ m₃) (tauStep T n) κ₁ κ₂ κ₃
              (correctedScheme3DSol L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n φ α f k) ijl +
              source3D L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n f k ijl)
        else α (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n (k + 1)) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- The explicit recursion `correctedScheme3DSol` satisfies `IsCorrectedScheme3DSol` whenever
`0 < T` and `0 < n`. -/
theorem correctedScheme3DSol_isSol {L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ : ℝ}
    {m₁ m₂ m₃ n : ℕ} (hT : 0 < T) (hn : 0 < n)
    (φ : (ℝ × ℝ × ℝ) → ℝ) (α f : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    IsCorrectedScheme3DSol L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n φ α f
      (correctedScheme3DSol L₁ R₁ L₂ R₂ L₃ R₃ T κ₁ κ₂ κ₃ m₁ m₂ m₃ n φ α f) := by
  have hτ : tauStep T n ≠ 0 := (tauStep_pos hT hn).ne'
  rw [isCorrectedScheme3DSol_def]
  refine ⟨fun k _ ijl hijl ↦ ?_, fun _ _ ↦ rfl, fun k hk1 _ ijl hijl ↦ ?_⟩
  · rw [δtFwd_apply, (correctedScheme3DSol_def ..).2 k]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hijl h)]; field_simp; ring
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [(correctedScheme3DSol_def ..).2 k']; dsimp only
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (mem_gamma3D_iff.mp hijl).2

private lemma memSmooth3D_of_contDiff {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} (px py pz pt : ℕ)
    {u : (ℝ × ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) (hT : 0 < T)
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    MemSmooth3D L₁ R₁ L₂ R₂ L₃ R₃ T px py pz pt u := by
  have hstep : ∀ (F : ((ℝ × ℝ × ℝ) × ℝ) → ℝ) (a b s₀ : ℝ) (g : ℝ → (ℝ × ℝ × ℝ) × ℝ)
      (v : (ℝ × ℝ × ℝ) × ℝ) (w : ℝ → ℝ), a < b → s₀ ∈ Icc a b → ContDiff ℝ ∞ F →
      EqOn w (F ∘ g) (Icc a b) → HasDerivAt g v s₀ →
      derivWithin w (Icc a b) s₀ = fderiv ℝ F (g s₀) v := fun F a b s₀ g v w hab hs₀ hF hEq hg ↦ by
    rw [derivWithin_congr hEq (hEq hs₀)]
    exact ((hF.differentiable (by simp) (g s₀)).hasFDerivAt.comp_hasDerivAt s₀ hg
      |>.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab s₀ hs₀)
  have hex : ∀ ds : List Coord3D, ∃ F : ((ℝ × ℝ × ℝ) × ℝ) → ℝ, ContDiff ℝ ∞ F ∧
      EqOn (Function.uncurry (wordDeriv3D L₁ R₁ L₂ R₂ L₃ R₃ T ds u)) F
        (closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T) := by
    intro ds; induction ds with
    | nil => exact ⟨Function.uncurry u, hu, fun _ _ ↦ by simp [wordDeriv3D_nil]⟩
    | cons d ds ih =>
      obtain ⟨F, hF, hEq⟩ := ih
      have hFc : ∀ v, ContDiff ℝ ∞ (fun q ↦ fderiv ℝ F q v) :=
        fun v ↦ (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      cases d with
      | x =>
        refine ⟨_, hFc ((1, 0, 0), 0), fun ⟨⟨x, y, z⟩, t⟩ hq ↦ ?_⟩
        rcases mem_closedCylinder3D_iff.mp hq with ⟨⟨hx, hy, hz⟩, ht⟩
        simpa only [Function.uncurry, wordDeriv3D_cons_x, pderivX3_apply] using
          hstep F L₁ R₁ x (fun s ↦ ((s, y, z), t)) ((1, 0, 0), 0) _ h₁ hx hF
            (fun s hs ↦ hEq (mem_closedCylinder3D_iff.mpr ⟨⟨hs, hy, hz⟩, ht⟩))
            (((hasDerivAt_id x).prodMk (hasDerivAt_const x (y, z))).prodMk (hasDerivAt_const x t))
      | y =>
        refine ⟨_, hFc ((0, 1, 0), 0), fun ⟨⟨x, y, z⟩, t⟩ hq ↦ ?_⟩
        rcases mem_closedCylinder3D_iff.mp hq with ⟨⟨hx, hy, hz⟩, ht⟩
        simpa only [Function.uncurry, wordDeriv3D_cons_y, pderivY3_apply] using
          hstep F L₂ R₂ y (fun s ↦ ((x, s, z), t)) ((0, 1, 0), 0) _ h₂ hy hF
            (fun s hs ↦ hEq (mem_closedCylinder3D_iff.mpr ⟨⟨hx, hs, hz⟩, ht⟩))
            (((hasDerivAt_const y x).prodMk
              ((hasDerivAt_id y).prodMk (hasDerivAt_const y z))).prodMk (hasDerivAt_const y t))
      | z =>
        refine ⟨_, hFc ((0, 0, 1), 0), fun ⟨⟨x, y, z⟩, t⟩ hq ↦ ?_⟩
        rcases mem_closedCylinder3D_iff.mp hq with ⟨⟨hx, hy, hz⟩, ht⟩
        simpa only [Function.uncurry, wordDeriv3D_cons_z, pderivZ3_apply] using
          hstep F L₃ R₃ z (fun s ↦ ((x, y, s), t)) ((0, 0, 1), 0) _ h₃ hz hF
            (fun s hs ↦ hEq (mem_closedCylinder3D_iff.mpr ⟨⟨hx, hy, hs⟩, ht⟩))
            (((hasDerivAt_const z x).prodMk
              ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))).prodMk (hasDerivAt_const z t))
      | t =>
        refine ⟨_, hFc ((0, 0, 0), 1), fun ⟨⟨x, y, z⟩, t⟩ hq ↦ ?_⟩
        rcases mem_closedCylinder3D_iff.mp hq with ⟨⟨hx, hy, hz⟩, ht⟩
        simpa only [Function.uncurry, wordDeriv3D_cons_t, pderivT3_apply] using
          hstep F 0 T t (fun s ↦ ((x, y, z), s)) ((0, 0, 0), 1) _ hT ht hF
            (fun s hs ↦ hEq (mem_closedCylinder3D_iff.mpr ⟨⟨hx, hy, hz⟩, hs⟩))
            ((hasDerivAt_const t (x, y, z)).prodMk (hasDerivAt_id t))
  rw [memSmooth3D_def]; intro ds _ _ _ _; obtain ⟨F, hF, hEq⟩ := hex ds
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hc : ∀ {a b : ℝ} {g : ℝ → (ℝ × ℝ × ℝ) × ℝ} {w : ℝ → ℝ}, Differentiable ℝ g →
      (∀ s ∈ Icc a b, w s = F (g s)) → DifferentiableOn ℝ w (Icc a b) :=
    fun hg hcongr ↦ (hFd.comp hg).differentiableOn.congr hcongr
  refine ⟨hF.continuous.continuousOn.congr hEq,
    fun _ y hy z hz t ht ↦ hc ((differentiable_id.prodMk (differentiable_const (y, z))).prodMk
      (differentiable_const t)) fun x hx ↦
        @hEq ((x, y, z), t) (mem_closedCylinder3D_iff.mpr ⟨⟨hx, hy, hz⟩, ht⟩),
    fun _ x hx z hz t ht ↦ hc (((differentiable_const x).prodMk
      (differentiable_id.prodMk (differentiable_const z))).prodMk (differentiable_const t))
      fun y hy ↦ @hEq ((x, y, z), t) (mem_closedCylinder3D_iff.mpr ⟨⟨hx, hy, hz⟩, ht⟩),
    fun _ x hx y hy t ht ↦ hc (((differentiable_const x).prodMk
      ((differentiable_const y).prodMk differentiable_id)).prodMk (differentiable_const t))
      fun z hz ↦ @hEq ((x, y, z), t) (mem_closedCylinder3D_iff.mpr ⟨⟨hx, hy, hz⟩, ht⟩),
    fun _ x hx y hy z hz ↦ hc ((differentiable_const (x, y, z)).prodMk differentiable_id)
      fun t ht ↦ @hEq ((x, y, z), t) (mem_closedCylinder3D_iff.mpr ⟨⟨hx, hy, hz⟩, ht⟩)⟩

/-- Joint non-vacuity witness for Example 7 (, Table 8a) and Theorem 2: for all `κ₁, κ₂, κ₃ >
0`, `example7ExactSol` and `example7Source κ₁ κ₂ κ₃`
satisfy `MemC6664`, `MemSmooth3D 0 1 0 1 0 1 1 2 2 2 1`, and `SatisfiesLinearIBVP3D`; moreover,
both Case I (`κ₁ = κ₂ = κ₃ = 1`, `(5, 5, 5, 150)`) and Case II (`κ₁ = 1, κ₂ = 1/100, κ₃ = 1/25`,
`(5, 50, 25, 150)`) satisfy `r_x = r_y = r_z = 1/6`, `CFL3DPureDiff`, and admit concrete
`IsCorrectedScheme3DSol` solutions. -/
theorem example7_joint_witness :
    (∀ κ₁ κ₂ κ₃ : ℝ, 0 < κ₁ → 0 < κ₂ → 0 < κ₃ →
      MemC6664 0 1 0 1 0 1 1 example7ExactSol ∧
      MemSmooth3D 0 1 0 1 0 1 1 2 2 2 1 (example7Source κ₁ κ₂ κ₃) ∧
      SatisfiesLinearIBVP3D 0 1 0 1 0 1 1 κ₁ κ₂ κ₃ 0 0 0
        (fun xyz ↦ example7ExactSol xyz 0) example7ExactSol
        (example7Source κ₁ κ₂ κ₃) example7ExactSol) ∧
    (let rx₁ := stepRatio 1 (tauStep 1 150) (gridStep 0 1 5)
     let ry₁ := stepRatio 1 (tauStep 1 150) (gridStep 0 1 5)
     let rz₁ := stepRatio 1 (tauStep 1 150) (gridStep 0 1 5)
     rx₁ = 1 / 6 ∧ ry₁ = 1 / 6 ∧ rz₁ = 1 / 6 ∧ CFL3DPureDiff rx₁ ry₁ rz₁ ∧
       IsCorrectedScheme3DSol 0 1 0 1 0 1 1 1 1 1 5 5 5 150
         (fun xyz ↦ example7ExactSol xyz 0) example7ExactSol
         (example7Source 1 1 1)
         (correctedScheme3DSol 0 1 0 1 0 1 1 1 1 1 5 5 5 150
           (fun xyz ↦ example7ExactSol xyz 0) example7ExactSol (example7Source 1 1 1))) ∧
    (let rx₂ := stepRatio 1 (tauStep 1 150) (gridStep 0 1 5)
     let ry₂ := stepRatio (1 / 100) (tauStep 1 150) (gridStep 0 1 50)
     let rz₂ := stepRatio (1 / 25) (tauStep 1 150) (gridStep 0 1 25)
     rx₂ = 1 / 6 ∧ ry₂ = 1 / 6 ∧ rz₂ = 1 / 6 ∧ CFL3DPureDiff rx₂ ry₂ rz₂ ∧
       IsCorrectedScheme3DSol 0 1 0 1 0 1 1 1 (1 / 100) (1 / 25) 5 50 25 150
         (fun xyz ↦ example7ExactSol xyz 0) example7ExactSol
         (example7Source 1 (1 / 100) (1 / 25))
         (correctedScheme3DSol 0 1 0 1 0 1 1 1 (1 / 100) (1 / 25) 5 50 25 150
           (fun xyz ↦ example7ExactSol xyz 0) example7ExactSol
           (example7Source 1 (1 / 100) (1 / 25)))) := by
  have hu_cd : ContDiff ℝ ∞ (Function.uncurry example7ExactSol) := by
    have harg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℝ ↦
        (q.1.1 + q.1.2.1 + q.1.2.2) / 2 - q.2) :=
      ((((contDiff_fst.comp contDiff_fst).add
        (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).add
        (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).div_const 2).sub contDiff_snd
    exact Real.contDiff_exp.comp harg
  have hu_mem : MemC6664 0 1 0 1 0 1 1 example7ExactSol :=
    memC6664_iff.mpr (memSmooth3D_of_contDiff 6 6 6 4 zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one hu_cd)
  have hdw01 : ∀ {g : ℝ → ℝ} {v s : ℝ}, s ∈ Icc (0 : ℝ) 1 → HasDerivAt g v s →
      derivWithin g (Icc 0 1) s = v := fun hs hg ↦
    hg.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one _ hs)
  have h1d : ∀ {g : ℝ → ℝ} {c s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      (∀ r ∈ Icc (0 : ℝ) 1, g r = Real.exp (c + r / 2)) →
      derivWithin g (Icc 0 1) s = (1 / 2) * Real.exp (c + s / 2) := fun {g c s} hs hg ↦ by
    rw [derivWithin_congr hg (hg s hs)]
    exact hdw01 hs ((((hasDerivAt_id s).div_const 2).const_add c).exp.congr_deriv
      (by simp only [id_eq]; ring))
  have h2d : ∀ {g : ℝ → ℝ} {c s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      (∀ r ∈ Icc (0 : ℝ) 1, g r = (1 / 2) * Real.exp (c + r / 2)) →
      derivWithin g (Icc 0 1) s = (1 / 4) * Real.exp (c + s / 2) := fun {g c s} hs hg ↦ by
    rw [derivWithin_congr hg (hg s hs)]
    have ha := ((hasDerivAt_id s).div_const 2).const_add c
    exact hdw01 hs ((ha.exp.const_mul (1 / 2 : ℝ)).congr_deriv (by simp only [id_eq]; ring))
  have hux : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y z t,
      wordDeriv3D 0 1 0 1 0 1 1 [.x] example7ExactSol (x, y, z) t =
        (1 / 2) * Real.exp ((y + z) / 2 - t + x / 2) := fun x hx y z t ↦ by
    rw [wordDeriv3D_cons_x, wordDeriv3D_nil, pderivX3_apply]
    exact h1d hx fun s _ ↦ by simp only [example7ExactSol_apply]; ring_nf
  have huxx : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y z t,
      wordDeriv3D 0 1 0 1 0 1 1 [.x, .x] example7ExactSol (x, y, z) t =
        (1 / 4 : ℝ) * example7ExactSol (x, y, z) t := fun x hx y z t ↦ by
    rw [wordDeriv3D_cons_x, pderivX3_apply, h2d hx (fun s hs ↦ hux s hs y z t),
      example7ExactSol_apply]; congr 2; ring
  have huy : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x z t,
      wordDeriv3D 0 1 0 1 0 1 1 [.y] example7ExactSol (x, y, z) t =
        (1 / 2) * Real.exp ((x + z) / 2 - t + y / 2) := fun y hy x z t ↦ by
    rw [wordDeriv3D_cons_y, wordDeriv3D_nil, pderivY3_apply]
    exact h1d hy fun s _ ↦ by simp only [example7ExactSol_apply]; ring_nf
  have huyy : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x z t,
      wordDeriv3D 0 1 0 1 0 1 1 [.y, .y] example7ExactSol (x, y, z) t =
        (1 / 4 : ℝ) * example7ExactSol (x, y, z) t := fun y hy x z t ↦ by
    rw [wordDeriv3D_cons_y, pderivY3_apply, h2d hy (fun s hs ↦ huy s hs x z t),
      example7ExactSol_apply]; congr 2; ring
  have huz : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x y t,
      wordDeriv3D 0 1 0 1 0 1 1 [.z] example7ExactSol (x, y, z) t =
        (1 / 2) * Real.exp ((x + y) / 2 - t + z / 2) := fun z hz x y t ↦ by
    rw [wordDeriv3D_cons_z, wordDeriv3D_nil, pderivZ3_apply]
    exact h1d hz fun s _ ↦ by simp only [example7ExactSol_apply]; ring_nf
  have huzz : ∀ z ∈ Icc (0 : ℝ) 1, ∀ x y t,
      wordDeriv3D 0 1 0 1 0 1 1 [.z, .z] example7ExactSol (x, y, z) t =
        (1 / 4 : ℝ) * example7ExactSol (x, y, z) t := fun z hz x y t ↦ by
    rw [wordDeriv3D_cons_z, pderivZ3_apply, h2d hz (fun s hs ↦ huz s hs x y t),
      example7ExactSol_apply]; congr 2; ring
  have hut : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y z,
      pderivT3 1 example7ExactSol (x, y, z) t = -example7ExactSol (x, y, z) t := fun t ht x y z ↦ by
    rw [pderivT3_apply]
    have ha : HasDerivAt (fun s : ℝ ↦ (x + y + z) / 2 - s) (-1) t :=
      (hasDerivAt_id t).const_sub ((x + y + z) / 2)
    exact hdw01 ht (by simpa only [example7ExactSol_apply, mul_neg, mul_one] using ha.exp)
  refine ⟨?_, ?_, ?_⟩
  · intro κ₁ κ₂ κ₃ _ _ _
    refine ⟨hu_mem, memSmooth3D_of_contDiff 2 2 2 1 zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one (contDiff_const.mul hu_cd), ?_⟩
    rw [satisfiesLinearIBVP3D_def, satisfiesLinearPDE3D_def]
    refine ⟨?_, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    rintro ⟨x, y, z⟩ hxyz t ⟨ht1, ht2⟩
    rcases mem_rectDomain3D_iff.mp hxyz with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩
    rw [hut t ⟨ht1.le, ht2⟩ x y z, huxx x ⟨hx1.le, hx2.le⟩ y z t,
      huyy y ⟨hy1.le, hy2.le⟩ x z t, huzz z ⟨hz1.le, hz2.le⟩ x y t, example7Source_apply]
    ring
  · dsimp only
    have hr : stepRatio 1 (tauStep 1 150) (gridStep 0 1 5) = 1 / 6 := by
      rw [stepRatio_def, tauStep_def, gridStep_def]; norm_num
    refine ⟨hr, hr, hr, ?_, correctedScheme3DSol_isSol zero_lt_one (by norm_num) _ _ _⟩
    rw [cfl3DPureDiff_iff, hr]; norm_num
  · dsimp only
    have hr1 : stepRatio 1 (tauStep 1 150) (gridStep 0 1 5) = 1 / 6 := by
      rw [stepRatio_def, tauStep_def, gridStep_def]; norm_num
    have hr2 : stepRatio (1 / 100) (tauStep 1 150) (gridStep 0 1 50) = 1 / 6 := by
      rw [stepRatio_def, tauStep_def, gridStep_def]; norm_num
    have hr3 : stepRatio (1 / 25) (tauStep 1 150) (gridStep 0 1 25) = 1 / 6 := by
      rw [stepRatio_def, tauStep_def, gridStep_def]; norm_num
    refine ⟨hr1, hr2, hr3, ?_, correctedScheme3DSol_isSol zero_lt_one (by norm_num) _ _ _⟩
    rw [cfl3DPureDiff_iff, hr1, hr2, hr3]; norm_num

end Papers.arxiv_2205_05864
