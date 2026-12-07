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
public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Order.Interval.Finset.Defs

/-!
# Domains, Grids, Finite-Difference Operators, and Discrete Maximum Norms

This module establishes the foundational continuous domains, space-time meshes, finite-difference
operators, and discrete $L^\infty$ norms for the two- and three-dimensional convection-diffusion
equations studied in `arXiv:2205.05864v1`, proved under standard Lean axioms:

* Rectangular spatial domains `rectDomain2D` ($\Omega = (L_1, R_1) \times (L_2, R_2)$) and
  `rectDomain3D` ($\Omega = (L_1, R_1) \times (L_2, R_2) \times (L_3, R_3)$), their space-time
  closures `closedCylinder2D` and `closedCylinder3D`, and exact characterizations of $\bar{\Omega}$
  and $\Gamma = \partial \Omega$.
* Uniform space-time meshes (`gridStep`, `tauStep`, `stepRatio`, `gridPoint2D`, `gridPoint3D`),
  discrete index sets $\bar{\omega}, \omega, \gamma$ (`barOmega2D`, `omega2D`, `gamma2D`,
  `barOmega3D`, `omega3D`, `gamma3D`), and proofs that $\omega$ and $\gamma$ correspond precisely
  to grid nodes lying in $\Omega$ and $\Gamma$.
* Forward temporal difference `δtFwd`, centered spatial difference operators (`δxFwd`, `δyFwd`,
  `δxSq`, `δySq`, `ΔxCentered`, `ΔyCentered`, and 3D analogues) built on
  `NumericalAnalysis.evenCenteredDiff` and `NumericalAnalysis.oddAvgDiff`, and discrete
  $L^\infty$ norms `gridSupNorm2D` and `gridSupNorm3D`.

## Main declarations

* `Papers.arxiv_2205_05864.rectDomain2D`, `Papers.arxiv_2205_05864.rectDomain3D`
* `Papers.arxiv_2205_05864.barOmega2D`, `Papers.arxiv_2205_05864.omega2D`,
  `Papers.arxiv_2205_05864.gamma2D`
* `Papers.arxiv_2205_05864.δtFwd` (`δtFwd_def`), `Papers.arxiv_2205_05864.δxFwd`
  (`δxFwd_def`), `Papers.arxiv_2205_05864.δyFwd` (`δyFwd_def`),
  `Papers.arxiv_2205_05864.δxSq` (`δxSq_def`), `Papers.arxiv_2205_05864.δySq` (`δySq_def`),
  `Papers.arxiv_2205_05864.ΔxCentered` (`ΔxCentered_def`),
  `Papers.arxiv_2205_05864.ΔyCentered` (`ΔyCentered_def`),
  `Papers.arxiv_2205_05864.δxSq3D` (`δxSq3D_def`), `Papers.arxiv_2205_05864.δySq3D` (`δySq3D_def`),
  `Papers.arxiv_2205_05864.δzSq3D` (`δzSq3D_def`),
  `Papers.arxiv_2205_05864.ΔxCentered3D` (`ΔxCentered3D_def`),
  `Papers.arxiv_2205_05864.ΔyCentered3D` (`ΔyCentered3D_def`),
  `Papers.arxiv_2205_05864.ΔzCentered3D` (`ΔzCentered3D_def`),
  `Papers.arxiv_2205_05864.gridSupNorm2D`, `Papers.arxiv_2205_05864.gridSupNorm3D`

## Source correspondence

* `Optimal_convergence_rate_high_dimension.tex`, Section 2 (lines 159--174: 2D grid, step-ratios,
  difference operators, and $\|\cdot\|_\infty$), Section 6 (lines 600--614: 3D grid and difference
  operators), `arXiv:2205.05864v1`.
-/

public section

namespace Papers.arxiv_2205_05864

open Set NumericalAnalysis

/-! ### Continuous Rectangular Domains and Space-Time Cylinders -/

/-- Open two-dimensional rectangular domain $\Omega = (L_1, R_1) \times (L_2, R_2)$. -/
def rectDomain2D (L₁ R₁ L₂ R₂ : ℝ) : Set (ℝ × ℝ) :=
  Ioo L₁ R₁ ×ˢ Ioo L₂ R₂

theorem rectDomain2D_def (L₁ R₁ L₂ R₂ : ℝ) :
    rectDomain2D L₁ R₁ L₂ R₂ = Ioo L₁ R₁ ×ˢ Ioo L₂ R₂ := by rfl

@[simp]
theorem mem_rectDomain2D_iff {L₁ R₁ L₂ R₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ rectDomain2D L₁ R₁ L₂ R₂ ↔ (L₁ < p.1 ∧ p.1 < R₁) ∧ (L₂ < p.2 ∧ p.2 < R₂) := by rfl

/-- Closed two-dimensional space-time cylinder $\bar{\Omega} \times [0, T]$. -/
def closedCylinder2D (L₁ R₁ L₂ R₂ T : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  (Icc L₁ R₁ ×ˢ Icc L₂ R₂) ×ˢ Icc 0 T

theorem closedCylinder2D_def (L₁ R₁ L₂ R₂ T : ℝ) :
    closedCylinder2D L₁ R₁ L₂ R₂ T = (Icc L₁ R₁ ×ˢ Icc L₂ R₂) ×ˢ Icc 0 T := by rfl

@[simp]
theorem mem_closedCylinder2D_iff {L₁ R₁ L₂ R₂ T : ℝ} {q : (ℝ × ℝ) × ℝ} :
    q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T ↔
      ((L₁ ≤ q.1.1 ∧ q.1.1 ≤ R₁) ∧ (L₂ ≤ q.1.2 ∧ q.1.2 ≤ R₂)) ∧ (0 ≤ q.2 ∧ q.2 ≤ T) := by rfl

/-- The topological closure of $(L_1, R_1) \times (L_2, R_2)$ is $[L_1, R_1] \times [L_2, R_2]$. -/
theorem closure_rectDomain2D {L₁ R₁ L₂ R₂ : ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) :
    closure (rectDomain2D L₁ R₁ L₂ R₂) = Icc L₁ R₁ ×ˢ Icc L₂ R₂ := by
  rw [rectDomain2D_def, closure_prod_eq, closure_Ioo h₁.ne, closure_Ioo h₂.ne]

/-- Membership in $\Gamma = \partial \Omega$ for $\Omega = (L_1, R_1) \times (L_2, R_2)$. -/
theorem mem_frontier_rectDomain2D_iff {L₁ R₁ L₂ R₂ : ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂)
    {p : ℝ × ℝ} :
    p ∈ frontier (rectDomain2D L₁ R₁ L₂ R₂) ↔
      (p.1 ∈ Icc L₁ R₁ ∧ p.2 ∈ Icc L₂ R₂) ∧
        (p.1 = L₁ ∨ p.1 = R₁ ∨ p.2 = L₂ ∨ p.2 = R₂) := by
  have hopen : IsOpen (rectDomain2D L₁ R₁ L₂ R₂) := isOpen_Ioo.prod isOpen_Ioo
  rw [frontier, hopen.interior_eq, closure_rectDomain2D h₁ h₂, mem_sdiff, mem_prod,
    mem_rectDomain2D_iff]
  constructor
  · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hnot⟩
    refine ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, ?_⟩
    by_contra h
    push Not at h
    exact hnot ⟨⟨lt_of_le_of_ne hx1 h.1.symm, lt_of_le_of_ne hx2 h.2.1⟩,
      ⟨lt_of_le_of_ne hy1 h.2.2.1.symm, lt_of_le_of_ne hy2 h.2.2.2⟩⟩
  · rintro ⟨hmem, hbd⟩
    refine ⟨hmem, ?_⟩
    rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    rcases hbd with rfl | rfl | rfl | rfl <;> linarith

/-- Open three-dimensional box $\Omega = (L_1, R_1) \times (L_2, R_2) \times (L_3, R_3)$. -/
def rectDomain3D (L₁ R₁ L₂ R₂ L₃ R₃ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo L₁ R₁ ×ˢ Ioo L₂ R₂ ×ˢ Ioo L₃ R₃

theorem rectDomain3D_def (L₁ R₁ L₂ R₂ L₃ R₃ : ℝ) :
    rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃ = Ioo L₁ R₁ ×ˢ Ioo L₂ R₂ ×ˢ Ioo L₃ R₃ := by rfl

@[simp]
theorem mem_rectDomain3D_iff {L₁ R₁ L₂ R₂ L₃ R₃ : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃ ↔
      (L₁ < p.1 ∧ p.1 < R₁) ∧ (L₂ < p.2.1 ∧ p.2.1 < R₂) ∧ (L₃ < p.2.2 ∧ p.2.2 < R₃) := by rfl

/-- Closed three-dimensional space-time cylinder $\bar{\Omega} \times [0, T]$. -/
def closedCylinder3D (L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ) : Set ((ℝ × ℝ × ℝ) × ℝ) :=
  (Icc L₁ R₁ ×ˢ Icc L₂ R₂ ×ˢ Icc L₃ R₃) ×ˢ Icc 0 T

theorem closedCylinder3D_def (L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ) : closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T =
      (Icc L₁ R₁ ×ˢ Icc L₂ R₂ ×ˢ Icc L₃ R₃) ×ˢ Icc 0 T := by rfl

@[simp]
theorem mem_closedCylinder3D_iff {L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ} {q : (ℝ × ℝ × ℝ) × ℝ} :
    q ∈ closedCylinder3D L₁ R₁ L₂ R₂ L₃ R₃ T ↔
      ((L₁ ≤ q.1.1 ∧ q.1.1 ≤ R₁) ∧ (L₂ ≤ q.1.2.1 ∧ q.1.2.1 ≤ R₂) ∧
        (L₃ ≤ q.1.2.2 ∧ q.1.2.2 ≤ R₃)) ∧ (0 ≤ q.2 ∧ q.2 ≤ T) := by rfl

/-- The closure of $(L_1, R_1) \times (L_2, R_2) \times (L_3, R_3)$ is the closed box. -/
theorem closure_rectDomain3D {L₁ R₁ L₂ R₂ L₃ R₃ : ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) :
    closure (rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃) = Icc L₁ R₁ ×ˢ Icc L₂ R₂ ×ˢ Icc L₃ R₃ := by
  rw [rectDomain3D_def, closure_prod_eq, closure_prod_eq, closure_Ioo h₁.ne,
    closure_Ioo h₂.ne, closure_Ioo h₃.ne]

/-- Membership in $\Gamma = \partial \Omega$ for the 3D rectangular box. -/
theorem mem_frontier_rectDomain3D_iff {L₁ R₁ L₂ R₂ L₃ R₃ : ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃) {p : ℝ × ℝ × ℝ} :
    p ∈ frontier (rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃) ↔
      (p.1 ∈ Icc L₁ R₁ ∧ p.2.1 ∈ Icc L₂ R₂ ∧ p.2.2 ∈ Icc L₃ R₃) ∧
        (p.1 = L₁ ∨ p.1 = R₁ ∨ p.2.1 = L₂ ∨ p.2.1 = R₂ ∨ p.2.2 = L₃ ∨ p.2.2 = R₃) := by
  have hopen : IsOpen (rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃) :=
    isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  rw [frontier, hopen.interior_eq, closure_rectDomain3D h₁ h₂ h₃, mem_sdiff, mem_prod, mem_prod,
    mem_rectDomain3D_iff]
  constructor
  · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩, hnot⟩
    refine ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩, ?_⟩
    by_contra h
    push Not at h
    exact hnot ⟨⟨lt_of_le_of_ne hx1 h.1.symm, lt_of_le_of_ne hx2 h.2.1⟩,
      ⟨lt_of_le_of_ne hy1 h.2.2.1.symm, lt_of_le_of_ne hy2 h.2.2.2.1⟩,
      ⟨lt_of_le_of_ne hz1 h.2.2.2.2.1.symm, lt_of_le_of_ne hz2 h.2.2.2.2.2⟩⟩
  · rintro ⟨hmem, hbd⟩
    refine ⟨hmem, ?_⟩
    rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩
    rcases hbd with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-! ### Uniform Space-Time Grids, Step Sizes, Step Ratios, and Discrete Node Sets -/

/-- Spatial mesh width $h = (R - L) / m$ along an interval $[L, R]$ subdivided into $m$ panels. -/
noncomputable def gridStep (L R : ℝ) (m : ℕ) : ℝ := (R - L) / (m : ℝ)

theorem gridStep_def (L R : ℝ) (m : ℕ) : gridStep L R m = (R - L) / (m : ℝ) := by rfl

@[simp]
theorem gridStep_pos {L R : ℝ} {m : ℕ} (hLR : L < R) (hm : 0 < m) : 0 < gridStep L R m := by
  rw [gridStep_def]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact div_pos (sub_pos.mpr hLR) hm'

theorem gridStep_le_length {L R : ℝ} {m : ℕ} (hLR : L ≤ R) (hm : 0 < m) :
    gridStep L R m ≤ R - L := by
  rw [gridStep_def]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_le_self (sub_nonneg.mpr hLR) hm1

/-- Temporal step size $\tau = T / n$. -/
noncomputable def tauStep (T : ℝ) (n : ℕ) : ℝ := T / (n : ℝ)

theorem tauStep_def (T : ℝ) (n : ℕ) : tauStep T n = T / (n : ℝ) := by rfl

@[simp]
theorem tauStep_pos {T : ℝ} {n : ℕ} (hT : 0 < T) (hn : 0 < n) : 0 < tauStep T n := by
  rw [tauStep_def]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact div_pos hT hn'

theorem tauStep_le_horizon {T : ℝ} {n : ℕ} (hT : 0 ≤ T) (hn : 0 < n) : tauStep T n ≤ T := by
  rw [tauStep_def]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_le_self hT hn1

/-- Parabolic step-ratio $r = \kappa \tau / h^2$ associated with diffusivity $\kappa$, time step
$\tau$, and spatial step $h$. -/
noncomputable def stepRatio (κ τ h : ℝ) : ℝ := κ * τ / h ^ 2

theorem stepRatio_def (κ τ h : ℝ) : stepRatio κ τ h = κ * τ / h ^ 2 := by rfl

theorem stepRatio_pos {κ τ h : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) (hh : 0 < h) :
    0 < stepRatio κ τ h := by
  rw [stepRatio_def]
  positivity

/-- One-dimensional grid coordinate $x_i = L + i h$. -/
noncomputable def gridCoord (L R : ℝ) (m : ℕ) (i : ℤ) : ℝ :=
  L + (i : ℝ) * gridStep L R m

theorem gridCoord_def (L R : ℝ) (m : ℕ) (i : ℤ) :
    gridCoord L R m i = L + (i : ℝ) * gridStep L R m := by rfl

@[simp]
theorem gridCoord_zero (L R : ℝ) (m : ℕ) : gridCoord L R m 0 = L := by
  simp [gridCoord_def]

theorem gridCoord_end (L R : ℝ) {m : ℕ} (hm : 0 < m) : gridCoord L R m m = R := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [gridCoord_def, gridStep_def]
  push_cast
  field_simp
  ring

theorem gridCoord_add_int (L R : ℝ) (m : ℕ) (i d : ℤ) :
    gridCoord L R m (i + d) = gridCoord L R m i + (d : ℝ) * gridStep L R m := by
  simp only [gridCoord_def, Int.cast_add]
  ring

theorem gridCoord_mem_Icc {L R : ℝ} {m : ℕ} (hLR : L ≤ R) {i : ℤ}
    (hi0 : 0 ≤ i) (him : i ≤ m) : gridCoord L R m i ∈ Icc L R := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · have hi_eq : i = 0 := by omega
    subst hi_eq
    simp [hLR]
  · have hh : 0 ≤ gridStep L R m := div_nonneg (sub_nonneg.mpr hLR) (Nat.cast_nonneg m)
    have hi0' : (0 : ℝ) ≤ i := by exact_mod_cast hi0
    have him' : (i : ℝ) ≤ m := by exact_mod_cast him
    refine ⟨?_, ?_⟩
    · rw [gridCoord_def]
      linarith [mul_nonneg hi0' hh]
    · calc gridCoord L R m i = L + (i : ℝ) * gridStep L R m := by rfl
        _ ≤ L + (m : ℝ) * gridStep L R m := by gcongr
        _ = gridCoord L R m m := by simp [gridCoord_def]
        _ = R := gridCoord_end L R hm

/-- Temporal grid level $t_k = k \tau$. -/
noncomputable def gridTime (T : ℝ) (n k : ℕ) : ℝ := (k : ℝ) * tauStep T n

theorem gridTime_def (T : ℝ) (n k : ℕ) : gridTime T n k = (k : ℝ) * tauStep T n := by rfl

@[simp]
theorem gridTime_zero (T : ℝ) (n : ℕ) : gridTime T n 0 = 0 := by simp [gridTime_def]

theorem gridTime_end (T : ℝ) {n : ℕ} (hn : 0 < n) : gridTime T n n = T := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [gridTime_def, tauStep_def]
  field_simp

theorem gridTime_succ (T : ℝ) (n k : ℕ) :
    gridTime T n (k + 1) = gridTime T n k + tauStep T n := by
  simp only [gridTime_def, Nat.cast_add, Nat.cast_one]
  ring

theorem gridTime_mem_Icc {T : ℝ} {n k : ℕ} (hT : 0 ≤ T) (hn : 0 < n) (hk : k ≤ n) :
    gridTime T n k ∈ Icc 0 T := by
  have hτ : 0 ≤ tauStep T n := div_nonneg hT (Nat.cast_nonneg n)
  have hk' : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  refine ⟨mul_nonneg (Nat.cast_nonneg k) hτ, ?_⟩
  calc gridTime T n k = (k : ℝ) * tauStep T n := by rfl
    _ ≤ (n : ℝ) * tauStep T n := mul_le_mul_of_nonneg_right hk' hτ
    _ = T := gridTime_end T hn

/-- Two-dimensional grid node $\mathbf{x}_{ij} = (x_i, y_j)$. -/
noncomputable def gridPoint2D (L₁ R₁ L₂ R₂ : ℝ) (m₁ m₂ : ℕ) (ij : ℤ × ℤ) : ℝ × ℝ :=
  (gridCoord L₁ R₁ m₁ ij.1, gridCoord L₂ R₂ m₂ ij.2)

theorem gridPoint2D_def (L₁ R₁ L₂ R₂ : ℝ) (m₁ m₂ : ℕ) (ij : ℤ × ℤ) :
    gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij =
      (gridCoord L₁ R₁ m₁ ij.1, gridCoord L₂ R₂ m₂ ij.2) := by rfl

@[simp]
theorem gridPoint2D_fst (L₁ R₁ L₂ R₂ : ℝ) (m₁ m₂ : ℕ) (ij : ℤ × ℤ) :
    (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij).1 = gridCoord L₁ R₁ m₁ ij.1 := by rfl

@[simp]
theorem gridPoint2D_snd (L₁ R₁ L₂ R₂ : ℝ) (m₁ m₂ : ℕ) (ij : ℤ × ℤ) :
    (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij).2 = gridCoord L₂ R₂ m₂ ij.2 := by rfl

/-- Three-dimensional grid node $\mathbf{x}_{ijl} = (x_i, y_j, z_l)$. -/
noncomputable def gridPoint3D (L₁ R₁ L₂ R₂ L₃ R₃ : ℝ) (m₁ m₂ m₃ : ℕ)
    (ijl : ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ :=
  (gridCoord L₁ R₁ m₁ ijl.1, gridCoord L₂ R₂ m₂ ijl.2.1, gridCoord L₃ R₃ m₃ ijl.2.2)

theorem gridPoint3D_def (L₁ R₁ L₂ R₂ L₃ R₃ : ℝ) (m₁ m₂ m₃ : ℕ) (ijl : ℤ × ℤ × ℤ) :
    gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl =
      (gridCoord L₁ R₁ m₁ ijl.1, gridCoord L₂ R₂ m₂ ijl.2.1, gridCoord L₃ R₃ m₃ ijl.2.2) := by rfl

/-- Exact grid restriction $U_{ij}^k = u(\mathbf{x}_{ij}, t_k)$ in 2D. -/
noncomputable def sampleGrid2D (L₁ R₁ L₂ R₂ T : ℝ) (m₁ m₂ n : ℕ)
    (u : (ℝ × ℝ) → ℝ → ℝ) (k : ℕ) (ij : ℤ × ℤ) : ℝ :=
  u (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k)

theorem sampleGrid2D_def (L₁ R₁ L₂ R₂ T : ℝ) (m₁ m₂ n : ℕ) (u : (ℝ × ℝ) → ℝ → ℝ) :
    sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u =
      fun k ij ↦ u (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k) := by rfl

@[simp]
theorem sampleGrid2D_apply (L₁ R₁ L₂ R₂ T : ℝ) (m₁ m₂ n : ℕ)
    (u : (ℝ × ℝ) → ℝ → ℝ) (k : ℕ) (ij : ℤ × ℤ) :
    sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k ij =
      u (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) (gridTime T n k) := by rfl

/-- Exact grid restriction $U_{ijl}^k = u(\mathbf{x}_{ijl}, t_k)$ in 3D. -/
noncomputable def sampleGrid3D (L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ) (m₁ m₂ m₃ n : ℕ)
    (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (k : ℕ) (ijl : ℤ × ℤ × ℤ) : ℝ :=
  u (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k)

theorem sampleGrid3D_def (L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ) (m₁ m₂ m₃ n : ℕ)
    (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) :
    sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u =
      fun k ijl ↦ u (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k) := by rfl

@[simp]
theorem sampleGrid3D_apply (L₁ R₁ L₂ R₂ L₃ R₃ T : ℝ) (m₁ m₂ m₃ n : ℕ)
    (u : (ℝ × ℝ × ℝ) → ℝ → ℝ) (k : ℕ) (ijl : ℤ × ℤ × ℤ) :
    sampleGrid3D L₁ R₁ L₂ R₂ L₃ R₃ T m₁ m₂ m₃ n u k ijl =
      u (gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl) (gridTime T n k) := by rfl

/-- Closed 2D index grid $\bar{\omega} = \{0, \dots, m_1\} \times \{0, \dots, m_2\}$. -/
def barOmega2D (m₁ m₂ : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc 0 (m₁ : ℤ) ×ˢ Finset.Icc 0 (m₂ : ℤ)

theorem barOmega2D_def (m₁ m₂ : ℕ) :
    barOmega2D m₁ m₂ = Finset.Icc 0 (m₁ : ℤ) ×ˢ Finset.Icc 0 (m₂ : ℤ) := by rfl

@[simp]
theorem mem_barOmega2D_iff {m₁ m₂ : ℕ} {ij : ℤ × ℤ} :
    ij ∈ barOmega2D m₁ m₂ ↔ (0 ≤ ij.1 ∧ ij.1 ≤ m₁) ∧ (0 ≤ ij.2 ∧ ij.2 ≤ m₂) := by
  simp [barOmega2D_def]

theorem barOmega2D_nonempty (m₁ m₂ : ℕ) : (barOmega2D m₁ m₂).Nonempty :=
  ⟨(0, 0), by simp⟩

/-- Interior 2D index set $\omega = \{1, \dots, m_1 - 1\} \times \{1, \dots, m_2 - 1\}$. -/
def omega2D (m₁ m₂ : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc 1 ((m₁ : ℤ) - 1) ×ˢ Finset.Icc 1 ((m₂ : ℤ) - 1)

theorem omega2D_def (m₁ m₂ : ℕ) :
    omega2D m₁ m₂ = Finset.Icc 1 ((m₁ : ℤ) - 1) ×ˢ Finset.Icc 1 ((m₂ : ℤ) - 1) := by rfl

@[simp]
theorem mem_omega2D_iff {m₁ m₂ : ℕ} {ij : ℤ × ℤ} :
    ij ∈ omega2D m₁ m₂ ↔ (1 ≤ ij.1 ∧ ij.1 ≤ (m₁ : ℤ) - 1) ∧ (1 ≤ ij.2 ∧ ij.2 ≤ (m₂ : ℤ) - 1) := by
  simp [omega2D_def]

/-- Boundary 2D index set $\gamma = \bar{\omega} \setminus \omega$. -/
def gamma2D (m₁ m₂ : ℕ) : Finset (ℤ × ℤ) :=
  barOmega2D m₁ m₂ \ omega2D m₁ m₂

theorem gamma2D_def (m₁ m₂ : ℕ) : gamma2D m₁ m₂ = barOmega2D m₁ m₂ \ omega2D m₁ m₂ := by rfl

@[simp]
theorem mem_gamma2D_iff {m₁ m₂ : ℕ} {ij : ℤ × ℤ} :
    ij ∈ gamma2D m₁ m₂ ↔ ij ∈ barOmega2D m₁ m₂ ∧ ij ∉ omega2D m₁ m₂ := by
  simp [gamma2D_def]

theorem omega2D_subset_barOmega2D (m₁ m₂ : ℕ) : omega2D m₁ m₂ ⊆ barOmega2D m₁ m₂ := by
  intro ij hij
  rw [mem_omega2D_iff] at hij
  rw [mem_barOmega2D_iff]
  omega

theorem omega2D_union_gamma2D (m₁ m₂ : ℕ) : omega2D m₁ m₂ ∪ gamma2D m₁ m₂ = barOmega2D m₁ m₂ :=
  Finset.union_sdiff_of_subset (omega2D_subset_barOmega2D m₁ m₂)

/-- Every nine-point stencil neighbor of $(i, j) \in \omega$ lies in $\bar{\omega}$. -/
theorem shift_mem_barOmega2D_of_mem_omega2D {m₁ m₂ : ℕ} {ij : ℤ × ℤ}
    (hij : ij ∈ omega2D m₁ m₂) {dx dy : ℤ} (hdx : |dx| ≤ 1) (hdy : |dy| ≤ 1) :
    (ij.1 + dx, ij.2 + dy) ∈ barOmega2D m₁ m₂ := by
  rw [mem_omega2D_iff] at hij
  rw [abs_le] at hdx hdy
  rw [mem_barOmega2D_iff]
  omega

private lemma gridCoord_mem_Ioo_iff {L R : ℝ} {m : ℕ} (hLR : L < R) (hm : 0 < m) (i : ℤ) :
    gridCoord L R m i ∈ Ioo L R ↔ 1 ≤ i ∧ i ≤ (m : ℤ) - 1 := by
  have hh : 0 < gridStep L R m := gridStep_pos hLR hm
  have hR : gridCoord L R m m = R := gridCoord_end L R hm
  constructor
  · rintro ⟨hL_lt, h_lt_R⟩
    have hi_pos : (0 : ℝ) < i := by
      rw [gridCoord_def] at hL_lt
      exact pos_of_mul_pos_left (by linarith) hh.le
    have hi_lt : (i : ℝ) < m := by
      have h_lt_R' : gridCoord L R m i < gridCoord L R m m := h_lt_R.trans_eq hR.symm
      simp only [gridCoord_def, Int.cast_natCast] at h_lt_R'
      have hmul : (i : ℝ) * gridStep L R m < (m : ℝ) * gridStep L R m := by linarith
      exact lt_of_mul_lt_mul_right hmul hh.le
    have hi1 : (0 : ℤ) < i := by exact_mod_cast hi_pos
    have hi2 : i < (m : ℤ) := by exact_mod_cast hi_lt
    omega
  · rintro ⟨hi1, hi2⟩
    have hi_pos : (0 : ℝ) < i := by
      have : (0 : ℤ) < i := by omega
      exact_mod_cast this
    have hi_lt : (i : ℝ) < m := by
      have : i < (m : ℤ) := by omega
      exact_mod_cast this
    refine ⟨?_, ?_⟩
    · rw [gridCoord_def]
      linarith [mul_pos hi_pos hh]
    · calc gridCoord L R m i = L + (i : ℝ) * gridStep L R m := by rw [gridCoord_def]
        _ < L + ((m : ℤ) : ℝ) * gridStep L R m := by
          simp only [Int.cast_natCast]
          linarith [mul_lt_mul_of_pos_right hi_lt hh]
        _ = gridCoord L R m m := by rw [gridCoord_def]
        _ = R := hR

/-- Exact geometric characterization $\omega = \{(i, j) \in \mathbb{Z}^2 \mid \mathbf{x}_{ij} \in
\Omega\}$. -/
theorem mem_omega2D_iff_gridPoint2D_mem {L₁ R₁ L₂ R₂ : ℝ} {m₁ m₂ : ℕ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (ij : ℤ × ℤ) :
    ij ∈ omega2D m₁ m₂ ↔ gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij ∈ rectDomain2D L₁ R₁ L₂ R₂ := by
  rw [mem_omega2D_iff, rectDomain2D_def, mem_prod, gridPoint2D_fst, gridPoint2D_snd,
    gridCoord_mem_Ioo_iff h₁ hm₁ ij.1, gridCoord_mem_Ioo_iff h₂ hm₂ ij.2]

/-- Exact geometric characterization $\gamma = \{(i, j) \in \bar{\omega} \mid \mathbf{x}_{ij} \in
\Gamma\}$. -/
theorem mem_gamma2D_iff_gridPoint2D_mem_frontier {L₁ R₁ L₂ R₂ : ℝ} {m₁ m₂ : ℕ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {ij : ℤ × ℤ} (hbar : ij ∈ barOmega2D m₁ m₂) :
    ij ∈ gamma2D m₁ m₂ ↔
      gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij ∈ frontier (rectDomain2D L₁ R₁ L₂ R₂) := by
  have hopen : IsOpen (rectDomain2D L₁ R₁ L₂ R₂) := isOpen_Ioo.prod isOpen_Ioo
  have hcl : gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij ∈ closure (rectDomain2D L₁ R₁ L₂ R₂) := by
    rw [closure_rectDomain2D h₁ h₂, mem_prod]
    rw [mem_barOmega2D_iff] at hbar
    exact ⟨gridCoord_mem_Icc h₁.le hbar.1.1 hbar.1.2,
      gridCoord_mem_Icc h₂.le hbar.2.1 hbar.2.2⟩
  rw [mem_gamma2D_iff, mem_omega2D_iff_gridPoint2D_mem h₁ h₂ hm₁ hm₂ ij,
    frontier, hopen.interior_eq, mem_sdiff]
  exact ⟨fun h ↦ ⟨hcl, h.2⟩, fun h ↦ ⟨hbar, h.2⟩⟩

/-- Closed 3D index grid $\bar{\omega} = \{0, \dots, m_1\} \times \{0, \dots, m_2\} \times
\{0, \dots, m_3\}$. -/
def barOmega3D (m₁ m₂ m₃ : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc 0 (m₁ : ℤ) ×ˢ Finset.Icc 0 (m₂ : ℤ) ×ˢ Finset.Icc 0 (m₃ : ℤ)

theorem barOmega3D_def (m₁ m₂ m₃ : ℕ) : barOmega3D m₁ m₂ m₃ =
      Finset.Icc 0 (m₁ : ℤ) ×ˢ Finset.Icc 0 (m₂ : ℤ) ×ˢ Finset.Icc 0 (m₃ : ℤ) := by rfl

@[simp]
theorem mem_barOmega3D_iff {m₁ m₂ m₃ : ℕ} {ijl : ℤ × ℤ × ℤ} : ijl ∈ barOmega3D m₁ m₂ m₃ ↔
      (0 ≤ ijl.1 ∧ ijl.1 ≤ m₁) ∧ (0 ≤ ijl.2.1 ∧ ijl.2.1 ≤ m₂) ∧
        (0 ≤ ijl.2.2 ∧ ijl.2.2 ≤ m₃) := by
  simp [barOmega3D_def]

theorem barOmega3D_nonempty (m₁ m₂ m₃ : ℕ) : (barOmega3D m₁ m₂ m₃).Nonempty :=
  ⟨(0, 0, 0), by simp⟩

/-- Interior 3D index set $\omega$. -/
def omega3D (m₁ m₂ m₃ : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc 1 ((m₁ : ℤ) - 1) ×ˢ Finset.Icc 1 ((m₂ : ℤ) - 1) ×ˢ Finset.Icc 1 ((m₃ : ℤ) - 1)

theorem omega3D_def (m₁ m₂ m₃ : ℕ) : omega3D m₁ m₂ m₃ =
      Finset.Icc 1 ((m₁ : ℤ) - 1) ×ˢ Finset.Icc 1 ((m₂ : ℤ) - 1) ×ˢ
        Finset.Icc 1 ((m₃ : ℤ) - 1) := by rfl

@[simp]
theorem mem_omega3D_iff {m₁ m₂ m₃ : ℕ} {ijl : ℤ × ℤ × ℤ} : ijl ∈ omega3D m₁ m₂ m₃ ↔
      (1 ≤ ijl.1 ∧ ijl.1 ≤ (m₁ : ℤ) - 1) ∧ (1 ≤ ijl.2.1 ∧ ijl.2.1 ≤ (m₂ : ℤ) - 1) ∧
        (1 ≤ ijl.2.2 ∧ ijl.2.2 ≤ (m₃ : ℤ) - 1) := by
  simp [omega3D_def]

/-- Boundary 3D index set $\gamma = \bar{\omega} \setminus \omega$. -/
def gamma3D (m₁ m₂ m₃ : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  barOmega3D m₁ m₂ m₃ \ omega3D m₁ m₂ m₃

theorem gamma3D_def (m₁ m₂ m₃ : ℕ) :
    gamma3D m₁ m₂ m₃ = barOmega3D m₁ m₂ m₃ \ omega3D m₁ m₂ m₃ := by rfl

@[simp]
theorem mem_gamma3D_iff {m₁ m₂ m₃ : ℕ} {ijl : ℤ × ℤ × ℤ} :
    ijl ∈ gamma3D m₁ m₂ m₃ ↔ ijl ∈ barOmega3D m₁ m₂ m₃ ∧ ijl ∉ omega3D m₁ m₂ m₃ := by
  simp [gamma3D_def]

theorem omega3D_subset_barOmega3D (m₁ m₂ m₃ : ℕ) :
    omega3D m₁ m₂ m₃ ⊆ barOmega3D m₁ m₂ m₃ := by
  intro ijl hijl
  rw [mem_omega3D_iff] at hijl
  rw [mem_barOmega3D_iff]
  omega

/-- Every 27-point cube neighbor of $(i, j, l) \in \omega$ lies in $\bar{\omega}$. -/
theorem shift_mem_barOmega3D_of_mem_omega3D {m₁ m₂ m₃ : ℕ} {ijl : ℤ × ℤ × ℤ}
    (hijl : ijl ∈ omega3D m₁ m₂ m₃) {dx dy dz : ℤ}
    (hdx : |dx| ≤ 1) (hdy : |dy| ≤ 1) (hdz : |dz| ≤ 1) :
    (ijl.1 + dx, ijl.2.1 + dy, ijl.2.2 + dz) ∈ barOmega3D m₁ m₂ m₃ := by
  rw [mem_omega3D_iff] at hijl
  rw [abs_le] at hdx hdy hdz
  rw [mem_barOmega3D_iff]
  dsimp only
  omega

/-- Exact geometric characterization $\omega = \{(i, j, l) \in \mathbb{Z}^3 \mid \mathbf{x}_{ijl}
\in \Omega\}$. -/
theorem mem_omega3D_iff_gridPoint3D_mem {L₁ R₁ L₂ R₂ L₃ R₃ : ℝ} {m₁ m₂ m₃ : ℕ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃) (ijl : ℤ × ℤ × ℤ) :
    ijl ∈ omega3D m₁ m₂ m₃ ↔
      gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl ∈ rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃ := by
  rw [mem_omega3D_iff, rectDomain3D_def, mem_prod, mem_prod, gridPoint3D_def,
    gridCoord_mem_Ioo_iff h₁ hm₁ ijl.1,
    gridCoord_mem_Ioo_iff h₂ hm₂ ijl.2.1,
    gridCoord_mem_Ioo_iff h₃ hm₃ ijl.2.2]

/-- Exact geometric characterization $\gamma = \{(i, j, l) \in \bar{\omega} \mid \mathbf{x}_{ijl}
\in \Gamma\}$. -/
theorem mem_gamma3D_iff_gridPoint3D_mem_frontier {L₁ R₁ L₂ R₂ L₃ R₃ : ℝ} {m₁ m₂ m₃ : ℕ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (h₃ : L₃ < R₃)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm₃ : 0 < m₃)
    {ijl : ℤ × ℤ × ℤ} (hbar : ijl ∈ barOmega3D m₁ m₂ m₃) :
    ijl ∈ gamma3D m₁ m₂ m₃ ↔
      gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl ∈
        frontier (rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃) := by
  have hopen : IsOpen (rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃) :=
    isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hcl : gridPoint3D L₁ R₁ L₂ R₂ L₃ R₃ m₁ m₂ m₃ ijl ∈
      closure (rectDomain3D L₁ R₁ L₂ R₂ L₃ R₃) := by
    rw [closure_rectDomain3D h₁ h₂ h₃, mem_prod, mem_prod, gridPoint3D_def]
    rw [mem_barOmega3D_iff] at hbar
    exact ⟨gridCoord_mem_Icc h₁.le hbar.1.1 hbar.1.2,
      gridCoord_mem_Icc h₂.le hbar.2.1.1 hbar.2.1.2,
      gridCoord_mem_Icc h₃.le hbar.2.2.1 hbar.2.2.2⟩
  rw [mem_gamma3D_iff, mem_omega3D_iff_gridPoint3D_mem h₁ h₂ h₃ hm₁ hm₂ hm₃ ijl,
    frontier, hopen.interior_eq, mem_sdiff]
  exact ⟨fun h ↦ ⟨hcl, h.2⟩, fun h ↦ ⟨hbar, h.2⟩⟩

/-! ### Finite-Difference Operators and Discrete $L^\infty$ Norms -/

/-- Forward temporal difference quotient $\delta_t v^{k + 1/2}_p = (v^{k+1}_p - v^k_p) / \tau$. -/
noncomputable def δtFwd {α : Type*} (τ : ℝ) (v : ℕ → α → ℝ) (k : ℕ) (p : α) : ℝ :=
  (v (k + 1) p - v k p) / τ

theorem δtFwd_def {α : Type*} (τ : ℝ) (v : ℕ → α → ℝ) :
    δtFwd τ v = fun k p ↦ (v (k + 1) p - v k p) / τ := by rfl

@[simp]
theorem δtFwd_apply {α : Type*} (τ : ℝ) (v : ℕ → α → ℝ) (k : ℕ) (p : α) :
    δtFwd τ v k p = (v (k + 1) p - v k p) / τ := by rfl

theorem δtFwd_sub {α : Type*} (τ : ℝ) (u v : ℕ → α → ℝ) (k : ℕ) (p : α) :
    δtFwd τ (fun m q ↦ u m q - v m q) k p = δtFwd τ u k p - δtFwd τ v k p := by
  simp only [δtFwd_apply]
  ring

/-- Forward first spatial difference $\delta_x v_{i + 1/2, j} = (v_{i+1, j} - v_{ij}) / h_x$. -/
noncomputable def δxFwd (hx : ℝ) (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  (w (ij.1 + 1, ij.2) - w ij) / hx

theorem δxFwd_def (hx : ℝ) (w : ℤ × ℤ → ℝ) :
    δxFwd hx w = fun ij ↦ (w (ij.1 + 1, ij.2) - w ij) / hx := by rfl

@[simp]
theorem δxFwd_apply (hx : ℝ) (w : ℤ × ℤ → ℝ) (i j : ℤ) :
    δxFwd hx w (i, j) = (w (i + 1, j) - w (i, j)) / hx := by rfl

/-- Forward first spatial difference $\delta_y v_{i, j + 1/2} = (v_{i, j+1} - v_{ij}) / h_y$. -/
noncomputable def δyFwd (hy : ℝ) (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  (w (ij.1, ij.2 + 1) - w ij) / hy

theorem δyFwd_def (hy : ℝ) (w : ℤ × ℤ → ℝ) :
    δyFwd hy w = fun ij ↦ (w (ij.1, ij.2 + 1) - w ij) / hy := by rfl

@[simp]
theorem δyFwd_apply (hy : ℝ) (w : ℤ × ℤ → ℝ) (i j : ℤ) :
    δyFwd hy w (i, j) = (w (i, j + 1) - w (i, j)) / hy := by rfl

/-- Centered second spatial difference $\delta_x^2 w_{ij} = (w_{i+1, j} - 2 w_{ij} + w_{i-1, j}) /
h_x^2$, built from `NumericalAnalysis.gridEvenDiffX`. -/
noncomputable def δxSq (hx : ℝ) (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  gridEvenDiffX 1 w ij / hx ^ 2

theorem δxSq_def (hx : ℝ) (w : ℤ × ℤ → ℝ) :
    δxSq hx w = fun ij ↦ gridEvenDiffX 1 w ij / hx ^ 2 := by rfl

@[simp]
theorem δxSq_apply (hx : ℝ) (w : ℤ × ℤ → ℝ) (i j : ℤ) :
    δxSq hx w (i, j) = (w (i + 1, j) - 2 * w (i, j) + w (i - 1, j)) / hx ^ 2 := by
  rw [δxSq_def]
  dsimp only
  rw [gridEvenDiffX_one]

theorem δxSq_sub (hx : ℝ) (u v : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    δxSq hx (fun p ↦ u p - v p) ij = δxSq hx u ij - δxSq hx v ij := by
  rcases ij with ⟨i, j⟩
  simp only [δxSq_apply]
  ring

/-- Centered second spatial difference $\delta_y^2 w_{ij} = (w_{i, j+1} - 2 w_{ij} + w_{i, j-1}) /
h_y^2$, built from `NumericalAnalysis.gridEvenDiffY`. -/
noncomputable def δySq (hy : ℝ) (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  gridEvenDiffY 1 w ij / hy ^ 2

theorem δySq_def (hy : ℝ) (w : ℤ × ℤ → ℝ) :
    δySq hy w = fun ij ↦ gridEvenDiffY 1 w ij / hy ^ 2 := by rfl

@[simp]
theorem δySq_apply (hy : ℝ) (w : ℤ × ℤ → ℝ) (i j : ℤ) :
    δySq hy w (i, j) = (w (i, j + 1) - 2 * w (i, j) + w (i, j - 1)) / hy ^ 2 := by
  rw [δySq_def]
  dsimp only
  rw [gridEvenDiffY_one]

theorem δySq_sub (hy : ℝ) (u v : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    δySq hy (fun p ↦ u p - v p) ij = δySq hy u ij - δySq hy v ij := by
  rcases ij with ⟨i, j⟩
  simp only [δySq_apply]
  ring

/-- Centered first spatial difference $\Delta_x w_{ij} = (w_{i+1, j} - w_{i-1, j}) / (2 h_x)$,
built from `NumericalAnalysis.gridAvgDiffX`. -/
noncomputable def ΔxCentered (hx : ℝ) (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  gridAvgDiffX w ij / hx

theorem ΔxCentered_def (hx : ℝ) (w : ℤ × ℤ → ℝ) :
    ΔxCentered hx w = fun ij ↦ gridAvgDiffX w ij / hx := by rfl

@[simp]
theorem ΔxCentered_apply (hx : ℝ) (w : ℤ × ℤ → ℝ) (i j : ℤ) :
    ΔxCentered hx w (i, j) = (w (i + 1, j) - w (i - 1, j)) / (2 * hx) := by
  rw [ΔxCentered_def]
  dsimp only
  rw [gridAvgDiffX_apply]
  ring

theorem ΔxCentered_sub (hx : ℝ) (u v : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    ΔxCentered hx (fun p ↦ u p - v p) ij = ΔxCentered hx u ij - ΔxCentered hx v ij := by
  rcases ij with ⟨i, j⟩
  simp only [ΔxCentered_apply]
  ring

/-- Centered first spatial difference $\Delta_y w_{ij} = (w_{i, j+1} - w_{i, j-1}) / (2 h_y)$,
built from `NumericalAnalysis.gridAvgDiffY`. -/
noncomputable def ΔyCentered (hy : ℝ) (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  gridAvgDiffY w ij / hy

theorem ΔyCentered_def (hy : ℝ) (w : ℤ × ℤ → ℝ) :
    ΔyCentered hy w = fun ij ↦ gridAvgDiffY w ij / hy := by rfl

@[simp]
theorem ΔyCentered_apply (hy : ℝ) (w : ℤ × ℤ → ℝ) (i j : ℤ) :
    ΔyCentered hy w (i, j) = (w (i, j + 1) - w (i, j - 1)) / (2 * hy) := by
  rw [ΔyCentered_def]
  dsimp only
  rw [gridAvgDiffY_apply]
  ring

theorem ΔyCentered_sub (hy : ℝ) (u v : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    ΔyCentered hy (fun p ↦ u p - v p) ij = ΔyCentered hy u ij - ΔyCentered hy v ij := by
  rcases ij with ⟨i, j⟩
  simp only [ΔyCentered_apply]
  ring

/-- Centered second spatial difference $\delta_x^2$ in 3D, built from `evenCenteredDiff 1`. -/
noncomputable def δxSq3D (hx : ℝ) (w : ℤ × ℤ × ℤ → ℝ) (ijl : ℤ × ℤ × ℤ) : ℝ :=
  evenCenteredDiff 1 (1, 0, 0) w ijl / hx ^ 2

theorem δxSq3D_def (hx : ℝ) (w : ℤ × ℤ × ℤ → ℝ) :
    δxSq3D hx w = fun ijl ↦ evenCenteredDiff 1 (1, 0, 0) w ijl / hx ^ 2 := by rfl

@[simp]
theorem δxSq3D_apply (hx : ℝ) (w : ℤ × ℤ × ℤ → ℝ) (i j l : ℤ) :
    δxSq3D hx w (i, j, l) = (w (i + 1, j, l) - 2 * w (i, j, l) + w (i - 1, j, l)) / hx ^ 2 := by
  rw [δxSq3D_def]; dsimp only; rw [evenCenteredDiff_one]
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, two_nsmul]; ring

/-- Centered second spatial difference $\delta_y^2$ in 3D, built from `evenCenteredDiff 1`. -/
noncomputable def δySq3D (hy : ℝ) (w : ℤ × ℤ × ℤ → ℝ) (ijl : ℤ × ℤ × ℤ) : ℝ :=
  evenCenteredDiff 1 (0, 1, 0) w ijl / hy ^ 2

theorem δySq3D_def (hy : ℝ) (w : ℤ × ℤ × ℤ → ℝ) :
    δySq3D hy w = fun ijl ↦ evenCenteredDiff 1 (0, 1, 0) w ijl / hy ^ 2 := by rfl

@[simp]
theorem δySq3D_apply (hy : ℝ) (w : ℤ × ℤ × ℤ → ℝ) (i j l : ℤ) :
    δySq3D hy w (i, j, l) = (w (i, j + 1, l) - 2 * w (i, j, l) + w (i, j - 1, l)) / hy ^ 2 := by
  rw [δySq3D_def]; dsimp only; rw [evenCenteredDiff_one]
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, two_nsmul]; ring

/-- Centered second spatial difference $\delta_z^2$ in 3D, built from `evenCenteredDiff 1`. -/
noncomputable def δzSq3D (hz : ℝ) (w : ℤ × ℤ × ℤ → ℝ) (ijl : ℤ × ℤ × ℤ) : ℝ :=
  evenCenteredDiff 1 (0, 0, 1) w ijl / hz ^ 2

theorem δzSq3D_def (hz : ℝ) (w : ℤ × ℤ × ℤ → ℝ) :
    δzSq3D hz w = fun ijl ↦ evenCenteredDiff 1 (0, 0, 1) w ijl / hz ^ 2 := by rfl

@[simp]
theorem δzSq3D_apply (hz : ℝ) (w : ℤ × ℤ × ℤ → ℝ) (i j l : ℤ) :
    δzSq3D hz w (i, j, l) = (w (i, j, l + 1) - 2 * w (i, j, l) + w (i, j, l - 1)) / hz ^ 2 := by
  rw [δzSq3D_def]; dsimp only; rw [evenCenteredDiff_one]
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, two_nsmul]; ring

/-- Centered first spatial difference $\Delta_x$ in 3D, built from `oddAvgDiff`. -/
noncomputable def ΔxCentered3D (hx : ℝ) (w : ℤ × ℤ × ℤ → ℝ) (ijl : ℤ × ℤ × ℤ) : ℝ :=
  oddAvgDiff (1, 0, 0) w ijl / hx

theorem ΔxCentered3D_def (hx : ℝ) (w : ℤ × ℤ × ℤ → ℝ) :
    ΔxCentered3D hx w = fun ijl ↦ oddAvgDiff (1, 0, 0) w ijl / hx := by rfl

@[simp]
theorem ΔxCentered3D_apply (hx : ℝ) (w : ℤ × ℤ × ℤ → ℝ) (i j l : ℤ) :
    ΔxCentered3D hx w (i, j, l) = (w (i + 1, j, l) - w (i - 1, j, l)) / (2 * hx) := by
  rw [ΔxCentered3D_def]; dsimp only; rw [oddAvgDiff_def]
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, smul_eq_mul]; ring

/-- Centered first spatial difference $\Delta_y$ in 3D, built from `oddAvgDiff`. -/
noncomputable def ΔyCentered3D (hy : ℝ) (w : ℤ × ℤ × ℤ → ℝ) (ijl : ℤ × ℤ × ℤ) : ℝ :=
  oddAvgDiff (0, 1, 0) w ijl / hy

theorem ΔyCentered3D_def (hy : ℝ) (w : ℤ × ℤ × ℤ → ℝ) :
    ΔyCentered3D hy w = fun ijl ↦ oddAvgDiff (0, 1, 0) w ijl / hy := by rfl

@[simp]
theorem ΔyCentered3D_apply (hy : ℝ) (w : ℤ × ℤ × ℤ → ℝ) (i j l : ℤ) :
    ΔyCentered3D hy w (i, j, l) = (w (i, j + 1, l) - w (i, j - 1, l)) / (2 * hy) := by
  rw [ΔyCentered3D_def]; dsimp only; rw [oddAvgDiff_def]
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, smul_eq_mul]; ring

/-- Centered first spatial difference $\Delta_z$ in 3D, built from `oddAvgDiff`. -/
noncomputable def ΔzCentered3D (hz : ℝ) (w : ℤ × ℤ × ℤ → ℝ) (ijl : ℤ × ℤ × ℤ) : ℝ :=
  oddAvgDiff (0, 0, 1) w ijl / hz

theorem ΔzCentered3D_def (hz : ℝ) (w : ℤ × ℤ × ℤ → ℝ) :
    ΔzCentered3D hz w = fun ijl ↦ oddAvgDiff (0, 0, 1) w ijl / hz := by rfl

@[simp]
theorem ΔzCentered3D_apply (hz : ℝ) (w : ℤ × ℤ × ℤ → ℝ) (i j l : ℤ) :
    ΔzCentered3D hz w (i, j, l) = (w (i, j, l + 1) - w (i, j, l - 1)) / (2 * hz) := by
  rw [ΔzCentered3D_def]; dsimp only; rw [oddAvgDiff_def]
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero, smul_eq_mul]; ring

/-- Discrete maximum norm $\|w\|_\infty = \max_{(i, j) \in \bar{\omega}} |w_{ij}|$ in 2D. -/
noncomputable def gridSupNorm2D (m₁ m₂ : ℕ) (w : ℤ × ℤ → ℝ) : ℝ :=
  (barOmega2D m₁ m₂).sup' (barOmega2D_nonempty m₁ m₂) (fun ij ↦ |w ij|)

theorem gridSupNorm2D_def (m₁ m₂ : ℕ) (w : ℤ × ℤ → ℝ) : gridSupNorm2D m₁ m₂ w =
      (barOmega2D m₁ m₂).sup' (barOmega2D_nonempty m₁ m₂) (fun ij ↦ |w ij|) := by rfl

theorem abs_le_gridSupNorm2D {m₁ m₂ : ℕ} (w : ℤ × ℤ → ℝ) {ij : ℤ × ℤ}
    (hij : ij ∈ barOmega2D m₁ m₂) : |w ij| ≤ gridSupNorm2D m₁ m₂ w :=
  Finset.le_sup' (fun p ↦ |w p|) hij

@[simp]
theorem gridSupNorm2D_le_iff {m₁ m₂ : ℕ} {w : ℤ × ℤ → ℝ} {B : ℝ} :
    gridSupNorm2D m₁ m₂ w ≤ B ↔ ∀ ij ∈ barOmega2D m₁ m₂, |w ij| ≤ B :=
  Finset.sup'_le_iff (barOmega2D_nonempty m₁ m₂) (fun p ↦ |w p|)

theorem gridSupNorm2D_nonneg (m₁ m₂ : ℕ) (w : ℤ × ℤ → ℝ) : 0 ≤ gridSupNorm2D m₁ m₂ w :=
  le_trans (abs_nonneg (w (0, 0))) (abs_le_gridSupNorm2D w (by simp))

@[simp]
theorem gridSupNorm2D_zero (m₁ m₂ : ℕ) : gridSupNorm2D m₁ m₂ (fun _ ↦ 0) = 0 :=
  le_antisymm (gridSupNorm2D_le_iff.mpr fun _ _ ↦ by simp) (gridSupNorm2D_nonneg m₁ m₂ _)

/-- Discrete maximum norm $\|w\|_\infty = \max_{(i, j, l) \in \bar{\omega}} |w_{ijl}|$ in 3D. -/
noncomputable def gridSupNorm3D (m₁ m₂ m₃ : ℕ) (w : ℤ × ℤ × ℤ → ℝ) : ℝ :=
  (barOmega3D m₁ m₂ m₃).sup' (barOmega3D_nonempty m₁ m₂ m₃) (fun ijl ↦ |w ijl|)

theorem gridSupNorm3D_def (m₁ m₂ m₃ : ℕ) (w : ℤ × ℤ × ℤ → ℝ) : gridSupNorm3D m₁ m₂ m₃ w =
      (barOmega3D m₁ m₂ m₃).sup' (barOmega3D_nonempty m₁ m₂ m₃) (fun ijl ↦ |w ijl|) := by rfl

theorem abs_le_gridSupNorm3D {m₁ m₂ m₃ : ℕ} (w : ℤ × ℤ × ℤ → ℝ) {ijl : ℤ × ℤ × ℤ}
    (hijl : ijl ∈ barOmega3D m₁ m₂ m₃) : |w ijl| ≤ gridSupNorm3D m₁ m₂ m₃ w :=
  Finset.le_sup' (fun p ↦ |w p|) hijl

@[simp]
theorem gridSupNorm3D_le_iff {m₁ m₂ m₃ : ℕ} {w : ℤ × ℤ × ℤ → ℝ} {B : ℝ} :
    gridSupNorm3D m₁ m₂ m₃ w ≤ B ↔ ∀ ijl ∈ barOmega3D m₁ m₂ m₃, |w ijl| ≤ B :=
  Finset.sup'_le_iff (barOmega3D_nonempty m₁ m₂ m₃) (fun p ↦ |w p|)

theorem gridSupNorm3D_nonneg (m₁ m₂ m₃ : ℕ) (w : ℤ × ℤ × ℤ → ℝ) : 0 ≤ gridSupNorm3D m₁ m₂ m₃ w :=
  le_trans (abs_nonneg (w (0, 0, 0))) (abs_le_gridSupNorm3D w (by simp))

@[simp]
theorem gridSupNorm3D_zero (m₁ m₂ m₃ : ℕ) : gridSupNorm3D m₁ m₂ m₃ (fun _ ↦ 0) = 0 :=
  le_antisymm (gridSupNorm3D_le_iff.mpr fun _ _ ↦ by simp) (gridSupNorm3D_nonneg m₁ m₂ m₃ _)

end Papers.arxiv_2205_05864
