module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, James D. Baeder,
   "Non-Oscillatory Limited-Time Integration for Conservation Laws and Convection-Diffusion
   Equations", arXiv:2210.14075 (v1), https://arxiv.org/abs/2210.14075. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14075.LDirk3OneD
public import PaperLib.NumericalAnalysis.TimeIntegration.ImplicitTVD
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue

/-!
# 2D Finite-Difference L-DIRK3 Scheme and 4-Directional Time Limiter

Formalization of the 2D semi-discrete scheme, 4-directional time-limiter, and `L-DIRK3` step in
Section 4.2 (Multidimensional extensions) of Lu and Baeder (`arXiv:2210.14075v1`) on 2D periodic
finite-difference grids `Fin Nx → Fin Ny → ℝ` (`[NeZero Nx] [NeZero Ny]`); the unconditional 2D
`IE-IE-IE` Rusanov TVD, $L^1$-contraction, and maximum-principle theory lives in
`Papers.arxiv_2210_14075.ImplicitTVDTwoD`:

1. Semi-discrete 2D conservative finite-difference scheme `IsPeriodicSemiDiscrete2DFV` and exact
   total discrete mass invariance over time.
2. Five-argument `minmod5`, four-directional monotonicity indicators (`dirIndicatorX2D`,
   `dirIndicatorY2D`, `dirIndicatorDiagMain2D`, `dirIndicatorDiagAnti2D`), scalar and
   observable-based 2D time limiters `timeLimiter2D` and `observableTimeLimiter2D` taking values in
   `[0, 1]`, interface averages `interfaceThetaX2D` / `interfaceThetaY2D`, extremum/reversal
   clipping, and a `Fin 3 × Fin 3` witness showing that diagonal indicators detect
   non-axis-aligned discontinuities missed by axis-aligned indicators.
3. Exact 3-stage 2D finite-difference L-DIRK3 step `IsLDirk3TwoDStep`, stagewise row-sum
   consistency (`ldirk3A_stage2_row_sum`, `ldirk3A_stage3_row_sum`), constant-state preservation,
   unconditional 2D discrete mass conservation for arbitrary local interface limiters and fluxes,
   and exact reductions at `θ = 0` (2D IE-IE-IE) and `θ = 1` (2D DIRK3).

## Main declarations

- `IsPeriodicSemiDiscrete2DFV`, `hasDerivAt_totalMass_isPeriodicSemiDiscrete2DFV`,
  `sum_eq_of_isPeriodicSemiDiscrete2DFV`, `isPeriodicSemiDiscrete2DFV_const_rhs`.
- `minmod5`, `dirIndicatorX2D`, `dirIndicatorY2D`, `dirIndicatorDiagMain2D`,
  `dirIndicatorDiagAnti2D`, `timeLimiter2D`, `observableTimeLimiter2D`, `interfaceThetaX2D`,
  `interfaceThetaY2D`, `timeLimiter2D_mem_Icc`, `observableTimeLimiter2D_mem_Icc`,
  `timeLimiter2D_eq_one_of_one_le`, `timeLimiter2D_diag_detection_witness`.
- `ldirk3A_stage2_row_sum`, `ldirk3A_stage3_row_sum`, `IsLDirk3TwoDStep`,
  `isLDirk3TwoDStep_mass_conservation`, `isLDirk3TwoDStep_const_state`,
  `isLDirk3TwoDStep_zero_iff_three_backwardEuler`, `isLDirk3TwoDStep_one_iff_dirk3`.

## Source correspondence

- `main.tex` (Section 4.2, lines 277–351):
  - Semi-discrete 2D conservative finite-difference form: `IsPeriodicSemiDiscrete2DFV`.
  - Four-directional 2D time limiter and interface averages: `minmod5`, `dirIndicator*2D`,
    `timeLimiter2D`, `observableTimeLimiter2D`, `interfaceThetaX2D`, `interfaceThetaY2D`.
  - 2D finite-difference L-DIRK3 formulation: `IsLDirk3TwoDStep` (reusing `ldirk3A21`–`ldirk3A33`
    from `LDirk3OneD` and using the standard interface limiters `θ2X`, `θ2Y` in `a^x_{31}` and
    `a^y_{31}`, matching `a^x_{32}, a^x_{33}` and `a^y_{32}, a^y_{33}`).
-/

public section

namespace Papers.arxiv_2210_14075

open NumericalAnalysis NumericalAnalysis.FiniteVolume

/-! ## 1. 2D Periodic Grid and Semi-Discrete Conservative Scheme -/

section SemiDiscrete2D

/-- Semi-discrete 2D periodic conservative finite-difference ODE with mesh spacings `dx`, `dy`
and numerical interface fluxes `fHat t i j` at `(i + 1/2, j)` and `gHat t i j` at `(i, j + 1/2)`. -/
def IsPeriodicSemiDiscrete2DFV {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (dx dy : ℝ) (fHat gHat : ℝ → Fin Nx → Fin Ny → ℝ)
    (u : ℝ → Fin Nx → Fin Ny → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin Nx, ∀ j : Fin Ny,
    HasDerivAt (fun s ↦ u s i j)
      (-((fHat t i j - fHat t (periodicPrev i) j) / dx) -
        (gHat t i j - gHat t i (periodicPrev j)) / dy) t

lemma isPeriodicSemiDiscrete2DFV_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (dx dy : ℝ) (fHat gHat : ℝ → Fin Nx → Fin Ny → ℝ)
    (u : ℝ → Fin Nx → Fin Ny → ℝ) (t : ℝ) :
    IsPeriodicSemiDiscrete2DFV dx dy fHat gHat u t =
      (∀ i : Fin Nx, ∀ j : Fin Ny,
        HasDerivAt (fun s ↦ u s i j)
          (-((fHat t i j - fHat t (periodicPrev i) j) / dx) -
            (gHat t i j - gHat t i (periodicPrev j)) / dy) t) := by rfl
@[grind =] lemma isPeriodicSemiDiscrete2DFV_iff {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {dx dy : ℝ} {fHat gHat : ℝ → Fin Nx → Fin Ny → ℝ}
    {u : ℝ → Fin Nx → Fin Ny → ℝ} {t : ℝ} :
    IsPeriodicSemiDiscrete2DFV dx dy fHat gHat u t ↔
      ∀ i : Fin Nx, ∀ j : Fin Ny,
        HasDerivAt (fun s ↦ u s i j)
          (-((fHat t i j - fHat t (periodicPrev i) j) / dx) -
            (gHat t i j - gHat t i (periodicPrev j)) / dy) t := by rfl

/-- Exact 2D discrete mass conservation rate: the time derivative of `∑ i, ∑ j, u t i j` along
any `IsPeriodicSemiDiscrete2DFV` solution is `0`. -/
theorem hasDerivAt_totalMass_isPeriodicSemiDiscrete2DFV {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {dx dy : ℝ} {fHat gHat : ℝ → Fin Nx → Fin Ny → ℝ}
    {u : ℝ → Fin Nx → Fin Ny → ℝ} {t : ℝ}
    (hode : IsPeriodicSemiDiscrete2DFV dx dy fHat gHat u t) :
    HasDerivAt (fun s ↦ ∑ i : Fin Nx, ∑ j : Fin Ny, u s i j) 0 t := by
  have hrow : ∀ i : Fin Nx, HasDerivAt (fun s ↦ ∑ j : Fin Ny, u s i j)
      (∑ j : Fin Ny, (-((fHat t i j - fHat t (periodicPrev i) j) / dx) -
        (gHat t i j - gHat t i (periodicPrev j)) / dy)) t := fun i ↦
    HasDerivAt.fun_sum fun j _ ↦ hode i j
  have htot := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hrow i
  refine htot.congr_deriv ?_
  have hsumX : ∀ j : Fin Ny,
      ∑ i : Fin Nx, -((fHat t i j - fHat t (periodicPrev i) j) / dx) = 0 := fun j ↦ by
    calc ∑ i : Fin Nx, -((fHat t i j - fHat t (periodicPrev i) j) / dx)
        = ∑ i : Fin Nx, ((-1 / dx) * fHat t i j - (-1 / dx) * fHat t (periodicPrev i) j) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by
          rw [Finset.sum_sub_distrib, sum_periodicPrev (fun i ↦ (-1 / dx) * fHat t i j), sub_self]
  have hsumY : ∀ i : Fin Nx,
      ∑ j : Fin Ny, -((gHat t i j - gHat t i (periodicPrev j)) / dy) = 0 := fun i ↦ by
    calc ∑ j : Fin Ny, -((gHat t i j - gHat t i (periodicPrev j)) / dy)
        = ∑ j : Fin Ny, ((-1 / dy) * gHat t i j - (-1 / dy) * gHat t i (periodicPrev j)) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by
          rw [Finset.sum_sub_distrib, sum_periodicPrev (fun j ↦ (-1 / dy) * gHat t i j), sub_self]
  calc ∑ i : Fin Nx, ∑ j : Fin Ny, (-((fHat t i j - fHat t (periodicPrev i) j) / dx) -
        (gHat t i j - gHat t i (periodicPrev j)) / dy)
      = ∑ i : Fin Nx, ((∑ j : Fin Ny, -((fHat t i j - fHat t (periodicPrev i) j) / dx)) +
          ∑ j : Fin Ny, -((gHat t i j - gHat t i (periodicPrev j)) / dy)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ j : Fin Ny, ∑ i : Fin Nx, -((fHat t i j - fHat t (periodicPrev i) j) / dx)) +
          ∑ i : Fin Nx, ∑ j : Fin Ny, -((gHat t i j - gHat t i (periodicPrev j)) / dy) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ = 0 := by simp [hsumX, hsumY]

/-- Global 2D discrete mass invariance: if `IsPeriodicSemiDiscrete2DFV` holds for all `s`, then
`∑ i, ∑ j, u t i j = ∑ i, ∑ j, u t₀ i j` for all `t, t₀`. -/
theorem sum_eq_of_isPeriodicSemiDiscrete2DFV {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {dx dy : ℝ} {fHat gHat : ℝ → Fin Nx → Fin Ny → ℝ}
    {u : ℝ → Fin Nx → Fin Ny → ℝ}
    (hode : ∀ s : ℝ, IsPeriodicSemiDiscrete2DFV dx dy fHat gHat u s) (t t₀ : ℝ) :
    ∑ i : Fin Nx, ∑ j : Fin Ny, u t i j = ∑ i : Fin Nx, ∑ j : Fin Ny, u t₀ i j := by
  have hder := fun s ↦ hasDerivAt_totalMass_isPeriodicSemiDiscrete2DFV (hode s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hder s).differentiableAt)
    (fun s ↦ (hder s).deriv) t t₀

/-- Constant-flux consistency: when `fHat t` is `x`-independent and `gHat t` is `y`-independent,
the semi-discrete 2D RHS vanishes identically. -/
theorem isPeriodicSemiDiscrete2DFV_const_rhs {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (dx dy : ℝ) {fHat gHat : ℝ → Fin Nx → Fin Ny → ℝ} {t : ℝ}
    (hf : ∀ i : Fin Nx, ∀ j : Fin Ny, fHat t i j = fHat t 0 j)
    (hg : ∀ i : Fin Nx, ∀ j : Fin Ny, gHat t i j = gHat t i 0) (i : Fin Nx) (j : Fin Ny) :
    -((fHat t i j - fHat t (periodicPrev i) j) / dx) -
      (gHat t i j - gHat t i (periodicPrev j)) / dy = 0 := by
  rw [hf i j, hf (periodicPrev i) j, hg i j, hg i (periodicPrev j)]; simp

end SemiDiscrete2D

/-! ## 2. Five-Argument Minmod and Four-Directional 2D Time Limiter -/

section FourDirectionalTimeLimiter

/-- Five-argument `minmod` limiter `minmod (minmod3 a b c) (minmod d e)`. -/
noncomputable def minmod5 (a b c d e : ℝ) : ℝ := minmod (minmod3 a b c) (minmod d e)
lemma minmod5_def (a b c d e : ℝ) :
    minmod5 a b c d e = minmod (minmod3 a b c) (minmod d e) := by rfl
private lemma ite_of_pos {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by split_ifs; rfl
private lemma ite_of_neg {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by split_ifs; rfl

/-- Piecewise sign-matching characterization of `minmod5`. -/
theorem minmod5_eq_ite (a b c d e : ℝ) :
    minmod5 a b c d e =
      if 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e then min a (min b (min c (min d e)))
      else if a < 0 ∧ b < 0 ∧ c < 0 ∧ d < 0 ∧ e < 0 then max a (max b (max c (max d e)))
      else 0 := by
  rw [minmod5_def]
  have h3p : 0 < minmod3 a b c → 0 < a ∧ 0 < b ∧ 0 < c := by
    intro h; rw [minmod3_eq_ite] at h; split_ifs at h with ha hb
    · exact ha
    · linarith [max_lt hb.1 (max_lt hb.2.1 hb.2.2)]
    · linarith
  have h2p : 0 < minmod d e → 0 < d ∧ 0 < e := by
    intro h; rw [minmod_def] at h; split_ifs at h with hd he
    · exact hd
    · linarith [max_lt he.1 he.2]
    · linarith
  have h3n : minmod3 a b c < 0 → a < 0 ∧ b < 0 ∧ c < 0 := by
    intro h; rw [minmod3_eq_ite] at h; split_ifs at h with ha hb
    · linarith [lt_min ha.1 (lt_min ha.2.1 ha.2.2)]
    · exact hb
    · linarith
  have h2n : minmod d e < 0 → d < 0 ∧ e < 0 := by
    intro h; rw [minmod_def] at h; split_ifs at h with hd he
    · linarith [lt_min hd.1 hd.2]
    · exact he
    · linarith
  by_cases hp : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e
  · have h3 : minmod3 a b c = min a (min b c) := by
      rw [minmod3_eq_ite, ite_of_pos ⟨hp.1, hp.2.1, hp.2.2.1⟩]
    have h2 : minmod d e = min d e := by
      rw [minmod_def, ite_of_pos ⟨hp.2.2.2.1, hp.2.2.2.2⟩]
    have hp3 : 0 < minmod3 a b c := h3 ▸ lt_min hp.1 (lt_min hp.2.1 hp.2.2.1)
    have hp2 : 0 < minmod d e := h2 ▸ lt_min hp.2.2.2.1 hp.2.2.2.2
    rw [ite_of_pos hp, minmod_def, ite_of_pos ⟨hp3, hp2⟩, h3, h2]; ac_rfl
  · by_cases hn : a < 0 ∧ b < 0 ∧ c < 0 ∧ d < 0 ∧ e < 0
    · have hp3' : ¬ (0 < a ∧ 0 < b ∧ 0 < c) := fun h ↦ by linarith [h.1, hn.1]
      have hp2' : ¬ (0 < d ∧ 0 < e) := fun h ↦ by linarith [h.1, hn.2.2.2.1]
      have h3 : minmod3 a b c = max a (max b c) := by
        rw [minmod3_eq_ite, ite_of_neg hp3', ite_of_pos ⟨hn.1, hn.2.1, hn.2.2.1⟩]
      have h2 : minmod d e = max d e := by
        rw [minmod_def, ite_of_neg hp2', ite_of_pos ⟨hn.2.2.2.1, hn.2.2.2.2⟩]
      have hn3 : minmod3 a b c < 0 := h3 ▸ max_lt hn.1 (max_lt hn.2.1 hn.2.2.1)
      have hn2 : minmod d e < 0 := h2 ▸ max_lt hn.2.2.2.1 hn.2.2.2.2
      have hnp : ¬ (0 < minmod3 a b c ∧ 0 < minmod d e) := fun h ↦ by linarith [h.1, hn3]
      rw [ite_of_neg hp, ite_of_pos hn, minmod_def, ite_of_neg hnp,
        ite_of_pos ⟨hn3, hn2⟩, h3, h2]; ac_rfl
    · rw [ite_of_neg hp, ite_of_neg hn, minmod_def,
        ite_of_neg (fun ⟨h1, h2⟩ ↦
          hp ⟨(h3p h1).1, (h3p h1).2.1, (h3p h1).2.2, (h2p h2).1, (h2p h2).2⟩),
        ite_of_neg (fun ⟨h1, h2⟩ ↦
          hn ⟨(h3n h1).1, (h3n h1).2.1, (h3n h1).2.2, (h2n h2).1, (h2n h2).2⟩)]

/-- Exact characterization of `0 < minmod5 a b c d e`. -/
theorem minmod5_pos_iff (a b c d e : ℝ) :
    0 < minmod5 a b c d e ↔ 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e := by
  rw [minmod5_eq_ite]
  by_cases hp : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e
  · rw [ite_of_pos hp]; simp [hp]
  · rw [ite_of_neg hp]
    by_cases hn : a < 0 ∧ b < 0 ∧ c < 0 ∧ d < 0 ∧ e < 0
    · rw [ite_of_pos hn]; simp only [hp, iff_false, not_lt]
      exact (max_lt hn.1 (max_lt hn.2.1 (max_lt hn.2.2.1 (max_lt hn.2.2.2.1 hn.2.2.2.2)))).le
    · rw [ite_of_neg hn]; simp [hp]

/-- Exact characterization of `minmod5 a b c d e < 0`. -/
theorem minmod5_neg_iff (a b c d e : ℝ) :
    minmod5 a b c d e < 0 ↔ a < 0 ∧ b < 0 ∧ c < 0 ∧ d < 0 ∧ e < 0 := by
  rw [minmod5_eq_ite]
  by_cases hp : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e
  · have hnot : ¬ (a < 0 ∧ b < 0 ∧ c < 0 ∧ d < 0 ∧ e < 0) := fun hn ↦ by linarith [hp.1, hn.1]
    rw [ite_of_pos hp]; simp only [hnot, iff_false, not_lt]
    exact (lt_min hp.1 (lt_min hp.2.1 (lt_min hp.2.2.1 (lt_min hp.2.2.2.1 hp.2.2.2.2)))).le
  · rw [ite_of_neg hp]
    by_cases hn : a < 0 ∧ b < 0 ∧ c < 0 ∧ d < 0 ∧ e < 0
    · rw [ite_of_pos hn]; simp [hn]
    · rw [ite_of_neg hn]; simp [hn]

/-- Exact characterization of `minmod5 a b c d e = 0`. -/
theorem minmod5_eq_zero_iff (a b c d e : ℝ) :
    minmod5 a b c d e = 0 ↔
      ¬ (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e) ∧
        ¬ (a < 0 ∧ b < 0 ∧ c < 0 ∧ d < 0 ∧ e < 0) := by
  rw [minmod5_eq_ite]
  by_cases hp : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e
  · rw [ite_of_pos hp]
    exact ⟨fun h ↦ absurd h (lt_min hp.1 (lt_min hp.2.1
      (lt_min hp.2.2.1 (lt_min hp.2.2.2.1 hp.2.2.2.2)))).ne', fun h ↦ absurd hp h.1⟩
  · rw [ite_of_neg hp]
    by_cases hn : a < 0 ∧ b < 0 ∧ c < 0 ∧ d < 0 ∧ e < 0
    · rw [ite_of_pos hn]
      exact ⟨fun h ↦ absurd h (max_lt hn.1 (max_lt hn.2.1
        (max_lt hn.2.2.1 (max_lt hn.2.2.2.1 hn.2.2.2.2)))).ne, fun h ↦ absurd hn h.2⟩
    · rw [ite_of_neg hn]; simp [hp, hn]

/-- Swap symmetry of `minmod5` in the first and second arguments. -/
theorem minmod5_comm_12 (a b c d e : ℝ) : minmod5 a b c d e = minmod5 b a c d e := by
  rw [minmod5_def, minmod5_def, minmod3_comm_left]
/-- Swap symmetry of `minmod5` in the second and third arguments. -/
theorem minmod5_comm_23 (a b c d e : ℝ) : minmod5 a b c d e = minmod5 a c b d e := by
  rw [minmod5_def, minmod5_def, minmod3_comm_right]
/-- Swap symmetry of `minmod5` in the fourth and fifth arguments. -/
theorem minmod5_comm_45 (a b c d e : ℝ) : minmod5 a b c d e = minmod5 a b c e d := by
  rw [minmod5_def, minmod5_def, minmod_comm d e]
/-- Swap symmetry of `minmod5` in the third and fourth arguments. -/
theorem minmod5_comm_34 (a b c d e : ℝ) : minmod5 a b c d e = minmod5 a b d c e := by
  rw [minmod5_eq_ite, minmod5_eq_ite]
  have hp_eq : (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e) ↔
      (0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < c ∧ 0 < e) := by tauto
  have hn_eq : (a < 0 ∧ b < 0 ∧ c < 0 ∧ d < 0 ∧ e < 0) ↔
      (a < 0 ∧ b < 0 ∧ d < 0 ∧ c < 0 ∧ e < 0) := by tauto
  by_cases hp : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e
  · rw [ite_of_pos hp, ite_of_pos (hp_eq.mp hp)]; ac_rfl
  · rw [ite_of_neg hp, ite_of_neg (mt hp_eq.mpr hp)]
    by_cases hn : a < 0 ∧ b < 0 ∧ c < 0 ∧ d < 0 ∧ e < 0
    · rw [ite_of_pos hn, ite_of_pos (hn_eq.mp hn)]; ac_rfl
    · rw [ite_of_neg hn, ite_of_neg (mt hn_eq.mpr hn)]

@[simp, grind =] lemma minmod5_self (a : ℝ) : minmod5 a a a a a = a := by
  rw [minmod5_def, minmod3_self, minmod_self, minmod_self]
@[simp, grind =] lemma minmod5_zero_1 (b c d e : ℝ) : minmod5 0 b c d e = 0 := by
  rw [minmod5_def, minmod3_zero_left, minmod_zero_left]
@[simp, grind =] lemma minmod5_zero_2 (a c d e : ℝ) : minmod5 a 0 c d e = 0 := by
  rw [minmod5_def, minmod3_zero_mid, minmod_zero_left]
@[simp, grind =] lemma minmod5_zero_3 (a b d e : ℝ) : minmod5 a b 0 d e = 0 := by
  rw [minmod5_def, minmod3_zero_right, minmod_zero_left]
@[simp, grind =] lemma minmod5_zero_4 (a b c e : ℝ) : minmod5 a b c 0 e = 0 := by
  rw [minmod5_def, minmod_zero_left, minmod_zero_right]
@[simp, grind =] lemma minmod5_zero_5 (a b c d : ℝ) : minmod5 a b c d 0 = 0 := by
  rw [minmod5_def, minmod_zero_right, minmod_zero_right]

/-- Oddness of `minmod5`. -/
theorem minmod5_neg (a b c d e : ℝ) :
    minmod5 (-a) (-b) (-c) (-d) (-e) = -minmod5 a b c d e := by
  rw [minmod5_def, minmod5_def, minmod3_neg, minmod_neg, minmod_neg]

/-- Nonnegativity of `minmod5 a b c d e` when `0 ≤ e`. -/
theorem minmod5_nonneg_of_last_nonneg (a b c d : ℝ) {e : ℝ} (he : 0 ≤ e) :
    0 ≤ minmod5 a b c d e := by
  have hde : 0 ≤ minmod d e := by rw [minmod_comm]; exact minmod_nonneg_of_nonneg he
  rw [minmod5_def, minmod_comm]; exact minmod_nonneg_of_nonneg hde

/-- Upper bound `minmod5 a b c d e ≤ e` when `0 ≤ e`. -/
theorem minmod5_le_last_of_last_nonneg (a b c d : ℝ) {e : ℝ} (he : 0 ≤ e) :
    minmod5 a b c d e ≤ e := by
  have hde_nn : 0 ≤ minmod d e := by rw [minmod_comm]; exact minmod_nonneg_of_nonneg he
  have hde_le : minmod d e ≤ e := by rw [minmod_comm]; exact minmod_le_left_of_nonneg he
  rw [minmod5_def, minmod_comm]; exact (minmod_le_left_of_nonneg hde_nn).trans hde_le

/-- Contraction bound `|minmod5 a b c d e| ≤ min |a| (min |b| (min |c| (min |d| |e|)))`. -/
theorem abs_minmod5_le (a b c d e : ℝ) :
    |minmod5 a b c d e| ≤ min |a| (min |b| (min |c| (min |d| |e|))) := by
  rw [minmod5_def]
  exact (abs_minmod_le_min _ _).trans (min_le_min (abs_minmod3_le a b c) (abs_minmod_le_min d e))
    |>.trans_eq (by simp [min_assoc])

/-- Horizontal guarded monotonicity indicator `r^(k),1_{i,j}` at `(i, j)`. -/
noncomputable def dirIndicatorX2D {Nx Ny : ℕ} [NeZero Nx]
    (uCurr uNext : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  if uCurr (periodicNext i) j - uCurr (periodicPrev i) j = 0 then 0
  else (uNext (periodicNext i) j - uNext (periodicPrev i) j) /
    (uCurr (periodicNext i) j - uCurr (periodicPrev i) j)
lemma dirIndicatorX2D_def {Nx Ny : ℕ} [NeZero Nx] (uCurr uNext : Fin Nx → Fin Ny → ℝ) :
    dirIndicatorX2D uCurr uNext = fun i j ↦
      if uCurr (periodicNext i) j - uCurr (periodicPrev i) j = 0 then 0
      else (uNext (periodicNext i) j - uNext (periodicPrev i) j) /
        (uCurr (periodicNext i) j - uCurr (periodicPrev i) j) := by rfl
@[simp, grind =] lemma dirIndicatorX2D_apply {Nx Ny : ℕ} [NeZero Nx]
    (uCurr uNext : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    dirIndicatorX2D uCurr uNext i j =
      if uCurr (periodicNext i) j - uCurr (periodicPrev i) j = 0 then 0
      else (uNext (periodicNext i) j - uNext (periodicPrev i) j) /
        (uCurr (periodicNext i) j - uCurr (periodicPrev i) j) := by rfl

/-- Vertical guarded monotonicity indicator `r^(k),2_{i,j}` at `(i, j)`. -/
noncomputable def dirIndicatorY2D {Nx Ny : ℕ} [NeZero Ny]
    (uCurr uNext : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  if uCurr i (periodicNext j) - uCurr i (periodicPrev j) = 0 then 0
  else (uNext i (periodicNext j) - uNext i (periodicPrev j)) /
    (uCurr i (periodicNext j) - uCurr i (periodicPrev j))
lemma dirIndicatorY2D_def {Nx Ny : ℕ} [NeZero Ny] (uCurr uNext : Fin Nx → Fin Ny → ℝ) :
    dirIndicatorY2D uCurr uNext = fun i j ↦
      if uCurr i (periodicNext j) - uCurr i (periodicPrev j) = 0 then 0
      else (uNext i (periodicNext j) - uNext i (periodicPrev j)) /
        (uCurr i (periodicNext j) - uCurr i (periodicPrev j)) := by rfl
@[simp, grind =] lemma dirIndicatorY2D_apply {Nx Ny : ℕ} [NeZero Ny]
    (uCurr uNext : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    dirIndicatorY2D uCurr uNext i j =
      if uCurr i (periodicNext j) - uCurr i (periodicPrev j) = 0 then 0
      else (uNext i (periodicNext j) - uNext i (periodicPrev j)) /
        (uCurr i (periodicNext j) - uCurr i (periodicPrev j)) := by rfl

/-- Main-diagonal guarded monotonicity indicator `r^(k),3_{i,j}` along `(i±1, j±1)`. -/
noncomputable def dirIndicatorDiagMain2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (uCurr uNext : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  if uCurr (periodicNext i) (periodicNext j) - uCurr (periodicPrev i) (periodicPrev j) = 0 then 0
  else (uNext (periodicNext i) (periodicNext j) - uNext (periodicPrev i) (periodicPrev j)) /
    (uCurr (periodicNext i) (periodicNext j) - uCurr (periodicPrev i) (periodicPrev j))
lemma dirIndicatorDiagMain2D_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (uCurr uNext : Fin Nx → Fin Ny → ℝ) : dirIndicatorDiagMain2D uCurr uNext = fun i j ↦
      if uCurr (periodicNext i) (periodicNext j) - uCurr (periodicPrev i) (periodicPrev j) = 0
      then 0
      else (uNext (periodicNext i) (periodicNext j) - uNext (periodicPrev i) (periodicPrev j)) /
        (uCurr (periodicNext i) (periodicNext j) -
          uCurr (periodicPrev i) (periodicPrev j)) := by rfl
@[simp, grind =] lemma dirIndicatorDiagMain2D_apply {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (uCurr uNext : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    dirIndicatorDiagMain2D uCurr uNext i j =
      if uCurr (periodicNext i) (periodicNext j) - uCurr (periodicPrev i) (periodicPrev j) = 0
      then 0
      else (uNext (periodicNext i) (periodicNext j) - uNext (periodicPrev i) (periodicPrev j)) /
        (uCurr (periodicNext i) (periodicNext j) -
          uCurr (periodicPrev i) (periodicPrev j)) := by rfl

/-- Anti-diagonal guarded monotonicity indicator `r^(k),4_{i,j}` along `(i∓1, j±1)`. -/
noncomputable def dirIndicatorDiagAnti2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (uCurr uNext : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  if uCurr (periodicPrev i) (periodicNext j) - uCurr (periodicNext i) (periodicPrev j) = 0 then 0
  else (uNext (periodicPrev i) (periodicNext j) - uNext (periodicNext i) (periodicPrev j)) /
    (uCurr (periodicPrev i) (periodicNext j) - uCurr (periodicNext i) (periodicPrev j))
lemma dirIndicatorDiagAnti2D_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (uCurr uNext : Fin Nx → Fin Ny → ℝ) : dirIndicatorDiagAnti2D uCurr uNext = fun i j ↦
      if uCurr (periodicPrev i) (periodicNext j) - uCurr (periodicNext i) (periodicPrev j) = 0
      then 0
      else (uNext (periodicPrev i) (periodicNext j) - uNext (periodicNext i) (periodicPrev j)) /
        (uCurr (periodicPrev i) (periodicNext j) -
          uCurr (periodicNext i) (periodicPrev j)) := by rfl
@[simp, grind =] lemma dirIndicatorDiagAnti2D_apply {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (uCurr uNext : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    dirIndicatorDiagAnti2D uCurr uNext i j =
      if uCurr (periodicPrev i) (periodicNext j) - uCurr (periodicNext i) (periodicPrev j) = 0
      then 0
      else (uNext (periodicPrev i) (periodicNext j) - uNext (periodicNext i) (periodicPrev j)) /
        (uCurr (periodicPrev i) (periodicNext j) -
          uCurr (periodicNext i) (periodicPrev j)) := by rfl

/-- Four-directional 2D time limiter `θ^(k)_{i,j} = minmod5 r1 r2 r3 r4 1`. -/
noncomputable def timeLimiter2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (uCurr uNext : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  minmod5 (dirIndicatorX2D uCurr uNext i j) (dirIndicatorY2D uCurr uNext i j)
    (dirIndicatorDiagMain2D uCurr uNext i j) (dirIndicatorDiagAnti2D uCurr uNext i j) 1
lemma timeLimiter2D_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (uCurr uNext : Fin Nx → Fin Ny → ℝ) : timeLimiter2D uCurr uNext = fun i j ↦
      minmod5 (dirIndicatorX2D uCurr uNext i j) (dirIndicatorY2D uCurr uNext i j)
        (dirIndicatorDiagMain2D uCurr uNext i j) (dirIndicatorDiagAnti2D uCurr uNext i j) 1 := by
  rfl
@[simp, grind =] lemma timeLimiter2D_apply {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (uCurr uNext : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    timeLimiter2D uCurr uNext i j =
      minmod5 (dirIndicatorX2D uCurr uNext i j) (dirIndicatorY2D uCurr uNext i j)
        (dirIndicatorDiagMain2D uCurr uNext i j) (dirIndicatorDiagAnti2D uCurr uNext i j) 1 := by
  rfl

/-- Observable-based four-directional 2D time limiter for hyperbolic systems on `Fin Nx × Fin Ny`,
evaluating `timeLimiter2D` on a scalar indicator `q : State → ℝ` (e.g., density for 2D Euler). -/
noncomputable def observableTimeLimiter2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {State : Type*}
    (q : State → ℝ) (UCurr UNext : Fin Nx → Fin Ny → State) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  timeLimiter2D (fun a b ↦ q (UCurr a b)) (fun a b ↦ q (UNext a b)) i j
lemma observableTimeLimiter2D_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {State : Type*}
    (q : State → ℝ) (UCurr UNext : Fin Nx → Fin Ny → State) :
    observableTimeLimiter2D q UCurr UNext =
      timeLimiter2D (fun a b ↦ q (UCurr a b)) (fun a b ↦ q (UNext a b)) := by rfl
@[simp, grind =] lemma observableTimeLimiter2D_apply {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {State : Type*} (q : State → ℝ) (UCurr UNext : Fin Nx → Fin Ny → State)
    (i : Fin Nx) (j : Fin Ny) :
    observableTimeLimiter2D q UCurr UNext i j =
      timeLimiter2D (fun a b ↦ q (UCurr a b)) (fun a b ↦ q (UNext a b)) i j := by rfl

/-- Horizontal interface limiter average `θ_{i+1/2,j} = (θ_{i,j} + θ_{i+1,j}) / 2`. -/
noncomputable def interfaceThetaX2D {Nx Ny : ℕ} [NeZero Nx]
    (θ : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  (θ i j + θ (periodicNext i) j) / 2
lemma interfaceThetaX2D_def {Nx Ny : ℕ} [NeZero Nx] (θ : Fin Nx → Fin Ny → ℝ) :
    interfaceThetaX2D θ = fun i j ↦ (θ i j + θ (periodicNext i) j) / 2 := by rfl
@[simp, grind =] lemma interfaceThetaX2D_apply {Nx Ny : ℕ} [NeZero Nx]
    (θ : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    interfaceThetaX2D θ i j = (θ i j + θ (periodicNext i) j) / 2 := by rfl

/-- Vertical interface limiter average `θ_{i,j+1/2} = (θ_{i,j} + θ_{i,j+1}) / 2`. -/
noncomputable def interfaceThetaY2D {Nx Ny : ℕ} [NeZero Ny]
    (θ : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  (θ i j + θ i (periodicNext j)) / 2
lemma interfaceThetaY2D_def {Nx Ny : ℕ} [NeZero Ny] (θ : Fin Nx → Fin Ny → ℝ) :
    interfaceThetaY2D θ = fun i j ↦ (θ i j + θ i (periodicNext j)) / 2 := by rfl
@[simp, grind =] lemma interfaceThetaY2D_apply {Nx Ny : ℕ} [NeZero Ny]
    (θ : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    interfaceThetaY2D θ i j = (θ i j + θ i (periodicNext j)) / 2 := by rfl

/-- Unconditional `[0, 1]` range of `timeLimiter2D`. -/
theorem timeLimiter2D_mem_Icc {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (uCurr uNext : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    timeLimiter2D uCurr uNext i j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨minmod5_nonneg_of_last_nonneg _ _ _ _ zero_le_one,
   minmod5_le_last_of_last_nonneg _ _ _ _ zero_le_one⟩

/-- Unconditional `[0, 1]` range of `observableTimeLimiter2D`. -/
theorem observableTimeLimiter2D_mem_Icc {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {State : Type*}
    (q : State → ℝ) (UCurr UNext : Fin Nx → Fin Ny → State) (i : Fin Nx) (j : Fin Ny) :
    observableTimeLimiter2D q UCurr UNext i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [observableTimeLimiter2D_apply]; exact timeLimiter2D_mem_Icc _ _ i j

/-- `[0, 1]` range preservation for `interfaceThetaX2D`. -/
theorem interfaceThetaX2D_mem_Icc {Nx Ny : ℕ} [NeZero Nx] {θ : Fin Nx → Fin Ny → ℝ}
    (hθ : ∀ i j, θ i j ∈ Set.Icc (0 : ℝ) 1) (i : Fin Nx) (j : Fin Ny) :
    interfaceThetaX2D θ i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [interfaceThetaX2D_apply, Set.mem_Icc]
  exact ⟨by linarith [(hθ i j).1, (hθ (periodicNext i) j).1],
    by linarith [(hθ i j).2, (hθ (periodicNext i) j).2]⟩

/-- `[0, 1]` range preservation for `interfaceThetaY2D`. -/
theorem interfaceThetaY2D_mem_Icc {Nx Ny : ℕ} [NeZero Ny] {θ : Fin Nx → Fin Ny → ℝ}
    (hθ : ∀ i j, θ i j ∈ Set.Icc (0 : ℝ) 1) (i : Fin Nx) (j : Fin Ny) :
    interfaceThetaY2D θ i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [interfaceThetaY2D_apply, Set.mem_Icc]
  exact ⟨by linarith [(hθ i j).1, (hθ i (periodicNext j)).1],
    by linarith [(hθ i j).2, (hθ i (periodicNext j)).2]⟩

/-- When all four directional indicators are at least `1`, `timeLimiter2D` equals `1`. -/
theorem timeLimiter2D_eq_one_of_one_le {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {uCurr uNext : Fin Nx → Fin Ny → ℝ} {i : Fin Nx} {j : Fin Ny}
    (hx : 1 ≤ dirIndicatorX2D uCurr uNext i j)
    (hy : 1 ≤ dirIndicatorY2D uCurr uNext i j)
    (hdm : 1 ≤ dirIndicatorDiagMain2D uCurr uNext i j)
    (hda : 1 ≤ dirIndicatorDiagAnti2D uCurr uNext i j) :
    timeLimiter2D uCurr uNext i j = 1 := by
  have hp : 0 < dirIndicatorX2D uCurr uNext i j ∧ 0 < dirIndicatorY2D uCurr uNext i j ∧
      0 < dirIndicatorDiagMain2D uCurr uNext i j ∧
      0 < dirIndicatorDiagAnti2D uCurr uNext i j ∧ (0 : ℝ) < 1 :=
    ⟨by linarith, by linarith, by linarith, by linarith, zero_lt_one⟩
  rw [timeLimiter2D_apply, minmod5_eq_ite, ite_of_pos hp]
  simp only [min_eq_right hda, min_eq_right hdm, min_eq_right hy, min_eq_right hx]

/-- When all four directional differences of `uCurr` are nonzero and `uNext = uCurr`,
`timeLimiter2D` equals `1`. -/
theorem timeLimiter2D_eq_one_of_eq {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {u : Fin Nx → Fin Ny → ℝ} {i : Fin Nx} {j : Fin Ny}
    (hx : u (periodicNext i) j - u (periodicPrev i) j ≠ 0)
    (hy : u i (periodicNext j) - u i (periodicPrev j) ≠ 0)
    (hdm : u (periodicNext i) (periodicNext j) - u (periodicPrev i) (periodicPrev j) ≠ 0)
    (hda : u (periodicPrev i) (periodicNext j) - u (periodicNext i) (periodicPrev j) ≠ 0) :
    timeLimiter2D u u i j = 1 :=
  timeLimiter2D_eq_one_of_one_le (by simp [hx]) (by simp [hy]) (by simp [hdm]) (by simp [hda])

/-- Horizontal nonpositivity `dirIndicatorX2D uCurr uNext i j ≤ 0` clips `timeLimiter2D` to `0`. -/
theorem timeLimiter2D_eq_zero_of_x_nonpos {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {uCurr uNext : Fin Nx → Fin Ny → ℝ} {i : Fin Nx} {j : Fin Ny}
    (hx : dirIndicatorX2D uCurr uNext i j ≤ 0) :
    timeLimiter2D uCurr uNext i j = 0 := by
  rw [timeLimiter2D_apply, minmod5_eq_zero_iff]
  exact ⟨fun h ↦ not_lt_of_ge hx h.1, fun h ↦ not_lt_of_ge zero_le_one h.2.2.2.2⟩

/-- Vertical nonpositivity `dirIndicatorY2D uCurr uNext i j ≤ 0` clips `timeLimiter2D` to `0`. -/
theorem timeLimiter2D_eq_zero_of_y_nonpos {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {uCurr uNext : Fin Nx → Fin Ny → ℝ} {i : Fin Nx} {j : Fin Ny}
    (hy : dirIndicatorY2D uCurr uNext i j ≤ 0) :
    timeLimiter2D uCurr uNext i j = 0 := by
  rw [timeLimiter2D_apply, minmod5_eq_zero_iff]
  exact ⟨fun h ↦ not_lt_of_ge hy h.2.1, fun h ↦ not_lt_of_ge zero_le_one h.2.2.2.2⟩

/-- Main-diagonal nonpositivity `dirIndicatorDiagMain2D uCurr uNext i j ≤ 0` clips `timeLimiter2D`
to `0`. -/
theorem timeLimiter2D_eq_zero_of_diagMain_nonpos {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {uCurr uNext : Fin Nx → Fin Ny → ℝ} {i : Fin Nx} {j : Fin Ny}
    (hdm : dirIndicatorDiagMain2D uCurr uNext i j ≤ 0) :
    timeLimiter2D uCurr uNext i j = 0 := by
  rw [timeLimiter2D_apply, minmod5_eq_zero_iff]
  exact ⟨fun h ↦ not_lt_of_ge hdm h.2.2.1, fun h ↦ not_lt_of_ge zero_le_one h.2.2.2.2⟩

/-- Anti-diagonal nonpositivity `dirIndicatorDiagAnti2D uCurr uNext i j ≤ 0` clips `timeLimiter2D`
to `0`. -/
theorem timeLimiter2D_eq_zero_of_diagAnti_nonpos {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {uCurr uNext : Fin Nx → Fin Ny → ℝ} {i : Fin Nx} {j : Fin Ny}
    (hda : dirIndicatorDiagAnti2D uCurr uNext i j ≤ 0) :
    timeLimiter2D uCurr uNext i j = 0 := by
  rw [timeLimiter2D_apply, minmod5_eq_zero_iff]
  exact ⟨fun h ↦ not_lt_of_ge hda h.2.2.2.1, fun h ↦ not_lt_of_ge zero_le_one h.2.2.2.2⟩
private lemma periodicNext_fin3 (i : Fin 3) :
    periodicNext i = match i with | 0 => 1 | 1 => 2 | 2 => 0 := by
  fin_cases i <;> (ext; rw [periodicNext_val]; decide)
private lemma periodicPrev_fin3 (i : Fin 3) :
    periodicPrev i = match i with | 0 => 2 | 1 => 0 | 2 => 1 := by
  fin_cases i <;> (ext; rw [periodicPrev_val]; decide)

/-- Diagonal discontinuity-detection witness on `Fin 3 × Fin 3`: at `(1, 1)`, horizontal and
vertical indicators both equal `1` (so an axis-aligned 2D limiter `minmod3 r1 r2 1` stays `1`),
whereas the main-diagonal difference reverses sign (`r3 = -1`) and forces `timeLimiter2D = 0`. -/
theorem timeLimiter2D_diag_detection_witness :
    let uCurr : Fin 3 → Fin 3 → ℝ := ![![0, 0, 1], ![0, 0, 1], ![0, 1, 1]]
    let uNext : Fin 3 → Fin 3 → ℝ := ![![1, 0, 1], ![0, 0, 1], ![0, 1, 0]]
    dirIndicatorX2D uCurr uNext 1 1 = 1 ∧
      dirIndicatorY2D uCurr uNext 1 1 = 1 ∧
      minmod3 (dirIndicatorX2D uCurr uNext 1 1) (dirIndicatorY2D uCurr uNext 1 1) 1 = 1 ∧
      dirIndicatorDiagMain2D uCurr uNext 1 1 = -1 ∧
      timeLimiter2D uCurr uNext 1 1 = 0 := by
  intro uCurr uNext
  have hx : dirIndicatorX2D uCurr uNext 1 1 = 1 := by
    rw [dirIndicatorX2D_apply, periodicNext_fin3, periodicPrev_fin3]; norm_num [uCurr, uNext]
  have hy : dirIndicatorY2D uCurr uNext 1 1 = 1 := by
    rw [dirIndicatorY2D_apply, periodicNext_fin3, periodicPrev_fin3]; norm_num [uCurr, uNext]
  have haxis : minmod3 (dirIndicatorX2D uCurr uNext 1 1)
      (dirIndicatorY2D uCurr uNext 1 1) 1 = 1 := by rw [hx, hy, minmod3_self]
  have hdm : dirIndicatorDiagMain2D uCurr uNext 1 1 = -1 := by
    rw [dirIndicatorDiagMain2D_apply, periodicNext_fin3, periodicPrev_fin3]; norm_num [uCurr, uNext]
  exact ⟨hx, hy, haxis, hdm, timeLimiter2D_eq_zero_of_diagMain_nonpos (by rw [hdm]; norm_num)⟩

end FourDirectionalTimeLimiter

/-! ## 3. 2D Finite-Difference L-DIRK3 Scheme, Conservation, and Consistency -/

section LDirk3TwoDScheme

/-- Stage-2 and stage-3 interface weight row sums equal `dirk3Tableau.nodes 1` and `1`
uniformly for every `θ : ℝ` (time-step consistency). -/
theorem ldirk3A_stage2_row_sum (θ : ℝ) :
    ldirk3A21 θ + ldirk3A22 θ = dirk3Tableau.nodes 1 := by
  rw [ldirk3A21_def, ldirk3A22_def, dirk3Tau2_def, dirk3Tableau_nodes_one]; ring

theorem ldirk3A_stage3_row_sum (θ : ℝ) :
    ldirk3A31 θ + ldirk3A32 θ + ldirk3A33 θ = 1 := by
  rw [ldirk3A31_def, ldirk3A32_def, ldirk3A33_def, dirk3Beta1_def, dirk3Beta2_def]; ring

/-- Exact 3-stage 2D periodic finite-difference L-DIRK3 step with mesh ratios `τx = Δt / Δx`,
`τy = Δt / Δy`, numerical interface fluxes `fHat`, `gHat`, stage states `u1`, `u2`, final state
`uNext`, and local interface limiters `θ1X`, `θ1Y`, `θ2X`, `θ2Y`. -/
def IsLDirk3TwoDStep {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (τx τy : ℝ)
    (fHat gHat : (Fin Nx → Fin Ny → ℝ) → Fin Nx → Fin Ny → ℝ)
    (u u1 u2 uNext θ1X θ1Y θ2X θ2Y : Fin Nx → Fin Ny → ℝ) : Prop :=
  (∀ i : Fin Nx, ∀ j : Fin Ny, u1 i j = u i j -
    τx * dirk3Nu * (fHat u1 i j - fHat u1 (periodicPrev i) j) -
    τy * dirk3Nu * (gHat u1 i j - gHat u1 i (periodicPrev j))) ∧
  (∀ i : Fin Nx, ∀ j : Fin Ny, u2 i j = u i j -
    τx * (ldirk3A21 (θ1X i j) * fHat u1 i j -
      ldirk3A21 (θ1X (periodicPrev i) j) * fHat u1 (periodicPrev i) j) -
    τy * (ldirk3A21 (θ1Y i j) * gHat u1 i j -
      ldirk3A21 (θ1Y i (periodicPrev j)) * gHat u1 i (periodicPrev j)) -
    τx * (ldirk3A22 (θ1X i j) * fHat u2 i j -
      ldirk3A22 (θ1X (periodicPrev i) j) * fHat u2 (periodicPrev i) j) -
    τy * (ldirk3A22 (θ1Y i j) * gHat u2 i j -
      ldirk3A22 (θ1Y i (periodicPrev j)) * gHat u2 i (periodicPrev j))) ∧
  (∀ i : Fin Nx, ∀ j : Fin Ny, uNext i j = u i j -
    τx * (ldirk3A31 (θ2X i j) * fHat u1 i j -
      ldirk3A31 (θ2X (periodicPrev i) j) * fHat u1 (periodicPrev i) j) -
    τy * (ldirk3A31 (θ2Y i j) * gHat u1 i j -
      ldirk3A31 (θ2Y i (periodicPrev j)) * gHat u1 i (periodicPrev j)) -
    τx * (ldirk3A32 (θ2X i j) * fHat u2 i j -
      ldirk3A32 (θ2X (periodicPrev i) j) * fHat u2 (periodicPrev i) j) -
    τy * (ldirk3A32 (θ2Y i j) * gHat u2 i j -
      ldirk3A32 (θ2Y i (periodicPrev j)) * gHat u2 i (periodicPrev j)) -
    τx * (ldirk3A33 (θ2X i j) * fHat uNext i j -
      ldirk3A33 (θ2X (periodicPrev i) j) * fHat uNext (periodicPrev i) j) -
    τy * (ldirk3A33 (θ2Y i j) * gHat uNext i j -
      ldirk3A33 (θ2Y i (periodicPrev j)) * gHat uNext i (periodicPrev j)))
lemma isLDirk3TwoDStep_def {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (τx τy : ℝ)
    (fHat gHat : (Fin Nx → Fin Ny → ℝ) → Fin Nx → Fin Ny → ℝ)
    (u u1 u2 uNext θ1X θ1Y θ2X θ2Y : Fin Nx → Fin Ny → ℝ) :
    IsLDirk3TwoDStep τx τy fHat gHat u u1 u2 uNext θ1X θ1Y θ2X θ2Y = (
      (∀ i j, u1 i j = u i j - τx * dirk3Nu * (fHat u1 i j - fHat u1 (periodicPrev i) j) -
        τy * dirk3Nu * (gHat u1 i j - gHat u1 i (periodicPrev j))) ∧
      (∀ i j, u2 i j = u i j -
        τx * (ldirk3A21 (θ1X i j) * fHat u1 i j -
          ldirk3A21 (θ1X (periodicPrev i) j) * fHat u1 (periodicPrev i) j) -
        τy * (ldirk3A21 (θ1Y i j) * gHat u1 i j -
          ldirk3A21 (θ1Y i (periodicPrev j)) * gHat u1 i (periodicPrev j)) -
        τx * (ldirk3A22 (θ1X i j) * fHat u2 i j -
          ldirk3A22 (θ1X (periodicPrev i) j) * fHat u2 (periodicPrev i) j) -
        τy * (ldirk3A22 (θ1Y i j) * gHat u2 i j -
          ldirk3A22 (θ1Y i (periodicPrev j)) * gHat u2 i (periodicPrev j))) ∧
      (∀ i j, uNext i j = u i j -
        τx * (ldirk3A31 (θ2X i j) * fHat u1 i j -
          ldirk3A31 (θ2X (periodicPrev i) j) * fHat u1 (periodicPrev i) j) -
        τy * (ldirk3A31 (θ2Y i j) * gHat u1 i j -
          ldirk3A31 (θ2Y i (periodicPrev j)) * gHat u1 i (periodicPrev j)) -
        τx * (ldirk3A32 (θ2X i j) * fHat u2 i j -
          ldirk3A32 (θ2X (periodicPrev i) j) * fHat u2 (periodicPrev i) j) -
        τy * (ldirk3A32 (θ2Y i j) * gHat u2 i j -
          ldirk3A32 (θ2Y i (periodicPrev j)) * gHat u2 i (periodicPrev j)) -
        τx * (ldirk3A33 (θ2X i j) * fHat uNext i j -
          ldirk3A33 (θ2X (periodicPrev i) j) * fHat uNext (periodicPrev i) j) -
        τy * (ldirk3A33 (θ2Y i j) * gHat uNext i j -
          ldirk3A33 (θ2Y i (periodicPrev j)) * gHat uNext i (periodicPrev j)))) := by rfl
@[grind =] lemma isLDirk3TwoDStep_iff {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {τx τy : ℝ}
    {fHat gHat : (Fin Nx → Fin Ny → ℝ) → Fin Nx → Fin Ny → ℝ}
    {u u1 u2 uNext θ1X θ1Y θ2X θ2Y : Fin Nx → Fin Ny → ℝ} :
    IsLDirk3TwoDStep τx τy fHat gHat u u1 u2 uNext θ1X θ1Y θ2X θ2Y ↔
      (∀ i j, u1 i j = u i j - τx * dirk3Nu * (fHat u1 i j - fHat u1 (periodicPrev i) j) -
        τy * dirk3Nu * (gHat u1 i j - gHat u1 i (periodicPrev j))) ∧
      (∀ i j, u2 i j = u i j -
        τx * (ldirk3A21 (θ1X i j) * fHat u1 i j -
          ldirk3A21 (θ1X (periodicPrev i) j) * fHat u1 (periodicPrev i) j) -
        τy * (ldirk3A21 (θ1Y i j) * gHat u1 i j -
          ldirk3A21 (θ1Y i (periodicPrev j)) * gHat u1 i (periodicPrev j)) -
        τx * (ldirk3A22 (θ1X i j) * fHat u2 i j -
          ldirk3A22 (θ1X (periodicPrev i) j) * fHat u2 (periodicPrev i) j) -
        τy * (ldirk3A22 (θ1Y i j) * gHat u2 i j -
          ldirk3A22 (θ1Y i (periodicPrev j)) * gHat u2 i (periodicPrev j))) ∧
      (∀ i j, uNext i j = u i j -
        τx * (ldirk3A31 (θ2X i j) * fHat u1 i j -
          ldirk3A31 (θ2X (periodicPrev i) j) * fHat u1 (periodicPrev i) j) -
        τy * (ldirk3A31 (θ2Y i j) * gHat u1 i j -
          ldirk3A31 (θ2Y i (periodicPrev j)) * gHat u1 i (periodicPrev j)) -
        τx * (ldirk3A32 (θ2X i j) * fHat u2 i j -
          ldirk3A32 (θ2X (periodicPrev i) j) * fHat u2 (periodicPrev i) j) -
        τy * (ldirk3A32 (θ2Y i j) * gHat u2 i j -
          ldirk3A32 (θ2Y i (periodicPrev j)) * gHat u2 i (periodicPrev j)) -
        τx * (ldirk3A33 (θ2X i j) * fHat uNext i j -
          ldirk3A33 (θ2X (periodicPrev i) j) * fHat uNext (periodicPrev i) j) -
        τy * (ldirk3A33 (θ2Y i j) * gHat uNext i j -
          ldirk3A33 (θ2Y i (periodicPrev j)) * gHat uNext i (periodicPrev j))) := by rfl

private lemma sum_periodic_flux_diffX {Nx Ny : ℕ} [NeZero Nx] (F : Fin Nx → Fin Ny → ℝ) :
    ∑ i : Fin Nx, ∑ j : Fin Ny, (F i j - F (periodicPrev i) j) = 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [Finset.sum_sub_distrib, sum_periodicPrev (fun i ↦ F i j), sub_self]

private lemma sum_periodic_flux_diffY {Nx Ny : ℕ} [NeZero Ny] (G : Fin Nx → Fin Ny → ℝ) :
    ∑ i : Fin Nx, ∑ j : Fin Ny, (G i j - G i (periodicPrev j)) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    rw [Finset.sum_sub_distrib, sum_periodicPrev (fun j ↦ G i j), sub_self]

/-- Unconditional stage-1 2D discrete mass conservation for `IsLDirk3TwoDStep`. -/
theorem isLDirk3TwoDStep_stage1_mass_conservation {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {τx τy : ℝ} {fHat gHat : (Fin Nx → Fin Ny → ℝ) → Fin Nx → Fin Ny → ℝ}
    {u u1 u2 uNext θ1X θ1Y θ2X θ2Y : Fin Nx → Fin Ny → ℝ}
    (hstep : IsLDirk3TwoDStep τx τy fHat gHat u u1 u2 uNext θ1X θ1Y θ2X θ2Y) :
    ∑ i : Fin Nx, ∑ j : Fin Ny, u1 i j = ∑ i : Fin Nx, ∑ j : Fin Ny, u i j := by
  have hsum : ∑ i : Fin Nx, ∑ j : Fin Ny, u1 i j =
      (∑ i : Fin Nx, ∑ j : Fin Ny, u i j) -
        (τx * dirk3Nu) * ∑ i : Fin Nx, ∑ j : Fin Ny,
          (fHat u1 i j - fHat u1 (periodicPrev i) j) -
        (τy * dirk3Nu) * ∑ i : Fin Nx, ∑ j : Fin Ny,
          (gHat u1 i j - gHat u1 i (periodicPrev j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hstep.1 i j
  rw [hsum, sum_periodic_flux_diffX, sum_periodic_flux_diffY]; ring

/-- Unconditional stage-2 2D discrete mass conservation for `IsLDirk3TwoDStep`. -/
theorem isLDirk3TwoDStep_stage2_mass_conservation {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {τx τy : ℝ} {fHat gHat : (Fin Nx → Fin Ny → ℝ) → Fin Nx → Fin Ny → ℝ}
    {u u1 u2 uNext θ1X θ1Y θ2X θ2Y : Fin Nx → Fin Ny → ℝ}
    (hstep : IsLDirk3TwoDStep τx τy fHat gHat u u1 u2 uNext θ1X θ1Y θ2X θ2Y) :
    ∑ i : Fin Nx, ∑ j : Fin Ny, u2 i j = ∑ i : Fin Nx, ∑ j : Fin Ny, u i j := by
  have hsum : ∑ i : Fin Nx, ∑ j : Fin Ny, u2 i j =
      (∑ i : Fin Nx, ∑ j : Fin Ny, u i j) -
        τx * ∑ i : Fin Nx, ∑ j : Fin Ny,
          (ldirk3A21 (θ1X i j) * fHat u1 i j -
            ldirk3A21 (θ1X (periodicPrev i) j) * fHat u1 (periodicPrev i) j) -
        τy * ∑ i : Fin Nx, ∑ j : Fin Ny,
          (ldirk3A21 (θ1Y i j) * gHat u1 i j -
            ldirk3A21 (θ1Y i (periodicPrev j)) * gHat u1 i (periodicPrev j)) -
        τx * ∑ i : Fin Nx, ∑ j : Fin Ny,
          (ldirk3A22 (θ1X i j) * fHat u2 i j -
            ldirk3A22 (θ1X (periodicPrev i) j) * fHat u2 (periodicPrev i) j) -
        τy * ∑ i : Fin Nx, ∑ j : Fin Ny,
          (ldirk3A22 (θ1Y i j) * gHat u2 i j -
            ldirk3A22 (θ1Y i (periodicPrev j)) * gHat u2 i (periodicPrev j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hstep.2.1 i j
  rw [hsum, sum_periodic_flux_diffX (fun i j ↦ ldirk3A21 (θ1X i j) * fHat u1 i j),
    sum_periodic_flux_diffY (fun i j ↦ ldirk3A21 (θ1Y i j) * gHat u1 i j),
    sum_periodic_flux_diffX (fun i j ↦ ldirk3A22 (θ1X i j) * fHat u2 i j),
    sum_periodic_flux_diffY (fun i j ↦ ldirk3A22 (θ1Y i j) * gHat u2 i j)]
  ring

/-- **Unconditional 2D Discrete Mass Conservation**: for all `τx, τy`, arbitrary local interface
limiters `θ1X, θ1Y, θ2X, θ2Y`, and arbitrary fluxes `fHat, gHat`, every solution of
`IsLDirk3TwoDStep` preserves total 2D discrete mass `∑ i, ∑ j, uNext i j = ∑ i, ∑ j, u i j`. -/
theorem isLDirk3TwoDStep_mass_conservation {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {τx τy : ℝ} {fHat gHat : (Fin Nx → Fin Ny → ℝ) → Fin Nx → Fin Ny → ℝ}
    {u u1 u2 uNext θ1X θ1Y θ2X θ2Y : Fin Nx → Fin Ny → ℝ}
    (hstep : IsLDirk3TwoDStep τx τy fHat gHat u u1 u2 uNext θ1X θ1Y θ2X θ2Y) :
    ∑ i : Fin Nx, ∑ j : Fin Ny, uNext i j = ∑ i : Fin Nx, ∑ j : Fin Ny, u i j := by
  have hsum : ∑ i : Fin Nx, ∑ j : Fin Ny, uNext i j =
      (∑ i : Fin Nx, ∑ j : Fin Ny, u i j) -
        τx * ∑ i : Fin Nx, ∑ j : Fin Ny,
          (ldirk3A31 (θ2X i j) * fHat u1 i j -
            ldirk3A31 (θ2X (periodicPrev i) j) * fHat u1 (periodicPrev i) j) -
        τy * ∑ i : Fin Nx, ∑ j : Fin Ny,
          (ldirk3A31 (θ2Y i j) * gHat u1 i j -
            ldirk3A31 (θ2Y i (periodicPrev j)) * gHat u1 i (periodicPrev j)) -
        τx * ∑ i : Fin Nx, ∑ j : Fin Ny,
          (ldirk3A32 (θ2X i j) * fHat u2 i j -
            ldirk3A32 (θ2X (periodicPrev i) j) * fHat u2 (periodicPrev i) j) -
        τy * ∑ i : Fin Nx, ∑ j : Fin Ny,
          (ldirk3A32 (θ2Y i j) * gHat u2 i j -
            ldirk3A32 (θ2Y i (periodicPrev j)) * gHat u2 i (periodicPrev j)) -
        τx * ∑ i : Fin Nx, ∑ j : Fin Ny,
          (ldirk3A33 (θ2X i j) * fHat uNext i j -
            ldirk3A33 (θ2X (periodicPrev i) j) * fHat uNext (periodicPrev i) j) -
        τy * ∑ i : Fin Nx, ∑ j : Fin Ny,
          (ldirk3A33 (θ2Y i j) * gHat uNext i j -
            ldirk3A33 (θ2Y i (periodicPrev j)) * gHat uNext i (periodicPrev j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hstep.2.2 i j
  rw [hsum, sum_periodic_flux_diffX (fun i j ↦ ldirk3A31 (θ2X i j) * fHat u1 i j),
    sum_periodic_flux_diffY (fun i j ↦ ldirk3A31 (θ2Y i j) * gHat u1 i j),
    sum_periodic_flux_diffX (fun i j ↦ ldirk3A32 (θ2X i j) * fHat u2 i j),
    sum_periodic_flux_diffY (fun i j ↦ ldirk3A32 (θ2Y i j) * gHat u2 i j),
    sum_periodic_flux_diffX (fun i j ↦ ldirk3A33 (θ2X i j) * fHat uNext i j),
    sum_periodic_flux_diffY (fun i j ↦ ldirk3A33 (θ2Y i j) * gHat uNext i j)]
  ring

/-- Constant-state preservation for `IsLDirk3TwoDStep` with arbitrary spatially varying interface
limiters `θ1X`, `θ1Y`, `θ2X`, `θ2Y`. -/
theorem isLDirk3TwoDStep_const_state {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (τx τy c : ℝ) {fHat gHat : (Fin Nx → Fin Ny → ℝ) → Fin Nx → Fin Ny → ℝ}
    (hf : ∀ i : Fin Nx, ∀ j : Fin Ny, fHat (fun _ _ ↦ c) i j = fHat (fun _ _ ↦ c) 0 0)
    (hg : ∀ i : Fin Nx, ∀ j : Fin Ny, gHat (fun _ _ ↦ c) i j = gHat (fun _ _ ↦ c) 0 0)
    (θ1X θ1Y θ2X θ2Y : Fin Nx → Fin Ny → ℝ) :
    IsLDirk3TwoDStep τx τy fHat gHat
      (fun _ _ ↦ c) (fun _ _ ↦ c) (fun _ _ ↦ c) (fun _ _ ↦ c)
      θ1X θ1Y θ2X θ2Y := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    simp only [hf i j, hf (periodicPrev i) j, hg i j, hg i (periodicPrev j)]
  · ring
  · simp [ldirk3A21_def, ldirk3A22_def, dirk3Tau2_def]; ring
  · simp [ldirk3A31_def, ldirk3A32_def, ldirk3A33_def, dirk3Beta1_def, dirk3Beta2_def]; ring

/-- Exact equivalence at uniform `θ = 0`: `IsLDirk3TwoDStep` with zero limiters equals three
successive 2D backward-Euler steps with weights `(dirk3Nu, (1 - dirk3Nu)/2, (1 - dirk3Nu)/2)`. -/
theorem isLDirk3TwoDStep_zero_iff_three_backwardEuler {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (τx τy : ℝ) (fHat gHat : (Fin Nx → Fin Ny → ℝ) → Fin Nx → Fin Ny → ℝ)
    (u u1 u2 uNext : Fin Nx → Fin Ny → ℝ) :
    IsLDirk3TwoDStep τx τy fHat gHat u u1 u2 uNext 0 0 0 0 ↔
      (∀ i : Fin Nx, ∀ j : Fin Ny,
        u1 i j + (τx * dirk3Nu) * (fHat u1 i j - fHat u1 (periodicPrev i) j) +
          (τy * dirk3Nu) * (gHat u1 i j - gHat u1 i (periodicPrev j)) = u i j) ∧
      (∀ i : Fin Nx, ∀ j : Fin Ny,
        u2 i j + (τx * ((1 - dirk3Nu) / 2)) * (fHat u2 i j - fHat u2 (periodicPrev i) j) +
          (τy * ((1 - dirk3Nu) / 2)) * (gHat u2 i j - gHat u2 i (periodicPrev j)) = u1 i j) ∧
      (∀ i : Fin Nx, ∀ j : Fin Ny,
        uNext i j +
          (τx * ((1 - dirk3Nu) / 2)) * (fHat uNext i j - fHat uNext (periodicPrev i) j) +
          (τy * ((1 - dirk3Nu) / 2)) * (gHat uNext i j - gHat uNext i (periodicPrev j)) =
            u2 i j) := by
  rw [isLDirk3TwoDStep_iff]
  simp only [Pi.zero_apply, ldirk3A21_zero, ldirk3A22_zero, ldirk3A31_zero,
    ldirk3A32_zero, ldirk3A33_zero, ← mul_sub]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun i j ↦ by linarith [h1 i j],
      fun i j ↦ by linarith [h1 i j, h2 i j], fun i j ↦ by linarith [h1 i j, h2 i j, h3 i j]⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun i j ↦ by linarith [h1 i j],
      fun i j ↦ by linarith [h1 i j, h2 i j], fun i j ↦ by linarith [h1 i j, h2 i j, h3 i j]⟩⟩

/-- Exact reduction at uniform `θ = 1`: `IsLDirk3TwoDStep` with unit limiters equals the
standard 3-stage Alexander `dirk3Tableau` scheme. -/
theorem isLDirk3TwoDStep_one_iff_dirk3 {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    (τx τy : ℝ) (fHat gHat : (Fin Nx → Fin Ny → ℝ) → Fin Nx → Fin Ny → ℝ)
    (u u1 u2 uNext : Fin Nx → Fin Ny → ℝ) :
    IsLDirk3TwoDStep τx τy fHat gHat u u1 u2 uNext
      (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1) ↔
      (∀ i : Fin Nx, ∀ j : Fin Ny, u1 i j = u i j -
        τx * dirk3Tableau.matrix 0 0 * (fHat u1 i j - fHat u1 (periodicPrev i) j) -
        τy * dirk3Tableau.matrix 0 0 * (gHat u1 i j - gHat u1 i (periodicPrev j))) ∧
      (∀ i : Fin Nx, ∀ j : Fin Ny, u2 i j = u i j -
        τx * dirk3Tableau.matrix 1 0 * (fHat u1 i j - fHat u1 (periodicPrev i) j) -
        τy * dirk3Tableau.matrix 1 0 * (gHat u1 i j - gHat u1 i (periodicPrev j)) -
        τx * dirk3Tableau.matrix 1 1 * (fHat u2 i j - fHat u2 (periodicPrev i) j) -
        τy * dirk3Tableau.matrix 1 1 * (gHat u2 i j - gHat u2 i (periodicPrev j))) ∧
      (∀ i : Fin Nx, ∀ j : Fin Ny, uNext i j = u i j -
        τx * dirk3Tableau.matrix 2 0 * (fHat u1 i j - fHat u1 (periodicPrev i) j) -
        τy * dirk3Tableau.matrix 2 0 * (gHat u1 i j - gHat u1 i (periodicPrev j)) -
        τx * dirk3Tableau.matrix 2 1 * (fHat u2 i j - fHat u2 (periodicPrev i) j) -
        τy * dirk3Tableau.matrix 2 1 * (gHat u2 i j - gHat u2 i (periodicPrev j)) -
        τx * dirk3Tableau.matrix 2 2 * (fHat uNext i j - fHat uNext (periodicPrev i) j) -
        τy * dirk3Tableau.matrix 2 2 * (gHat uNext i j - gHat uNext i (periodicPrev j))) := by
  rw [isLDirk3TwoDStep_iff]
  simp only [ldirk3A21_one, ldirk3A22_one, ldirk3A31_one, ldirk3A32_one, ldirk3A33_one,
    dirk3Tableau_matrix_zero_zero, ← mul_sub, mul_assoc]

end LDirk3TwoDScheme

end Papers.arxiv_2210_14075
