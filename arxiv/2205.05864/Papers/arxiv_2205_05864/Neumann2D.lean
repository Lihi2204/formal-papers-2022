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
public import Papers.arxiv_2205_05864.Nonlinear2D

/-!
# Section 5: Nonlinear 2D Neumann IBVP, Fourth-Order Boundary Formulas, and 3-Step Solvability

This module formalizes Section 5 and Figure `\ref{sketch}` of `arXiv:2205.05864v1` under standard
Lean axioms:

* Continuous 2D nonlinear convection-diffusion IBVP under Neumann boundary conditions
  `\eqref{eqn6.1}` (`SatisfiesNonlinearNeumannBC2D`, `SatisfiesNonlinearNeumannIBVP2D`).
* Five-point fourth-order one-sided boundary difference operators `\eqref{eqna}`
  (`leftNeumannOp5`, `rightNeumannOp5`, `bottomNeumannOp5`, `topNeumannOp5`) and quantitative
  $O(h_x^4)$ / $O(h_y^4)$ truncation bounds (`leftNeumannOp5_deriv_order4_bound`,
  `neumann_left_order4_bound`, and their right/bottom/top counterparts).
* Discrete Neumann boundary condition predicate `\eqref{eqn_boundary}`
  (`SatisfiesDiscreteNeumannBC2D`), the Figure `\ref{sketch}` partition of `barOmega2D` into
  `solidPoints2D`, `hollowPoints2D`, and `starPoints2D`, stencil threshold characterizations for
  `5 ≤ m₁, 5 ≤ m₂`, and algebraic $2 \times 2$ invertibility at `m₁ = 4`.
* Explicit 3-step update `neumannStep2D`, time-marched solver `neumannTrajectory2D`, and existence
  and uniqueness of discrete Neumann scheme solutions (`existsUnique_nonlinearNeumannSchemeSol`).

## Source correspondence

* `Optimal_convergence_rate_high_dimension.tex`, Section 5 (lines 499--578) and Figure
  `\ref{sketch}` (`sketch.eps`), `arXiv:2205.05864v1`.

## Source notation notes

* In `\eqref{eqn6.4aa}` and `\eqref{eqn6.5aa}` (source lines 565, 567), the compiled source writes
  capital `U_{i1}^k` and `U_{i,m_2-2}^k` in place of `u_{i1}^k` and `u_{i,m_2-2}^k`; we
  formalize the consistent discrete scheme on `w` (`bottomNeumannOp5`, `topNeumannOp5`).
-/

public section

namespace Papers.arxiv_2205_05864

open Set

/-! ### Section 5.1: Nonlinear Neumann IBVP `\eqref{eqn6.1}` -/

/-- Neumann boundary conditions `\eqref{eqn6.1c}`--`\eqref{eqn6.1d}` for the 2D nonlinear
convection-diffusion problem on $\Omega = (L_1, R_1) \times (L_2, R_2)$ over $(0, T]$. -/
def SatisfiesNonlinearNeumannBC2D (L₁ R₁ L₂ R₂ T : ℝ) (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ)
    (u : (ℝ × ℝ) → ℝ → ℝ) : Prop :=
  (∀ y ∈ Icc L₂ R₂, ∀ t ∈ Ioc 0 T,
    wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u (L₁, y) t = α₁ y t ∧
      wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u (R₁, y) t = α₂ y t) ∧
  (∀ x ∈ Ioo L₁ R₁, ∀ t ∈ Ioc 0 T,
    wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u (x, L₂) t = β₁ x t ∧
      wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u (x, R₂) t = β₂ x t)

theorem satisfiesNonlinearNeumannBC2D_def (L₁ R₁ L₂ R₂ T : ℝ) (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ)
    (u : (ℝ × ℝ) → ℝ → ℝ) :
    SatisfiesNonlinearNeumannBC2D L₁ R₁ L₂ R₂ T α₁ α₂ β₁ β₂ u =
      ((∀ y ∈ Icc L₂ R₂, ∀ t ∈ Ioc 0 T,
        wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u (L₁, y) t = α₁ y t ∧
          wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u (R₁, y) t = α₂ y t) ∧
      (∀ x ∈ Ioo L₁ R₁, ∀ t ∈ Ioc 0 T,
        wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u (x, L₂) t = β₁ x t ∧
          wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u (x, R₂) t = β₂ x t)) := by rfl

/-- Full 2D nonlinear convection-diffusion IBVP under Neumann boundary conditions
`\eqref{eqn6.1}`. -/
def SatisfiesNonlinearNeumannIBVP2D (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) (u : (ℝ × ℝ) → ℝ → ℝ) : Prop :=
  SatisfiesNonlinearPDE2D L₁ R₁ L₂ R₂ T a b f g r u ∧
    (∀ xy ∈ Icc L₁ R₁ ×ˢ Icc L₂ R₂, u xy 0 = φ xy) ∧
    SatisfiesNonlinearNeumannBC2D L₁ R₁ L₂ R₂ T α₁ α₂ β₁ β₂ u

theorem satisfiesNonlinearNeumannIBVP2D_def (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) (u : (ℝ × ℝ) → ℝ → ℝ) :
    SatisfiesNonlinearNeumannIBVP2D L₁ R₁ L₂ R₂ T a b f g r φ α₁ α₂ β₁ β₂ u =
      (SatisfiesNonlinearPDE2D L₁ R₁ L₂ R₂ T a b f g r u ∧
        (∀ xy ∈ Icc L₁ R₁ ×ˢ Icc L₂ R₂, u xy 0 = φ xy) ∧
        SatisfiesNonlinearNeumannBC2D L₁ R₁ L₂ R₂ T α₁ α₂ β₁ β₂ u) := by rfl

/-! ### Section 5.2: Five-Point One-Sided Boundary Difference Operators `\eqref{eqna}` -/

/-- Fourth-order five-point forward difference operator approximating $u_x(L_1, y_j, t)$
(`\eqref{eqn6.2a}`). -/
noncomputable def leftNeumannOp5 (hx : ℝ) (w : ℤ × ℤ → ℝ) (j : ℤ) : ℝ :=
  ((-25 / 12 : ℝ) * w (0, j) + 4 * w (1, j) - 3 * w (2, j) +
    (4 / 3 : ℝ) * w (3, j) - (1 / 4 : ℝ) * w (4, j)) / hx

theorem leftNeumannOp5_def (hx : ℝ) (w : ℤ × ℤ → ℝ) :
    leftNeumannOp5 hx w = fun j ↦
      ((-25 / 12 : ℝ) * w (0, j) + 4 * w (1, j) - 3 * w (2, j) +
        (4 / 3 : ℝ) * w (3, j) - (1 / 4 : ℝ) * w (4, j)) / hx := by rfl

@[simp]
theorem leftNeumannOp5_apply (hx : ℝ) (w : ℤ × ℤ → ℝ) (j : ℤ) :
    leftNeumannOp5 hx w j =
      ((-25 / 12 : ℝ) * w (0, j) + 4 * w (1, j) - 3 * w (2, j) +
        (4 / 3 : ℝ) * w (3, j) - (1 / 4 : ℝ) * w (4, j)) / hx := by rfl

/-- Fourth-order five-point backward difference operator approximating $u_x(R_1, y_j, t)$
(`\eqref{eqn6.3a}`). -/
noncomputable def rightNeumannOp5 (hx : ℝ) (m₁ : ℕ) (w : ℤ × ℤ → ℝ) (j : ℤ) : ℝ :=
  ((1 / 4 : ℝ) * w ((m₁ : ℤ) - 4, j) - (4 / 3 : ℝ) * w ((m₁ : ℤ) - 3, j) +
    3 * w ((m₁ : ℤ) - 2, j) - 4 * w ((m₁ : ℤ) - 1, j) +
    (25 / 12 : ℝ) * w ((m₁ : ℤ), j)) / hx

theorem rightNeumannOp5_def (hx : ℝ) (m₁ : ℕ) (w : ℤ × ℤ → ℝ) :
    rightNeumannOp5 hx m₁ w = fun j ↦
      ((1 / 4 : ℝ) * w ((m₁ : ℤ) - 4, j) - (4 / 3 : ℝ) * w ((m₁ : ℤ) - 3, j) +
        3 * w ((m₁ : ℤ) - 2, j) - 4 * w ((m₁ : ℤ) - 1, j) +
        (25 / 12 : ℝ) * w ((m₁ : ℤ), j)) / hx := by rfl

@[simp]
theorem rightNeumannOp5_apply (hx : ℝ) (m₁ : ℕ) (w : ℤ × ℤ → ℝ) (j : ℤ) :
    rightNeumannOp5 hx m₁ w j =
      ((1 / 4 : ℝ) * w ((m₁ : ℤ) - 4, j) - (4 / 3 : ℝ) * w ((m₁ : ℤ) - 3, j) +
        3 * w ((m₁ : ℤ) - 2, j) - 4 * w ((m₁ : ℤ) - 1, j) +
        (25 / 12 : ℝ) * w ((m₁ : ℤ), j)) / hx := by rfl

/-- Fourth-order five-point forward difference operator approximating $u_y(x_i, L_2, t)$
(`\eqref{eqn6.4a}`). -/
noncomputable def bottomNeumannOp5 (hy : ℝ) (w : ℤ × ℤ → ℝ) (i : ℤ) : ℝ :=
  ((-25 / 12 : ℝ) * w (i, 0) + 4 * w (i, 1) - 3 * w (i, 2) +
    (4 / 3 : ℝ) * w (i, 3) - (1 / 4 : ℝ) * w (i, 4)) / hy

theorem bottomNeumannOp5_def (hy : ℝ) (w : ℤ × ℤ → ℝ) :
    bottomNeumannOp5 hy w = fun i ↦
      ((-25 / 12 : ℝ) * w (i, 0) + 4 * w (i, 1) - 3 * w (i, 2) +
        (4 / 3 : ℝ) * w (i, 3) - (1 / 4 : ℝ) * w (i, 4)) / hy := by rfl

@[simp]
theorem bottomNeumannOp5_apply (hy : ℝ) (w : ℤ × ℤ → ℝ) (i : ℤ) :
    bottomNeumannOp5 hy w i =
      ((-25 / 12 : ℝ) * w (i, 0) + 4 * w (i, 1) - 3 * w (i, 2) +
        (4 / 3 : ℝ) * w (i, 3) - (1 / 4 : ℝ) * w (i, 4)) / hy := by rfl

/-- Fourth-order five-point backward difference operator approximating $u_y(x_i, R_2, t)$
(`\eqref{eqn6.5a}`). -/
noncomputable def topNeumannOp5 (hy : ℝ) (m₂ : ℕ) (w : ℤ × ℤ → ℝ) (i : ℤ) : ℝ :=
  ((1 / 4 : ℝ) * w (i, (m₂ : ℤ) - 4) - (4 / 3 : ℝ) * w (i, (m₂ : ℤ) - 3) +
    3 * w (i, (m₂ : ℤ) - 2) - 4 * w (i, (m₂ : ℤ) - 1) +
    (25 / 12 : ℝ) * w (i, (m₂ : ℤ))) / hy

theorem topNeumannOp5_def (hy : ℝ) (m₂ : ℕ) (w : ℤ × ℤ → ℝ) :
    topNeumannOp5 hy m₂ w = fun i ↦
      ((1 / 4 : ℝ) * w (i, (m₂ : ℤ) - 4) - (4 / 3 : ℝ) * w (i, (m₂ : ℤ) - 3) +
        3 * w (i, (m₂ : ℤ) - 2) - 4 * w (i, (m₂ : ℤ) - 1) +
        (25 / 12 : ℝ) * w (i, (m₂ : ℤ))) / hy := by rfl

@[simp]
theorem topNeumannOp5_apply (hy : ℝ) (m₂ : ℕ) (w : ℤ × ℤ → ℝ) (i : ℤ) :
    topNeumannOp5 hy m₂ w i =
      ((1 / 4 : ℝ) * w (i, (m₂ : ℤ) - 4) - (4 / 3 : ℝ) * w (i, (m₂ : ℤ) - 3) +
        3 * w (i, (m₂ : ℤ) - 2) - 4 * w (i, (m₂ : ℤ) - 1) +
        (25 / 12 : ℝ) * w (i, (m₂ : ℤ))) / hy := by rfl

/-! ### Section 5.3: Fourth-Order One-Sided Boundary Truncation Bounds `\eqref{eqna}` -/

private lemma memSmooth2D_mono_neumann {L₁ R₁ L₂ R₂ T : ℝ} {px py pt px' py' pt' : ℕ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (hx : px ≤ px') (hy : py ≤ py') (ht : pt ≤ pt')
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T px' py' pt' u) :
    MemSmooth2D L₁ R₁ L₂ R₂ T px py pt u := by
  rw [memSmooth2D_def] at hu ⊢
  intro ds hdsx hdsy hdst
  have h := hu ds (hdsx.trans hx) (hdsy.trans hy) (hdst.trans ht)
  exact ⟨h.1, fun hx' ↦ h.2.1 (lt_of_lt_of_le hx' hx),
    fun hy' ↦ h.2.2.1 (lt_of_lt_of_le hy' hy), fun ht' ↦ h.2.2.2 (lt_of_lt_of_le ht' ht)⟩

/-- Standing `MemC664` regularity implies `MemSmooth2D L₁ R₁ L₂ R₂ T 5 5 0 u`. -/
theorem memSmooth2D_550_of_memC664 {L₁ R₁ L₂ R₂ T : ℝ} {u : (ℝ × ℝ) → ℝ → ℝ}
    (hu : MemC664 L₁ R₁ L₂ R₂ T u) : MemSmooth2D L₁ R₁ L₂ R₂ T 5 5 0 u :=
  memSmooth2D_mono_neumann (by decide) (by decide) (by decide) (memC664_iff.mp hu)

private lemma gridCoord_mem_Ioo {L R : ℝ} {m : ℕ} (hLR : L < R) (hm : 0 < m) {i : ℤ}
    (hi1 : 1 ≤ i) (him : i ≤ (m : ℤ) - 1) : gridCoord L R m i ∈ Ioo L R := by
  have hh : 0 < gridStep L R m := gridStep_pos hLR hm
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast (by omega : (0 : ℤ) < i)
  have hi_lt : (i : ℝ) < m := by exact_mod_cast (by omega : i < (m : ℤ))
  refine ⟨?_, ?_⟩
  · rw [gridCoord_def]; linarith [mul_pos hi_pos hh]
  · calc gridCoord L R m i = L + (i : ℝ) * gridStep L R m := gridCoord_def L R m i
      _ < L + ((m : ℕ) : ℝ) * gridStep L R m := by linarith [mul_lt_mul_of_pos_right hi_lt hh]
      _ = gridCoord L R m m := (gridCoord_def L R m m).symm
      _ = R := gridCoord_end L R hm

private lemma gridTime_mem_Ioc {T : ℝ} {n k : ℕ} (hT : 0 < T) (hn : 0 < n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) : gridTime T n k ∈ Ioc 0 T := by
  have hτ : 0 < tauStep T n := tauStep_pos hT hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  exact ⟨by rw [gridTime_def]; exact mul_pos hk_pos hτ,
    (gridTime_mem_Icc hT.le hn hkn).2⟩

private lemma oneSidedForwardFourthOrder_grid {f : ℝ → ℝ} {L R M₅ : ℝ} {m : ℕ}
    (hLR : L < R) (hm : 4 ≤ m) (hf : ContDiffOn ℝ 5 f (Icc L R))
    (hbd : ∀ s ∈ Icc L R, |iteratedDerivWithin 5 f (Icc L R) s| ≤ M₅) :
    |((-25 / 12 : ℝ) * f (gridCoord L R m 0) + 4 * f (gridCoord L R m 1) -
        3 * f (gridCoord L R m 2) + (4 / 3 : ℝ) * f (gridCoord L R m 3) -
        (1 / 4 : ℝ) * f (gridCoord L R m 4)) / gridStep L R m -
      iteratedDerivWithin 1 f (Icc L R) L| ≤ (85 / 3 : ℝ) * M₅ * gridStep L R m ^ 4 := by
  set h := gridStep L R m
  have hh : 0 < h := gridStep_pos hLR (by omega)
  have hc0 : gridCoord L R m 0 = L := gridCoord_zero L R m
  have hc1 : gridCoord L R m 1 = L + h := by rw [gridCoord_def]; simp [h]
  have hc2 : gridCoord L R m 2 = L + 2 * h := by rw [gridCoord_def]; norm_num [h]
  have hc3 : gridCoord L R m 3 = L + 3 * h := by rw [gridCoord_def]; norm_num [h]
  have hc4 : gridCoord L R m 4 = L + 4 * h := by rw [gridCoord_def]; norm_num [h]
  have h0 : L ∈ Icc L R := left_mem_Icc.mpr hLR.le
  have h1 : L + h ∈ Icc L R := hc1 ▸ gridCoord_mem_Icc (m := m) hLR.le (by omega) (by omega)
  have h2 : L + 2 * h ∈ Icc L R := hc2 ▸ gridCoord_mem_Icc (m := m) hLR.le (by omega) (by omega)
  have h3 : L + 3 * h ∈ Icc L R := hc3 ▸ gridCoord_mem_Icc (m := m) hLR.le (by omega) (by omega)
  have h4 : L + 4 * h ∈ Icc L R := hc4 ▸ gridCoord_mem_Icc (m := m) hLR.le (by omega) (by omega)
  simpa only [hc0, hc1, hc2, hc3, hc4] using
    oneSidedForwardFourthOrder_bound hh h0 h1 h2 h3 h4 hf hbd

private lemma oneSidedBackwardFourthOrder_grid {f : ℝ → ℝ} {L R M₅ : ℝ} {m : ℕ}
    (hLR : L < R) (hm : 4 ≤ m) (hf : ContDiffOn ℝ 5 f (Icc L R))
    (hbd : ∀ s ∈ Icc L R, |iteratedDerivWithin 5 f (Icc L R) s| ≤ M₅) :
    |((1 / 4 : ℝ) * f (gridCoord L R m ((m : ℤ) - 4)) -
        (4 / 3 : ℝ) * f (gridCoord L R m ((m : ℤ) - 3)) +
        3 * f (gridCoord L R m ((m : ℤ) - 2)) -
        4 * f (gridCoord L R m ((m : ℤ) - 1)) +
        (25 / 12 : ℝ) * f (gridCoord L R m (m : ℤ))) / gridStep L R m -
      iteratedDerivWithin 1 f (Icc L R) R| ≤ (85 / 3 : ℝ) * M₅ * gridStep L R m ^ 4 := by
  set h := gridStep L R m
  have hh : 0 < h := gridStep_pos hLR (by omega)
  have hsh : ∀ s : ℤ, gridCoord L R m ((m : ℤ) - s) = R - (s : ℝ) * h := fun s ↦ by
    rw [sub_eq_add_neg, gridCoord_add_int, gridCoord_end L R (by omega)]; push_cast; ring
  have hmem : ∀ s : ℤ, 0 ≤ s → s ≤ 4 → R - (s : ℝ) * h ∈ Icc L R := fun s hs0 hs4 ↦ by
    rw [← hsh s]; exact gridCoord_mem_Icc (m := m) hLR.le (by omega) (by omega)
  have h0 : R ∈ Icc L R := right_mem_Icc.mpr hLR.le
  have h1 : R - h ∈ Icc L R := by simpa using hmem 1 (by omega) (by omega)
  have h2 : R - 2 * h ∈ Icc L R := by simpa using hmem 2 (by omega) (by omega)
  have h3 : R - 3 * h ∈ Icc L R := by simpa using hmem 3 (by omega) (by omega)
  have h4 : R - 4 * h ∈ Icc L R := by simpa using hmem 4 (by omega) (by omega)
  have hm_end : gridCoord L R m (m : ℤ) = R := gridCoord_end L R (by omega)
  have hsh1 : gridCoord L R m ((m : ℤ) - 1) = R - h := by simpa using hsh 1
  have hsh2 : gridCoord L R m ((m : ℤ) - 2) = R - 2 * h := by simpa using hsh 2
  have hsh3 : gridCoord L R m ((m : ℤ) - 3) = R - 3 * h := by simpa using hsh 3
  have hsh4 : gridCoord L R m ((m : ℤ) - 4) = R - 4 * h := by simpa using hsh 4
  simpa only [hm_end, hsh1, hsh2, hsh3, hsh4] using
    oneSidedBackwardFourthOrder_bound hh h0 h1 h2 h3 h4 hf hbd

private lemma xSlice_contDiff5_bounds {L₁ R₁ L₂ R₂ T : ℝ} {u : (ℝ × ℝ) → ℝ → ℝ}
    (h₁ : L₁ < R₁) (hu : MemSmooth2D L₁ R₁ L₂ R₂ T 5 5 0 u) {Mx5 : ℝ}
    (hMx5 : ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      |wordDeriv2D L₁ R₁ L₂ R₂ T [.x, .x, .x, .x, .x] u q.1 q.2| ≤ Mx5)
    {y t : ℝ} (hy0 : y ∈ Icc L₂ R₂) (ht0 : t ∈ Icc 0 T) :
    ContDiffOn ℝ 5 (fun s ↦ u (s, y) t) (Icc L₁ R₁) ∧
      (∀ x ∈ Icc L₁ R₁,
        iteratedDerivWithin 1 (fun s ↦ u (s, y) t) (Icc L₁ R₁) x =
          wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u (x, y) t) ∧
      (∀ s ∈ Icc L₁ R₁,
        |iteratedDerivWithin 5 (fun z ↦ u (z, y) t) (Icc L₁ R₁) s| ≤ Mx5) := by
  have hx_cd := memSmooth2D_contDiffOn_x h₁ hu (ds := []) (m := 5)
    (by decide) (by decide) (by decide) hy0 ht0
  have hx_iter : ∀ d ≤ 5, ∀ s ∈ Icc L₁ R₁,
      iteratedDerivWithin d (fun z ↦ u (z, y) t) (Icc L₁ R₁) s =
        wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate d Coord2D.x) u (s, y) t := fun d hd s hs ↦ by
    have h := hx_cd.2 d hd s hs; simp only [wordDeriv2D_nil, List.append_nil] at h; exact h
  refine ⟨hx_cd.1.congr fun s _ ↦ (congrFun (congrFun (wordDeriv2D_nil L₁ R₁ L₂ R₂ T u)
    (s, y)) t).symm, fun x hx ↦ by simp [List.replicate, hx_iter 1 (by decide) x hx],
    fun s hs ↦ ?_⟩
  rw [hx_iter 5 le_rfl s hs]
  simpa only [List.replicate] using hMx5 ((s, y), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hs, hy0⟩, ht0⟩)

private lemma ySlice_contDiff5_bounds {L₁ R₁ L₂ R₂ T : ℝ} {u : (ℝ × ℝ) → ℝ → ℝ}
    (h₂ : L₂ < R₂) (hu : MemSmooth2D L₁ R₁ L₂ R₂ T 5 5 0 u) {My5 : ℝ}
    (hMy5 : ∀ q ∈ closedCylinder2D L₁ R₁ L₂ R₂ T,
      |wordDeriv2D L₁ R₁ L₂ R₂ T [.y, .y, .y, .y, .y] u q.1 q.2| ≤ My5)
    {x t : ℝ} (hx0 : x ∈ Icc L₁ R₁) (ht0 : t ∈ Icc 0 T) :
    ContDiffOn ℝ 5 (fun s ↦ u (x, s) t) (Icc L₂ R₂) ∧
      (∀ y ∈ Icc L₂ R₂,
        iteratedDerivWithin 1 (fun s ↦ u (x, s) t) (Icc L₂ R₂) y =
          wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u (x, y) t) ∧
      (∀ s ∈ Icc L₂ R₂,
        |iteratedDerivWithin 5 (fun z ↦ u (x, z) t) (Icc L₂ R₂) s| ≤ My5) := by
  have hy_cd := memSmooth2D_contDiffOn_y h₂ hu (ds := []) (m := 5)
    (by decide) (by decide) (by decide) hx0 ht0
  have hy_iter : ∀ d ≤ 5, ∀ s ∈ Icc L₂ R₂,
      iteratedDerivWithin d (fun z ↦ u (x, z) t) (Icc L₂ R₂) s =
        wordDeriv2D L₁ R₁ L₂ R₂ T (List.replicate d Coord2D.y) u (x, s) t := fun d hd s hs ↦ by
    have h := hy_cd.2 d hd s hs; simp only [wordDeriv2D_nil, List.append_nil] at h; exact h
  refine ⟨hy_cd.1.congr fun s _ ↦ (congrFun (congrFun (wordDeriv2D_nil L₁ R₁ L₂ R₂ T u)
    (x, s)) t).symm, fun y hy ↦ by simp [List.replicate, hy_iter 1 (by decide) y hy],
    fun s hs ↦ ?_⟩
  rw [hy_iter 5 le_rfl s hs]
  simpa only [List.replicate] using hMy5 ((x, s), t) (mem_closedCylinder2D_iff.mpr ⟨⟨hx0, hs⟩, ht0⟩)

/-- Quantitative fourth-order bound for `\eqref{eqn6.2a}` against $u_x(L_1, y_j, t_k)$ for all
$0 \le k \le n$ and $0 \le j \le m_2$. -/
theorem leftNeumannOp5_deriv_order4_bound {L₁ R₁ L₂ R₂ T : ℝ} {u : (ℝ × ℝ) → ℝ → ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T) (hu : MemSmooth2D L₁ R₁ L₂ R₂ T 5 5 0 u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 4 ≤ m₁ → 0 < m₂ → 0 < n →
      ∀ k ≤ n, ∀ j : ℤ, 0 ≤ j → j ≤ m₂ →
        |leftNeumannOp5 (gridStep L₁ R₁ m₁) (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) j -
          wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u (L₁, gridCoord L₂ R₂ m₂ j) (gridTime T n k)| ≤
          C * gridStep L₁ R₁ m₁ ^ 4 := by
  obtain ⟨Mx5, hMx5_0, hMx5⟩ :=
    wordDeriv2D_bound hu [.x, .x, .x, .x, .x] (by decide) (by decide) (by decide)
  refine ⟨(85 / 3 : ℝ) * Mx5, by positivity, fun m₁ m₂ n hm₁ hm₂ hn k hk j hj0 hjm ↦ ?_⟩
  obtain ⟨hcd5, hd1, hd5⟩ := xSlice_contDiff5_bounds h₁ hu hMx5
    (gridCoord_mem_Icc h₂.le hj0 hjm) (gridTime_mem_Icc hT.le hn hk)
  have hbd := oneSidedForwardFourthOrder_grid h₁ hm₁ hcd5 hd5
  rw [hd1 L₁ (left_mem_Icc.mpr h₁.le)] at hbd
  simpa only [leftNeumannOp5_apply, sampleGrid2D_apply, gridPoint2D_def] using hbd

/-- Quantitative fourth-order bound for `\eqref{eqn6.3a}` against $u_x(R_1, y_j, t_k)$ for all
$0 \le k \le n$ and $0 \le j \le m_2$. -/
theorem rightNeumannOp5_deriv_order4_bound {L₁ R₁ L₂ R₂ T : ℝ} {u : (ℝ × ℝ) → ℝ → ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T) (hu : MemSmooth2D L₁ R₁ L₂ R₂ T 5 5 0 u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 4 ≤ m₁ → 0 < m₂ → 0 < n →
      ∀ k ≤ n, ∀ j : ℤ, 0 ≤ j → j ≤ m₂ →
        |rightNeumannOp5 (gridStep L₁ R₁ m₁) m₁ (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) j -
          wordDeriv2D L₁ R₁ L₂ R₂ T [.x] u (R₁, gridCoord L₂ R₂ m₂ j) (gridTime T n k)| ≤
          C * gridStep L₁ R₁ m₁ ^ 4 := by
  obtain ⟨Mx5, hMx5_0, hMx5⟩ :=
    wordDeriv2D_bound hu [.x, .x, .x, .x, .x] (by decide) (by decide) (by decide)
  refine ⟨(85 / 3 : ℝ) * Mx5, by positivity, fun m₁ m₂ n hm₁ hm₂ hn k hk j hj0 hjm ↦ ?_⟩
  obtain ⟨hcd5, hd1, hd5⟩ := xSlice_contDiff5_bounds h₁ hu hMx5
    (gridCoord_mem_Icc h₂.le hj0 hjm) (gridTime_mem_Icc hT.le hn hk)
  have hbd := oneSidedBackwardFourthOrder_grid h₁ hm₁ hcd5 hd5
  rw [hd1 R₁ (right_mem_Icc.mpr h₁.le)] at hbd
  simpa only [rightNeumannOp5_apply, sampleGrid2D_apply, gridPoint2D_def] using hbd

/-- Quantitative fourth-order bound for `\eqref{eqn6.4a}` against $u_y(x_i, L_2, t_k)$ for all
$0 \le k \le n$ and $0 \le i \le m_1$. -/
theorem bottomNeumannOp5_deriv_order4_bound {L₁ R₁ L₂ R₂ T : ℝ} {u : (ℝ × ℝ) → ℝ → ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T) (hu : MemSmooth2D L₁ R₁ L₂ R₂ T 5 5 0 u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 4 ≤ m₂ → 0 < n →
      ∀ k ≤ n, ∀ i : ℤ, 0 ≤ i → i ≤ m₁ →
        |bottomNeumannOp5 (gridStep L₂ R₂ m₂) (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) i -
          wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u (gridCoord L₁ R₁ m₁ i, L₂) (gridTime T n k)| ≤
          C * gridStep L₂ R₂ m₂ ^ 4 := by
  obtain ⟨My5, hMy5_0, hMy5⟩ :=
    wordDeriv2D_bound hu [.y, .y, .y, .y, .y] (by decide) (by decide) (by decide)
  refine ⟨(85 / 3 : ℝ) * My5, by positivity, fun m₁ m₂ n hm₁ hm₂ hn k hk i hi0 him ↦ ?_⟩
  obtain ⟨hcd5, hd1, hd5⟩ := ySlice_contDiff5_bounds h₂ hu hMy5
    (gridCoord_mem_Icc h₁.le hi0 him) (gridTime_mem_Icc hT.le hn hk)
  have hbd := oneSidedForwardFourthOrder_grid h₂ hm₂ hcd5 hd5
  rw [hd1 L₂ (left_mem_Icc.mpr h₂.le)] at hbd
  simpa only [bottomNeumannOp5_apply, sampleGrid2D_apply, gridPoint2D_def] using hbd

/-- Quantitative fourth-order bound for `\eqref{eqn6.5a}` against $u_y(x_i, R_2, t_k)$ for all
$0 \le k \le n$ and $0 \le i \le m_1$. -/
theorem topNeumannOp5_deriv_order4_bound {L₁ R₁ L₂ R₂ T : ℝ} {u : (ℝ × ℝ) → ℝ → ℝ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T) (hu : MemSmooth2D L₁ R₁ L₂ R₂ T 5 5 0 u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 4 ≤ m₂ → 0 < n →
      ∀ k ≤ n, ∀ i : ℤ, 0 ≤ i → i ≤ m₁ →
        |topNeumannOp5 (gridStep L₂ R₂ m₂) m₂ (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) i -
          wordDeriv2D L₁ R₁ L₂ R₂ T [.y] u (gridCoord L₁ R₁ m₁ i, R₂) (gridTime T n k)| ≤
          C * gridStep L₂ R₂ m₂ ^ 4 := by
  obtain ⟨My5, hMy5_0, hMy5⟩ :=
    wordDeriv2D_bound hu [.y, .y, .y, .y, .y] (by decide) (by decide) (by decide)
  refine ⟨(85 / 3 : ℝ) * My5, by positivity, fun m₁ m₂ n hm₁ hm₂ hn k hk i hi0 him ↦ ?_⟩
  obtain ⟨hcd5, hd1, hd5⟩ := ySlice_contDiff5_bounds h₂ hu hMy5
    (gridCoord_mem_Icc h₁.le hi0 him) (gridTime_mem_Icc hT.le hn hk)
  have hbd := oneSidedBackwardFourthOrder_grid h₂ hm₂ hcd5 hd5
  rw [hd1 R₂ (right_mem_Icc.mpr h₂.le)] at hbd
  simpa only [topNeumannOp5_apply, sampleGrid2D_apply, gridPoint2D_def] using hbd

/-- Fourth-order boundary consistency bound `\eqref{eqn6.2a}` against $\alpha_1(y_j, t_k)$ for
$1 \le k \le n$ and $0 \le j \le m_2$. -/
theorem neumann_left_order4_bound {L₁ R₁ L₂ R₂ T : ℝ} {α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T 5 5 0 u)
    (hbc : SatisfiesNonlinearNeumannBC2D L₁ R₁ L₂ R₂ T α₁ α₂ β₁ β₂ u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 4 ≤ m₁ → 0 < m₂ → 0 < n →
      ∀ k, 1 ≤ k → k ≤ n → ∀ j : ℤ, 0 ≤ j → j ≤ m₂ →
        |leftNeumannOp5 (gridStep L₁ R₁ m₁) (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) j -
          α₁ (gridCoord L₂ R₂ m₂ j) (gridTime T n k)| ≤ C * gridStep L₁ R₁ m₁ ^ 4 := by
  obtain ⟨C, hC0, hC⟩ := leftNeumannOp5_deriv_order4_bound h₁ h₂ hT hu
  rw [satisfiesNonlinearNeumannBC2D_def] at hbc
  refine ⟨C, hC0, fun m₁ m₂ n hm₁ hm₂ hn k hk1 hkn j hj0 hjm ↦ ?_⟩
  rw [← (hbc.1 (gridCoord L₂ R₂ m₂ j) (gridCoord_mem_Icc h₂.le hj0 hjm)
    (gridTime T n k) (gridTime_mem_Ioc hT hn hk1 hkn)).1]
  exact hC m₁ m₂ n hm₁ hm₂ hn k hkn j hj0 hjm

/-- Fourth-order boundary consistency bound `\eqref{eqn6.3a}` against $\alpha_2(y_j, t_k)$ for
$1 \le k \le n$ and $0 \le j \le m_2$. -/
theorem neumann_right_order4_bound {L₁ R₁ L₂ R₂ T : ℝ} {α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T 5 5 0 u)
    (hbc : SatisfiesNonlinearNeumannBC2D L₁ R₁ L₂ R₂ T α₁ α₂ β₁ β₂ u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 4 ≤ m₁ → 0 < m₂ → 0 < n →
      ∀ k, 1 ≤ k → k ≤ n → ∀ j : ℤ, 0 ≤ j → j ≤ m₂ →
        |rightNeumannOp5 (gridStep L₁ R₁ m₁) m₁ (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) j -
          α₂ (gridCoord L₂ R₂ m₂ j) (gridTime T n k)| ≤ C * gridStep L₁ R₁ m₁ ^ 4 := by
  obtain ⟨C, hC0, hC⟩ := rightNeumannOp5_deriv_order4_bound h₁ h₂ hT hu
  rw [satisfiesNonlinearNeumannBC2D_def] at hbc
  refine ⟨C, hC0, fun m₁ m₂ n hm₁ hm₂ hn k hk1 hkn j hj0 hjm ↦ ?_⟩
  rw [← (hbc.1 (gridCoord L₂ R₂ m₂ j) (gridCoord_mem_Icc h₂.le hj0 hjm)
    (gridTime T n k) (gridTime_mem_Ioc hT hn hk1 hkn)).2]
  exact hC m₁ m₂ n hm₁ hm₂ hn k hkn j hj0 hjm

/-- Fourth-order boundary consistency bound `\eqref{eqn6.4a}` against $\beta_1(x_i, t_k)$ for
$1 \le k \le n$ and $1 \le i \le m_1 - 1$. -/
theorem neumann_bottom_order4_bound {L₁ R₁ L₂ R₂ T : ℝ} {α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T 5 5 0 u)
    (hbc : SatisfiesNonlinearNeumannBC2D L₁ R₁ L₂ R₂ T α₁ α₂ β₁ β₂ u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 4 ≤ m₂ → 0 < n →
      ∀ k, 1 ≤ k → k ≤ n → ∀ i : ℤ, 1 ≤ i → i ≤ (m₁ : ℤ) - 1 →
        |bottomNeumannOp5 (gridStep L₂ R₂ m₂) (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) i -
          β₁ (gridCoord L₁ R₁ m₁ i) (gridTime T n k)| ≤ C * gridStep L₂ R₂ m₂ ^ 4 := by
  obtain ⟨C, hC0, hC⟩ := bottomNeumannOp5_deriv_order4_bound h₁ h₂ hT hu
  rw [satisfiesNonlinearNeumannBC2D_def] at hbc
  refine ⟨C, hC0, fun m₁ m₂ n hm₁ hm₂ hn k hk1 hkn i hi1 him ↦ ?_⟩
  rw [← (hbc.2 (gridCoord L₁ R₁ m₁ i) (gridCoord_mem_Ioo h₁ hm₁ hi1 him)
    (gridTime T n k) (gridTime_mem_Ioc hT hn hk1 hkn)).1]
  exact hC m₁ m₂ n hm₁ hm₂ hn k hkn i (by omega) (by omega)

/-- Fourth-order boundary consistency bound `\eqref{eqn6.5a}` against $\beta_2(x_i, t_k)$ for
$1 \le k \le n$ and $1 \le i \le m_1 - 1$. -/
theorem neumann_top_order4_bound {L₁ R₁ L₂ R₂ T : ℝ} {α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ}
    {u : (ℝ × ℝ) → ℝ → ℝ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hu : MemSmooth2D L₁ R₁ L₂ R₂ T 5 5 0 u)
    (hbc : SatisfiesNonlinearNeumannBC2D L₁ R₁ L₂ R₂ T α₁ α₂ β₁ β₂ u) :
    ∃ C ≥ 0, ∀ (m₁ m₂ n : ℕ), 0 < m₁ → 4 ≤ m₂ → 0 < n →
      ∀ k, 1 ≤ k → k ≤ n → ∀ i : ℤ, 1 ≤ i → i ≤ (m₁ : ℤ) - 1 →
        |topNeumannOp5 (gridStep L₂ R₂ m₂) m₂ (sampleGrid2D L₁ R₁ L₂ R₂ T m₁ m₂ n u k) i -
          β₂ (gridCoord L₁ R₁ m₁ i) (gridTime T n k)| ≤ C * gridStep L₂ R₂ m₂ ^ 4 := by
  obtain ⟨C, hC0, hC⟩ := topNeumannOp5_deriv_order4_bound h₁ h₂ hT hu
  rw [satisfiesNonlinearNeumannBC2D_def] at hbc
  refine ⟨C, hC0, fun m₁ m₂ n hm₁ hm₂ hn k hk1 hkn i hi1 him ↦ ?_⟩
  rw [← (hbc.2 (gridCoord L₁ R₁ m₁ i) (gridCoord_mem_Ioo h₁ hm₁ hi1 him)
    (gridTime T n k) (gridTime_mem_Ioc hT hn hk1 hkn)).2]
  exact hC m₁ m₂ n hm₁ hm₂ hn k hkn i (by omega) (by omega)

/-! ### Section 5.4: Discrete Boundary Equations `\eqref{eqn_boundary}` & Figure `\ref{sketch}` -/

/-- Discrete Neumann boundary equations `\eqref{eqn6.2aa}`--`\eqref{eqn6.5aa}` at time $t$ for a
2D grid function $w : \mathbb{Z} \times \mathbb{Z} \to \mathbb{R}$. -/
def SatisfiesDiscreteNeumannBC2D (L₁ R₁ L₂ R₂ : ℝ) (m₁ m₂ : ℕ)
    (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) (t : ℝ) (w : ℤ × ℤ → ℝ) : Prop :=
  (∀ j : ℤ, 0 ≤ j → j ≤ m₂ →
    leftNeumannOp5 (gridStep L₁ R₁ m₁) w j = α₁ (gridCoord L₂ R₂ m₂ j) t ∧
      rightNeumannOp5 (gridStep L₁ R₁ m₁) m₁ w j = α₂ (gridCoord L₂ R₂ m₂ j) t) ∧
  (∀ i : ℤ, 1 ≤ i → i ≤ (m₁ : ℤ) - 1 →
    bottomNeumannOp5 (gridStep L₂ R₂ m₂) w i = β₁ (gridCoord L₁ R₁ m₁ i) t ∧
      topNeumannOp5 (gridStep L₂ R₂ m₂) m₂ w i = β₂ (gridCoord L₁ R₁ m₁ i) t)

theorem satisfiesDiscreteNeumannBC2D_def (L₁ R₁ L₂ R₂ : ℝ) (m₁ m₂ : ℕ)
    (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) (t : ℝ) (w : ℤ × ℤ → ℝ) :
    SatisfiesDiscreteNeumannBC2D L₁ R₁ L₂ R₂ m₁ m₂ α₁ α₂ β₁ β₂ t w =
      ((∀ j : ℤ, 0 ≤ j → j ≤ m₂ →
        leftNeumannOp5 (gridStep L₁ R₁ m₁) w j = α₁ (gridCoord L₂ R₂ m₂ j) t ∧
          rightNeumannOp5 (gridStep L₁ R₁ m₁) m₁ w j = α₂ (gridCoord L₂ R₂ m₂ j) t) ∧
      (∀ i : ℤ, 1 ≤ i → i ≤ (m₁ : ℤ) - 1 →
        bottomNeumannOp5 (gridStep L₂ R₂ m₂) w i = β₁ (gridCoord L₁ R₁ m₁ i) t ∧
          topNeumannOp5 (gridStep L₂ R₂ m₂) m₂ w i = β₂ (gridCoord L₁ R₁ m₁ i) t)) := by rfl

/-- Solid interior grid points (filled circles $\bullet$ in Figure `\ref{sketch}`), equal to
`omega2D m₁ m₂`. -/
def solidPoints2D (m₁ m₂ : ℕ) : Finset (ℤ × ℤ) :=
  omega2D m₁ m₂

theorem solidPoints2D_def (m₁ m₂ : ℕ) : solidPoints2D m₁ m₂ = omega2D m₁ m₂ := by rfl

@[simp]
theorem mem_solidPoints2D_iff {m₁ m₂ : ℕ} {ij : ℤ × ℤ} :
    ij ∈ solidPoints2D m₁ m₂ ↔
      (1 ≤ ij.1 ∧ ij.1 ≤ (m₁ : ℤ) - 1) ∧ (1 ≤ ij.2 ∧ ij.2 ≤ (m₂ : ℤ) - 1) := by
  rw [solidPoints2D_def, mem_omega2D_iff]

/-- Hollow non-corner boundary grid points (open circles $\circ$ in Figure `\ref{sketch}`). -/
def hollowPoints2D (m₁ m₂ : ℕ) : Finset (ℤ × ℤ) :=
  (gamma2D m₁ m₂).filter (fun ij ↦ (0 < ij.1 ∧ ij.1 < (m₁ : ℤ)) ∨ (0 < ij.2 ∧ ij.2 < (m₂ : ℤ)))

theorem hollowPoints2D_def (m₁ m₂ : ℕ) : hollowPoints2D m₁ m₂ =
      (gamma2D m₁ m₂).filter
        (fun ij ↦ (0 < ij.1 ∧ ij.1 < (m₁ : ℤ)) ∨ (0 < ij.2 ∧ ij.2 < (m₂ : ℤ))) := by rfl

@[simp]
theorem mem_hollowPoints2D_iff {m₁ m₂ : ℕ} {ij : ℤ × ℤ} :
    ij ∈ hollowPoints2D m₁ m₂ ↔
      ((ij.1 = 0 ∨ ij.1 = (m₁ : ℤ)) ∧ 1 ≤ ij.2 ∧ ij.2 ≤ (m₂ : ℤ) - 1) ∨
        ((ij.2 = 0 ∨ ij.2 = (m₂ : ℤ)) ∧ 1 ≤ ij.1 ∧ ij.1 ≤ (m₁ : ℤ) - 1) := by
  rw [hollowPoints2D_def, Finset.mem_filter, mem_gamma2D_iff, mem_barOmega2D_iff, mem_omega2D_iff]
  omega

/-- Corner grid points (stars $\star$ in Figure `\ref{sketch}`). -/
def starPoints2D (m₁ m₂ : ℕ) : Finset (ℤ × ℤ) :=
  (gamma2D m₁ m₂).filter
    (fun ij ↦ (ij.1 = 0 ∨ ij.1 = (m₁ : ℤ)) ∧ (ij.2 = 0 ∨ ij.2 = (m₂ : ℤ)))

theorem starPoints2D_def (m₁ m₂ : ℕ) : starPoints2D m₁ m₂ =
      (gamma2D m₁ m₂).filter
        (fun ij ↦ (ij.1 = 0 ∨ ij.1 = (m₁ : ℤ)) ∧ (ij.2 = 0 ∨ ij.2 = (m₂ : ℤ))) := by rfl

@[simp]
theorem mem_starPoints2D_iff {m₁ m₂ : ℕ} {ij : ℤ × ℤ} :
    ij ∈ starPoints2D m₁ m₂ ↔
      (ij.1 = 0 ∨ ij.1 = (m₁ : ℤ)) ∧ (ij.2 = 0 ∨ ij.2 = (m₂ : ℤ)) := by
  rw [starPoints2D_def, Finset.mem_filter, mem_gamma2D_iff, mem_barOmega2D_iff, mem_omega2D_iff]
  omega

/-- Exact identification of `starPoints2D m₁ m₂` with the four corner nodes. -/
theorem starPoints2D_eq_corners (m₁ m₂ : ℕ) :
    starPoints2D m₁ m₂ = {(0, 0), ((m₁ : ℤ), 0), (0, (m₂ : ℤ)), ((m₁ : ℤ), (m₂ : ℤ))} := by
  ext ⟨i, j⟩
  simp only [mem_starPoints2D_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  tauto

theorem solidPoints2D_disjoint_hollowPoints2D (m₁ m₂ : ℕ) :
    Disjoint (solidPoints2D m₁ m₂) (hollowPoints2D m₁ m₂) :=
  Finset.disjoint_left.mpr fun _ hs hh ↦ by
    rw [mem_solidPoints2D_iff] at hs; rw [mem_hollowPoints2D_iff] at hh; omega

theorem solidPoints2D_disjoint_starPoints2D (m₁ m₂ : ℕ) :
    Disjoint (solidPoints2D m₁ m₂) (starPoints2D m₁ m₂) :=
  Finset.disjoint_left.mpr fun _ hs hst ↦ by
    rw [mem_solidPoints2D_iff] at hs; rw [mem_starPoints2D_iff] at hst; omega

theorem hollowPoints2D_disjoint_starPoints2D (m₁ m₂ : ℕ) :
    Disjoint (hollowPoints2D m₁ m₂) (starPoints2D m₁ m₂) :=
  Finset.disjoint_left.mpr fun _ hh hst ↦ by
    rw [mem_hollowPoints2D_iff] at hh; rw [mem_starPoints2D_iff] at hst; omega

/-- `solidPoints2D`, `hollowPoints2D`, and `starPoints2D` form an exact partition of
`barOmega2D m₁ m₂` matching Figure `\ref{sketch}`. -/
theorem solid_union_hollow_union_star_eq_barOmega2D (m₁ m₂ : ℕ) :
    solidPoints2D m₁ m₂ ∪ hollowPoints2D m₁ m₂ ∪ starPoints2D m₁ m₂ = barOmega2D m₁ m₂ := by
  ext ij
  simp only [Finset.mem_union, mem_solidPoints2D_iff, mem_hollowPoints2D_iff,
    mem_starPoints2D_iff, mem_barOmega2D_iff]
  omega

/-- The four interior points used in Step `(ii)` for the left boundary lie in `solidPoints2D`
if and only if `5 ≤ m₁`. -/
theorem leftStencil_mem_solid_iff {m₁ m₂ : ℕ} {j : ℤ} (hj1 : 1 ≤ j) (hjm : j ≤ (m₂ : ℤ) - 1) :
    ((1, j) ∈ solidPoints2D m₁ m₂ ∧ (2, j) ∈ solidPoints2D m₁ m₂ ∧
      (3, j) ∈ solidPoints2D m₁ m₂ ∧ (4, j) ∈ solidPoints2D m₁ m₂) ↔ 5 ≤ m₁ := by
  simp only [mem_solidPoints2D_iff]; omega

/-- The four interior points used in Step `(ii)` for the right boundary lie in `solidPoints2D`
if and only if `5 ≤ m₁`. -/
theorem rightStencil_mem_solid_iff {m₁ m₂ : ℕ} {j : ℤ} (hj1 : 1 ≤ j) (hjm : j ≤ (m₂ : ℤ) - 1) :
    (((m₁ : ℤ) - 4, j) ∈ solidPoints2D m₁ m₂ ∧ ((m₁ : ℤ) - 3, j) ∈ solidPoints2D m₁ m₂ ∧
      ((m₁ : ℤ) - 2, j) ∈ solidPoints2D m₁ m₂ ∧ ((m₁ : ℤ) - 1, j) ∈ solidPoints2D m₁ m₂) ↔
      5 ≤ m₁ := by
  simp only [mem_solidPoints2D_iff]; omega

/-- The four interior points used in Step `(ii)` for the bottom boundary lie in `solidPoints2D`
if and only if `5 ≤ m₂`. -/
theorem bottomStencil_mem_solid_iff {m₁ m₂ : ℕ} {i : ℤ} (hi1 : 1 ≤ i) (him : i ≤ (m₁ : ℤ) - 1) :
    ((i, 1) ∈ solidPoints2D m₁ m₂ ∧ (i, 2) ∈ solidPoints2D m₁ m₂ ∧
      (i, 3) ∈ solidPoints2D m₁ m₂ ∧ (i, 4) ∈ solidPoints2D m₁ m₂) ↔ 5 ≤ m₂ := by
  simp only [mem_solidPoints2D_iff]; omega

/-- The four interior points used in Step `(ii)` for the top boundary lie in `solidPoints2D`
if and only if `5 ≤ m₂`. -/
theorem topStencil_mem_solid_iff {m₁ m₂ : ℕ} {i : ℤ} (hi1 : 1 ≤ i) (him : i ≤ (m₁ : ℤ) - 1) :
    ((i, (m₂ : ℤ) - 4) ∈ solidPoints2D m₁ m₂ ∧ (i, (m₂ : ℤ) - 3) ∈ solidPoints2D m₁ m₂ ∧
      (i, (m₂ : ℤ) - 2) ∈ solidPoints2D m₁ m₂ ∧ (i, (m₂ : ℤ) - 1) ∈ solidPoints2D m₁ m₂) ↔
      5 ≤ m₂ := by
  simp only [mem_solidPoints2D_iff]; omega

/-- Even at `m₁ = 4`, where `(4, j) ∉ solidPoints2D 4 m₂` prevents decoupled Step `(ii)` ordering,
the left and right equations `\eqref{eqn6.2aa}`--`\eqref{eqn6.3aa}` form a nonsingular
$2 \times 2$ system (determinant $-77/18 \ne 0$) with a unique solution `(u₀, u₄)` given
interior values `(u₁, u₂, u₃)`. -/
theorem leftRightNeumannOp5_m1_eq_4_existsUnique {hx : ℝ} (hhx : hx ≠ 0)
    (u₁ u₂ u₃ a₁ a₂ : ℝ) :
    ∃! p : ℝ × ℝ,
      ((-25 / 12 : ℝ) * p.1 + 4 * u₁ - 3 * u₂ + (4 / 3 : ℝ) * u₃ - (1 / 4 : ℝ) * p.2) / hx =
        a₁ ∧
      ((1 / 4 : ℝ) * p.1 - (4 / 3 : ℝ) * u₁ + 3 * u₂ - 4 * u₃ + (25 / 12 : ℝ) * p.2) / hx =
        a₂ := by
  let b₁ := hx * a₁ - (4 * u₁ - 3 * u₂ + (4 / 3 : ℝ) * u₃)
  let b₂ := hx * a₂ - (-(4 / 3 : ℝ) * u₁ + 3 * u₂ - 4 * u₃)
  let u₀ := (-300 * b₁ - 36 * b₂) / 616
  let u₄ := (36 * b₁ + 300 * b₂) / 616
  refine ⟨(u₀, u₄), ⟨?_, ?_⟩, ?_⟩
  · dsimp only [u₀, u₄, b₁, b₂]; field_simp; ring
  · dsimp only [u₀, u₄, b₁, b₂]; field_simp; ring
  · rintro ⟨v₀, v₄⟩ ⟨h1, h2⟩
    have h1' : (-25 / 12 : ℝ) * v₀ - (1 / 4 : ℝ) * v₄ = b₁ := by
      dsimp only [b₁]; field_simp at h1; linarith
    have h2' : (1 / 4 : ℝ) * v₀ + (25 / 12 : ℝ) * v₄ = b₂ := by
      dsimp only [b₂]; field_simp at h2; linarith
    ext <;> dsimp only [u₀, u₄] <;> linarith

/-! ### Section 5.5: Explicit Three-Step Solver and Scheme Solvability -/

/-- Explicit Step `(ii)`/`(iii)` solve of `\eqref{eqn6.2aa}` for $w_{0,j}$. -/
noncomputable def solveLeftNeumann5 (hx αval : ℝ) (u : ℤ × ℤ → ℝ) (j : ℤ) : ℝ :=
  (12 / 25 : ℝ) * (4 * u (1, j) - 3 * u (2, j) + (4 / 3 : ℝ) * u (3, j) -
    (1 / 4 : ℝ) * u (4, j) - hx * αval)

theorem solveLeftNeumann5_def (hx αval : ℝ) (u : ℤ × ℤ → ℝ) :
    solveLeftNeumann5 hx αval u = fun j ↦
      (12 / 25 : ℝ) * (4 * u (1, j) - 3 * u (2, j) + (4 / 3 : ℝ) * u (3, j) -
        (1 / 4 : ℝ) * u (4, j) - hx * αval) := by rfl

@[simp]
theorem solveLeftNeumann5_apply (hx αval : ℝ) (u : ℤ × ℤ → ℝ) (j : ℤ) :
    solveLeftNeumann5 hx αval u j =
      (12 / 25 : ℝ) * (4 * u (1, j) - 3 * u (2, j) + (4 / 3 : ℝ) * u (3, j) -
        (1 / 4 : ℝ) * u (4, j) - hx * αval) := by rfl

/-- Explicit Step `(ii)`/`(iii)` solve of `\eqref{eqn6.3aa}` for $w_{m_1,j}$. -/
noncomputable def solveRightNeumann5 (hx αval : ℝ) (m₁ : ℕ) (u : ℤ × ℤ → ℝ) (j : ℤ) : ℝ :=
  (12 / 25 : ℝ) * (4 * u ((m₁ : ℤ) - 1, j) - 3 * u ((m₁ : ℤ) - 2, j) +
    (4 / 3 : ℝ) * u ((m₁ : ℤ) - 3, j) - (1 / 4 : ℝ) * u ((m₁ : ℤ) - 4, j) + hx * αval)

theorem solveRightNeumann5_def (hx αval : ℝ) (m₁ : ℕ) (u : ℤ × ℤ → ℝ) :
    solveRightNeumann5 hx αval m₁ u = fun j ↦
      (12 / 25 : ℝ) * (4 * u ((m₁ : ℤ) - 1, j) - 3 * u ((m₁ : ℤ) - 2, j) +
        (4 / 3 : ℝ) * u ((m₁ : ℤ) - 3, j) - (1 / 4 : ℝ) * u ((m₁ : ℤ) - 4, j) + hx * αval) := by
  rfl

@[simp]
theorem solveRightNeumann5_apply (hx αval : ℝ) (m₁ : ℕ) (u : ℤ × ℤ → ℝ) (j : ℤ) :
    solveRightNeumann5 hx αval m₁ u j =
      (12 / 25 : ℝ) * (4 * u ((m₁ : ℤ) - 1, j) - 3 * u ((m₁ : ℤ) - 2, j) +
        (4 / 3 : ℝ) * u ((m₁ : ℤ) - 3, j) - (1 / 4 : ℝ) * u ((m₁ : ℤ) - 4, j) + hx * αval) := by
  rfl

/-- Explicit Step `(ii)` solve of `\eqref{eqn6.4aa}` for $w_{i,0}$. -/
noncomputable def solveBottomNeumann5 (hy βval : ℝ) (u : ℤ × ℤ → ℝ) (i : ℤ) : ℝ :=
  (12 / 25 : ℝ) * (4 * u (i, 1) - 3 * u (i, 2) + (4 / 3 : ℝ) * u (i, 3) -
    (1 / 4 : ℝ) * u (i, 4) - hy * βval)

theorem solveBottomNeumann5_def (hy βval : ℝ) (u : ℤ × ℤ → ℝ) :
    solveBottomNeumann5 hy βval u = fun i ↦
      (12 / 25 : ℝ) * (4 * u (i, 1) - 3 * u (i, 2) + (4 / 3 : ℝ) * u (i, 3) -
        (1 / 4 : ℝ) * u (i, 4) - hy * βval) := by rfl

@[simp]
theorem solveBottomNeumann5_apply (hy βval : ℝ) (u : ℤ × ℤ → ℝ) (i : ℤ) :
    solveBottomNeumann5 hy βval u i =
      (12 / 25 : ℝ) * (4 * u (i, 1) - 3 * u (i, 2) + (4 / 3 : ℝ) * u (i, 3) -
        (1 / 4 : ℝ) * u (i, 4) - hy * βval) := by rfl

/-- Explicit Step `(ii)` solve of `\eqref{eqn6.5aa}` for $w_{i,m_2}$. -/
noncomputable def solveTopNeumann5 (hy βval : ℝ) (m₂ : ℕ) (u : ℤ × ℤ → ℝ) (i : ℤ) : ℝ :=
  (12 / 25 : ℝ) * (4 * u (i, (m₂ : ℤ) - 1) - 3 * u (i, (m₂ : ℤ) - 2) +
    (4 / 3 : ℝ) * u (i, (m₂ : ℤ) - 3) - (1 / 4 : ℝ) * u (i, (m₂ : ℤ) - 4) + hy * βval)

theorem solveTopNeumann5_def (hy βval : ℝ) (m₂ : ℕ) (u : ℤ × ℤ → ℝ) :
    solveTopNeumann5 hy βval m₂ u = fun i ↦
      (12 / 25 : ℝ) * (4 * u (i, (m₂ : ℤ) - 1) - 3 * u (i, (m₂ : ℤ) - 2) +
        (4 / 3 : ℝ) * u (i, (m₂ : ℤ) - 3) - (1 / 4 : ℝ) * u (i, (m₂ : ℤ) - 4) + hy * βval) := by
  rfl

@[simp]
theorem solveTopNeumann5_apply (hy βval : ℝ) (m₂ : ℕ) (u : ℤ × ℤ → ℝ) (i : ℤ) :
    solveTopNeumann5 hy βval m₂ u i =
      (12 / 25 : ℝ) * (4 * u (i, (m₂ : ℤ) - 1) - 3 * u (i, (m₂ : ℤ) - 2) +
        (4 / 3 : ℝ) * u (i, (m₂ : ℤ) - 3) - (1 / 4 : ℝ) * u (i, (m₂ : ℤ) - 4) + hy * βval) := by
  rfl

theorem leftNeumannOp5_eq_iff {hx : ℝ} (hhx : hx ≠ 0) (u : ℤ × ℤ → ℝ) (j : ℤ) (αval : ℝ) :
    leftNeumannOp5 hx u j = αval ↔ u (0, j) = solveLeftNeumann5 hx αval u j := by
  simp only [leftNeumannOp5_apply, solveLeftNeumann5_apply]
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

theorem rightNeumannOp5_eq_iff {hx : ℝ} (hhx : hx ≠ 0) (m₁ : ℕ) (u : ℤ × ℤ → ℝ) (j : ℤ)
    (αval : ℝ) :
    rightNeumannOp5 hx m₁ u j = αval ↔ u ((m₁ : ℤ), j) = solveRightNeumann5 hx αval m₁ u j := by
  simp only [rightNeumannOp5_apply, solveRightNeumann5_apply]
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

theorem bottomNeumannOp5_eq_iff {hy : ℝ} (hhy : hy ≠ 0) (u : ℤ × ℤ → ℝ) (i : ℤ) (βval : ℝ) :
    bottomNeumannOp5 hy u i = βval ↔ u (i, 0) = solveBottomNeumann5 hy βval u i := by
  simp only [bottomNeumannOp5_apply, solveBottomNeumann5_apply]
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

theorem topNeumannOp5_eq_iff {hy : ℝ} (hhy : hy ≠ 0) (m₂ : ℕ) (u : ℤ × ℤ → ℝ) (i : ℤ)
    (βval : ℝ) :
    topNeumannOp5 hy m₂ u i = βval ↔ u (i, (m₂ : ℤ)) = solveTopNeumann5 hy βval m₂ u i := by
  simp only [topNeumannOp5_apply, solveTopNeumann5_apply]
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

/-- Step `(i)` solid-point explicit update from `\eqref{eqn4.3a}`. -/
noncomputable def neumannSolidUpdate2D (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (m₁ m₂ n : ℕ) (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  w ij + tauStep T n *
    nonlinearCorrectedStep2D a b f g r (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂) (tauStep T n) w ij

theorem neumannSolidUpdate2D_def (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (m₁ m₂ n : ℕ) (w : ℤ × ℤ → ℝ) :
    neumannSolidUpdate2D L₁ R₁ L₂ R₂ T a b f g r m₁ m₂ n w = fun ij ↦
      w ij + tauStep T n *
        nonlinearCorrectedStep2D a b f g r (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
          (tauStep T n) w ij := by rfl

@[simp]
theorem neumannSolidUpdate2D_apply (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (m₁ m₂ n : ℕ) (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    neumannSolidUpdate2D L₁ R₁ L₂ R₂ T a b f g r m₁ m₂ n w ij =
      w ij + tauStep T n *
        nonlinearCorrectedStep2D a b f g r (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
          (tauStep T n) w ij := by rfl

/-- Step `(ii)` hollow-point explicit update computed solely from solid values `uSolid` and
boundary data at $t_{k+1}$. -/
noncomputable def neumannHollowUpdate2D (L₁ R₁ L₂ R₂ T : ℝ) (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ)
    (m₁ m₂ n k : ℕ) (uSolid : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  let hx := gridStep L₁ R₁ m₁
  let hy := gridStep L₂ R₂ m₂
  let t := gridTime T n (k + 1)
  if ij ∈ solidPoints2D m₁ m₂ then uSolid ij
  else if ij.1 = 0 ∧ 1 ≤ ij.2 ∧ ij.2 ≤ (m₂ : ℤ) - 1 then
    solveLeftNeumann5 hx (α₁ (gridCoord L₂ R₂ m₂ ij.2) t) uSolid ij.2
  else if ij.1 = (m₁ : ℤ) ∧ 1 ≤ ij.2 ∧ ij.2 ≤ (m₂ : ℤ) - 1 then
    solveRightNeumann5 hx (α₂ (gridCoord L₂ R₂ m₂ ij.2) t) m₁ uSolid ij.2
  else if ij.2 = 0 ∧ 1 ≤ ij.1 ∧ ij.1 ≤ (m₁ : ℤ) - 1 then
    solveBottomNeumann5 hy (β₁ (gridCoord L₁ R₁ m₁ ij.1) t) uSolid ij.1
  else if ij.2 = (m₂ : ℤ) ∧ 1 ≤ ij.1 ∧ ij.1 ≤ (m₁ : ℤ) - 1 then
    solveTopNeumann5 hy (β₂ (gridCoord L₁ R₁ m₁ ij.1) t) m₂ uSolid ij.1
  else uSolid ij

theorem neumannHollowUpdate2D_def (L₁ R₁ L₂ R₂ T : ℝ) (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ)
    (m₁ m₂ n k : ℕ) (uSolid : ℤ × ℤ → ℝ) :
    neumannHollowUpdate2D L₁ R₁ L₂ R₂ T α₁ α₂ β₁ β₂ m₁ m₂ n k uSolid = fun ij ↦
      let hx := gridStep L₁ R₁ m₁
      let hy := gridStep L₂ R₂ m₂
      let t := gridTime T n (k + 1)
      if ij ∈ solidPoints2D m₁ m₂ then uSolid ij
      else if ij.1 = 0 ∧ 1 ≤ ij.2 ∧ ij.2 ≤ (m₂ : ℤ) - 1 then
        solveLeftNeumann5 hx (α₁ (gridCoord L₂ R₂ m₂ ij.2) t) uSolid ij.2
      else if ij.1 = (m₁ : ℤ) ∧ 1 ≤ ij.2 ∧ ij.2 ≤ (m₂ : ℤ) - 1 then
        solveRightNeumann5 hx (α₂ (gridCoord L₂ R₂ m₂ ij.2) t) m₁ uSolid ij.2
      else if ij.2 = 0 ∧ 1 ≤ ij.1 ∧ ij.1 ≤ (m₁ : ℤ) - 1 then
        solveBottomNeumann5 hy (β₁ (gridCoord L₁ R₁ m₁ ij.1) t) uSolid ij.1
      else if ij.2 = (m₂ : ℤ) ∧ 1 ≤ ij.1 ∧ ij.1 ≤ (m₁ : ℤ) - 1 then
        solveTopNeumann5 hy (β₂ (gridCoord L₁ R₁ m₁ ij.1) t) m₂ uSolid ij.1
      else uSolid ij := by rfl

/-- Explicit 3-step update advancing level $k$ values $w$ to level $k + 1$ according to
Figure `\ref{sketch}`: (i) solid points via `\eqref{eqn4.3a}`, (ii) hollow points via
`\eqref{eqn6.2aa}`--`\eqref{eqn6.5aa}`, and (iii) star corners via
`\eqref{eqn6.2aa}`--`\eqref{eqn6.3aa}`. -/
noncomputable def neumannStep2D (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) (m₁ m₂ n k : ℕ) (w : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  let uSolid := neumannSolidUpdate2D L₁ R₁ L₂ R₂ T a b f g r m₁ m₂ n w
  let uHollow := neumannHollowUpdate2D L₁ R₁ L₂ R₂ T α₁ α₂ β₁ β₂ m₁ m₂ n k uSolid
  let hx := gridStep L₁ R₁ m₁
  let t := gridTime T n (k + 1)
  if ij.1 = 0 ∧ (ij.2 = 0 ∨ ij.2 = (m₂ : ℤ)) then
    solveLeftNeumann5 hx (α₁ (gridCoord L₂ R₂ m₂ ij.2) t) uHollow ij.2
  else if ij.1 = (m₁ : ℤ) ∧ (ij.2 = 0 ∨ ij.2 = (m₂ : ℤ)) then
    solveRightNeumann5 hx (α₂ (gridCoord L₂ R₂ m₂ ij.2) t) m₁ uHollow ij.2
  else uHollow ij

theorem neumannStep2D_def (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) (m₁ m₂ n k : ℕ) (w : ℤ × ℤ → ℝ) :
    neumannStep2D L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w = fun ij ↦
      let uSolid := neumannSolidUpdate2D L₁ R₁ L₂ R₂ T a b f g r m₁ m₂ n w
      let uHollow := neumannHollowUpdate2D L₁ R₁ L₂ R₂ T α₁ α₂ β₁ β₂ m₁ m₂ n k uSolid
      let hx := gridStep L₁ R₁ m₁
      let t := gridTime T n (k + 1)
      if ij.1 = 0 ∧ (ij.2 = 0 ∨ ij.2 = (m₂ : ℤ)) then
        solveLeftNeumann5 hx (α₁ (gridCoord L₂ R₂ m₂ ij.2) t) uHollow ij.2
      else if ij.1 = (m₁ : ℤ) ∧ (ij.2 = 0 ∨ ij.2 = (m₂ : ℤ)) then
        solveRightNeumann5 hx (α₂ (gridCoord L₂ R₂ m₂ ij.2) t) m₁ uHollow ij.2
      else uHollow ij := by rfl

private lemma neumannStep2D_solid (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) (m₁ m₂ n k : ℕ) (w : ℤ × ℤ → ℝ)
    {ij : ℤ × ℤ} (hij : ij ∈ solidPoints2D m₁ m₂) :
    neumannStep2D L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w ij =
      neumannSolidUpdate2D L₁ R₁ L₂ R₂ T a b f g r m₁ m₂ n w ij := by
  have hij' := mem_solidPoints2D_iff.mp hij
  rw [neumannStep2D_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), neumannHollowUpdate2D_def]; dsimp only
  rw [ite_eq_left hij]

private lemma neumannStep2D_hollow_left (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) (m₁ m₂ n k : ℕ) (w : ℤ × ℤ → ℝ)
    {j : ℤ} (hj1 : 1 ≤ j) (hjm : j ≤ (m₂ : ℤ) - 1) :
    neumannStep2D L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w (0, j) =
      solveLeftNeumann5 (gridStep L₁ R₁ m₁) (α₁ (gridCoord L₂ R₂ m₂ j) (gridTime T n (k + 1)))
        (neumannSolidUpdate2D L₁ R₁ L₂ R₂ T a b f g r m₁ m₂ n w) j := by
  have hns : (0, j) ∉ solidPoints2D m₁ m₂ := by rw [mem_solidPoints2D_iff]; omega
  rw [neumannStep2D_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), neumannHollowUpdate2D_def]; dsimp only
  rw [ite_eq_right hns, ite_eq_left ⟨rfl, hj1, hjm⟩]

private lemma neumannStep2D_hollow_right (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) {m₁ m₂ n k : ℕ} (hm₁ : 1 ≤ m₁) (w : ℤ × ℤ → ℝ)
    {j : ℤ} (hj1 : 1 ≤ j) (hjm : j ≤ (m₂ : ℤ) - 1) :
    neumannStep2D L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w ((m₁ : ℤ), j) =
      solveRightNeumann5 (gridStep L₁ R₁ m₁) (α₂ (gridCoord L₂ R₂ m₂ j) (gridTime T n (k + 1)))
        m₁ (neumannSolidUpdate2D L₁ R₁ L₂ R₂ T a b f g r m₁ m₂ n w) j := by
  have hns : ((m₁ : ℤ), j) ∉ solidPoints2D m₁ m₂ := by rw [mem_solidPoints2D_iff]; omega
  rw [neumannStep2D_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), neumannHollowUpdate2D_def]; dsimp only
  rw [ite_eq_right hns, ite_eq_right (by omega), ite_eq_left ⟨rfl, hj1, hjm⟩]

private lemma neumannStep2D_hollow_bottom (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) (m₁ m₂ n k : ℕ) (w : ℤ × ℤ → ℝ)
    {i : ℤ} (hi1 : 1 ≤ i) (him : i ≤ (m₁ : ℤ) - 1) :
    neumannStep2D L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w (i, 0) =
      solveBottomNeumann5 (gridStep L₂ R₂ m₂) (β₁ (gridCoord L₁ R₁ m₁ i) (gridTime T n (k + 1)))
        (neumannSolidUpdate2D L₁ R₁ L₂ R₂ T a b f g r m₁ m₂ n w) i := by
  have hns : (i, 0) ∉ solidPoints2D m₁ m₂ := by rw [mem_solidPoints2D_iff]; omega
  rw [neumannStep2D_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), neumannHollowUpdate2D_def]; dsimp only
  rw [ite_eq_right hns, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨rfl, hi1, him⟩]

private lemma neumannStep2D_hollow_top (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) {m₁ m₂ n k : ℕ} (hm₂ : 1 ≤ m₂) (w : ℤ × ℤ → ℝ)
    {i : ℤ} (hi1 : 1 ≤ i) (him : i ≤ (m₁ : ℤ) - 1) :
    neumannStep2D L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w (i, (m₂ : ℤ)) =
      solveTopNeumann5 (gridStep L₂ R₂ m₂) (β₂ (gridCoord L₁ R₁ m₁ i) (gridTime T n (k + 1)))
        m₂ (neumannSolidUpdate2D L₁ R₁ L₂ R₂ T a b f g r m₁ m₂ n w) i := by
  have hns : (i, (m₂ : ℤ)) ∉ solidPoints2D m₁ m₂ := by rw [mem_solidPoints2D_iff]; omega
  rw [neumannStep2D_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), neumannHollowUpdate2D_def]; dsimp only
  rw [ite_eq_right hns, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨rfl, hi1, him⟩]

private lemma neumannStep2D_star_left (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) (m₁ m₂ n k : ℕ) (w : ℤ × ℤ → ℝ)
    {j : ℤ} (hj : j = 0 ∨ j = (m₂ : ℤ)) :
    neumannStep2D L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w (0, j) =
      solveLeftNeumann5 (gridStep L₁ R₁ m₁) (α₁ (gridCoord L₂ R₂ m₂ j) (gridTime T n (k + 1)))
        (neumannHollowUpdate2D L₁ R₁ L₂ R₂ T α₁ α₂ β₁ β₂ m₁ m₂ n k
          (neumannSolidUpdate2D L₁ R₁ L₂ R₂ T a b f g r m₁ m₂ n w)) j := by
  rw [neumannStep2D_def]; dsimp only
  rw [ite_eq_left ⟨rfl, hj⟩]

private lemma neumannStep2D_star_right (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) {m₁ m₂ n k : ℕ} (hm₁ : 1 ≤ m₁) (w : ℤ × ℤ → ℝ)
    {j : ℤ} (hj : j = 0 ∨ j = (m₂ : ℤ)) :
    neumannStep2D L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w ((m₁ : ℤ), j) =
      solveRightNeumann5 (gridStep L₁ R₁ m₁) (α₂ (gridCoord L₂ R₂ m₂ j) (gridTime T n (k + 1)))
        m₁ (neumannHollowUpdate2D L₁ R₁ L₂ R₂ T α₁ α₂ β₁ β₂ m₁ m₂ n k
          (neumannSolidUpdate2D L₁ R₁ L₂ R₂ T a b f g r m₁ m₂ n w)) j := by
  rw [neumannStep2D_def]; dsimp only
  rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, hj⟩]

private lemma neumannHollow_eq_neumannStep_of_interior_i {L₁ R₁ L₂ R₂ T a b : ℝ} {f g r : ℝ → ℝ}
    {α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ} {m₁ m₂ n k : ℕ} (w : ℤ × ℤ → ℝ)
    {i j : ℤ} (hi1 : 1 ≤ i) (him : i ≤ (m₁ : ℤ) - 1) :
    neumannHollowUpdate2D L₁ R₁ L₂ R₂ T α₁ α₂ β₁ β₂ m₁ m₂ n k
        (neumannSolidUpdate2D L₁ R₁ L₂ R₂ T a b f g r m₁ m₂ n w) (i, j) =
      neumannStep2D L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w (i, j) := by
  rw [neumannStep2D_def]; dsimp only
  split_ifs with h1 h2
  · exfalso; omega
  · exfalso; omega
  · rfl

/-- For `5 ≤ m₁` and `5 ≤ m₂`, the explicit 3-step update `neumannStep2D` satisfies both the
interior corrected equation `\eqref{eqn4.3a}` on `omega2D` and `SatisfiesDiscreteNeumannBC2D` at
`gridTime T n (k + 1)`. -/
theorem neumannStep2D_satisfies_equations {L₁ R₁ L₂ R₂ T a b : ℝ} {f g r : ℝ → ℝ}
    {α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ} {m₁ m₂ n : ℕ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hm₁ : 5 ≤ m₁) (hm₂ : 5 ≤ m₂) (hn : 0 < n) (k : ℕ) (w : ℤ × ℤ → ℝ) :
    let v' := neumannStep2D L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w
    (∀ ij ∈ omega2D m₁ m₂,
      (v' ij - w ij) / tauStep T n =
        nonlinearCorrectedStep2D a b f g r (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
          (tauStep T n) w ij) ∧
    SatisfiesDiscreteNeumannBC2D L₁ R₁ L₂ R₂ m₁ m₂ α₁ α₂ β₁ β₂ (gridTime T n (k + 1)) v' := by
  dsimp only
  have hm1_1 : 1 ≤ m₁ := by omega
  have hm2_1 : 1 ≤ m₂ := by omega
  have hhx : gridStep L₁ R₁ m₁ ≠ 0 := (gridStep_pos h₁ hm1_1).ne'
  have hhy : gridStep L₂ R₂ m₂ ≠ 0 := (gridStep_pos h₂ hm2_1).ne'
  have hτ : tauStep T n ≠ 0 := (tauStep_pos hT hn).ne'
  have hv_solid : ∀ {ij : ℤ × ℤ}, ij ∈ solidPoints2D m₁ m₂ →
      neumannStep2D L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w ij =
        neumannSolidUpdate2D L₁ R₁ L₂ R₂ T a b f g r m₁ m₂ n w ij := fun hij ↦
    neumannStep2D_solid L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w hij
  refine ⟨fun ij hij ↦ ?_, ⟨fun j hj0 hjm ↦ ?_, fun i hi1 him ↦ ?_⟩⟩
  · rw [hv_solid ((solidPoints2D_def m₁ m₂).symm ▸ hij), neumannSolidUpdate2D_apply]
    field_simp
    ring
  · rcases (by omega : (j = 0 ∨ j = (m₂ : ℤ)) ∨ (1 ≤ j ∧ j ≤ (m₂ : ℤ) - 1)) with
      hj_bd | ⟨hj1, hjm1⟩
    · have hrow : ∀ s : ℤ, 1 ≤ s → s ≤ (m₁ : ℤ) - 1 →
          neumannHollowUpdate2D L₁ R₁ L₂ R₂ T α₁ α₂ β₁ β₂ m₁ m₂ n k
            (neumannSolidUpdate2D L₁ R₁ L₂ R₂ T a b f g r m₁ m₂ n w) (s, j) =
            neumannStep2D L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w (s, j) :=
        fun s hs1 hsm ↦ neumannHollow_eq_neumannStep_of_interior_i w hs1 hsm
      constructor
      · rw [leftNeumannOp5_eq_iff hhx,
          neumannStep2D_star_left L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w hj_bd]
        simp only [solveLeftNeumann5_apply]
        rw [hrow 1 (by omega) (by omega), hrow 2 (by omega) (by omega),
          hrow 3 (by omega) (by omega), hrow 4 (by omega) (by omega)]
      · rw [rightNeumannOp5_eq_iff hhx,
          neumannStep2D_star_right L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ hm1_1 w hj_bd]
        simp only [solveRightNeumann5_apply]
        rw [hrow ((m₁ : ℤ) - 1) (by omega) (by omega), hrow ((m₁ : ℤ) - 2) (by omega) (by omega),
          hrow ((m₁ : ℤ) - 3) (by omega) (by omega), hrow ((m₁ : ℤ) - 4) (by omega) (by omega)]
    · have hL := (leftStencil_mem_solid_iff (m₁ := m₁) hj1 hjm1).mpr hm₁
      have hR := (rightStencil_mem_solid_iff (m₁ := m₁) hj1 hjm1).mpr hm₁
      constructor
      · rw [leftNeumannOp5_eq_iff hhx,
          neumannStep2D_hollow_left L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w hj1 hjm1]
        simp only [solveLeftNeumann5_apply]
        rw [hv_solid hL.1, hv_solid hL.2.1, hv_solid hL.2.2.1, hv_solid hL.2.2.2]
      · rw [rightNeumannOp5_eq_iff hhx,
          neumannStep2D_hollow_right L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ hm1_1 w hj1 hjm1]
        simp only [solveRightNeumann5_apply]
        rw [hv_solid hR.2.2.2, hv_solid hR.2.2.1, hv_solid hR.2.1, hv_solid hR.1]
  · have hB := (bottomStencil_mem_solid_iff (m₂ := m₂) hi1 him).mpr hm₂
    have hT' := (topStencil_mem_solid_iff (m₂ := m₂) hi1 him).mpr hm₂
    constructor
    · rw [bottomNeumannOp5_eq_iff hhy,
        neumannStep2D_hollow_bottom L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w hi1 him]
      simp only [solveBottomNeumann5_apply]
      rw [hv_solid hB.1, hv_solid hB.2.1, hv_solid hB.2.2.1, hv_solid hB.2.2.2]
    · rw [topNeumannOp5_eq_iff hhy,
        neumannStep2D_hollow_top L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ hm2_1 w hi1 him]
      simp only [solveTopNeumann5_apply]
      rw [hv_solid hT'.2.2.2, hv_solid hT'.2.2.1, hv_solid hT'.2.1, hv_solid hT'.1]

/-- Uniqueness of the single-step update on `barOmega2D m₁ m₂` for `5 ≤ m₁, 5 ≤ m₂`. -/
theorem neumannStep2D_unique {L₁ R₁ L₂ R₂ T a b : ℝ} {f g r : ℝ → ℝ}
    {α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ} {m₁ m₂ n : ℕ} (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T)
    (hm₁ : 5 ≤ m₁) (hm₂ : 5 ≤ m₂) (hn : 0 < n) (k : ℕ) {w w' : ℤ × ℤ → ℝ}
    (hint : ∀ ij ∈ omega2D m₁ m₂,
      (w' ij - w ij) / tauStep T n =
        nonlinearCorrectedStep2D a b f g r (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
          (tauStep T n) w ij)
    (hbc : SatisfiesDiscreteNeumannBC2D L₁ R₁ L₂ R₂ m₁ m₂ α₁ α₂ β₁ β₂ (gridTime T n (k + 1)) w') :
    ∀ ij ∈ barOmega2D m₁ m₂,
      w' ij = neumannStep2D L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w ij := by
  set v' := neumannStep2D L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k w
  have hhx : gridStep L₁ R₁ m₁ ≠ 0 := (gridStep_pos h₁ (by omega)).ne'
  have hhy : gridStep L₂ R₂ m₂ ≠ 0 := (gridStep_pos h₂ (by omega)).ne'
  have hτ : tauStep T n ≠ 0 := (tauStep_pos hT hn).ne'
  have hv_eq := neumannStep2D_satisfies_equations (a := a) (b := b) (f := f) (g := g) (r := r)
    (α₁ := α₁) (α₂ := α₂) (β₁ := β₁) (β₂ := β₂) h₁ h₂ hT hm₁ hm₂ hn k w
  have hv_bc := hv_eq.2
  rw [satisfiesDiscreteNeumannBC2D_def] at hbc hv_bc
  have hsolid : ∀ ij ∈ solidPoints2D m₁ m₂, w' ij = v' ij := by
    intro ij hij
    have hij_o : ij ∈ omega2D m₁ m₂ := (solidPoints2D_def m₁ m₂).symm ▸ hij
    have h1 := hint ij hij_o; have h2 := hv_eq.1 ij hij_o
    field_simp at h1 h2; linarith
  have hhollow : ∀ ij ∈ hollowPoints2D m₁ m₂, w' ij = v' ij := by
    rintro ⟨i, j⟩ hij
    rw [mem_hollowPoints2D_iff] at hij
    rcases hij with ⟨hi0m, hj1, hjm⟩ | ⟨hj0m, hi1, him⟩
    · have hL := (leftStencil_mem_solid_iff (m₁ := m₁) hj1 hjm).mpr hm₁
      have hR := (rightStencil_mem_solid_iff (m₁ := m₁) hj1 hjm).mpr hm₁
      rcases hi0m with rfl | rfl
      · rw [(leftNeumannOp5_eq_iff hhx w' j _).mp (hbc.1 j (by omega) (by omega)).1,
          (leftNeumannOp5_eq_iff hhx v' j _).mp (hv_bc.1 j (by omega) (by omega)).1]
        simp only [solveLeftNeumann5_apply]
        rw [hsolid _ hL.1, hsolid _ hL.2.1, hsolid _ hL.2.2.1, hsolid _ hL.2.2.2]
      · rw [(rightNeumannOp5_eq_iff hhx m₁ w' j _).mp (hbc.1 j (by omega) (by omega)).2,
          (rightNeumannOp5_eq_iff hhx m₁ v' j _).mp (hv_bc.1 j (by omega) (by omega)).2]
        simp only [solveRightNeumann5_apply]
        rw [hsolid _ hR.2.2.2, hsolid _ hR.2.2.1, hsolid _ hR.2.1, hsolid _ hR.1]
    · have hB := (bottomStencil_mem_solid_iff (m₂ := m₂) hi1 him).mpr hm₂
      have hT' := (topStencil_mem_solid_iff (m₂ := m₂) hi1 him).mpr hm₂
      rcases hj0m with rfl | rfl
      · rw [(bottomNeumannOp5_eq_iff hhy w' i _).mp (hbc.2 i hi1 him).1,
          (bottomNeumannOp5_eq_iff hhy v' i _).mp (hv_bc.2 i hi1 him).1]
        simp only [solveBottomNeumann5_apply]
        rw [hsolid _ hB.1, hsolid _ hB.2.1, hsolid _ hB.2.2.1, hsolid _ hB.2.2.2]
      · rw [(topNeumannOp5_eq_iff hhy m₂ w' i _).mp (hbc.2 i hi1 him).2,
          (topNeumannOp5_eq_iff hhy m₂ v' i _).mp (hv_bc.2 i hi1 him).2]
        simp only [solveTopNeumann5_apply]
        rw [hsolid _ hT'.2.2.2, hsolid _ hT'.2.2.1, hsolid _ hT'.2.1, hsolid _ hT'.1]
  have hstar : ∀ ij ∈ starPoints2D m₁ m₂, w' ij = v' ij := by
    rintro ⟨i, j⟩ hij
    rw [mem_starPoints2D_iff] at hij
    rcases hij with ⟨hi0m, hj0m⟩
    have hj0 : 0 ≤ j := by rcases hj0m with rfl | rfl <;> omega
    have hjm : j ≤ m₂ := by rcases hj0m with rfl | rfl <;> omega
    have hh_mem : ∀ s : ℤ, 1 ≤ s → s ≤ (m₁ : ℤ) - 1 → (s, j) ∈ hollowPoints2D m₁ m₂ :=
      fun s hs1 hsm ↦ mem_hollowPoints2D_iff.mpr (Or.inr ⟨hj0m, hs1, hsm⟩)
    rcases hi0m with rfl | rfl
    · rw [(leftNeumannOp5_eq_iff hhx w' j _).mp (hbc.1 j hj0 hjm).1,
        (leftNeumannOp5_eq_iff hhx v' j _).mp (hv_bc.1 j hj0 hjm).1]
      simp only [solveLeftNeumann5_apply]
      rw [hhollow _ (hh_mem 1 (by omega) (by omega)), hhollow _ (hh_mem 2 (by omega) (by omega)),
        hhollow _ (hh_mem 3 (by omega) (by omega)), hhollow _ (hh_mem 4 (by omega) (by omega))]
    · rw [(rightNeumannOp5_eq_iff hhx m₁ w' j _).mp (hbc.1 j hj0 hjm).2,
        (rightNeumannOp5_eq_iff hhx m₁ v' j _).mp (hv_bc.1 j hj0 hjm).2]
      simp only [solveRightNeumann5_apply]
      rw [hhollow _ (hh_mem ((m₁ : ℤ) - 1) (by omega) (by omega)),
        hhollow _ (hh_mem ((m₁ : ℤ) - 2) (by omega) (by omega)),
        hhollow _ (hh_mem ((m₁ : ℤ) - 3) (by omega) (by omega)),
        hhollow _ (hh_mem ((m₁ : ℤ) - 4) (by omega) (by omega))]
  intro ij hij
  rw [← solid_union_hollow_union_star_eq_barOmega2D m₁ m₂,
    Finset.mem_union, Finset.mem_union] at hij
  rcases hij with (h | h) | h
  · exact hsolid ij h
  · exact hhollow ij h
  · exact hstar ij h

/-- Solution predicate for the nonlinear 2D Neumann difference scheme (`\eqref{eqn4.3a}`,
initial condition `\eqref{eqn4.3b}`, and discrete boundary equations `\eqref{eqn_boundary}`). -/
def IsNonlinearNeumannSchemeSol (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) (m₁ m₂ n : ℕ)
    (v : ℕ → ℤ × ℤ → ℝ) : Prop :=
  (∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
    δtFwd (tauStep T n) v k ij =
      nonlinearCorrectedStep2D a b f g r (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
        (tauStep T n) (v k) ij) ∧
  (∀ ij ∈ barOmega2D m₁ m₂, v 0 ij = φ (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij)) ∧
  (∀ k < n,
    SatisfiesDiscreteNeumannBC2D L₁ R₁ L₂ R₂ m₁ m₂ α₁ α₂ β₁ β₂ (gridTime T n (k + 1)) (v (k + 1)))

theorem isNonlinearNeumannSchemeSol_def (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) (m₁ m₂ n : ℕ) (v : ℕ → ℤ × ℤ → ℝ) :
    IsNonlinearNeumannSchemeSol L₁ R₁ L₂ R₂ T a b f g r φ α₁ α₂ β₁ β₂ m₁ m₂ n v =
      ((∀ k < n, ∀ ij ∈ omega2D m₁ m₂,
        δtFwd (tauStep T n) v k ij =
          nonlinearCorrectedStep2D a b f g r (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂)
            (tauStep T n) (v k) ij) ∧
      (∀ ij ∈ barOmega2D m₁ m₂, v 0 ij = φ (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij)) ∧
      (∀ k < n, SatisfiesDiscreteNeumannBC2D L₁ R₁ L₂ R₂ m₁ m₂ α₁ α₂ β₁ β₂
        (gridTime T n (k + 1)) (v (k + 1)))) := by rfl

/-- Boundary condition at positive time steps $1 \le k \le n$ for any
`IsNonlinearNeumannSchemeSol`. -/
theorem isNonlinearNeumannSchemeSol_bc_at {L₁ R₁ L₂ R₂ T a b : ℝ} {f g r : ℝ → ℝ}
    {φ : (ℝ × ℝ) → ℝ} {α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ} {m₁ m₂ n : ℕ} {v : ℕ → ℤ × ℤ → ℝ}
    (hv : IsNonlinearNeumannSchemeSol L₁ R₁ L₂ R₂ T a b f g r φ α₁ α₂ β₁ β₂ m₁ m₂ n v)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    SatisfiesDiscreteNeumannBC2D L₁ R₁ L₂ R₂ m₁ m₂ α₁ α₂ β₁ β₂ (gridTime T n k) (v k) := by
  rw [isNonlinearNeumannSchemeSol_def] at hv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one]
  exact hv.2.2 m (by omega)

/-- Time-marched discrete trajectory generated by iterating `neumannStep2D` from the initial data
$\varphi(\mathbf{x}_{ij})$. -/
noncomputable def neumannTrajectory2D (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) (m₁ m₂ n : ℕ) : ℕ → ℤ × ℤ → ℝ
  | 0 => fun ij ↦ φ (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij)
  | k + 1 => neumannStep2D L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k
      (neumannTrajectory2D L₁ R₁ L₂ R₂ T a b f g r φ α₁ α₂ β₁ β₂ m₁ m₂ n k)

@[simp]
theorem neumannTrajectory2D_zero (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) (m₁ m₂ n : ℕ) :
    neumannTrajectory2D L₁ R₁ L₂ R₂ T a b f g r φ α₁ α₂ β₁ β₂ m₁ m₂ n 0 =
      fun ij ↦ φ (gridPoint2D L₁ R₁ L₂ R₂ m₁ m₂ ij) := by rfl

@[simp]
theorem neumannTrajectory2D_succ (L₁ R₁ L₂ R₂ T a b : ℝ) (f g r : ℝ → ℝ)
    (φ : (ℝ × ℝ) → ℝ) (α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ) (m₁ m₂ n k : ℕ) :
    neumannTrajectory2D L₁ R₁ L₂ R₂ T a b f g r φ α₁ α₂ β₁ β₂ m₁ m₂ n (k + 1) =
      neumannStep2D L₁ R₁ L₂ R₂ T a b f g r α₁ α₂ β₁ β₂ m₁ m₂ n k
        (neumannTrajectory2D L₁ R₁ L₂ R₂ T a b f g r φ α₁ α₂ β₁ β₂ m₁ m₂ n k) := by rfl

private lemma nonlinearCorrectedStep2D_congr_on_barOmega2D (a b : ℝ) (f g r : ℝ → ℝ)
    (hx hy τ : ℝ) {m₁ m₂ : ℕ} {w₁ w₂ : ℤ × ℤ → ℝ}
    (heq : ∀ p ∈ barOmega2D m₁ m₂, w₁ p = w₂ p) {ij : ℤ × ℤ} (hij : ij ∈ omega2D m₁ m₂) :
    nonlinearCorrectedStep2D a b f g r hx hy τ w₁ ij =
      nonlinearCorrectedStep2D a b f g r hx hy τ w₂ ij := by
  rcases ij with ⟨i, j⟩
  have hst : ∀ dx dy : ℤ, |dx| ≤ 1 → |dy| ≤ 1 → w₁ (i + dx, j + dy) = w₂ (i + dx, j + dy) :=
    fun dx dy hdx hdy ↦ heq _ (shift_mem_barOmega2D_of_mem_omega2D hij hdx hdy)
  have h00 : w₁ (i, j) = w₂ (i, j) := by simpa using hst 0 0 (by decide) (by decide)
  have hp0 : w₁ (i + 1, j) = w₂ (i + 1, j) := by simpa using hst 1 0 (by decide) (by decide)
  have hm0 : w₁ (i - 1, j) = w₂ (i - 1, j) := by
    simpa [sub_eq_add_neg] using hst (-1) 0 (by decide) (by decide)
  have h0p : w₁ (i, j + 1) = w₂ (i, j + 1) := by simpa using hst 0 1 (by decide) (by decide)
  have h0m : w₁ (i, j - 1) = w₂ (i, j - 1) := by
    simpa [sub_eq_add_neg] using hst 0 (-1) (by decide) (by decide)
  have hpp : w₁ (i + 1, j + 1) = w₂ (i + 1, j + 1) := hst 1 1 (by decide) (by decide)
  have hpm : w₁ (i + 1, j - 1) = w₂ (i + 1, j - 1) := by
    simpa [sub_eq_add_neg] using hst 1 (-1) (by decide) (by decide)
  have hmp : w₁ (i - 1, j + 1) = w₂ (i - 1, j + 1) := by
    simpa [sub_eq_add_neg] using hst (-1) 1 (by decide) (by decide)
  have hmm : w₁ (i - 1, j - 1) = w₂ (i - 1, j - 1) := by
    simpa [sub_eq_add_neg] using hst (-1) (-1) (by decide) (by decide)
  rw [nonlinearCorrectedStep2D_def, nonlinearCorrectedStep2D_def]
  simp only [ΔxCentered_apply, ΔyCentered_apply, δxSq_apply, δySq_apply,
    h00, hp0, hm0, h0p, h0m, hpp, hpm, hmp, hmm]

/-- Existence and uniqueness on $\bar{\omega} \times \{0, \dots, n\}$ of solutions to the
nonlinear 2D Neumann difference scheme for `5 ≤ m₁` and `5 ≤ m₂`. -/
theorem existsUnique_nonlinearNeumannSchemeSol {L₁ R₁ L₂ R₂ T a b : ℝ} {f g r : ℝ → ℝ}
    {φ : (ℝ × ℝ) → ℝ} {α₁ α₂ β₁ β₂ : ℝ → ℝ → ℝ} {m₁ m₂ n : ℕ}
    (h₁ : L₁ < R₁) (h₂ : L₂ < R₂) (hT : 0 < T) (hm₁ : 5 ≤ m₁) (hm₂ : 5 ≤ m₂) (hn : 0 < n) :
    let traj := neumannTrajectory2D L₁ R₁ L₂ R₂ T a b f g r φ α₁ α₂ β₁ β₂ m₁ m₂ n
    IsNonlinearNeumannSchemeSol L₁ R₁ L₂ R₂ T a b f g r φ α₁ α₂ β₁ β₂ m₁ m₂ n traj ∧
      ∀ v : ℕ → ℤ × ℤ → ℝ,
        IsNonlinearNeumannSchemeSol L₁ R₁ L₂ R₂ T a b f g r φ α₁ α₂ β₁ β₂ m₁ m₂ n v →
          ∀ k ≤ n, ∀ ij ∈ barOmega2D m₁ m₂, v k ij = traj k ij := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [isNonlinearNeumannSchemeSol_def]
    refine ⟨fun k _ ij hij ↦ ?_, fun ij _ ↦ rfl, fun k _ ↦ ?_⟩
    · rw [δtFwd_apply, neumannTrajectory2D_succ]
      exact (neumannStep2D_satisfies_equations h₁ h₂ hT hm₁ hm₂ hn k _).1 ij hij
    · rw [neumannTrajectory2D_succ]
      exact (neumannStep2D_satisfies_equations h₁ h₂ hT hm₁ hm₂ hn k _).2
  · intro v hv k hk
    rw [isNonlinearNeumannSchemeSol_def] at hv
    induction k with
    | zero =>
      intro ij hij
      rw [neumannTrajectory2D_zero]
      exact hv.2.1 ij hij
    | succ k ih =>
      have hk_lt : k < n := by omega
      have ihk := ih hk_lt.le
      rw [neumannTrajectory2D_succ]
      refine neumannStep2D_unique h₁ h₂ hT hm₁ hm₂ hn k ?_ (hv.2.2 k hk_lt)
      intro ij hij
      have h_int := hv.1 k hk_lt ij hij
      rw [δtFwd_apply] at h_int
      rw [← ihk ij (omega2D_subset_barOmega2D m₁ m₂ hij), h_int]
      exact nonlinearCorrectedStep2D_congr_on_barOmega2D a b f g r
        (gridStep L₁ R₁ m₁) (gridStep L₂ R₂ m₂) (tauStep T n) ihk hij

end Papers.arxiv_2205_05864
