module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard V Craster, Bryn Davies, "Asymptotic
   characterisation of localised defect modes: Su-Schrieffer-Heeger and related models",
   arXiv:2202.07324v2, https://arxiv.org/abs/2202.07324. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07324.BlochDecay
public import Papers.arxiv_2202_07324.DistributionalODE

/-!
# Semi-Infinite Defects in Periodic Media: Defect Modes and HFH Envelopes

Formalization of Section 3 of Richard V. Craster and Bryn Davies,
*Asymptotic characterisation of localised defect modes: Su-Schrieffer-Heeger and related models*
(`arXiv:2202.07324v2`), under standard Lean axioms:

1. Uniform interface mesh `semiInfiniteMesh x₀ h n = x₀ + n * h` and piecewise periodic symmetric
   interface media `IsSemiInfiniteDefectMedium c c_A c_B x₀ h` equal to `(c_A, h)` for `x < x₀`
   and `(c_B, h)` for `x > x₀`.
2. Forward and backward transfer-matrix recurrence equations (`\eqref{eq:transfer_half_left}` and
   `\eqref{eq:transfer_half_right}`), iterated matrix-power propagation, and discrete interface
   difference equations (`\eqref{eq:discrete_half1}` and `\eqref{eq:discrete_half2}`).
3. Spectral exclusion (`ω.im = 0` and `ω.re ∉ blochSpectrum c_A h ∪ blochSpectrum c_B h`),
   necessity (`thm_localised_half_necessity`), and sufficiency (`thm_localised_half_sufficiency`)
   of the dispersion relation `V₂₁^A V₁₁^B + V₁₁^A V₂₁^B = 0`.
4. Exact modal representation and uniform geometric decay rates `O(|λ₁^A|^{-n})` as `n → -∞` and
   `O(|λ₁^B|^{n})` as `n → +∞`.
5. Uniform `O(ε)` high-frequency homogenisation exponential-envelope estimate
    linked to the coupled point-source distributional system
   (`\eqref{eq:general_f_half}`).

## Main declarations

- `Papers.arxiv_2202_07324.semiInfiniteMesh`,
  `Papers.arxiv_2202_07324.IsSemiInfiniteDefectMedium`: uniform interface mesh and semi-infinite
  two-medium interface predicate.
- `Papers.arxiv_2202_07324.semiInfiniteDefect_transfer_forward`,
  `Papers.arxiv_2202_07324.semiInfiniteDefect_transfer_backward`,
  `Papers.arxiv_2202_07324.semiInfiniteDefect_discrete_eq1`,
  `Papers.arxiv_2202_07324.semiInfiniteDefect_discrete_eq2`: interface transfer and discrete
  difference equations (`\eqref{eq:transfer_half_left}`–`\eqref{eq:discrete_half2}`).
- `Papers.arxiv_2202_07324.not_mem_blochSpectrum_of_semiInfiniteDefect_localized`,
  `Papers.arxiv_2202_07324.thm_localised_half_necessity`,
  `Papers.arxiv_2202_07324.thm_localised_half_sufficiency`: Theorem 3.
- `Papers.arxiv_2202_07324.cor_eigenval_decay_half`: Corollary 2.
- `Papers.arxiv_2202_07324.semiInfiniteDefect_equalDiag_modal_identities`,
  `Papers.arxiv_2202_07324.thm_HFH_envelope_half`,
  `Papers.arxiv_2202_07324.thm_HFH_envelope_half_of_coupled_ode`: Theorem 4.

## Source correspondence

- `SSH_HFH-arXiv.tex`, Section 3 (,
  lines 579–738):
  - Problem setting (lines 583–605): `semiInfiniteMesh`, `IsSemiInfiniteDefectMedium`.
  - Equations `\eqref{eq:transfer_half_left}` and `\eqref{eq:transfer_half_right}` (lines 616–627):
    `semiInfiniteDefect_transfer_forward`, `semiInfiniteDefect_transfer_backward`.
  - Theorem 3 (, lines 631–640):
    `not_mem_blochSpectrum_of_semiInfiniteDefect_localized`, `thm_localised_half_necessity`,
    `thm_localised_half_sufficiency`.
  - Corollary 2 (, lines 644–654): `cor_eigenval_decay_half`.
  - Equations `\eqref{eq:discrete_half1}` and `\eqref{eq:discrete_half2}` (lines 704–714):
    `semiInfiniteDefect_discrete_eq1`, `semiInfiniteDefect_discrete_eq2`.
  - Theorem 4 (, lines 723–738): `thm_HFH_envelope_half`,
    `thm_HFH_envelope_half_of_coupled_ode`.

## Formalization notes

- In `SSH_HFH-arXiv.tex` (`arXiv:2202.07324v2`), lines 731–738 in
  the proof of  display swapped boundary values `g(0)` in `f(\eta)`
  and `f(0)` in `g(\eta)`; see `coupledPointSource_printed_swap_ne` in `DistributionalODE`. The
  consistency condition `\T_f = \frac{1}{2}\sqrt{(P_0)_{12}(P_0)_{21}}` and Theorem 4 itself are
  unaffected.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2202_07324

/-! ### 1. Uniform Interface Mesh and Semi-Infinite Defect Media -/

section SemiInfiniteMedium

/-- Uniform mesh `x_n = x₀ + n h` (`n ∈ ℤ`) centered at the interface point `x₀` with step `h`. -/
@[expose] def semiInfiniteMesh (x₀ h : ℝ) (n : ℤ) : ℝ :=
  x₀ + (n : ℝ) * h

/-- Definitional unfolding of `Papers.arxiv_2202_07324.semiInfiniteMesh`. -/
theorem semiInfiniteMesh_def (x₀ h : ℝ) (n : ℤ) :
    semiInfiniteMesh x₀ h n = x₀ + (n : ℝ) * h := rfl

@[simp, grind =]
theorem semiInfiniteMesh_zero (x₀ h : ℝ) :
    semiInfiniteMesh x₀ h 0 = x₀ := by
  simp [semiInfiniteMesh_def]

@[simp, grind =]
theorem semiInfiniteMesh_add_one (x₀ h : ℝ) (n : ℤ) :
    semiInfiniteMesh x₀ h (n + 1) = semiInfiniteMesh x₀ h n + h := by
  simp only [semiInfiniteMesh_def, Int.cast_add, Int.cast_one]; ring

@[simp]
theorem semiInfiniteMesh_sub_one (x₀ h : ℝ) (n : ℤ) :
    semiInfiniteMesh x₀ h (n - 1) = semiInfiniteMesh x₀ h n - h := by
  simp only [semiInfiniteMesh_def, Int.cast_sub, Int.cast_one]; ring

/-- Evaluation of `semiInfiniteMesh` at nonnegative integer indices `n : ℕ`. -/
theorem semiInfiniteMesh_natCast (x₀ h : ℝ) (n : ℕ) :
    semiInfiniteMesh x₀ h (n : ℤ) = x₀ + (n : ℝ) * h := by
  simp [semiInfiniteMesh_def]

/-- Evaluation of `semiInfiniteMesh` at nonpositive integer indices `-(n : ℤ)` (`n : ℕ`). -/
theorem semiInfiniteMesh_neg_natCast (x₀ h : ℝ) (n : ℕ) :
    semiInfiniteMesh x₀ h (-(n : ℤ)) = x₀ - (n : ℝ) * h := by
  simp only [semiInfiniteMesh_def, Int.cast_neg, Int.cast_natCast]; ring

/-- A medium with a semi-infinite interface at `x₀` and cell step `h` joins two periodic symmetric
media `(c_A, h)` on `x < x₀` (`n < 0`) and `(c_B, h)` on `x > x₀` (`0 ≤ n`). -/
@[expose] def IsSemiInfiniteDefectMedium (c c_A c_B : ℝ → ℝ) (x₀ h : ℝ) : Prop :=
  IsPeriodicSymmetricMedium c_A h ∧ IsPeriodicSymmetricMedium c_B h ∧
    IsInvSqLocIntegrable c ∧ (∀ᵐ x, c x ≠ 0) ∧
    (∀ n : ℤ, n < 0 → ∀ᵐ t ∂volume.restrict (Ioo 0 h),
      (c (semiInfiniteMesh x₀ h n + t))⁻¹ ^ 2 = (c_A t)⁻¹ ^ 2) ∧
    (∀ n : ℤ, 0 ≤ n → ∀ᵐ t ∂volume.restrict (Ioo 0 h),
      (c (semiInfiniteMesh x₀ h n + t))⁻¹ ^ 2 = (c_B t)⁻¹ ^ 2)

/-- Characterization of `Papers.arxiv_2202_07324.IsSemiInfiniteDefectMedium`. -/
@[simp, grind =]
theorem isSemiInfiniteDefectMedium_iff (c c_A c_B : ℝ → ℝ) (x₀ h : ℝ) :
    IsSemiInfiniteDefectMedium c c_A c_B x₀ h ↔
      IsPeriodicSymmetricMedium c_A h ∧ IsPeriodicSymmetricMedium c_B h ∧
        IsInvSqLocIntegrable c ∧ (∀ᵐ x, c x ≠ 0) ∧
        (∀ n : ℤ, n < 0 → ∀ᵐ t ∂volume.restrict (Ioo 0 h),
          (c (semiInfiniteMesh x₀ h n + t))⁻¹ ^ 2 = (c_A t)⁻¹ ^ 2) ∧
        (∀ n : ℤ, 0 ≤ n → ∀ᵐ t ∂volume.restrict (Ioo 0 h),
          (c (semiInfiniteMesh x₀ h n + t))⁻¹ ^ 2 = (c_B t)⁻¹ ^ 2) := Iff.rfl

/-- On any cell `[x_n, x_{n+1}]` with `n < 0`, the transfer matrix equals `T_A(ω)`. -/
theorem IsSemiInfiniteDefectMedium.transfer_cell_left {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) (ω : ℝ) {n : ℤ} (hn : n < 0) :
    helmholtzTransferMatrix c ω (semiInfiniteMesh x₀ h n) (semiInfiniteMesh x₀ h (n + 1)) =
      helmholtzTransferMatrix c_A ω 0 h := by
  have hper := hmed.2.2.2.2.1 n hn
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hper
  have hshift := helmholtzTransferMatrix_shift hmed.2.2.1 hmed.1.2.1 ω
    (semiInfiniteMesh x₀ h n) hmed.1.1.le
    (hper.mono fun t ht ↦ by simpa only [add_comm t (semiInfiniteMesh x₀ h n)] using ht)
  rwa [show 0 + semiInfiniteMesh x₀ h n = semiInfiniteMesh x₀ h n from zero_add _,
    show h + semiInfiniteMesh x₀ h n = semiInfiniteMesh x₀ h (n + 1) by
      rw [semiInfiniteMesh_add_one]; ring] at hshift

/-- On any cell `[x_n, x_{n+1}]` with `0 ≤ n`, the transfer matrix equals `T_B(ω)`. -/
theorem IsSemiInfiniteDefectMedium.transfer_cell_right {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) (ω : ℝ) {n : ℤ} (hn : 0 ≤ n) :
    helmholtzTransferMatrix c ω (semiInfiniteMesh x₀ h n) (semiInfiniteMesh x₀ h (n + 1)) =
      helmholtzTransferMatrix c_B ω 0 h := by
  have hper := hmed.2.2.2.2.2 n hn
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hper
  have hshift := helmholtzTransferMatrix_shift hmed.2.2.1 hmed.2.1.2.1 ω
    (semiInfiniteMesh x₀ h n) hmed.2.1.1.le
    (hper.mono fun t ht ↦ by simpa only [add_comm t (semiInfiniteMesh x₀ h n)] using ht)
  rwa [show 0 + semiInfiniteMesh x₀ h n = semiInfiniteMesh x₀ h n from zero_add _,
    show h + semiInfiniteMesh x₀ h n = semiInfiniteMesh x₀ h (n + 1) by
      rw [semiInfiniteMesh_add_one]; ring] at hshift

/-- Backward cell transfer matrix from `x_n` to `x_{n-1}` for `n ≤ 0`: equals `S T_A(ω) S`. -/
theorem IsSemiInfiniteDefectMedium.transfer_cell_left_back {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) (ω : ℝ) {n : ℤ} (hn : n ≤ 0) :
    helmholtzTransferMatrix c ω (semiInfiniteMesh x₀ h n) (semiInfiniteMesh x₀ h (n - 1)) =
      helmholtzSymmetryMat * helmholtzTransferMatrix c_A ω 0 h * helmholtzSymmetryMat := by
  have hfwd := hmed.transfer_cell_left ω (by omega : n - 1 < 0)
  rw [sub_add_cancel] at hfwd
  rw [helmholtzTransferMatrix_inv hmed.2.2.1, hfwd, (hmed.1.transfer_symm_rel ω).1]

/-- Backward cell transfer matrix from `x_n` to `x_{n-1}` for `0 < n`: equals `S T_B(ω) S`. -/
theorem IsSemiInfiniteDefectMedium.transfer_cell_right_back {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) (ω : ℝ) {n : ℤ} (hn : 0 < n) :
    helmholtzTransferMatrix c ω (semiInfiniteMesh x₀ h n) (semiInfiniteMesh x₀ h (n - 1)) =
      helmholtzSymmetryMat * helmholtzTransferMatrix c_B ω 0 h * helmholtzSymmetryMat := by
  have hfwd := hmed.transfer_cell_right ω (by omega : 0 ≤ n - 1)
  rw [sub_add_cancel] at hfwd
  rw [helmholtzTransferMatrix_inv hmed.2.2.1, hfwd, (hmed.2.1.transfer_symm_rel ω).1]

end SemiInfiniteMedium

/-! ### 2. Interface Transfer Equations and Discrete Difference Equations -/

section InterfaceTransfer

/-- Forward one-step transfer relation `\eqref{eq:transfer_half_left}` for all `n : ℤ`. -/
theorem semiInfiniteDefect_transfer_forward {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) {ω : ℂ} (hω : ω.im = 0)
    {u v : ℝ → ℂ} (hsol : IsHelmholtzSol c ω u v) (n : ℤ) :
    (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h (n + 1))
      else v (semiInfiniteMesh x₀ h (n + 1))) =
      (if 0 ≤ n then (helmholtzTransferMatrix c_B ω.re 0 h).map Complex.ofReal
       else (helmholtzTransferMatrix c_A ω.re 0 h).map Complex.ofReal) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h n)
          else v (semiInfiniteMesh x₀ h n)) := by
  rw [hsol.helmholtzTransferMatrix_map_ofReal_mulVec hmed.2.2.1 hω
    (semiInfiniteMesh x₀ h n) (semiInfiniteMesh x₀ h (n + 1))]
  split_ifs with hn
  · rw [hmed.transfer_cell_right ω.re hn]
  · rw [hmed.transfer_cell_left ω.re (not_le.mp hn)]

/-- Backward one-step transfer relation `\eqref{eq:transfer_half_right}` for all `n : ℤ`. -/
theorem semiInfiniteDefect_transfer_backward {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) {ω : ℂ} (hω : ω.im = 0)
    {u v : ℝ → ℂ} (hsol : IsHelmholtzSol c ω u v) (n : ℤ) :
    (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h (n - 1))
      else v (semiInfiniteMesh x₀ h (n - 1))) =
      (if 0 < n then
        (helmholtzSymmetryMat * helmholtzTransferMatrix c_B ω.re 0 h *
          helmholtzSymmetryMat).map Complex.ofReal
       else
        (helmholtzSymmetryMat * helmholtzTransferMatrix c_A ω.re 0 h *
          helmholtzSymmetryMat).map Complex.ofReal) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h n)
          else v (semiInfiniteMesh x₀ h n)) := by
  rw [hsol.helmholtzTransferMatrix_map_ofReal_mulVec hmed.2.2.1 hω
    (semiInfiniteMesh x₀ h n) (semiInfiniteMesh x₀ h (n - 1))]
  split_ifs with hn
  · rw [hmed.transfer_cell_right_back ω.re hn]
  · rw [hmed.transfer_cell_left_back ω.re (not_lt.mp hn)]

/-- Iterated forward propagation on the right half-lattice `x_n` (`n : ℕ`) by powers of `T_B`. -/
theorem semiInfiniteDefect_transfer_pow_right {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) {ω : ℂ} (hω : ω.im = 0)
    {u v : ℝ → ℂ} (hsol : IsHelmholtzSol c ω u v) (n : ℕ) :
    (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h (n : ℤ))
      else v (semiInfiniteMesh x₀ h (n : ℤ))) =
      (((helmholtzTransferMatrix c_B ω.re 0 h).map Complex.ofReal) ^ n) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then u x₀ else v x₀) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep := semiInfiniteDefect_transfer_forward hmed hω hsol (k : ℤ)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.cast_nonneg k) h] at hstep
    simpa only [Nat.cast_add, Nat.cast_one, pow_succ', ← Matrix.mulVec_mulVec, ih] using hstep

/-- Iterated backward propagation on the left half-lattice `x_{-n}` (`n : ℕ`) by `S T_A S`. -/
theorem semiInfiniteDefect_transfer_pow_left {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) {ω : ℂ} (hω : ω.im = 0)
    {u v : ℝ → ℂ} (hsol : IsHelmholtzSol c ω u v) (n : ℕ) :
    (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h (-(n : ℤ)))
      else v (semiInfiniteMesh x₀ h (-(n : ℤ)))) =
      (((helmholtzSymmetryMat * helmholtzTransferMatrix c_A ω.re 0 h *
          helmholtzSymmetryMat).map Complex.ofReal) ^ n) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then u x₀ else v x₀) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep := semiInfiniteDefect_transfer_backward hmed hω hsol (-(k : ℤ))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h
      (not_lt.mpr (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg k)))] at hstep
    rw [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at hstep
    simpa only [pow_succ', ← Matrix.mulVec_mulVec, ih] using hstep

private lemma matrix_map_ofReal_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma symmetry_mul_conj_add (M : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℂ) :
    M.map Complex.ofReal *ᵥ w +
      (helmholtzSymmetryMat * (helmholtzSymmetryMat * M * helmholtzSymmetryMat)).map
        Complex.ofReal *ᵥ w =
      ((2 : ℝ) • M).map Complex.ofReal *ᵥ (fun i : Fin 2 ↦ if i = 0 then w 0 else 0) := by
  rw [← Matrix.mul_assoc helmholtzSymmetryMat, ← Matrix.mul_assoc helmholtzSymmetryMat,
    helmholtzSymmetryMat_sq, Matrix.one_mul]
  ext i; fin_cases i <;>
    simp [helmholtzSymmetryMat_def, Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_two] <;> ring

private lemma symmetry_mul_conj_sub (M : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℂ) :
    M.map Complex.ofReal *ᵥ w -
      (helmholtzSymmetryMat * (helmholtzSymmetryMat * M * helmholtzSymmetryMat)).map
        Complex.ofReal *ᵥ w =
      ((2 : ℝ) • M).map Complex.ofReal *ᵥ (fun i : Fin 2 ↦ if i = 0 then 0 else w 1) := by
  rw [← Matrix.mul_assoc helmholtzSymmetryMat, ← Matrix.mul_assoc helmholtzSymmetryMat,
    helmholtzSymmetryMat_sq, Matrix.one_mul]
  ext i; fin_cases i <;>
    simp [helmholtzSymmetryMat_def, Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_two] <;> ring

/-- First discrete interface equation `\eqref{eq:discrete_half1}` for all `n : ℤ`. -/
theorem semiInfiniteDefect_discrete_eq1 {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) {ω : ℂ} (hω : ω.im = 0)
    {u v : ℝ → ℂ} (hsol : IsHelmholtzSol c ω u v) {ε : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : ε • P = helmholtzTransferMatrix c_B ω.re 0 h - helmholtzTransferMatrix c_A ω.re 0 h)
    (n : ℤ) :
    (fun i : Fin 2 ↦
      if i = 0 then u (semiInfiniteMesh x₀ h (n + 1)) + u (semiInfiniteMesh x₀ h (n - 1))
      else v (semiInfiniteMesh x₀ h (n + 1)) - v (semiInfiniteMesh x₀ h (n - 1))) =
      (((2 : ℝ) • helmholtzTransferMatrix c_A ω.re 0 h).map Complex.ofReal) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h n) else 0) +
      (if 0 < n then (((2 * ε) • P).map Complex.ofReal) else 0) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h n) else 0) +
      (if n = 0 then ((ε • P).map Complex.ofReal) else 0) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h n)
          else v (semiInfiniteMesh x₀ h n)) := by
  set T_A := helmholtzTransferMatrix c_A ω.re 0 h
  set T_B := helmholtzTransferMatrix c_B ω.re 0 h
  set w : Fin 2 → ℂ := fun i ↦ if i = 0 then u (semiInfiniteMesh x₀ h n)
    else v (semiInfiniteMesh x₀ h n)
  have hw0 : w 0 = u (semiInfiniteMesh x₀ h n) := rfl
  have hTB : T_B = T_A + ε • P := eq_add_of_sub_eq' hP.symm
  have hlhs : (fun i : Fin 2 ↦
      if i = 0 then u (semiInfiniteMesh x₀ h (n + 1)) + u (semiInfiniteMesh x₀ h (n - 1))
      else v (semiInfiniteMesh x₀ h (n + 1)) - v (semiInfiniteMesh x₀ h (n - 1))) =
      (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h (n + 1))
        else v (semiInfiniteMesh x₀ h (n + 1))) +
      (helmholtzSymmetryMat.map Complex.ofReal) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h (n - 1))
          else v (semiInfiniteMesh x₀ h (n - 1))) := by
    ext i; fin_cases i <;> simp [helmholtzSymmetryMat_map_ofReal_mulVec, sub_eq_add_neg]
  rw [hlhs, semiInfiniteDefect_transfer_forward hmed hω hsol n,
    semiInfiniteDefect_transfer_backward hmed hω hsol n, Matrix.mulVec_mulVec]
  change (if 0 ≤ n then T_B.map Complex.ofReal else T_A.map Complex.ofReal) *ᵥ w +
    (helmholtzSymmetryMat.map Complex.ofReal *
      (if 0 < n then (helmholtzSymmetryMat * T_B * helmholtzSymmetryMat).map Complex.ofReal
       else (helmholtzSymmetryMat * T_A * helmholtzSymmetryMat).map Complex.ofReal)) *ᵥ w = _
  rcases lt_trichotomy n 0 with hn_lt | rfl | hn_gt
  · split_ifs <;> try omega
    simp only [Matrix.zero_mulVec, add_zero, ← matrix_map_ofReal_mul]
    simpa only [hw0] using symmetry_mul_conj_add T_A w
  · split_ifs <;> try omega
    simp only [Matrix.zero_mulVec, add_zero, ← matrix_map_ofReal_mul]
    rw [hTB, Matrix.map_add _ Complex.ofReal_add, Matrix.add_mulVec, add_assoc,
      add_comm ((ε • P).map Complex.ofReal *ᵥ w), ← add_assoc]
    congr 1; simpa only [hw0] using symmetry_mul_conj_add T_A w
  · split_ifs <;> try omega
    simp only [Matrix.zero_mulVec, add_zero, ← matrix_map_ofReal_mul]
    rw [symmetry_mul_conj_add T_B w, hw0, hTB, smul_add, smul_smul,
      Matrix.map_add _ Complex.ofReal_add, Matrix.add_mulVec]

/-- Second discrete interface equation `\eqref{eq:discrete_half2}` for all `n : ℤ`. -/
theorem semiInfiniteDefect_discrete_eq2 {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) {ω : ℂ} (hω : ω.im = 0)
    {u v : ℝ → ℂ} (hsol : IsHelmholtzSol c ω u v) {ε : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : ε • P = helmholtzTransferMatrix c_B ω.re 0 h - helmholtzTransferMatrix c_A ω.re 0 h)
    (n : ℤ) :
    (fun i : Fin 2 ↦
      if i = 0 then u (semiInfiniteMesh x₀ h (n + 1)) - u (semiInfiniteMesh x₀ h (n - 1))
      else v (semiInfiniteMesh x₀ h (n + 1)) + v (semiInfiniteMesh x₀ h (n - 1))) =
      (((2 : ℝ) • helmholtzTransferMatrix c_A ω.re 0 h).map Complex.ofReal) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then 0 else v (semiInfiniteMesh x₀ h n)) +
      (if 0 < n then (((2 * ε) • P).map Complex.ofReal) else 0) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then 0 else v (semiInfiniteMesh x₀ h n)) +
      (if n = 0 then ((ε • P).map Complex.ofReal) else 0) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h n)
          else v (semiInfiniteMesh x₀ h n)) := by
  set T_A := helmholtzTransferMatrix c_A ω.re 0 h
  set T_B := helmholtzTransferMatrix c_B ω.re 0 h
  set w : Fin 2 → ℂ := fun i ↦ if i = 0 then u (semiInfiniteMesh x₀ h n)
    else v (semiInfiniteMesh x₀ h n)
  have hw1 : w 1 = v (semiInfiniteMesh x₀ h n) := rfl
  have hTB : T_B = T_A + ε • P := eq_add_of_sub_eq' hP.symm
  have hlhs : (fun i : Fin 2 ↦
      if i = 0 then u (semiInfiniteMesh x₀ h (n + 1)) - u (semiInfiniteMesh x₀ h (n - 1))
      else v (semiInfiniteMesh x₀ h (n + 1)) + v (semiInfiniteMesh x₀ h (n - 1))) =
      (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h (n + 1))
        else v (semiInfiniteMesh x₀ h (n + 1))) -
      (helmholtzSymmetryMat.map Complex.ofReal) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h (n - 1))
          else v (semiInfiniteMesh x₀ h (n - 1))) := by
    ext i; fin_cases i <;> simp [helmholtzSymmetryMat_map_ofReal_mulVec, sub_neg_eq_add]
  rw [hlhs, semiInfiniteDefect_transfer_forward hmed hω hsol n,
    semiInfiniteDefect_transfer_backward hmed hω hsol n, Matrix.mulVec_mulVec]
  change (if 0 ≤ n then T_B.map Complex.ofReal else T_A.map Complex.ofReal) *ᵥ w -
    (helmholtzSymmetryMat.map Complex.ofReal *
      (if 0 < n then (helmholtzSymmetryMat * T_B * helmholtzSymmetryMat).map Complex.ofReal
       else (helmholtzSymmetryMat * T_A * helmholtzSymmetryMat).map Complex.ofReal)) *ᵥ w = _
  rcases lt_trichotomy n 0 with hn_lt | rfl | hn_gt
  · split_ifs <;> try omega
    simp only [Matrix.zero_mulVec, add_zero, ← matrix_map_ofReal_mul]
    simpa only [hw1] using symmetry_mul_conj_sub T_A w
  · split_ifs <;> try omega
    simp only [Matrix.zero_mulVec, add_zero, ← matrix_map_ofReal_mul]
    rw [hTB, Matrix.map_add _ Complex.ofReal_add, Matrix.add_mulVec, add_sub_right_comm]
    congr 1; simpa only [hw1] using symmetry_mul_conj_sub T_A w
  · split_ifs <;> try omega
    simp only [Matrix.zero_mulVec, add_zero, ← matrix_map_ofReal_mul]
    rw [symmetry_mul_conj_sub T_B w, hw1, hTB, smul_add, smul_smul,
      Matrix.map_add _ Complex.ofReal_add, Matrix.add_mulVec]

end InterfaceTransfer

/-! ### 3. Theorem 3 and Corollary 2 -/

section LocalizedModesHalf

private def vecOfReal (v : Fin 2 → ℝ) : Fin 2 → ℂ := fun i ↦ (v i : ℂ)

@[simp] private lemma vecOfReal_apply (v : Fin 2 → ℝ) (i : Fin 2) :
    vecOfReal v i = (v i : ℂ) := rfl

private lemma vecOfReal_smul (a : ℝ) (v : Fin 2 → ℝ) :
    vecOfReal (a • v) = (a : ℂ) • vecOfReal v := by
  ext i; simp

private lemma complex_mulVec_ofReal_eigenvector {M : Matrix (Fin 2) (Fin 2) ℝ} {lam : ℝ}
    {v : Fin 2 → ℝ} (hv : M *ᵥ v = lam • v) :
    (M.map Complex.ofReal) *ᵥ vecOfReal v = (lam : ℂ) • vecOfReal v := by
  ext i; have hvi := congrFun hv i
  fin_cases i <;>
    simpa [vecOfReal, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.ofReal_sum,
      Complex.ofReal_mul] using congrArg Complex.ofReal hvi

private lemma complex_pow_mulVec_ofReal_eigenvector {M : Matrix (Fin 2) (Fin 2) ℝ} {lam : ℝ}
    {v : Fin 2 → ℝ} (hv : M *ᵥ v = lam • v) (n : ℕ) :
    ((M.map Complex.ofReal) ^ n) *ᵥ vecOfReal v = ((lam ^ n : ℝ) : ℂ) • vecOfReal v := by
  have hvC := complex_mulVec_ofReal_eigenvector hv
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hvC, smul_smul, pow_succ']
    congr 1; push_cast; ring

private lemma hyperbolic_eigenbasis_decomp {v1 v2 : Fin 2 → ℝ}
    (hdet : v1 0 * v2 1 - v1 1 * v2 0 ≠ 0) (w : Fin 2 → ℂ) :
    let Δ : ℂ := ((v1 0 * v2 1 - v1 1 * v2 0 : ℝ) : ℂ)
    let c1 : ℂ := (w 0 * (v2 1 : ℂ) - w 1 * (v2 0 : ℂ)) / Δ
    let c2 : ℂ := ((v1 0 : ℂ) * w 1 - (v1 1 : ℂ) * w 0) / Δ
    w = c1 • vecOfReal v1 + c2 • vecOfReal v2 := by
  intro Δ c1 c2
  have hΔ : Δ ≠ 0 := Complex.ofReal_ne_zero.mpr hdet
  ext i; fin_cases i
  · change w 0 = c1 * (v1 0 : ℂ) + c2 * (v2 0 : ℂ)
    simp only [c1, c2]; field_simp [hΔ]; simp only [Δ, Complex.ofReal_sub, Complex.ofReal_mul]; ring
  · change w 1 = c1 * (v1 1 : ℂ) + c2 * (v2 1 : ℂ)
    simp only [c1, c2]; field_simp [hΔ]; simp only [Δ, Complex.ofReal_sub, Complex.ofReal_mul]; ring

private lemma hyperbolic_coeff_two_eq_zero_of_tendsto_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    {lam1 lam2 : ℝ} {v1 v2 : Fin 2 → ℝ} (h1 : |lam1| < 1) (h2 : 1 < |lam2|)
    (hv1 : M *ᵥ v1 = lam1 • v1) (hv2 : M *ᵥ v2 = lam2 • v2)
    (hdet : v1 0 * v2 1 - v1 1 * v2 0 ≠ 0) {w : Fin 2 → ℂ}
    (htend : Tendsto (fun n : ℕ ↦ ((M.map Complex.ofReal) ^ n) *ᵥ w) atTop (𝓝 0)) :
    (v1 0 : ℂ) * w 1 - (v1 1 : ℂ) * w 0 = 0 ∧ ∃ c1 : ℂ, w = c1 • vecOfReal v1 := by
  let Δ : ℂ := ((v1 0 * v2 1 - v1 1 * v2 0 : ℝ) : ℂ)
  let c1 : ℂ := (w 0 * (v2 1 : ℂ) - w 1 * (v2 0 : ℂ)) / Δ
  let c2 : ℂ := ((v1 0 : ℂ) * w 1 - (v1 1 : ℂ) * w 0) / Δ
  have hΔ : Δ ≠ 0 := Complex.ofReal_ne_zero.mpr hdet
  have hdecomp : w = c1 • vecOfReal v1 + c2 • vecOfReal v2 :=
    hyperbolic_eigenbasis_decomp hdet w
  have hpow_w : ∀ n : ℕ, ((M.map Complex.ofReal) ^ n) *ᵥ w =
      (c1 * ((lam1 ^ n : ℝ) : ℂ)) • vecOfReal v1 +
      (c2 * ((lam2 ^ n : ℝ) : ℂ)) • vecOfReal v2 := fun n ↦ by
    calc ((M.map Complex.ofReal) ^ n) *ᵥ w
        = ((M.map Complex.ofReal) ^ n) *ᵥ (c1 • vecOfReal v1) +
          ((M.map Complex.ofReal) ^ n) *ᵥ (c2 • vecOfReal v2) := by
            conv_lhs => rw [hdecomp]; rw [Matrix.mulVec_add]
      _ = (c1 * ((lam1 ^ n : ℝ) : ℂ)) • vecOfReal v1 +
          (c2 * ((lam2 ^ n : ℝ) : ℂ)) • vecOfReal v2 := by
            rw [Matrix.mulVec_smul, Matrix.mulVec_smul,
              complex_pow_mulVec_ofReal_eigenvector hv1,
              complex_pow_mulVec_ofReal_eigenvector hv2, smul_smul, smul_smul]
  have hlim1 : Tendsto (fun n : ℕ ↦ (c1 * ((lam1 ^ n : ℝ) : ℂ)) • vecOfReal v1)
      atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun n : ℕ ↦ ((lam1 ^ n : ℝ) : ℂ)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa only [Complex.norm_real, Real.norm_eq_abs, abs_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg lam1) h1)
    simpa only [mul_zero, zero_smul] using
      ((tendsto_const_nhds.mul hpow0).smul_const (vecOfReal v1))
  have hlim2 : Tendsto (fun n : ℕ ↦ (c2 * ((lam2 ^ n : ℝ) : ℂ)) • vecOfReal v2)
      atTop (𝓝 0) := by
    have hsub : ∀ n : ℕ, ((M.map Complex.ofReal) ^ n) *ᵥ w -
        (c1 * ((lam1 ^ n : ℝ) : ℂ)) • vecOfReal v1 =
        (c2 * ((lam2 ^ n : ℝ) : ℂ)) • vecOfReal v2 := fun n ↦ by rw [hpow_w n, add_sub_cancel_left]
    simp_rw [← hsub]; simpa only [sub_self] using htend.sub hlim1
  have hv2_ne : vecOfReal v2 ≠ 0 := fun hc ↦ hdet (by
    simp [Complex.ofReal_eq_zero.mp (congrFun hc 0), Complex.ofReal_eq_zero.mp (congrFun hc 1)])
  have hc2 : c2 = 0 := by
    by_contra hc2_ne
    have hpos : 0 < ‖c2‖ * ‖vecOfReal v2‖ :=
      mul_pos (norm_pos_iff.mpr hc2_ne) (norm_pos_iff.mpr hv2_ne)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim2.norm) (‖c2‖ * ‖vecOfReal v2‖) hpos
    have hN0 := hN N le_rfl
    rw [norm_zero, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_pow] at hN0
    have hge : 1 ≤ |lam2| ^ N := one_le_pow₀ h2.le
    have hmul : ‖c2‖ * ‖vecOfReal v2‖ ≤ ‖c2‖ * |lam2| ^ N * ‖vecOfReal v2‖ := by
      calc ‖c2‖ * ‖vecOfReal v2‖ = ‖c2‖ * 1 * ‖vecOfReal v2‖ := by ring
        _ ≤ ‖c2‖ * |lam2| ^ N * ‖vecOfReal v2‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hge (norm_nonneg _)) (norm_nonneg _)
    linarith
  refine ⟨(div_eq_zero_iff.mp hc2).resolve_right hΔ, c1, ?_⟩
  rw [hdecomp, hc2, zero_smul, add_zero]

private lemma symmetry_conj_eigenvector {M : Matrix (Fin 2) (Fin 2) ℝ} {lam : ℝ}
    {v : Fin 2 → ℝ} (hv : M *ᵥ v = lam • v) :
    (helmholtzSymmetryMat * M * helmholtzSymmetryMat) *ᵥ (helmholtzSymmetryMat *ᵥ v) =
      lam • (helmholtzSymmetryMat *ᵥ v) := by
  calc (helmholtzSymmetryMat * M * helmholtzSymmetryMat) *ᵥ (helmholtzSymmetryMat *ᵥ v)
      = helmholtzSymmetryMat *ᵥ
          (M *ᵥ ((helmholtzSymmetryMat * helmholtzSymmetryMat) *ᵥ v)) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = lam • (helmholtzSymmetryMat *ᵥ v) := by
        rw [helmholtzSymmetryMat_sq, Matrix.one_mulVec, hv, Matrix.mulVec_smul]

private lemma eigenvector_fst_ne_zero_of_not_mem_blochSpectrum {c₀ : ℝ → ℝ} {h ω lam : ℝ}
    {v : Fin 2 → ℝ} (hmed : IsPeriodicSymmetricMedium c₀ h) (hω : ω ∉ blochSpectrum c₀ h)
    (hv_ne : v ≠ 0) (hv : helmholtzTransferMatrix c₀ ω 0 h *ᵥ v = lam • v) :
    v 0 ≠ 0 := by
  intro hv0
  have hv1 : v 1 ≠ 0 := fun h1 ↦ hv_ne (by ext i; fin_cases i <;> simp [hv0, h1])
  set T := helmholtzTransferMatrix c₀ ω 0 h
  have hrow0 := congrFun hv 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0, mul_zero, zero_add,
    Pi.smul_apply, smul_eq_mul] at hrow0
  have hT01 : T 0 1 = 0 := (mul_eq_zero.mp hrow0).resolve_right hv1
  have hdiag : T 0 0 = T 1 1 := (hmed.transfer_symm_rel ω).2.2
  have hdet : T 0 0 * T 1 1 - T 0 1 * T 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using det_helmholtzTransferMatrix hmed.2.1 ω 0 h
  rw [hT01, zero_mul, sub_zero, ← hdiag, ← sq] at hdet
  have htr : |T.trace| ≤ 2 := by
    rw [Matrix.trace_fin_two, ← hdiag, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rcases sq_eq_one_iff.mp hdet with h0 | h0 <;> simp [h0]
  exact hω ((mem_blochSpectrum_iff_abs_trace_le_two hmed.2.1 h ω).mpr htr)

private lemma stateAt_zero_ne_zero_of_localized {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) {ω : ℂ} {u v : ℝ → ℂ}
    (hloc : IsHelmholtzLocalizedSol c ω u v) :
    (fun i : Fin 2 ↦ if i = 0 then u x₀ else v x₀) ≠ 0 := by
  have hω : ω.im = 0 := hloc.im_eq_zero hmed.2.2.1 hmed.2.2.2.1
  intro hw; obtain ⟨x, hx⟩ := hloc.2.1
  have hprop := hloc.1.helmholtzTransferMatrix_map_ofReal_mulVec hmed.2.2.1 hω x₀ x
  rw [hw, Matrix.mulVec_zero] at hprop
  rcases hx with hu | hv
  · exact hu (by simpa using congrFun hprop 0)
  · exact hv (by simpa using congrFun hprop 1)

private lemma tendsto_transfer_pow_right_of_localized {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) {ω : ℂ} {u v : ℝ → ℂ}
    (hloc : IsHelmholtzLocalizedSol c ω u v) :
    Tendsto (fun n : ℕ ↦
      (((helmholtzTransferMatrix c_B ω.re 0 h).map Complex.ofReal) ^ n) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then u x₀ else v x₀)) atTop (𝓝 0) := by
  have hω : ω.im = 0 := hloc.im_eq_zero hmed.2.2.1 hmed.2.2.2.1
  have hx_top : Tendsto (fun n : ℕ ↦ semiInfiniteMesh x₀ h (n : ℤ)) atTop atTop := by
    simp_rw [semiInfiniteMesh_natCast]
    exact tendsto_atTop_add_const_left atTop x₀
      (tendsto_natCast_atTop_atTop.atTop_mul_const hmed.2.1.1)
  have hconv : ∀ n : ℕ, (((helmholtzTransferMatrix c_B ω.re 0 h).map Complex.ofReal) ^ n) *ᵥ
      (fun i : Fin 2 ↦ if i = 0 then u x₀ else v x₀) =
      fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h (n : ℤ))
        else v (semiInfiniteMesh x₀ h (n : ℤ)) := fun n ↦
    (semiInfiniteDefect_transfer_pow_right hmed hω hloc.1 n).symm
  simp_rw [hconv]
  exact tendsto_pi_nhds.mpr fun i ↦ by
    fin_cases i; exacts [hloc.2.2.1.comp hx_top, hloc.2.2.2.1.comp hx_top]

private lemma tendsto_transfer_pow_left_of_localized {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) {ω : ℂ} {u v : ℝ → ℂ}
    (hloc : IsHelmholtzLocalizedSol c ω u v) :
    Tendsto (fun n : ℕ ↦
      (((helmholtzSymmetryMat * helmholtzTransferMatrix c_A ω.re 0 h *
          helmholtzSymmetryMat).map Complex.ofReal) ^ n) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then u x₀ else v x₀)) atTop (𝓝 0) := by
  have hω : ω.im = 0 := hloc.im_eq_zero hmed.2.2.1 hmed.2.2.2.1
  have hx_bot : Tendsto (fun n : ℕ ↦ semiInfiniteMesh x₀ h (-(n : ℤ))) atTop atBot := by
    have hsub : ∀ n : ℕ, semiInfiniteMesh x₀ h (-(n : ℤ)) = -((n : ℝ) * h) + x₀ := fun n ↦ by
      rw [semiInfiniteMesh_neg_natCast]; ring
    simp_rw [hsub]
    exact tendsto_atBot_add_const_right atTop x₀
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hmed.1.1))
  have hconv : ∀ n : ℕ,
      (((helmholtzSymmetryMat * helmholtzTransferMatrix c_A ω.re 0 h *
          helmholtzSymmetryMat).map Complex.ofReal) ^ n) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then u x₀ else v x₀) =
      fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h (-(n : ℤ)))
        else v (semiInfiniteMesh x₀ h (-(n : ℤ))) := fun n ↦
    (semiInfiniteDefect_transfer_pow_left hmed hω hloc.1 n).symm
  simp_rw [hconv]
  exact tendsto_pi_nhds.mpr fun i ↦ by
    fin_cases i; exacts [hloc.2.2.2.2.1.comp hx_bot, hloc.2.2.2.2.2.comp hx_bot]

private lemma right_eigenvector_eq_smul_left {v1A v1B : Fin 2 → ℝ} (hv1A0 : v1A 0 ≠ 0)
    (hdisp : v1A 1 * v1B 0 + v1A 0 * v1B 1 = 0) :
    v1B = (v1B 0 / v1A 0) • (helmholtzSymmetryMat *ᵥ v1A) := by
  ext i; fin_cases i
  · simp [helmholtzSymmetryMat_mulVec, div_mul_cancel₀ _ hv1A0]
  · simp only [helmholtzSymmetryMat_mulVec, Pi.smul_apply, smul_eq_mul]
    change v1B 1 = (v1B 0 / v1A 0) * (-v1A 1)
    have hrel : -(v1B 0 * v1A 1) = v1B 1 * v1A 0 := by linarith
    rw [div_mul_eq_mul_div, mul_neg, hrel]
    exact (mul_div_cancel_right₀ (v1B 1) hv1A0).symm

private lemma tendsto_mesh_top_of_semiInfinite {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) {ω : ℂ} {u v : ℝ → ℂ}
    (hsol : IsHelmholtzSol c ω u v)
    (hu : Tendsto (fun n : ℕ ↦ u (semiInfiniteMesh x₀ h (n : ℤ))) atTop (𝓝 0))
    (hv : Tendsto (fun n : ℕ ↦ v (semiInfiniteMesh x₀ h (n : ℤ))) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) :=
  tendsto_helmholtzSol_zero_atTop_of_mesh hmed.2.2.1 hsol
    (fun n ↦ by
      rw [semiInfiniteMesh_natCast, semiInfiniteMesh_natCast]; push_cast; linarith [hmed.2.1.1])
    (by
      simp_rw [semiInfiniteMesh_natCast]
      exact tendsto_atTop_add_const_left atTop x₀
        (tendsto_natCast_atTop_atTop.atTop_mul_const hmed.2.1.1))
    (H := h)
    (fun n ↦ by rw [semiInfiniteMesh_natCast, semiInfiniteMesh_natCast]; push_cast; linarith)
    (K := ∫ s in (0 : ℝ)..h, (c_B s)⁻¹ ^ 2)
    (fun n ↦ by
      have hper := hmed.2.2.2.2.2 (n : ℤ) (Nat.cast_nonneg n)
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hper
      have hcmp := intervalIntegral.integral_comp_add_right
        (fun s ↦ (c s)⁻¹ ^ 2) (semiInfiniteMesh x₀ h (n : ℤ)) (a := (0 : ℝ)) (b := h)
      rw [zero_add, add_comm h, ← semiInfiniteMesh_add_one] at hcmp
      have hae : (∫ s in (0 : ℝ)..h, (c (s + semiInfiniteMesh x₀ h (n : ℤ)))⁻¹ ^ 2) =
          ∫ s in (0 : ℝ)..h, (c_B s)⁻¹ ^ 2 :=
        intervalIntegral.integral_congr_ae (by
          have h' := (ae_restrict_iff' measurableSet_Ioc).mp (hper.filter_mono (ae_mono
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)))
          filter_upwards [h'] with s hs hm
          rw [uIoc_of_le hmed.2.1.1.le] at hm; simpa only [add_comm s] using hs hm)
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, ← hcmp, hae])
    hu hv

private lemma tendsto_mesh_bot_of_semiInfinite {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) {ω : ℂ} {u v : ℝ → ℂ}
    (hsol : IsHelmholtzSol c ω u v)
    (hu : Tendsto (fun n : ℕ ↦ u (semiInfiniteMesh x₀ h (-(n : ℤ)))) atTop (𝓝 0))
    (hv : Tendsto (fun n : ℕ ↦ v (semiInfiniteMesh x₀ h (-(n : ℤ)))) atTop (𝓝 0)) :
    Tendsto u atBot (𝓝 0) ∧ Tendsto v atBot (𝓝 0) :=
  tendsto_helmholtzSol_zero_atBot_of_mesh hmed.2.2.1 hsol
    (fun n ↦ by
      rw [semiInfiniteMesh_neg_natCast, semiInfiniteMesh_neg_natCast]
      push_cast; linarith [hmed.1.1])
    (by
      have hsub : ∀ n : ℕ, semiInfiniteMesh x₀ h (-(n : ℤ)) = -((n : ℝ) * h) + x₀ := fun n ↦ by
        rw [semiInfiniteMesh_neg_natCast]; ring
      simp_rw [hsub]
      exact tendsto_atBot_add_const_right atTop x₀
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hmed.1.1)))
    (H := h)
    (fun n ↦ by
      rw [semiInfiniteMesh_neg_natCast, semiInfiniteMesh_neg_natCast]; push_cast; linarith)
    (K := ∫ s in (0 : ℝ)..h, (c_A s)⁻¹ ^ 2)
    (fun n ↦ by
      have hper := hmed.2.2.2.2.1 (-((n + 1 : ℕ) : ℤ)) (by omega)
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hper
      have hcmp := intervalIntegral.integral_comp_add_right
        (fun s ↦ (c s)⁻¹ ^ 2) (semiInfiniteMesh x₀ h (-((n + 1 : ℕ) : ℤ))) (a := (0 : ℝ)) (b := h)
      rw [zero_add, add_comm h, ← semiInfiniteMesh_add_one,
        show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring] at hcmp
      have hae : (∫ s in (0 : ℝ)..h, (c (s + semiInfiniteMesh x₀ h (-((n + 1 : ℕ) : ℤ))))⁻¹ ^ 2) =
          ∫ s in (0 : ℝ)..h, (c_A s)⁻¹ ^ 2 :=
        intervalIntegral.integral_congr_ae (by
          have h' := (ae_restrict_iff' measurableSet_Ioc).mp (hper.filter_mono (ae_mono
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)))
          filter_upwards [h'] with s hs hm
          rw [uIoc_of_le hmed.1.1.le] at hm; simpa only [add_comm s] using hs hm)
      rw [← hcmp, hae])
    hu hv

/-- **Spectral exclusion for semi-infinite defect modes.**
Any localized eigenmode on a semi-infinite interface medium has real frequency `ω.im = 0` lying
outside the Floquet–Bloch spectra of both background periodic media (`ω.re ∉ σ(c_A) ∪ σ(c_B)`). -/
theorem not_mem_blochSpectrum_of_semiInfiniteDefect_localized {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) {ω : ℂ} {u v : ℝ → ℂ}
    (hloc : IsHelmholtzLocalizedSol c ω u v) :
    ω.im = 0 ∧ ω.re ∉ blochSpectrum c_A h ∧ ω.re ∉ blochSpectrum c_B h := by
  have hw₀ := stateAt_zero_ne_zero_of_localized hmed hloc
  have hnotB : ω.re ∉ blochSpectrum c_B h := by
    rw [mem_blochSpectrum_iff_abs_trace_le_two hmed.2.1.2.1, not_le]
    exact two_lt_abs_trace_of_pow_mulVec_tendsto_zero
      (det_helmholtzTransferMatrix hmed.2.1.2.1 ω.re 0 h) hw₀
      (tendsto_transfer_pow_right_of_localized hmed hloc)
  have hnotA : ω.re ∉ blochSpectrum c_A h := by
    rw [mem_blochSpectrum_iff_abs_trace_le_two hmed.1.2.1, not_le]
    let M_A := helmholtzSymmetryMat * helmholtzTransferMatrix c_A ω.re 0 h * helmholtzSymmetryMat
    have hdetA : M_A.det = 1 := by
      simp [M_A, Matrix.det_mul, det_helmholtzTransferMatrix hmed.1.2.1 ω.re 0 h]
    have htrA : M_A.trace = (helmholtzTransferMatrix c_A ω.re 0 h).trace := by
      calc M_A.trace = (helmholtzSymmetryMat * (helmholtzSymmetryMat *
              helmholtzTransferMatrix c_A ω.re 0 h)).trace := by
            simpa [M_A, Matrix.mul_assoc] using
              Matrix.trace_mul_comm (helmholtzSymmetryMat * helmholtzTransferMatrix c_A ω.re 0 h)
                helmholtzSymmetryMat
        _ = (helmholtzTransferMatrix c_A ω.re 0 h).trace := by
            rw [← Matrix.mul_assoc, helmholtzSymmetryMat_sq, Matrix.one_mul]
    rw [← htrA]
    exact two_lt_abs_trace_of_pow_mulVec_tendsto_zero hdetA hw₀
      (tendsto_transfer_pow_left_of_localized hmed hloc)
  exact ⟨hloc.im_eq_zero hmed.2.2.1 hmed.2.2.2.1, hnotA, hnotB⟩

/-- **Theorem 3 (necessity, ).**
For any localized eigenmode `(u, v)` on a semi-infinite interface medium, the interface state
`(u(x₀), v(x₀))ᵀ` is proportional to the decaying eigenvector `v₁^B` of `T_B(ω.re)`
(`V₂₁^B u(x₀) = V₁₁^B u'(x₀)`), and the dispersion relation `V₂₁^A V₁₁^B + V₁₁^A V₂₁^B = 0` holds.
-/
theorem thm_localised_half_necessity {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) {ω : ℂ} {u v : ℝ → ℂ}
    (hloc : IsHelmholtzLocalizedSol c ω u v)
    {lam1A lam2A : ℝ} {v1A v2A : Fin 2 → ℝ} (h1A : |lam1A| < 1) (h2A : 1 < |lam2A|)
    (hv1A : helmholtzTransferMatrix c_A ω.re 0 h *ᵥ v1A = lam1A • v1A)
    (hv2A : helmholtzTransferMatrix c_A ω.re 0 h *ᵥ v2A = lam2A • v2A)
    (hdetA : v1A 0 * v2A 1 - v1A 1 * v2A 0 ≠ 0)
    {lam1B lam2B : ℝ} {v1B v2B : Fin 2 → ℝ} (h1B : |lam1B| < 1) (h2B : 1 < |lam2B|)
    (hv1B : helmholtzTransferMatrix c_B ω.re 0 h *ᵥ v1B = lam1B • v1B)
    (hv2B : helmholtzTransferMatrix c_B ω.re 0 h *ᵥ v2B = lam2B • v2B)
    (hdetB : v1B 0 * v2B 1 - v1B 1 * v2B 0 ≠ 0) :
    (v1B 1 : ℂ) * u x₀ = (v1B 0 : ℂ) * v x₀ ∧ v1A 1 * v1B 0 + v1A 0 * v1B 1 = 0 := by
  have hw₀ := stateAt_zero_ne_zero_of_localized hmed hloc
  obtain ⟨hcrossB, c1B, hc1B⟩ :=
    hyperbolic_coeff_two_eq_zero_of_tendsto_zero h1B h2B hv1B hv2B hdetB
      (tendsto_transfer_pow_right_of_localized hmed hloc)
  have hbd_cond : (v1B 1 : ℂ) * u x₀ = (v1B 0 : ℂ) * v x₀ := by
    change (v1B 0 : ℂ) * v x₀ - (v1B 1 : ℂ) * u x₀ = 0 at hcrossB
    linear_combination -hcrossB
  have hc1B_ne : c1B ≠ 0 := fun h0 ↦ hw₀ (by rw [hc1B, h0, zero_smul])
  have hdetA_S : (helmholtzSymmetryMat *ᵥ v1A) 0 * (helmholtzSymmetryMat *ᵥ v2A) 1 -
      (helmholtzSymmetryMat *ᵥ v1A) 1 * (helmholtzSymmetryMat *ᵥ v2A) 0 ≠ 0 := by
    simp only [helmholtzSymmetryMat_mulVec, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    exact fun hc ↦ hdetA (by linarith)
  obtain ⟨hcrossA, _, _⟩ := hyperbolic_coeff_two_eq_zero_of_tendsto_zero h1A h2A
    (symmetry_conj_eigenvector hv1A) (symmetry_conj_eigenvector hv2A) hdetA_S
    (tendsto_transfer_pow_left_of_localized hmed hloc)
  have hw₀0 : u x₀ = c1B * (v1B 0 : ℂ) := by simpa using congrFun hc1B 0
  have hw₀1 : v x₀ = c1B * (v1B 1 : ℂ) := by simpa using congrFun hc1B 1
  change ((helmholtzSymmetryMat *ᵥ v1A) 0 : ℂ) * v x₀ -
    ((helmholtzSymmetryMat *ᵥ v1A) 1 : ℂ) * u x₀ = 0 at hcrossA
  simp only [helmholtzSymmetryMat_mulVec, ↓reduceIte, Fin.isValue, Fin.reduceEq,
    Complex.ofReal_neg, hw₀0, hw₀1] at hcrossA
  have hfac : c1B * ((v1A 1 * v1B 0 + v1A 0 * v1B 1 : ℝ) : ℂ) = 0 := by
    simp only [Complex.ofReal_add, Complex.ofReal_mul]; linear_combination hcrossA
  exact ⟨hbd_cond, Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hc1B_ne)⟩

/-- **Theorem 3 (sufficiency, ).**
If `ω ∈ ℝ \ (σ(c_A) ∪ σ(c_B))` satisfies `V₂₁^A V₁₁^B + V₁₁^A V₂₁^B = 0`, then any global
Helmholtz solution initialized at `(u(x₀), v(x₀)) = (V₁₁^B, V₂₁^B)` is a localized eigenmode. -/
theorem thm_localised_half_sufficiency {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) {ω : ℝ}
    (hωA : ω ∉ blochSpectrum c_A h)
    {lam1A : ℝ} {v1A : Fin 2 → ℝ} (h1A : |lam1A| < 1) (hv1A_ne : v1A ≠ 0)
    (hv1A : helmholtzTransferMatrix c_A ω 0 h *ᵥ v1A = lam1A • v1A)
    {lam1B : ℝ} {v1B : Fin 2 → ℝ} (h1B : |lam1B| < 1)
    (hv1B : helmholtzTransferMatrix c_B ω 0 h *ᵥ v1B = lam1B • v1B)
    (hv1B_ne : v1B ≠ 0) (hdisp : v1A 1 * v1B 0 + v1A 0 * v1B 1 = 0)
    {u v : ℝ → ℂ} (hsol : IsHelmholtzSol c (ω : ℂ) u v)
    (hu₀ : u x₀ = (v1B 0 : ℂ)) (hv₀ : v x₀ = (v1B 1 : ℂ)) :
    IsHelmholtzLocalizedSol c (ω : ℂ) u v := by
  have hω_im : ((ω : ℂ)).im = 0 := Complex.ofReal_im ω
  have hne : ∃ x : ℝ, u x ≠ 0 ∨ v x ≠ 0 := ⟨x₀, by
    by_cases h0 : v1B 0 ≠ 0
    · exact Or.inl (by simp [hu₀, h0])
    · push Not at h0
      have hv1B1 : v1B 1 ≠ 0 := fun h1 ↦ hv1B_ne (by ext i; fin_cases i <;> simp [h0, h1])
      exact Or.inr (by simp [hv₀, hv1B1])⟩
  have hw₀ : (fun i : Fin 2 ↦ if i = 0 then u x₀ else v x₀) = vecOfReal v1B := by
    ext i; fin_cases i <;> simp [hu₀, hv₀]
  have hlim_geomB : Tendsto (fun n : ℕ ↦ ((lam1B ^ n : ℝ) : ℂ)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg lam1B) h1B)
  have htop := tendsto_mesh_top_of_semiInfinite hmed hsol
    (by
      have hconv : ∀ n : ℕ, u (semiInfiniteMesh x₀ h (n : ℤ)) =
          ((lam1B ^ n : ℝ) : ℂ) * (v1B 0 : ℂ) := fun n ↦ by
        have hp := congrFun (semiInfiniteDefect_transfer_pow_right hmed hω_im hsol n) 0
        rw [Complex.ofReal_re, hw₀, complex_pow_mulVec_ofReal_eigenvector hv1B] at hp; exact hp
      simp_rw [hconv]; simpa only [zero_mul] using hlim_geomB.mul_const (v1B 0 : ℂ))
    (by
      have hconv : ∀ n : ℕ, v (semiInfiniteMesh x₀ h (n : ℤ)) =
          ((lam1B ^ n : ℝ) : ℂ) * (v1B 1 : ℂ) := fun n ↦ by
        have hp := congrFun (semiInfiniteDefect_transfer_pow_right hmed hω_im hsol n) 1
        rw [Complex.ofReal_re, hw₀, complex_pow_mulVec_ofReal_eigenvector hv1B] at hp; exact hp
      simp_rw [hconv]; simpa only [zero_mul] using hlim_geomB.mul_const (v1B 1 : ℂ))
  have hv1A0 := eigenvector_fst_ne_zero_of_not_mem_blochSpectrum hmed.1 hωA hv1A_ne hv1A
  have hrelAB := right_eigenvector_eq_smul_left hv1A0 hdisp
  have hpowA : ∀ n : ℕ,
      (((helmholtzSymmetryMat * helmholtzTransferMatrix c_A ω 0 h *
          helmholtzSymmetryMat).map Complex.ofReal) ^ n) *ᵥ vecOfReal v1B =
      (((v1B 0 / v1A 0) * lam1A ^ n : ℝ) : ℂ) • vecOfReal (helmholtzSymmetryMat *ᵥ v1A) :=
    fun n ↦ by
      conv_lhs => rw [hrelAB]
      rw [vecOfReal_smul, Matrix.mulVec_smul,
        complex_pow_mulVec_ofReal_eigenvector (symmetry_conj_eigenvector hv1A), smul_smul]
      congr 1; push_cast; ring
  have hlim_geomA : Tendsto (fun n : ℕ ↦ (((v1B 0 / v1A 0) * lam1A ^ n : ℝ) : ℂ)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg lam1A) h1A))
  have hbot := tendsto_mesh_bot_of_semiInfinite hmed hsol
    (by
      have hconv : ∀ n : ℕ, u (semiInfiniteMesh x₀ h (-(n : ℤ))) =
          (((v1B 0 / v1A 0) * lam1A ^ n : ℝ) : ℂ) * ((helmholtzSymmetryMat *ᵥ v1A) 0 : ℂ) :=
        fun n ↦ by
          have hp := congrFun (semiInfiniteDefect_transfer_pow_left hmed hω_im hsol n) 0
          rw [Complex.ofReal_re, hw₀, hpowA] at hp; exact hp
      simp_rw [hconv]
      simpa only [zero_mul] using hlim_geomA.mul_const ((helmholtzSymmetryMat *ᵥ v1A) 0 : ℂ))
    (by
      have hconv : ∀ n : ℕ, v (semiInfiniteMesh x₀ h (-(n : ℤ))) =
          (((v1B 0 / v1A 0) * lam1A ^ n : ℝ) : ℂ) * ((helmholtzSymmetryMat *ᵥ v1A) 1 : ℂ) :=
        fun n ↦ by
          have hp := congrFun (semiInfiniteDefect_transfer_pow_left hmed hω_im hsol n) 1
          rw [Complex.ofReal_re, hw₀, hpowA] at hp; exact hp
      simp_rw [hconv]
      simpa only [zero_mul] using hlim_geomA.mul_const ((helmholtzSymmetryMat *ᵥ v1A) 1 : ℂ))
  exact ⟨hsol, hne, htop.1, htop.2, hbot.1, hbot.2⟩

private lemma norm_mul_real_pow_mul_real_le {z : ℂ} {lam a C : ℝ}
    (hcoeff : ‖z‖ * |a| ≤ C) (n : ℕ) :
    ‖z * ((lam ^ n : ℝ) : ℂ) * (a : ℂ)‖ ≤ C * |lam| ^ n := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow,
    Complex.norm_real, Real.norm_eq_abs]
  calc ‖z‖ * |lam| ^ n * |a| = (‖z‖ * |a|) * |lam| ^ n := by ring
    _ ≤ C * |lam| ^ n := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (abs_nonneg _) n)

/-- **Corollary 2.**
Any localized eigenmode `(u, v)` on a semi-infinite interface medium satisfies exact modal
representations on `x_n` (`n ≥ 0`) and `x_{-n}` (`n ≥ 0`) together with uniform geometric decay
`u(x_n), v(x_n) = O(|λ₁^B|^n)` as `n → +∞` and `u(x_n), v(x_n) = O(|λ₁^A|^{-n})` as `n → -∞`. -/
theorem cor_eigenval_decay_half {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) {ω : ℂ} {u v : ℝ → ℂ}
    (hloc : IsHelmholtzLocalizedSol c ω u v)
    {lam1A lam2A : ℝ} {v1A v2A : Fin 2 → ℝ} (h1A : |lam1A| < 1) (h2A : 1 < |lam2A|)
    (hv1A : helmholtzTransferMatrix c_A ω.re 0 h *ᵥ v1A = lam1A • v1A)
    (hv2A : helmholtzTransferMatrix c_A ω.re 0 h *ᵥ v2A = lam2A • v2A)
    (hdetA : v1A 0 * v2A 1 - v1A 1 * v2A 0 ≠ 0)
    {lam1B lam2B : ℝ} {v1B v2B : Fin 2 → ℝ} (h1B : |lam1B| < 1) (h2B : 1 < |lam2B|)
    (hv1B : helmholtzTransferMatrix c_B ω.re 0 h *ᵥ v1B = lam1B • v1B)
    (hv2B : helmholtzTransferMatrix c_B ω.re 0 h *ᵥ v2B = lam2B • v2B)
    (hdetB : v1B 0 * v2B 1 - v1B 1 * v2B 0 ≠ 0) :
    (∃ c₀ : ℂ, c₀ ≠ 0 ∧ v1A 0 ≠ 0 ∧
      (∀ n : ℕ, (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h (n : ℤ))
        else v (semiInfiniteMesh x₀ h (n : ℤ))) =
        (c₀ * ((lam1B ^ n : ℝ) : ℂ)) • (fun i : Fin 2 ↦ (v1B i : ℂ))) ∧
      (∀ n : ℕ, (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h (-(n : ℤ)))
        else v (semiInfiniteMesh x₀ h (-(n : ℤ)))) =
        (c₀ * ((v1B 0 / v1A 0 : ℝ) : ℂ) * ((lam1A ^ n : ℝ) : ℂ)) •
          (fun i : Fin 2 ↦ ((helmholtzSymmetryMat *ᵥ v1A) i : ℂ)))) ∧
    (∃ C : ℝ, 0 < C ∧
      (∀ n : ℕ, ‖u (semiInfiniteMesh x₀ h (n : ℤ))‖ ≤ C * |lam1B| ^ n ∧
        ‖v (semiInfiniteMesh x₀ h (n : ℤ))‖ ≤ C * |lam1B| ^ n) ∧
      (∀ n : ℕ, ‖u (semiInfiniteMesh x₀ h (-(n : ℤ)))‖ ≤ C * |lam1A| ^ n ∧
        ‖v (semiInfiniteMesh x₀ h (-(n : ℤ)))‖ ≤ C * |lam1A| ^ n)) := by
  obtain ⟨hω, hnotA, _⟩ := not_mem_blochSpectrum_of_semiInfiniteDefect_localized hmed hloc
  obtain ⟨_, hdisp⟩ := thm_localised_half_necessity hmed hloc h1A h2A hv1A hv2A hdetA
    h1B h2B hv1B hv2B hdetB
  have hw₀ := stateAt_zero_ne_zero_of_localized hmed hloc
  obtain ⟨_, c₀, hc₀⟩ :=
    hyperbolic_coeff_two_eq_zero_of_tendsto_zero h1B h2B hv1B hv2B hdetB
      (tendsto_transfer_pow_right_of_localized hmed hloc)
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hw₀ (by rw [hc₀, h0, zero_smul])
  have hv1A0 := eigenvector_fst_ne_zero_of_not_mem_blochSpectrum hmed.1 hnotA
    (fun h0 ↦ hdetA (by simp [h0])) hv1A
  have hrelAB := right_eigenvector_eq_smul_left hv1A0 hdisp
  have hrepR : ∀ n : ℕ, (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h (n : ℤ))
      else v (semiInfiniteMesh x₀ h (n : ℤ))) =
      (c₀ * ((lam1B ^ n : ℝ) : ℂ)) • vecOfReal v1B := fun n ↦ by
    rw [semiInfiniteDefect_transfer_pow_right hmed hω hloc.1 n, hc₀, Matrix.mulVec_smul,
      complex_pow_mulVec_ofReal_eigenvector hv1B, smul_smul]
  have hrepL : ∀ n : ℕ, (fun i : Fin 2 ↦ if i = 0 then u (semiInfiniteMesh x₀ h (-(n : ℤ)))
      else v (semiInfiniteMesh x₀ h (-(n : ℤ)))) =
      (c₀ * ((v1B 0 / v1A 0 : ℝ) : ℂ) * ((lam1A ^ n : ℝ) : ℂ)) •
        vecOfReal (helmholtzSymmetryMat *ᵥ v1A) := fun n ↦ by
    rw [semiInfiniteDefect_transfer_pow_left hmed hω hloc.1 n, hc₀]
    conv_lhs => rw [hrelAB]
    rw [vecOfReal_smul, smul_smul, Matrix.mulVec_smul,
      complex_pow_mulVec_ofReal_eigenvector (symmetry_conj_eigenvector hv1A), smul_smul]
  let C : ℝ := max (‖c₀‖ * max |v1B 0| |v1B 1|)
    (‖c₀ * ((v1B 0 / v1A 0 : ℝ) : ℂ)‖ * max |v1A 0| |v1A 1|) + 1
  refine ⟨⟨c₀, hc₀_ne, hv1A0, hrepR, hrepL⟩, C, by positivity, fun n ↦ ⟨?_, ?_⟩, fun n ↦ ⟨?_, ?_⟩⟩
  · rw [show u (semiInfiniteMesh x₀ h (n : ℤ)) =
        c₀ * ((lam1B ^ n : ℝ) : ℂ) * (v1B 0 : ℂ) from congrFun (hrepR n) 0]
    exact norm_mul_real_pow_mul_real_le
      ((mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)).trans
        ((le_max_left _ _).trans (by linarith))) n
  · rw [show v (semiInfiniteMesh x₀ h (n : ℤ)) =
        c₀ * ((lam1B ^ n : ℝ) : ℂ) * (v1B 1 : ℂ) from congrFun (hrepR n) 1]
    exact norm_mul_real_pow_mul_real_le
      ((mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)).trans
        ((le_max_left _ _).trans (by linarith))) n
  · have h0 := congrFun (hrepL n) 0
    simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, vecOfReal_apply,
      helmholtzSymmetryMat_mulVec] at h0
    rw [h0]; exact norm_mul_real_pow_mul_real_le
      ((mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)).trans
        ((le_max_right _ _).trans (by linarith))) n
  · have h1 := congrFun (hrepL n) 1
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      vecOfReal_apply, helmholtzSymmetryMat_mulVec, Complex.ofReal_neg, mul_neg] at h1
    rw [h1, norm_neg]; exact norm_mul_real_pow_mul_real_le
      ((mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)).trans
        ((le_max_right _ _).trans (by linarith))) n

end LocalizedModesHalf

/-! ### 4. Theorem 4: High-Frequency Homogenisation Envelope -/

section HFHEnvelopeHalf

private lemma zpow_neg_one_eq_pow_natAbs (n : ℤ) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ n.natAbs := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simp
  · simp only [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; norm_num)

/-- Exact modal and transfer-matrix identities for a localized eigenmode `(u, v)` on a
semi-infinite defect medium whose left and right unit-cell transfer matrices share the same
diagonal `(T_B)_{1,1} = (T_A)_{1,1}` (Lemma 6, ). -/
theorem semiInfiniteDefect_equalDiag_modal_identities {c c_A c_B : ℝ → ℝ} {x₀ h : ℝ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h) {ω : ℂ} {u v : ℝ → ℂ}
    (hloc : IsHelmholtzLocalizedSol c ω u v)
    (hdiag : (helmholtzTransferMatrix c_B ω.re 0 h) 0 0 =
      (helmholtzTransferMatrix c_A ω.re 0 h) 0 0) :
    let T_A := helmholtzTransferMatrix c_A ω.re 0 h
    let T_B := helmholtzTransferMatrix c_B ω.re 0 h
    let d := T_A 0 0
    let μ := (1 / 2) * Real.sqrt ((T_B 0 1 - T_A 0 1) * (T_B 1 0 - T_A 1 0))
    let lam := if 0 < d then d - Real.sqrt (d ^ 2 - 1) else d + Real.sqrt (d ^ 2 - 1)
    ω.im = 0 ∧ 1 < |d| ∧ T_B 0 1 = -T_A 0 1 ∧ T_B 1 0 = -T_A 1 0 ∧
      (T_B 0 1 - T_A 0 1) * (T_B 1 0 - T_A 1 0) = 4 * (d ^ 2 - 1) ∧
      μ = Real.sqrt (d ^ 2 - 1) ∧ 0 < μ ∧
      |lam| = |d| - Real.sqrt (d ^ 2 - 1) ∧ 0 < |lam| ∧ |lam| < 1 ∧ u x₀ ≠ 0 ∧
      (∀ n : ℤ, u (semiInfiniteMesh x₀ h n) = u x₀ * ((lam ^ n.natAbs : ℝ) : ℂ)) ∧
      (∀ n : ℤ, ‖u (semiInfiniteMesh x₀ h n)‖ = ‖u x₀‖ * |lam| ^ n.natAbs) ∧
      IsGreatest (range fun n : ℤ ↦ ‖u (semiInfiniteMesh x₀ h n)‖) ‖u x₀‖ := by
  dsimp only
  set T_A := helmholtzTransferMatrix c_A ω.re 0 h
  set T_B := helmholtzTransferMatrix c_B ω.re 0 h
  set d := T_A 0 0
  set μ := (1 / 2) * Real.sqrt ((T_B 0 1 - T_A 0 1) * (T_B 1 0 - T_A 1 0))
  set lam := if 0 < d then d - Real.sqrt (d ^ 2 - 1) else d + Real.sqrt (d ^ 2 - 1)
  obtain ⟨hω_im, hnotA, hnotB⟩ := not_mem_blochSpectrum_of_semiInfiniteDefect_localized hmed hloc
  obtain ⟨htrA, hAd, hA01, _, lam1A, lam2A, v1A, v2A, h1A, h2A, hprodA, hsumA, _, _, _,
    hv1A, hv2A, hdetA, hv1A0, _, _⟩ :=
    exists_hyperbolic_eigenpairs_of_not_mem_blochSpectrum hmed.1 hnotA
  obtain ⟨_, hBd, _, _, lam1B, lam2B, v1B, v2B, h1B, h2B, hprodB, hsumB, _, _, _,
    hv1B, hv2B, hdetB, hv1B0, _, _⟩ :=
    exists_hyperbolic_eigenpairs_of_not_mem_blochSpectrum hmed.2.1 hnotB
  change 2 < |T_A.trace| at htrA
  change d = T_A 1 1 at hAd
  change T_A 0 1 ≠ 0 at hA01
  change lam1A + lam2A = T_A.trace at hsumA
  change T_A *ᵥ v1A = lam1A • v1A at hv1A
  change T_B 0 0 = T_B 1 1 at hBd
  change lam1B + lam2B = T_B.trace at hsumB
  change T_B *ᵥ v1B = lam1B • v1B at hv1B
  have htrA_eq : T_A.trace = 2 * d := by rw [Matrix.trace_fin_two, ← hAd]; ring
  have htrB_eq : T_B.trace = 2 * d := by rw [Matrix.trace_fin_two, ← hBd, hdiag]; ring
  have hd_gt : 1 < |d| := by
    rw [htrA_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htrA; linarith
  have hd_sq : 1 < d ^ 2 := by nlinarith [sq_abs d, abs_nonneg d]
  obtain ⟨hlamA_eq, hlam_abs⟩ :=
    unique_decaying_root_of_vieta hd_gt h1A hprodA (htrA_eq ▸ hsumA)
  obtain ⟨hlamB_eq, _⟩ :=
    unique_decaying_root_of_vieta hd_gt h1B hprodB (htrB_eq ▸ hsumB)
  change lam1A = lam at hlamA_eq
  change lam1B = lam at hlamB_eq
  rw [hlamA_eq] at hlam_abs h1A hv1A
  rw [hlamB_eq] at hv1B
  obtain ⟨_, hdisp⟩ := thm_localised_half_necessity hmed hloc
    (hlamA_eq.symm ▸ h1A) h2A (hlamA_eq.symm ▸ hv1A) hv2A hdetA
    (hlamB_eq.symm ▸ h1B) h2B (hlamB_eq.symm ▸ hv1B) hv2B hdetB
  have hrowA : T_A 0 1 * v1A 1 = (lam - d) * v1A 0 := by
    have hr := congrFun hv1A 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hr
    change d * v1A 0 + T_A 0 1 * v1A 1 = lam * v1A 0 at hr; linarith
  have hrowB : T_B 0 1 * v1B 1 = (lam - d) * v1B 0 := by
    have hr := congrFun hv1B 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hr
    change T_B 0 0 * v1B 0 + T_B 0 1 * v1B 1 = lam * v1B 0 at hr
    rw [hdiag] at hr; linarith
  have hlam_ne_d : lam - d ≠ 0 := fun h0 ↦ by
    have heq : lam = d := sub_eq_zero.mp h0; rw [heq] at h1A; linarith
  have hfac01 : (lam - d) * v1A 0 * v1B 0 * (T_B 0 1 + T_A 0 1) = 0 := by
    linear_combination -T_B 0 1 * v1B 0 * hrowA - T_A 0 1 * v1A 0 * hrowB +
      T_A 0 1 * T_B 0 1 * hdisp
  have hnz_pre : (lam - d) * v1A 0 * v1B 0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hlam_ne_d hv1A0) hv1B0
  have hB01_eq : T_B 0 1 = -T_A 0 1 :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac01).resolve_left hnz_pre)
  have hdet_TA : d ^ 2 - T_A 0 1 * T_A 1 0 = 1 := by
    have hd1 : T_A.det = 1 := det_helmholtzTransferMatrix hmed.1.2.1 ω.re 0 h
    rw [Matrix.det_fin_two, ← hAd] at hd1; change d * d - T_A 0 1 * T_A 1 0 = 1 at hd1
    linear_combination hd1
  have hdet_TB : d ^ 2 - T_B 0 1 * T_B 1 0 = 1 := by
    have hd1 : T_B.det = 1 := det_helmholtzTransferMatrix hmed.2.1.2.1 ω.re 0 h
    rw [Matrix.det_fin_two, ← hBd, hdiag] at hd1
    change d * d - T_B 0 1 * T_B 1 0 = 1 at hd1
    linear_combination hd1
  have hB10_eq : T_B 1 0 = -T_A 1 0 := by
    have h1 : T_A 0 1 * (T_B 1 0 + T_A 1 0) = 0 := by
      rw [hB01_eq] at hdet_TB; linear_combination hdet_TB - hdet_TA
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h1).resolve_left hA01)
  have hprod_off : (T_B 0 1 - T_A 0 1) * (T_B 1 0 - T_A 1 0) = 4 * (d ^ 2 - 1) := by
    rw [hB01_eq, hB10_eq]; linear_combination -4 * hdet_TA
  have hμ_eq : μ = Real.sqrt (d ^ 2 - 1) := by
    dsimp only [μ]
    rw [hprod_off, show 4 * (d ^ 2 - 1) = (2 : ℝ) ^ 2 * (d ^ 2 - 1) by ring,
      Real.sqrt_mul' (2 ^ 2) (by linarith), Real.sqrt_sq zero_le_two]
    ring
  have hμ_pos : 0 < μ := by rw [hμ_eq]; exact Real.sqrt_pos.2 (by linarith)
  obtain ⟨hlam_pos, _, _, _, _, _⟩ := abs_sub_neg_log_hyperbolic_le hd_gt
  rw [sq_abs] at hlam_pos
  rw [← hlam_abs] at hlam_pos
  obtain ⟨⟨c₀, hc₀_ne, _, hrepR, hrepL⟩, _⟩ := cor_eigenval_decay_half hmed hloc
    (hlamA_eq.symm ▸ h1A) h2A (hlamA_eq.symm ▸ hv1A) hv2A hdetA
    (hlamB_eq.symm ▸ h1B) h2B (hlamB_eq.symm ▸ hv1B) hv2B hdetB
  have hu0_eq : u x₀ = c₀ * (v1B 0 : ℂ) := by
    have h0 := congrFun (hrepR 0) 0
    simpa [semiInfiniteMesh_zero] using h0
  have hu0_ne : u x₀ ≠ 0 := by
    rw [hu0_eq]; exact mul_ne_zero hc₀_ne (Complex.ofReal_ne_zero.mpr hv1B0)
  have hu_all : ∀ n : ℤ, u (semiInfiniteMesh x₀ h n) = u x₀ * ((lam ^ n.natAbs : ℝ) : ℂ) := by
    intro n
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · have hk := congrFun (hrepR k) 0
      simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, Int.natAbs_natCast] at hk ⊢
      rw [hk, hu0_eq]; ring
    · have hk := congrFun (hrepL k) 0
      simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, helmholtzSymmetryMat_mulVec,
        hlamA_eq, Int.natAbs_neg, Int.natAbs_natCast] at hk ⊢
      have hcancel : ((v1B 0 / v1A 0 : ℝ) : ℂ) * (v1A 0 : ℂ) = (v1B 0 : ℂ) := by
        rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hv1A0]
      rw [hk, hu0_eq]; linear_combination c₀ * ((lam ^ k : ℝ) : ℂ) * hcancel
  have hnorm_all : ∀ n : ℤ, ‖u (semiInfiniteMesh x₀ h n)‖ = ‖u x₀‖ * |lam| ^ n.natAbs := fun n ↦ by
    rw [hu_all n, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
  have hgreat : IsGreatest (range fun n : ℤ ↦ ‖u (semiInfiniteMesh x₀ h n)‖) ‖u x₀‖ := by
    refine ⟨⟨0, by simp⟩, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [hnorm_all n]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hlam_pos.le h1A.le)
  exact ⟨hω_im, hd_gt, hB01_eq, hB10_eq, hprod_off, hμ_eq, hμ_pos, hlam_abs, hlam_pos, h1A,
    hu0_ne, hu_all, hnorm_all, hgreat⟩

/-- **Theorem 4.**
For any localized eigenmode `(u, v)` (`IsHelmholtzLocalizedSol c ω u v`) of a semi-infinite
interface medium `IsSemiInfiniteDefectMedium c c_A c_B x₀ h` normalized by
`max_n |u(x_n)| = 1` whose perturbation `ε P = T_B - T_A` (`0 < ε`) has vanishing diagonal
`P_{1,1} = 0` (Lemma 6, ), we have `P_{1,2} P_{2,1} > 0`, the uniform `O(ε²)`
(hence `O(ε)`) exponential-envelope bound
`||u(x_n)| - exp(-½ √(((T_B)₁₂ - (T_A)₁₂)((T_B)₂₁ - (T_A)₂₁)) |n|)| ≤ (P₁₂ P₂₁ / 12) ε²`
for all `n ∈ ℤ`, and in the anti-periodic band gap `(T_A)_{1,1} < 0` the signed standing-wave
(`(-1)^n`, `\eqref{hfh_ansatz1}`) bound on `u(x_n)`. -/
theorem thm_HFH_envelope_half {c c_A c_B : ℝ → ℝ} {x₀ h ε : ℝ}
    {P : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℂ} {u v : ℝ → ℂ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h)
    (hloc : IsHelmholtzLocalizedSol c ω u v)
    (hnorm : IsGreatest (range fun n : ℤ ↦ ‖u (semiInfiniteMesh x₀ h n)‖) 1)
    (hε : 0 < ε)
    (hP : ε • P = helmholtzTransferMatrix c_B ω.re 0 h - helmholtzTransferMatrix c_A ω.re 0 h)
    (hdiag : P 0 0 = 0) :
    let T_A := helmholtzTransferMatrix c_A ω.re 0 h
    let T_B := helmholtzTransferMatrix c_B ω.re 0 h
    0 < P 0 1 * P 1 0 ∧
      (∀ n : ℤ,
        |‖u (semiInfiniteMesh x₀ h n)‖ -
          Real.exp (-(1 / 2) * Real.sqrt ((T_B 0 1 - T_A 0 1) * (T_B 1 0 - T_A 1 0)) *
            |(n : ℝ)|)| ≤ ((P 0 1 * P 1 0) / 12) * ε ^ 2) ∧
      (T_A 0 0 < 0 → ∀ n : ℤ,
        ‖u (semiInfiniteMesh x₀ h n) -
          u x₀ * ((-1 : ℂ) ^ n) *
            ((Real.exp (-(1 / 2) * Real.sqrt ((T_B 0 1 - T_A 0 1) * (T_B 1 0 - T_A 1 0)) *
              |(n : ℝ)|) : ℝ) : ℂ)‖ ≤ ((P 0 1 * P 1 0) / 12) * ε ^ 2) := by
  dsimp only
  set T_A := helmholtzTransferMatrix c_A ω.re 0 h
  set T_B := helmholtzTransferMatrix c_B ω.re 0 h
  have hTB_TA_00 : T_B 0 0 = T_A 0 0 := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hP
    simp only [Matrix.smul_apply, smul_eq_mul, hdiag, mul_zero, Matrix.sub_apply] at h00
    linarith
  obtain ⟨_, hd_gt, _, _, hprod_off, hμ_eq, _, hlam_abs, _, _, _, hu_all, hnorm_all, hgreat⟩ :=
    semiInfiniteDefect_equalDiag_modal_identities hmed hloc hTB_TA_00
  have hu0_norm : ‖u x₀‖ = 1 := hgreat.unique hnorm
  have h01 : T_B 0 1 - T_A 0 1 = ε * P 0 1 := by
    simpa [T_A, T_B] using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hP).symm
  have h10 : T_B 1 0 - T_A 1 0 = ε * P 1 0 := by
    simpa [T_A, T_B] using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hP).symm
  set d := T_A 0 0
  have hd_sq : 1 < d ^ 2 := by nlinarith [sq_abs d, abs_nonneg d]
  have hP_prod_eq : ε ^ 2 * (P 0 1 * P 1 0) = 4 * (d ^ 2 - 1) := by
    calc ε ^ 2 * (P 0 1 * P 1 0) = (ε * P 0 1) * (ε * P 1 0) := by ring
      _ = (T_B 0 1 - T_A 0 1) * (T_B 1 0 - T_A 1 0) := by rw [← h01, ← h10]
      _ = 4 * (d ^ 2 - 1) := hprod_off
  have hP0_pos : 0 < P 0 1 * P 1 0 := by
    have hpos : 0 < ε ^ 2 * (P 0 1 * P 1 0) := by rw [hP_prod_eq]; linarith
    exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hε)).mp hpos
  set μ := (1 / 2) * Real.sqrt ((T_B 0 1 - T_A 0 1) * (T_B 1 0 - T_A 1 0))
  have hμ_sq_div : (Real.sqrt (|d| ^ 2 - 1)) ^ 2 / 3 = ((P 0 1 * P 1 0) / 12) * ε ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (by linarith)]
    linear_combination -hP_prod_eq / 12
  have hmod_bd : ∀ n : ℤ,
      |(|d| - Real.sqrt (|d| ^ 2 - 1)) ^ n.natAbs - Real.exp (-μ * |(n : ℝ)|)| ≤
        ((P 0 1 * P 1 0) / 12) * ε ^ 2 := fun n ↦ by
    have hhyp := abs_pow_natAbs_sub_exp_hyperbolic_le_of_one_lt hd_gt n
    dsimp only at hhyp
    rw [hμ_eq, ← sq_abs d] at *
    rwa [hμ_sq_div] at hhyp
  refine ⟨hP0_pos, fun n ↦ ?_, fun hd_neg n ↦ ?_⟩
  · rw [hnorm_all n, hu0_norm, one_mul, hlam_abs, ← sq_abs d,
      show -(1 / 2) * Real.sqrt ((T_B 0 1 - T_A 0 1) * (T_B 1 0 - T_A 1 0)) = -μ by
        dsimp only [μ]; ring]
    exact hmod_bd n
  · set lam := if 0 < d then d - Real.sqrt (d ^ 2 - 1) else d + Real.sqrt (d ^ 2 - 1)
    have hlam_neg_abs : lam = -(|d| - Real.sqrt (|d| ^ 2 - 1)) := by
      have hn0 : ¬ 0 < d := not_lt.mpr hd_neg.le
      simp only [lam, hn0, ↓reduceIte, abs_of_neg hd_neg, neg_sq]
      ring
    have hpow_sign : ((lam ^ n.natAbs : ℝ) : ℂ) =
        ((-1 : ℂ) ^ n) * ((((|d| - Real.sqrt (|d| ^ 2 - 1)) ^ n.natAbs : ℝ)) : ℂ) := by
      rw [zpow_neg_one_eq_pow_natAbs, hlam_neg_abs,
        show -(|d| - Real.sqrt (|d| ^ 2 - 1)) = (-1) * (|d| - Real.sqrt (|d| ^ 2 - 1)) by ring,
        mul_pow, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    rw [hu_all n, hpow_sign,
      show -(1 / 2) * Real.sqrt ((T_B 0 1 - T_A 0 1) * (T_B 1 0 - T_A 1 0)) = -μ by
        dsimp only [μ]; ring,
      show u x₀ * (((-1 : ℂ) ^ n) * ((((|d| - Real.sqrt (|d| ^ 2 - 1)) ^ n.natAbs : ℝ)) : ℂ)) -
          u x₀ * ((-1 : ℂ) ^ n) * ((Real.exp (-μ * |(n : ℝ)|) : ℝ) : ℂ) =
        u x₀ * ((-1 : ℂ) ^ n) *
          ((((|d| - Real.sqrt (|d| ^ 2 - 1)) ^ n.natAbs - Real.exp (-μ * |(n : ℝ)|) : ℝ)) : ℂ)
        by push_cast; ring,
      norm_mul, norm_mul, hu0_norm, one_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact hmod_bd n

/-- Coupled distributional ODE formulation of Theorem 4 (,
`\eqref{eq:general_f_half}`): constructs the exact coupled `𝓓'(⊤, ℝ)` point-source solution pair
`(f, g)` with `f(0) = 1`, verifies the spectral consistency law `τ = ½ √(P₁₂ P₂₁)`, and bounds
`||u(x_n)| - f(n ε)| ≤ (P₁₂ P₂₁ / 12) ε²` for all `n ∈ ℤ` without smuggling an ansatz bound. -/
theorem thm_HFH_envelope_half_of_coupled_ode {c c_A c_B : ℝ → ℝ} {x₀ h ε : ℝ}
    {P : Matrix (Fin 2) (Fin 2) ℝ} {ω : ℂ} {u v : ℝ → ℂ}
    (hmed : IsSemiInfiniteDefectMedium c c_A c_B x₀ h)
    (hloc : IsHelmholtzLocalizedSol c ω u v)
    (hnorm : IsGreatest (range fun n : ℤ ↦ ‖u (semiInfiniteMesh x₀ h n)‖) 1)
    (hε : 0 < ε)
    (hP : ε • P = helmholtzTransferMatrix c_B ω.re 0 h - helmholtzTransferMatrix c_A ω.re 0 h)
    (hdiag : P 0 0 = 0) :
    let τ := (1 / 2) * Real.sqrt (P 0 1 * P 1 0)
    let g₀ := 2 * τ / P 0 1
    let f : ℝ → ℝ := pointSourceExp 0 τ (P 0 1 * g₀)
    let g : ℝ → ℝ := pointSourceExp 0 τ (P 1 0 * 1)
    0 < τ ∧ f 0 = 1 ∧ g 0 = g₀ ∧
      (LineDeriv.lineDerivOp (1 : ℝ))^[2]
          (Distribution.ofFun (⊤ : TopologicalSpace.Opens ℝ) f volume ⊤) -
        (τ ^ 2) • Distribution.ofFun (⊤ : TopologicalSpace.Opens ℝ) f volume ⊤ +
        (P 0 1 * g 0) • Distribution.delta 0 = 0 ∧
      (LineDeriv.lineDerivOp (1 : ℝ))^[2]
          (Distribution.ofFun (⊤ : TopologicalSpace.Opens ℝ) g volume ⊤) -
        (τ ^ 2) • Distribution.ofFun (⊤ : TopologicalSpace.Opens ℝ) g volume ⊤ +
        (P 1 0 * f 0) • Distribution.delta 0 = 0 ∧
      (∀ τ' g₀' : ℝ, 0 < τ' →
        pointSourceExp 0 τ' (P 0 1 * g₀') 0 = 1 →
        pointSourceExp 0 τ' (P 1 0 * 1) 0 = g₀' → τ' = τ) ∧
      (∀ n : ℤ, |‖u (semiInfiniteMesh x₀ h n)‖ - f ((n : ℝ) * ε)| ≤
        ((P 0 1 * P 1 0) / 12) * ε ^ 2) := by
  obtain ⟨hP0_pos, hbd, _⟩ := thm_HFH_envelope_half hmed hloc hnorm hε hP hdiag
  intro τ g₀ f g
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hP01_ne : P 0 1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hP0_pos; exact lt_irrefl 0 hP0_pos
  have h4τ : P 0 1 * P 1 0 = 4 * τ ^ 2 := by
    dsimp only [τ]; rw [mul_pow, Real.sq_sqrt hP0_pos.le]; ring
  have hf₀_compat : 2 * τ * 1 = P 0 1 * g₀ := by
    dsimp only [g₀]; rw [mul_one, mul_div_cancel₀ _ hP01_ne]
  have hsys := coupledPointSource_distributional_system hτ_pos h4τ hf₀_compat
  dsimp only at hsys
  set T_A := helmholtzTransferMatrix c_A ω.re 0 h
  set T_B := helmholtzTransferMatrix c_B ω.re 0 h
  have h01 : T_B 0 1 - T_A 0 1 = ε * P 0 1 := by
    simpa [T_A, T_B] using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hP).symm
  have h10 : T_B 1 0 - T_A 1 0 = ε * P 1 0 := by
    simpa [T_A, T_B] using (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hP).symm
  have hsqrt : Real.sqrt ((T_B 0 1 - T_A 0 1) * (T_B 1 0 - T_A 1 0)) =
      ε * Real.sqrt (P 0 1 * P 1 0) := by
    rw [h01, h10, show (ε * P 0 1) * (ε * P 1 0) = ε ^ 2 * (P 0 1 * P 1 0) by ring,
      Real.sqrt_mul' (ε ^ 2) hP0_pos.le, Real.sqrt_sq hε.le]
  refine ⟨hτ_pos, hsys.1, hsys.2.1, hsys.2.2.2.2.2.2.1, hsys.2.2.2.2.2.2.2,
    fun τ' g₀' hτ' hf' hg' ↦ ?_, fun n ↦ ?_⟩
  · have hc := coupledPointSource_consistency hτ' hf' hg' (Or.inl one_ne_zero)
    dsimp only [τ]
    rw [hc, show 4 * τ' ^ 2 = (2 * τ') ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  · have hf_n : f ((n : ℝ) * ε) = Real.exp
        (-(1 / 2) * Real.sqrt ((T_B 0 1 - T_A 0 1) * (T_B 1 0 - T_A 1 0)) * |(n : ℝ)|) := by
      have hc1 : P 0 1 * g₀ / (2 * τ) = 1 := by simpa only [pointSourceExp_self] using hsys.1
      dsimp only [f]
      rw [pointSourceExp_def, sub_zero, hc1, one_mul, hsqrt, abs_mul, abs_of_pos hε]
      congr 1; dsimp only [τ]; ring
    rw [hf_n]
    exact hbd n

end HFHEnvelopeHalf

end Papers.arxiv_2202_07324
