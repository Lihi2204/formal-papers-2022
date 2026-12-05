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

/-!
# Bounded Defect Modes and Eigenvalue-Power Decay

Formalization of Section 2.3 and the discrete propagation framework of Section 2.4 of Richard V.
Craster and Bryn Davies, *Asymptotic characterisation of localised defect modes:
Su-Schrieffer-Heeger and related models* (`arXiv:2202.07324v2`):

1. **Bounded defect mesh and medium**: `boundedDefectMesh` and `IsBoundedDefectMedium`,
   representing a periodic symmetric medium `(c₀, h)` perturbed inside `(x₀, x₁)`.
2. **Defect transfer matrices and discrete propagation**: `leftDefectMatrix` (`D^L`),
   `rightDefectMatrix` (`D^R = (D^L)⁻¹`), reflection symmetry `S D^R S = D^L` for symmetric
   defects, forward and backward discrete step equations (`\eqref{eq:transfer_defect}`,
   `\eqref{eq:transfer_defect_right}`), summed and skew-symmetric difference equations
   (`\eqref{eq:discrete}`), and closed-form power formulas (`\eqref{eq:eigenval_right}`,
   `\eqref{eq:eigenval_left}`).
3. **Theorem 1**: spectral band-gap necessity
   (`not_mem_blochSpectrum_of_boundedDefect_localized`), dispersion and initial-data necessity
   (`thm_localised_necessity`), and constructive sufficiency (`thm_localised_sufficiency`).
4. **Corollary 1**: exact eigenvalue-power representation and
   uniform geometric decay `O(|λ₁|^|n|)` (`cor_eigenval_decay`).

High-frequency homogenisation exponential-envelope bounds (Theorem 2, )
are proved in `Papers.arxiv_2202_07324.BoundedDefectEnvelope`.

## Main declarations

* `Papers.arxiv_2202_07324.boundedDefectMesh`,
  `Papers.arxiv_2202_07324.IsBoundedDefectMedium`.
* `Papers.arxiv_2202_07324.leftDefectMatrix`,
  `Papers.arxiv_2202_07324.rightDefectMatrix`,
  `Papers.arxiv_2202_07324.rightDefectMatrix_eq_inv`,
  `Papers.arxiv_2202_07324.helmholtzSymmetryMat_mul_rightDefectMatrix_mul_helmholtzSymmetryMat`.
* `Papers.arxiv_2202_07324.boundedDefect_step_forward`,
  `Papers.arxiv_2202_07324.boundedDefect_step_backward`,
  `Papers.arxiv_2202_07324.boundedDefect_diff_sum`,
  `Papers.arxiv_2202_07324.boundedDefect_diff_sub`,
  `Papers.arxiv_2202_07324.boundedDefect_state_of_pos`,
  `Papers.arxiv_2202_07324.boundedDefect_state_of_nonpos`.
* `Papers.arxiv_2202_07324.not_mem_blochSpectrum_of_boundedDefect_localized`,
  `Papers.arxiv_2202_07324.thm_localised_necessity`,
  `Papers.arxiv_2202_07324.thm_localised_sufficiency`.
* `Papers.arxiv_2202_07324.cor_eigenval_decay`.

## Source correspondence

Formalizes `SSH_HFH-arXiv.tex` (`arXiv:2202.07324v2`), Sections
2.3 and 2.4 (equations `\eqref{eq:defect_matrix}`–`\eqref{eq:discrete}`, Theorem 1
, and Corollary 1 , lines 174–285 and
357–362).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2202_07324

/-! ### 1. Bounded Defect Mesh and Medium -/

section BoundedDefectMesh

/-- Exterior lattice mesh `x_n` around a bounded defect region `(x₀, x₁)` in a periodic medium
of cell width `h`: `x_n = x₀ + n h` for `n ≤ 0` and `x_n = x₁ + (n - 1) h` for `n ≥ 1`. -/
@[expose] def boundedDefectMesh (x₀ x₁ h : ℝ) (n : ℤ) : ℝ :=
  if n ≤ 0 then x₀ + n * h else x₁ + (n - 1) * h

theorem boundedDefectMesh_def (x₀ x₁ h : ℝ) (n : ℤ) :
    boundedDefectMesh x₀ x₁ h n = if n ≤ 0 then x₀ + n * h else x₁ + (n - 1) * h := rfl

@[simp, grind =]
theorem boundedDefectMesh_of_nonpos {x₀ x₁ h : ℝ} {n : ℤ} (hn : n ≤ 0) :
    boundedDefectMesh x₀ x₁ h n = x₀ + n * h :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd hn hnot

@[simp, grind =]
theorem boundedDefectMesh_of_pos {x₀ x₁ h : ℝ} {n : ℤ} (hn : 0 < n) :
    boundedDefectMesh x₀ x₁ h n = x₁ + (n - 1) * h :=
  ite_eq_right_iff.mpr fun hle ↦ absurd hn (not_lt.mpr hle)

theorem boundedDefectMesh_zero (x₀ x₁ h : ℝ) : boundedDefectMesh x₀ x₁ h 0 = x₀ := by
  simp

theorem boundedDefectMesh_one (x₀ x₁ h : ℝ) : boundedDefectMesh x₀ x₁ h 1 = x₁ := by
  simp

/-- Cell step `x_{n+1} = x_n + h` for every exterior cell `n ≠ 0`. -/
theorem boundedDefectMesh_succ_of_ne_zero {x₀ x₁ h : ℝ} {n : ℤ} (hn : n ≠ 0) :
    boundedDefectMesh x₀ x₁ h (n + 1) = boundedDefectMesh x₀ x₁ h n + h := by
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · rw [boundedDefectMesh_of_nonpos (by omega), boundedDefectMesh_of_nonpos (by omega)]
    push_cast
    ring
  · rw [boundedDefectMesh_of_pos (by omega), boundedDefectMesh_of_pos hgt]
    push_cast
    ring

/-- Backward cell step `x_{n-1} = x_n - h` for every index `n ≠ 1`. -/
theorem boundedDefectMesh_sub_one_of_ne_one {x₀ x₁ h : ℝ} {n : ℤ} (hn : n ≠ 1) :
    boundedDefectMesh x₀ x₁ h (n - 1) = boundedDefectMesh x₀ x₁ h n - h := by
  have h := boundedDefectMesh_succ_of_ne_zero (x₀ := x₀) (x₁ := x₁) (h := h) (n := n - 1)
    (by omega)
  rw [sub_add_cancel] at h
  linarith

/-- Monotonicity of `boundedDefectMesh x₀ x₁ h` when `x₀ < x₁` and `0 < h`. -/
theorem boundedDefectMesh_mono {x₀ x₁ h : ℝ} (hx : x₀ < x₁) (hh : 0 < h) :
    Monotone (boundedDefectMesh x₀ x₁ h) := by
  intro m n hmn
  by_cases hm : m ≤ 0
  · by_cases hn : n ≤ 0
    · rw [boundedDefectMesh_of_nonpos hm, boundedDefectMesh_of_nonpos hn]
      have hcast : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      nlinarith
    · push Not at hn
      rw [boundedDefectMesh_of_nonpos hm, boundedDefectMesh_of_pos hn]
      have hm_le : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      have hn_ge : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      nlinarith
  · push Not at hm
    have hn : 0 < n := hm.trans_le hmn
    rw [boundedDefectMesh_of_pos hm, boundedDefectMesh_of_pos hn]
    have hcast : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    nlinarith

/-- Rightward divergence `x_n → +∞` as `n → +∞` for `0 < h`. -/
theorem tendsto_boundedDefectMesh_atTop {x₀ x₁ h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ boundedDefectMesh x₀ x₁ h (n : ℤ)) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((B - x₁) / h + 1)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (by omega : 0 < n)
  rw [boundedDefectMesh_of_pos hn_pos, Int.cast_natCast]
  have hN_le : (B - x₁) / h + 1 < (n : ℝ) :=
    hN.trans_le (by exact_mod_cast le_trans (le_max_left N 1) hn)
  have hmul : B - x₁ < ((n : ℝ) - 1) * h := by
    have := (div_lt_iff₀ hh).mp (by linarith : (B - x₁) / h < (n : ℝ) - 1)
    linarith
  linarith

/-- Leftward divergence `x_{-n} → -∞` as `n → +∞` for `0 < h`. -/
theorem tendsto_boundedDefectMesh_atBot {x₀ x₁ h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ boundedDefectMesh x₀ x₁ h (-(n : ℤ))) atTop atBot := by
  refine tendsto_atTop_atBot.mpr fun B ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((x₀ - B) / h)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_nonpos : -(n : ℤ) ≤ 0 := by omega
  rw [boundedDefectMesh_of_nonpos hn_nonpos, Int.cast_neg, Int.cast_natCast]
  have hN_le : (x₀ - B) / h < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hmul : x₀ - B < (n : ℝ) * h := (div_lt_iff₀ hh).mp hN_le
  linarith

/-- A medium `c : ℝ → ℝ` with a bounded defect on `(x₀, x₁)` embedded in a periodic symmetric
background medium `(c₀, h)`. -/
@[expose] def IsBoundedDefectMedium (c c₀ : ℝ → ℝ) (x₀ x₁ h : ℝ) : Prop :=
  IsPeriodicSymmetricMedium c₀ h ∧ x₀ < x₁ ∧ IsInvSqLocIntegrable c ∧ (∀ᵐ x, c x ≠ 0) ∧
    (∀ n : ℤ, n < 0 → ∀ᵐ t ∂volume.restrict (Ioo 0 h),
      (c (boundedDefectMesh x₀ x₁ h n + t))⁻¹ ^ 2 = (c₀ t)⁻¹ ^ 2) ∧
    (∀ n : ℤ, 0 < n → ∀ᵐ t ∂volume.restrict (Ioo 0 h),
      (c (boundedDefectMesh x₀ x₁ h n + t))⁻¹ ^ 2 = (c₀ t)⁻¹ ^ 2)

@[grind =]
theorem isBoundedDefectMedium_iff (c c₀ : ℝ → ℝ) (x₀ x₁ h : ℝ) :
    IsBoundedDefectMedium c c₀ x₀ x₁ h ↔
      IsPeriodicSymmetricMedium c₀ h ∧ x₀ < x₁ ∧ IsInvSqLocIntegrable c ∧ (∀ᵐ x, c x ≠ 0) ∧
      (∀ n : ℤ, n < 0 → ∀ᵐ t ∂volume.restrict (Ioo 0 h),
        (c (boundedDefectMesh x₀ x₁ h n + t))⁻¹ ^ 2 = (c₀ t)⁻¹ ^ 2) ∧
      (∀ n : ℤ, 0 < n → ∀ᵐ t ∂volume.restrict (Ioo 0 h),
        (c (boundedDefectMesh x₀ x₁ h n + t))⁻¹ ^ 2 = (c₀ t)⁻¹ ^ 2) := Iff.rfl

/-- On every exterior cell `[x_n, x_{n+1}]` (`n ≠ 0`), the transfer matrix of a bounded-defect
medium equals the periodic unit-cell transfer matrix `T(ω)`. -/
theorem IsBoundedDefectMedium.transfer_cell {c c₀ : ℝ → ℝ} {x₀ x₁ h : ℝ}
    (hmed : IsBoundedDefectMedium c c₀ x₀ x₁ h) (ω : ℝ) {n : ℤ} (hn : n ≠ 0) :
    helmholtzTransferMatrix c ω (boundedDefectMesh x₀ x₁ h n)
        (boundedDefectMesh x₀ x₁ h (n + 1)) =
      helmholtzTransferMatrix c₀ ω 0 h := by
  have hper : ∀ᵐ t ∂volume.restrict (Ioo 0 h),
      (c (boundedDefectMesh x₀ x₁ h n + t))⁻¹ ^ 2 = (c₀ t)⁻¹ ^ 2 := by
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact hmed.2.2.2.2.1 n hlt
    · exact hmed.2.2.2.2.2 n hgt
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hper
  have hshift := helmholtzTransferMatrix_shift hmed.2.2.1 hmed.1.2.1 ω
    (boundedDefectMesh x₀ x₁ h n) hmed.1.1.le
    (hper.mono fun t ht ↦ by simpa only [add_comm t] using ht)
  rwa [zero_add, add_comm h, ← boundedDefectMesh_succ_of_ne_zero hn] at hshift

/-- On every exterior cell `[x_n, x_{n+1}]` (`n ≠ 0`), the inverse-square integral of `c` equals
that of `c₀` on `[0, h]`. -/
theorem IsBoundedDefectMedium.integral_invSq_cell {c c₀ : ℝ → ℝ} {x₀ x₁ h : ℝ}
    (hmed : IsBoundedDefectMedium c c₀ x₀ x₁ h) {n : ℤ} (hn : n ≠ 0) :
    ∫ s in boundedDefectMesh x₀ x₁ h n..boundedDefectMesh x₀ x₁ h (n + 1), (c s)⁻¹ ^ 2 =
      ∫ s in (0 : ℝ)..h, (c₀ s)⁻¹ ^ 2 := by
  have hper : ∀ᵐ t ∂volume.restrict (Ioo 0 h),
      (c (boundedDefectMesh x₀ x₁ h n + t))⁻¹ ^ 2 = (c₀ t)⁻¹ ^ 2 := by
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact hmed.2.2.2.2.1 n hlt
    · exact hmed.2.2.2.2.2 n hgt
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hper
  have hshift := intervalIntegral.integral_comp_add_right (fun s ↦ (c s)⁻¹ ^ 2)
    (boundedDefectMesh x₀ x₁ h n) (a := 0) (b := h)
  rw [zero_add, add_comm h, ← boundedDefectMesh_succ_of_ne_zero hn] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hper] with t ht hm
  rw [uIoc_of_le hmed.1.1.le] at hm
  simpa only [add_comm t] using ht hm

end BoundedDefectMesh

/-! ### 2. Defect Transfer Matrices and Discrete Propagation -/

section DefectTransfer

/-- Left-to-right defect transfer matrix `D^L(ω)` propagating `(u(x₀), u'(x₀))ᵀ` to
`(u(x₁), u'(x₁))ᵀ` (`\eqref{eq:defect_matrix}`). -/
@[expose] noncomputable def leftDefectMatrix (c : ℝ → ℝ) (ω x₀ x₁ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  helmholtzTransferMatrix c ω x₀ x₁

theorem leftDefectMatrix_def (c : ℝ → ℝ) (ω x₀ x₁ : ℝ) :
    leftDefectMatrix c ω x₀ x₁ = helmholtzTransferMatrix c ω x₀ x₁ := rfl

@[simp, grind =]
theorem leftDefectMatrix_apply (c : ℝ → ℝ) (ω x₀ x₁ : ℝ) (i j : Fin 2) :
    leftDefectMatrix c ω x₀ x₁ i j = helmholtzTransferMatrix c ω x₀ x₁ i j := rfl

/-- Right-to-left defect transfer matrix `D^R(ω)` propagating `(u(x₁), u'(x₁))ᵀ` to
`(u(x₀), u'(x₀))ᵀ` (`\eqref{eq:defect_matrix_right}`). -/
@[expose] noncomputable def rightDefectMatrix (c : ℝ → ℝ) (ω x₀ x₁ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  helmholtzTransferMatrix c ω x₁ x₀

theorem rightDefectMatrix_def (c : ℝ → ℝ) (ω x₀ x₁ : ℝ) :
    rightDefectMatrix c ω x₀ x₁ = helmholtzTransferMatrix c ω x₁ x₀ := rfl

@[simp, grind =]
theorem rightDefectMatrix_apply (c : ℝ → ℝ) (ω x₀ x₁ : ℝ) (i j : Fin 2) :
    rightDefectMatrix c ω x₀ x₁ i j = helmholtzTransferMatrix c ω x₁ x₀ i j := rfl

theorem det_leftDefectMatrix {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c) (ω x₀ x₁ : ℝ) :
    (leftDefectMatrix c ω x₀ x₁).det = 1 :=
  det_helmholtzTransferMatrix hc ω x₀ x₁

theorem det_rightDefectMatrix {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c) (ω x₀ x₁ : ℝ) :
    (rightDefectMatrix c ω x₀ x₁).det = 1 :=
  det_helmholtzTransferMatrix hc ω x₁ x₀

/-- Inversion relation `D^R = (D^L)⁻¹`. -/
theorem rightDefectMatrix_eq_inv {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c) (ω x₀ x₁ : ℝ) :
    rightDefectMatrix c ω x₀ x₁ = (leftDefectMatrix c ω x₀ x₁)⁻¹ :=
  helmholtzTransferMatrix_inv hc ω x₀ x₁

/-- Reflection symmetry `S D^R S = D^L` and diagonal equality `D^L_{11} = D^L_{22}` when the
defect is symmetric on `(x₀, x₁)`. -/
theorem helmholtzSymmetryMat_mul_rightDefectMatrix_mul_helmholtzSymmetryMat {c : ℝ → ℝ}
    (hc : IsInvSqLocIntegrable c) (ω : ℝ) {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁)
    (hsymm : ∀ᵐ t ∂volume.restrict (Ioo 0 (x₁ - x₀)),
      (c (x₀ + t))⁻¹ ^ 2 = (c (x₁ - t))⁻¹ ^ 2) :
    helmholtzSymmetryMat * rightDefectMatrix c ω x₀ x₁ * helmholtzSymmetryMat =
      leftDefectMatrix c ω x₀ x₁ ∧
      (leftDefectMatrix c ω x₀ x₁) 0 0 = (leftDefectMatrix c ω x₀ x₁) 1 1 := by
  have hrel := helmholtzTransferMatrix_symm_rel hc ω hx hsymm
  dsimp only at hrel
  refine ⟨?_, hrel.2.2⟩
  rw [rightDefectMatrix_eq_inv hc ω x₀ x₁, leftDefectMatrix_def, ← hrel.1]
  simp only [← Matrix.mul_assoc, helmholtzSymmetryMat_sq, one_mul]
  simp only [Matrix.mul_assoc, helmholtzSymmetryMat_sq, mul_one]

private lemma map_ofReal_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma map_ofReal_sub (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal := by
  ext i j; simp

/-- Forward discrete propagation equation `\eqref{eq:transfer_defect}` across all `n : ℤ`. -/
theorem boundedDefect_step_forward {c c₀ : ℝ → ℝ} {x₀ x₁ h ω : ℝ} {u v : ℝ → ℂ}
    (hmed : IsBoundedDefectMedium c c₀ x₀ x₁ h) (hsol : IsHelmholtzSol c (ω : ℂ) u v) (n : ℤ) :
    let T := helmholtzTransferMatrix c₀ ω 0 h
    let DL := leftDefectMatrix c ω x₀ x₁
    let U : ℤ → Fin 2 → ℂ := fun k i ↦
      if i = 0 then u (boundedDefectMesh x₀ x₁ h k) else v (boundedDefectMesh x₀ x₁ h k)
    U (n + 1) = (T.map Complex.ofReal) *ᵥ U n +
      if n = 0 then ((DL - T).map Complex.ofReal) *ᵥ U n else 0 := by
  intro T DL U
  have hprop := IsHelmholtzSol.helmholtzTransferMatrix_map_ofReal_mulVec hmed.2.2.1
    (Complex.ofReal_im ω) hsol (boundedDefectMesh x₀ x₁ h n) (boundedDefectMesh x₀ x₁ h (n + 1))
  rw [Complex.ofReal_re] at hprop
  by_cases hn : n = 0
  · subst hn
    dsimp only [U, DL, leftDefectMatrix_def]
    simp only [zero_add, ↓reduceIte, boundedDefectMesh_zero, boundedDefectMesh_one] at hprop ⊢
    rw [map_ofReal_sub, Matrix.sub_mulVec, add_sub_cancel]
    exact hprop
  · simp only [hn, ↓reduceIte, add_zero]
    rw [hmed.transfer_cell ω hn] at hprop
    exact hprop

/-- Backward discrete propagation equation `\eqref{eq:transfer_defect_right}` across all `n : ℤ`. -/
theorem boundedDefect_step_backward {c c₀ : ℝ → ℝ} {x₀ x₁ h ω : ℝ} {u v : ℝ → ℂ}
    (hmed : IsBoundedDefectMedium c c₀ x₀ x₁ h) (hsol : IsHelmholtzSol c (ω : ℂ) u v) (n : ℤ) :
    let T := helmholtzTransferMatrix c₀ ω 0 h
    let S := helmholtzSymmetryMat
    let DR := rightDefectMatrix c ω x₀ x₁
    let U : ℤ → Fin 2 → ℂ := fun k i ↦
      if i = 0 then u (boundedDefectMesh x₀ x₁ h k) else v (boundedDefectMesh x₀ x₁ h k)
    U (n - 1) = ((S * T * S).map Complex.ofReal) *ᵥ U n +
      if n = 1 then ((DR - S * T * S).map Complex.ofReal) *ᵥ U n else 0 := by
  intro T S DR U
  have hprop := IsHelmholtzSol.helmholtzTransferMatrix_map_ofReal_mulVec hmed.2.2.1
    (Complex.ofReal_im ω) hsol (boundedDefectMesh x₀ x₁ h n) (boundedDefectMesh x₀ x₁ h (n - 1))
  rw [Complex.ofReal_re] at hprop
  by_cases hn : n = 1
  · subst hn
    dsimp only [U, DR, rightDefectMatrix_def]
    simp only [sub_self, ↓reduceIte, boundedDefectMesh_one, boundedDefectMesh_zero] at hprop ⊢
    rw [map_ofReal_sub, Matrix.sub_mulVec, add_sub_cancel]
    exact hprop
  · simp only [hn, ↓reduceIte, add_zero]
    have hinv : helmholtzTransferMatrix c ω (boundedDefectMesh x₀ x₁ h n)
        (boundedDefectMesh x₀ x₁ h (n - 1)) = S * T * S := by
      rw [helmholtzTransferMatrix_inv hmed.2.2.1 ω]
      have hcell := hmed.transfer_cell ω (n := n - 1) (by omega)
      rw [sub_add_cancel] at hcell
      rw [hcell, (hmed.1.transfer_symm_rel ω).1]
    rw [hinv] at hprop
    exact hprop

/-- Summed symmetric discrete difference equation `\eqref{eq:discrete}` across all `n : ℤ`. -/
theorem boundedDefect_diff_sum {c c₀ : ℝ → ℝ} {x₀ x₁ h ω : ℝ} {u v : ℝ → ℂ}
    (hmed : IsBoundedDefectMedium c c₀ x₀ x₁ h) (hsol : IsHelmholtzSol c (ω : ℂ) u v) (n : ℤ) :
    let T := helmholtzTransferMatrix c₀ ω 0 h
    let S := helmholtzSymmetryMat
    let DL := leftDefectMatrix c ω x₀ x₁
    let DR := rightDefectMatrix c ω x₀ x₁
    let U : ℤ → Fin 2 → ℂ := fun k i ↦
      if i = 0 then u (boundedDefectMesh x₀ x₁ h k) else v (boundedDefectMesh x₀ x₁ h k)
    U (n + 1) + (S.map Complex.ofReal) *ᵥ U (n - 1) =
      ((2 • T).map Complex.ofReal) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then u (boundedDefectMesh x₀ x₁ h n) else 0) +
      (if n = 0 then ((DL - T).map Complex.ofReal) *ᵥ U n else 0) +
      (if n = 1 then ((S * DR * S - T).map Complex.ofReal) *ᵥ ((S.map Complex.ofReal) *ᵥ U n)
        else 0) := by
  intro T S DL DR U
  have hfwd := boundedDefect_step_forward hmed hsol n
  change U (n + 1) = (T.map Complex.ofReal) *ᵥ U n +
    if n = 0 then ((DL - T).map Complex.ofReal) *ᵥ U n else 0 at hfwd
  have hbwd0 := boundedDefect_step_backward hmed hsol n
  change U (n - 1) = ((S * T * S).map Complex.ofReal) *ᵥ U n +
    if n = 1 then ((DR - S * T * S).map Complex.ofReal) *ᵥ U n else 0 at hbwd0
  have hbwd := congrArg ((S.map Complex.ofReal) *ᵥ ·) hbwd0
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← map_ofReal_mul] at hbwd
  have hSTS : S * (S * T * S) = T * S := by
    dsimp only [S]
    simp only [← Matrix.mul_assoc, helmholtzSymmetryMat_sq, one_mul]
  rw [hSTS] at hbwd
  have hbulk : (T.map Complex.ofReal) *ᵥ U n + ((T * S).map Complex.ofReal) *ᵥ U n =
      ((2 • T).map Complex.ofReal) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then u (boundedDefectMesh x₀ x₁ h n) else 0) := by
    rw [map_ofReal_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
    have hvec : U n + (S.map Complex.ofReal) *ᵥ U n =
        (2 : ℂ) • (fun i : Fin 2 ↦ if i = 0 then u (boundedDefectMesh x₀ x₁ h n) else 0) := by
      ext i
      fin_cases i <;> simp [S, U, two_mul]
    rw [hvec, Matrix.mulVec_smul]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, two_mul] <;> ring
  have hdef1 :
      (S.map Complex.ofReal) *ᵥ
        (if n = 1 then ((DR - S * T * S).map Complex.ofReal) *ᵥ U n else 0) =
      if n = 1 then ((S * DR * S - T).map Complex.ofReal) *ᵥ ((S.map Complex.ofReal) *ᵥ U n)
      else 0 := by
    by_cases hn1 : n = 1
    · simp only [hn1, ↓reduceIte]
      rw [Matrix.mulVec_mulVec, ← map_ofReal_mul, Matrix.mulVec_mulVec, ← map_ofReal_mul]
      congr 2
      dsimp only [S]
      rw [Matrix.mul_sub, Matrix.sub_mul]
      simp only [← Matrix.mul_assoc, helmholtzSymmetryMat_sq, one_mul]
      simp only [Matrix.mul_assoc, helmholtzSymmetryMat_sq, mul_one]
    · simp [hn1]
  rw [hfwd, hbwd, hdef1]
  calc (T.map Complex.ofReal) *ᵥ U n +
        (if n = 0 then ((DL - T).map Complex.ofReal) *ᵥ U n else 0) +
        (((T * S).map Complex.ofReal) *ᵥ U n +
          if n = 1 then ((S * DR * S - T).map Complex.ofReal) *ᵥ ((S.map Complex.ofReal) *ᵥ U n)
          else 0)
      = ((T.map Complex.ofReal) *ᵥ U n + ((T * S).map Complex.ofReal) *ᵥ U n) +
          (if n = 0 then ((DL - T).map Complex.ofReal) *ᵥ U n else 0) +
          (if n = 1 then ((S * DR * S - T).map Complex.ofReal) *ᵥ ((S.map Complex.ofReal) *ᵥ U n)
            else 0) := by abel
    _ = ((2 • T).map Complex.ofReal) *ᵥ
          (fun i : Fin 2 ↦ if i = 0 then u (boundedDefectMesh x₀ x₁ h n) else 0) +
          (if n = 0 then ((DL - T).map Complex.ofReal) *ᵥ U n else 0) +
          (if n = 1 then ((S * DR * S - T).map Complex.ofReal) *ᵥ ((S.map Complex.ofReal) *ᵥ U n)
            else 0) := by rw [hbulk]

/-- Skew-symmetric discrete difference equation (line 359 of `SSH_HFH-arXiv.tex`) across `n : ℤ`. -/
theorem boundedDefect_diff_sub {c c₀ : ℝ → ℝ} {x₀ x₁ h ω : ℝ} {u v : ℝ → ℂ}
    (hmed : IsBoundedDefectMedium c c₀ x₀ x₁ h) (hsol : IsHelmholtzSol c (ω : ℂ) u v) (n : ℤ) :
    let T := helmholtzTransferMatrix c₀ ω 0 h
    let S := helmholtzSymmetryMat
    let DL := leftDefectMatrix c ω x₀ x₁
    let DR := rightDefectMatrix c ω x₀ x₁
    let U : ℤ → Fin 2 → ℂ := fun k i ↦
      if i = 0 then u (boundedDefectMesh x₀ x₁ h k) else v (boundedDefectMesh x₀ x₁ h k)
    U (n + 1) - (S.map Complex.ofReal) *ᵥ U (n - 1) =
      ((2 • T).map Complex.ofReal) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then 0 else v (boundedDefectMesh x₀ x₁ h n)) +
      (if n = 0 then ((DL - T).map Complex.ofReal) *ᵥ U n else 0) +
      (if n = 1 then ((S * DR * S - T).map Complex.ofReal) *ᵥ (-((S.map Complex.ofReal) *ᵥ U n))
        else 0) := by
  intro T S DL DR U
  have hfwd := boundedDefect_step_forward hmed hsol n
  change U (n + 1) = (T.map Complex.ofReal) *ᵥ U n +
    if n = 0 then ((DL - T).map Complex.ofReal) *ᵥ U n else 0 at hfwd
  have hbwd0 := boundedDefect_step_backward hmed hsol n
  change U (n - 1) = ((S * T * S).map Complex.ofReal) *ᵥ U n +
    if n = 1 then ((DR - S * T * S).map Complex.ofReal) *ᵥ U n else 0 at hbwd0
  have hbwd := congrArg ((S.map Complex.ofReal) *ᵥ ·) hbwd0
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← map_ofReal_mul] at hbwd
  have hSTS : S * (S * T * S) = T * S := by
    dsimp only [S]
    simp only [← Matrix.mul_assoc, helmholtzSymmetryMat_sq, one_mul]
  rw [hSTS] at hbwd
  have hbulk : (T.map Complex.ofReal) *ᵥ U n - ((T * S).map Complex.ofReal) *ᵥ U n =
      ((2 • T).map Complex.ofReal) *ᵥ
        (fun i : Fin 2 ↦ if i = 0 then 0 else v (boundedDefectMesh x₀ x₁ h n)) := by
    rw [map_ofReal_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
    have hvec : U n - (S.map Complex.ofReal) *ᵥ U n =
        (2 : ℂ) • (fun i : Fin 2 ↦ if i = 0 then 0 else v (boundedDefectMesh x₀ x₁ h n)) := by
      ext i
      fin_cases i <;> simp [S, U, two_mul]
    rw [hvec, Matrix.mulVec_smul]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, two_mul] <;> ring
  have hdef1 :
      -((S.map Complex.ofReal) *ᵥ
          (if n = 1 then ((DR - S * T * S).map Complex.ofReal) *ᵥ U n else 0)) =
        if n = 1 then ((S * DR * S - T).map Complex.ofReal) *ᵥ
          (-((S.map Complex.ofReal) *ᵥ U n))
        else 0 := by
    by_cases hn1 : n = 1
    · simp only [hn1, ↓reduceIte]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← map_ofReal_mul, Matrix.mulVec_mulVec,
        ← map_ofReal_mul]
      congr 3
      dsimp only [S]
      rw [Matrix.mul_sub, Matrix.sub_mul]
      simp only [← Matrix.mul_assoc, helmholtzSymmetryMat_sq, one_mul]
      simp only [Matrix.mul_assoc, helmholtzSymmetryMat_sq, mul_one]
    · simp [hn1]
  rw [hfwd, hbwd]
  calc (T.map Complex.ofReal) *ᵥ U n +
        (if n = 0 then ((DL - T).map Complex.ofReal) *ᵥ U n else 0) -
        (((T * S).map Complex.ofReal) *ᵥ U n +
          (S.map Complex.ofReal) *ᵥ
            (if n = 1 then ((DR - S * T * S).map Complex.ofReal) *ᵥ U n else 0))
      = ((T.map Complex.ofReal) *ᵥ U n - ((T * S).map Complex.ofReal) *ᵥ U n) +
          (if n = 0 then ((DL - T).map Complex.ofReal) *ᵥ U n else 0) +
          (-((S.map Complex.ofReal) *ᵥ
            (if n = 1 then ((DR - S * T * S).map Complex.ofReal) *ᵥ U n else 0))) := by abel
    _ = ((2 • T).map Complex.ofReal) *ᵥ
          (fun i : Fin 2 ↦ if i = 0 then 0 else v (boundedDefectMesh x₀ x₁ h n)) +
          (if n = 0 then ((DL - T).map Complex.ofReal) *ᵥ U n else 0) +
          (if n = 1 then ((S * DR * S - T).map Complex.ofReal) *ᵥ
            (-((S.map Complex.ofReal) *ᵥ U n))
            else 0) := by rw [hbulk, hdef1]

/-- Closed-form right propagation `\eqref{eq:eigenval_right}` for `1 ≤ n`. -/
theorem boundedDefect_state_of_pos {c c₀ : ℝ → ℝ} {x₀ x₁ h ω : ℝ} {u v : ℝ → ℂ}
    (hmed : IsBoundedDefectMedium c c₀ x₀ x₁ h) (hsol : IsHelmholtzSol c (ω : ℂ) u v)
    {n : ℤ} (hn : 1 ≤ n) :
    let T := helmholtzTransferMatrix c₀ ω 0 h
    let DL := leftDefectMatrix c ω x₀ x₁
    let U : ℤ → Fin 2 → ℂ := fun k i ↦
      if i = 0 then u (boundedDefectMesh x₀ x₁ h k) else v (boundedDefectMesh x₀ x₁ h k)
    U n = (((T ^ (n - 1).natAbs) * DL).map Complex.ofReal) *ᵥ U 0 := by
  intro T DL U
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).natAbs, by omega⟩
  have hnat : (((k : ℤ) + 1 - 1).natAbs) = k := by omega
  rw [hnat]
  clear hn hnat
  induction k with
  | zero =>
    have h0 := boundedDefect_step_forward hmed hsol 0
    dsimp only at h0
    simp only [zero_add, ↓reduceIte, pow_zero, one_mul] at h0 ⊢
    rw [map_ofReal_sub, Matrix.sub_mulVec, add_sub_cancel] at h0
    exact h0
  | succ m ih =>
    have hm_pos : (m : ℤ) + 1 ≠ 0 := by omega
    have hstep := boundedDefect_step_forward hmed hsol ((m : ℤ) + 1)
    dsimp only at hstep
    simp only [hm_pos, ↓reduceIte, add_zero] at hstep
    change U (((m + 1 : ℕ) : ℤ) + 1) = (T.map Complex.ofReal) *ᵥ U ((m : ℤ) + 1) at hstep
    rw [hstep, ih, pow_succ', Matrix.mul_assoc, Matrix.mulVec_mulVec]
    simp only [map_ofReal_mul]

/-- Closed-form left propagation `\eqref{eq:eigenval_left}` for `n ≤ 0`. -/
theorem boundedDefect_state_of_nonpos {c c₀ : ℝ → ℝ} {x₀ x₁ h ω : ℝ} {u v : ℝ → ℂ}
    (hmed : IsBoundedDefectMedium c c₀ x₀ x₁ h) (hsol : IsHelmholtzSol c (ω : ℂ) u v)
    {n : ℤ} (hn : n ≤ 0) :
    let T := helmholtzTransferMatrix c₀ ω 0 h
    let S := helmholtzSymmetryMat
    let U : ℤ → Fin 2 → ℂ := fun k i ↦
      if i = 0 then u (boundedDefectMesh x₀ x₁ h k) else v (boundedDefectMesh x₀ x₁ h k)
    U n = ((S * (T ^ n.natAbs) * S).map Complex.ofReal) *ᵥ U 0 := by
  intro T S U
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨n.natAbs, by omega⟩
  have hnat : (-(k : ℤ)).natAbs = k := Int.natAbs_neg _
  rw [hnat]
  clear hn hnat
  induction k with
  | zero =>
    simp [S, pow_zero]
  | succ m ih =>
    have hm_ne : -(m : ℤ) ≠ 1 := by omega
    have hstep := boundedDefect_step_backward hmed hsol (-(m : ℤ))
    dsimp only at hstep
    simp only [hm_ne, ↓reduceIte, add_zero] at hstep
    change U (-(m : ℤ) - 1) = ((S * T * S).map Complex.ofReal) *ᵥ U (-(m : ℤ)) at hstep
    rw [show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 by push_cast; ring, hstep, ih,
      Matrix.mulVec_mulVec, ← map_ofReal_mul]
    congr 2
    calc (S * T * S) * (S * T ^ m * S)
        = S * T * (S * S) * T ^ m * S := by simp only [Matrix.mul_assoc]
      _ = S * (T * T ^ m) * S := by
          rw [helmholtzSymmetryMat_sq, mul_one]
          simp only [Matrix.mul_assoc]
      _ = S * T ^ (m + 1) * S := by rw [← pow_succ']

end DefectTransfer

/-! ### 3. Theorem 1: Eigenfrequency and Initial-Data Characterization -/

section Theorem1

private def ofRealVec (v : Fin 2 → ℝ) : Fin 2 → ℂ := fun i ↦ (v i : ℂ)

@[simp]
private lemma ofRealVec_apply (v : Fin 2 → ℝ) (i : Fin 2) : ofRealVec v i = (v i : ℂ) := rfl

private lemma ofRealVec_smul (a : ℝ) (v : Fin 2 → ℝ) :
    ofRealVec (a • v) = (a : ℂ) • ofRealVec v := by
  ext i; simp

private lemma map_ofReal_pow (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    (M ^ k).map Complex.ofReal = (M.map Complex.ofReal) ^ k := by
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ m ih =>
    rw [pow_succ', pow_succ', map_ofReal_mul, ih]

private lemma map_ofReal_mulVec_ofRealVec (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    (M.map Complex.ofReal) *ᵥ ofRealVec v = ofRealVec (M *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma pow_map_ofReal_mulVec_eigenvector {M : Matrix (Fin 2) (Fin 2) ℝ} {lam : ℝ}
    {v : Fin 2 → ℝ} (hv : M *ᵥ v = lam • v) (k : ℕ) :
    ((M.map Complex.ofReal) ^ k) *ᵥ ofRealVec v = ((lam : ℂ) ^ k) • ofRealVec v := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      map_ofReal_mulVec_ofRealVec, hv, ofRealVec_smul, smul_smul, mul_comm, ← pow_succ']

private lemma annihilation_of_pow_tendsto_zero {T : Matrix (Fin 2) (Fin 2) ℝ}
    {lam1 lam2 : ℝ} {v1 v2 : Fin 2 → ℝ}
    (h1 : |lam1| < 1) (h2 : 1 < |lam2|) (hv2_ne : v2 ≠ 0)
    (hv1 : T *ᵥ v1 = lam1 • v1) (hv2 : T *ᵥ v2 = lam2 • v2)
    (hbasis : v1 0 * v2 1 - v1 1 * v2 0 ≠ 0)
    {z : Fin 2 → ℂ}
    (htend : Tendsto (fun k : ℕ ↦ ((T.map Complex.ofReal) ^ k) *ᵥ z) atTop (𝓝 0)) :
    -(v1 1 : ℂ) * z 0 + (v1 0 : ℂ) * z 1 = 0 := by
  let Δ : ℂ := ((v1 0 * v2 1 - v1 1 * v2 0 : ℝ) : ℂ)
  have hΔ : Δ ≠ 0 := Complex.ofReal_ne_zero.mpr hbasis
  have hΔ' : (v1 0 : ℂ) * (v2 1 : ℂ) - (v1 1 : ℂ) * (v2 0 : ℂ) ≠ 0 := by
    exact_mod_cast hbasis
  have hΔ'' : (v2 1 : ℂ) * (v1 0 : ℂ) - (v2 0 : ℂ) * (v1 1 : ℂ) ≠ 0 := by
    intro h; apply hΔ'; linear_combination h
  let c₁ : ℂ := (z 0 * (v2 1 : ℂ) - z 1 * (v2 0 : ℂ)) / Δ
  let c₂ : ℂ := (-(v1 1 : ℂ) * z 0 + (v1 0 : ℂ) * z 1) / Δ
  have hz_decomp : z = c₁ • ofRealVec v1 + c₂ • ofRealVec v2 := by
    ext i
    fin_cases i
    · simp only [c₁, c₂, Δ, Pi.add_apply, Pi.smul_apply, ofRealVec_apply, smul_eq_mul]
      push_cast
      field_simp [hΔ', hΔ'']
      ring
    · simp only [c₁, c₂, Δ, Pi.add_apply, Pi.smul_apply, ofRealVec_apply, smul_eq_mul]
      push_cast
      field_simp [hΔ', hΔ'']
      ring
  have hpow : ∀ k : ℕ, ((T.map Complex.ofReal) ^ k) *ᵥ z =
      (c₁ * (lam1 : ℂ) ^ k) • ofRealVec v1 + (c₂ * (lam2 : ℂ) ^ k) • ofRealVec v2 := fun k ↦ by
    rw [hz_decomp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      pow_map_ofReal_mulVec_eigenvector hv1 k, pow_map_ofReal_mulVec_eigenvector hv2 k,
      smul_smul, smul_smul]
  have hterm1 : Tendsto (fun k : ℕ ↦ (c₁ * (lam1 : ℂ) ^ k) • ofRealVec v1) atTop (𝓝 0) := by
    have hpow1 : Tendsto (fun k : ℕ ↦ (lam1 : ℂ) ^ k) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg lam1) h1
    simpa only [mul_zero, zero_smul] using (tendsto_const_nhds.mul hpow1).smul_const (ofRealVec v1)
  have hterm2 : Tendsto (fun k : ℕ ↦ (c₂ * (lam2 : ℂ) ^ k) • ofRealVec v2) atTop (𝓝 0) := by
    have hsub : (fun k : ℕ ↦ (c₂ * (lam2 : ℂ) ^ k) • ofRealVec v2) =
        fun k ↦ ((T.map Complex.ofReal) ^ k) *ᵥ z - (c₁ * (lam1 : ℂ) ^ k) • ofRealVec v1 :=
      funext fun k ↦ by rw [hpow k, add_sub_cancel_left]
    rw [hsub]
    simpa only [sub_zero] using htend.sub hterm1
  have hc₂ : c₂ = 0 := by
    by_contra hc₂_ne
    have hv2C_ne : ofRealVec v2 ≠ 0 := fun h0 ↦ hv2_ne (by
      ext i
      have := congrFun h0 i
      simpa using this)
    have hpos : 0 < ‖c₂‖ * ‖ofRealVec v2‖ :=
      mul_pos (norm_pos_iff.mpr hc₂_ne) (norm_pos_iff.mpr hv2C_ne)
    have hnorm_lim := hterm2.norm
    rw [norm_zero] at hnorm_lim
    have hge : ∀ k : ℕ, ‖c₂‖ * ‖ofRealVec v2‖ ≤
        ‖(c₂ * (lam2 : ℂ) ^ k) • ofRealVec v2‖ := fun k ↦ by
      rw [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hpow_ge : 1 ≤ |lam2| ^ k := one_le_pow₀ h2.le
      calc ‖c₂‖ * ‖ofRealVec v2‖
          = (‖c₂‖ * 1) * ‖ofRealVec v2‖ := by ring
        _ ≤ (‖c₂‖ * |lam2| ^ k) * ‖ofRealVec v2‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_ge (norm_nonneg _))
              (norm_nonneg _)
    have hle := ge_of_tendsto hnorm_lim (Eventually.of_forall hge)
    linarith
  exact (div_eq_zero_iff.mp hc₂).resolve_right hΔ

/-- **Band-gap necessity for localised defect modes (Theorem 1, spectral part).** Any localised
eigenmode `(u, v)` on a bounded-defect medium has real eigenfrequency `ω` lying strictly outside
the Floquet–Bloch spectrum `blochSpectrum c₀ h`. -/
theorem not_mem_blochSpectrum_of_boundedDefect_localized {c c₀ : ℝ → ℝ} {x₀ x₁ h : ℝ}
    {ω : ℂ} {u v : ℝ → ℂ} (hmed : IsBoundedDefectMedium c c₀ x₀ x₁ h)
    (hloc : IsHelmholtzLocalizedSol c ω u v) :
    ω.im = 0 ∧ ω.re ∉ blochSpectrum c₀ h := by
  have hω_im : ω.im = 0 := hloc.im_eq_zero hmed.2.2.1 hmed.2.2.2.1
  refine ⟨hω_im, fun hmem ↦ ?_⟩
  have hω_eq : (ω.re : ℂ) = ω := Complex.ext rfl hω_im.symm
  have hsol_re : IsHelmholtzSol c (ω.re : ℂ) u v := hω_eq ▸ hloc.1
  let T := helmholtzTransferMatrix c₀ ω.re 0 h
  let DL := leftDefectMatrix c ω.re x₀ x₁
  have htr : |T.trace| ≤ 2 := (mem_blochSpectrum_iff_abs_trace_le_two hmed.1.2.1 h ω.re).mp hmem
  have hdetT : T.det = 1 := det_helmholtzTransferMatrix hmed.1.2.1 ω.re 0 h
  let U : ℤ → Fin 2 → ℂ := fun k i ↦
    if i = 0 then u (boundedDefectMesh x₀ x₁ h k) else v (boundedDefectMesh x₀ x₁ h k)
  have hzero_sol : IsHelmholtzSol c (ω.re : ℂ) (fun _ ↦ 0) (fun _ ↦ 0) :=
    fun _ _ _ ↦ ⟨continuousOn_const, continuousOn_const, fun _ _ ↦ ⟨by simp, by simp⟩⟩
  have hU0 : U 0 ≠ 0 := by
    intro h0
    have hu0 : u x₀ = 0 := by simpa [U] using congrFun h0 0
    have hv0 : v x₀ = 0 := by simpa [U] using congrFun h0 1
    obtain ⟨x, hx⟩ := hloc.2.1
    have hzero := eq_of_isHelmholtzSol_eq_at hmed.2.2.1 hsol_re hzero_sol hu0 hv0
    rcases hx with hu | hv
    · exact hu (congrFun hzero.1 x)
    · exact hv (congrFun hzero.2 x)
  let w : Fin 2 → ℂ := (DL.map Complex.ofReal) *ᵥ U 0
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hdetDL : (DL.map Complex.ofReal).det = 1 := by
      rw [Matrix.det_fin_two]; simp only [Matrix.map_apply]
      dsimp only [DL, leftDefectMatrix_def]
      have hdetR := det_leftDefectMatrix hmed.2.2.1 ω.re x₀ x₁
      rw [leftDefectMatrix_def, Matrix.det_fin_two] at hdetR
      exact_mod_cast hdetR
    have hinv := congrArg ((DL.map Complex.ofReal)⁻¹ *ᵥ ·) hw0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by rw [hdetDL]; exact isUnit_one),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hU0 hinv
  have hpow_eq : ∀ k : ℕ, ((T.map Complex.ofReal) ^ k) *ᵥ w = U ((k : ℤ) + 1) := fun k ↦ by
    have hp := boundedDefect_state_of_pos hmed hsol_re (n := (k : ℤ) + 1) (by omega)
    change U ((k : ℤ) + 1) =
      (((T ^ ((k : ℤ) + 1 - 1).natAbs) * DL).map Complex.ofReal) *ᵥ U 0 at hp
    have hnat : (((k : ℤ) + 1 - 1).natAbs) = k := by omega
    rw [hnat, map_ofReal_mul, map_ofReal_pow, ← Matrix.mulVec_mulVec] at hp
    exact hp.symm
  have htend_U : Tendsto (fun k : ℕ ↦ U ((k : ℤ) + 1)) atTop (𝓝 0) := by
    have hmesh :
        Tendsto (fun k : ℕ ↦ boundedDefectMesh x₀ x₁ h ((k + 1 : ℕ) : ℤ)) atTop atTop :=
      (tendsto_boundedDefectMesh_atTop hmed.1.1).comp (tendsto_add_atTop_nat 1)
    have hu_lim :
        Tendsto (fun k : ℕ ↦ u (boundedDefectMesh x₀ x₁ h ((k : ℤ) + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hloc.2.2.1.comp hmesh
    have hv_lim :
        Tendsto (fun k : ℕ ↦ v (boundedDefectMesh x₀ x₁ h ((k : ℤ) + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hloc.2.2.2.1.comp hmesh
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [U] using hu_lim
    · simpa [U] using hv_lim
  exact not_tendsto_zero_pow_mulVec_of_abs_trace_le_two hdetT htr hw_ne
    (by simpa only [hpow_eq] using htend_U)

/-- **Theorem 1 (necessity).** Any localised eigenmode `(u, v)` on a bounded-defect medium has real
eigenfrequency `ω ∉ blochSpectrum c₀ h`, satisfies `V₂₁ u(x₀) = -V₁₁ u'(x₀)`, and satisfies the
defect dispersion relation `(-V₂₁, V₁₁) D^L (V₁₁, -V₂₁)ᵀ = 0`. -/
theorem thm_localised_necessity {c c₀ : ℝ → ℝ} {x₀ x₁ h : ℝ} {ω : ℂ} {u v : ℝ → ℂ}
    (hmed : IsBoundedDefectMedium c c₀ x₀ x₁ h) (hloc : IsHelmholtzLocalizedSol c ω u v) :
    ω.im = 0 ∧ ω.re ∉ blochSpectrum c₀ h ∧
      let T := helmholtzTransferMatrix c₀ ω.re 0 h
      let DL := leftDefectMatrix c ω.re x₀ x₁
      ∀ (lam1 lam2 : ℝ) (v1 v2 : Fin 2 → ℝ),
        |lam1| < 1 → 1 < |lam2| → lam1 * lam2 = 1 →
        T *ᵥ v1 = lam1 • v1 → T *ᵥ v2 = lam2 • v2 →
        v1 0 * v2 1 - v1 1 * v2 0 ≠ 0 →
        (v1 1 : ℂ) * u x₀ = -(v1 0 : ℂ) * v x₀ ∧
          ((-v1 1 : ℂ) * ((DL 0 0 : ℂ) * (v1 0 : ℂ) + (DL 0 1 : ℂ) * (-v1 1 : ℂ)) +
            (v1 0 : ℂ) * ((DL 1 0 : ℂ) * (v1 0 : ℂ) + (DL 1 1 : ℂ) * (-v1 1 : ℂ))) = 0 ∧
          (-v1 1) * (DL 0 0 * v1 0 + DL 0 1 * (-v1 1)) +
            v1 0 * (DL 1 0 * v1 0 + DL 1 1 * (-v1 1)) = 0 := by
  obtain ⟨hω_im, hnot_mem⟩ := not_mem_blochSpectrum_of_boundedDefect_localized hmed hloc
  refine ⟨hω_im, hnot_mem, ?_⟩
  intro T DL lam1 lam2 v1 v2 h1 h2 _ hv1 hv2 hbasis
  have hω_eq : (ω.re : ℂ) = ω := Complex.ext rfl hω_im.symm
  have hsol_re : IsHelmholtzSol c (ω.re : ℂ) u v := hω_eq ▸ hloc.1
  have hv1_ne : v1 ≠ 0 := fun h0 ↦ hbasis (by simp [h0])
  have hv2_ne : v2 ≠ 0 := fun h0 ↦ hbasis (by simp [h0])
  let U : ℤ → Fin 2 → ℂ := fun k i ↦
    if i = 0 then u (boundedDefectMesh x₀ x₁ h k) else v (boundedDefectMesh x₀ x₁ h k)
  let S := helmholtzSymmetryMat
  have htend_pos :
      Tendsto (fun k : ℕ ↦ ((T.map Complex.ofReal) ^ k) *ᵥ ((DL.map Complex.ofReal) *ᵥ U 0))
        atTop (𝓝 0) := by
    have hpow : ∀ k : ℕ, ((T.map Complex.ofReal) ^ k) *ᵥ ((DL.map Complex.ofReal) *ᵥ U 0) =
        U ((k : ℤ) + 1) := fun k ↦ by
      have hp := boundedDefect_state_of_pos hmed hsol_re (n := (k : ℤ) + 1) (by omega)
      change U ((k : ℤ) + 1) =
        (((T ^ ((k : ℤ) + 1 - 1).natAbs) * DL).map Complex.ofReal) *ᵥ U 0 at hp
      have hnat : (((k : ℤ) + 1 - 1).natAbs) = k := by omega
      rw [hnat, map_ofReal_mul, map_ofReal_pow, ← Matrix.mulVec_mulVec] at hp
      exact hp.symm
    simp_rw [hpow]
    have hmesh :
        Tendsto (fun k : ℕ ↦ boundedDefectMesh x₀ x₁ h ((k + 1 : ℕ) : ℤ)) atTop atTop :=
      (tendsto_boundedDefectMesh_atTop hmed.1.1).comp (tendsto_add_atTop_nat 1)
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [U, Function.comp_def, Nat.cast_add, Nat.cast_one] using hloc.2.2.1.comp hmesh
    · simpa [U, Function.comp_def, Nat.cast_add, Nat.cast_one] using hloc.2.2.2.1.comp hmesh
  have htend_neg :
      Tendsto (fun k : ℕ ↦ ((T.map Complex.ofReal) ^ k) *ᵥ ((S.map Complex.ofReal) *ᵥ U 0))
        atTop (𝓝 0) := by
    have hpow : ∀ k : ℕ, ((T.map Complex.ofReal) ^ k) *ᵥ ((S.map Complex.ofReal) *ᵥ U 0) =
        (S.map Complex.ofReal) *ᵥ U (-(k : ℤ)) := fun k ↦ by
      have hp := boundedDefect_state_of_nonpos hmed hsol_re (n := -(k : ℤ)) (by omega)
      change U (-(k : ℤ)) = ((S * (T ^ (-(k : ℤ)).natAbs) * S).map Complex.ofReal) *ᵥ U 0 at hp
      rw [Int.natAbs_neg, Int.natAbs_natCast, map_ofReal_mul, map_ofReal_mul, map_ofReal_pow,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hp
      have hinv := congrArg ((S.map Complex.ofReal) *ᵥ ·) hp
      rw [Matrix.mulVec_mulVec, helmholtzSymmetryMat_map_ofReal_sq,
        Matrix.one_mulVec] at hinv
      exact hinv.symm
    simp_rw [hpow]
    have hmesh := tendsto_boundedDefectMesh_atBot (x₀ := x₀) (x₁ := x₁) hmed.1.1
    have hU_bot : Tendsto (fun k : ℕ ↦ U (-(k : ℤ))) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · simpa [U, Function.comp_def] using hloc.2.2.2.2.1.comp hmesh
      · simpa [U, Function.comp_def] using hloc.2.2.2.2.2.comp hmesh
    have hcont : Continuous (fun w : Fin 2 → ℂ ↦ (S.map Complex.ofReal) *ᵥ w) := by
      rw [continuous_pi_iff]
      intro i
      dsimp only [S, Matrix.mulVec, dotProduct]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]
        fun_prop
      · simp only [Fin.mk_one, Fin.isValue]
        fun_prop
    simpa only [Function.comp_def, Matrix.mulVec_zero] using (hcont.tendsto 0).comp hU_bot
  have hleft := annihilation_of_pow_tendsto_zero h1 h2 hv2_ne hv1 hv2 hbasis htend_neg
  have hright := annihilation_of_pow_tendsto_zero h1 h2 hv2_ne hv1 hv2 hbasis htend_pos
  have hinit_rel : (v1 1 : ℂ) * u x₀ = -(v1 0 : ℂ) * v x₀ := by
    have h0 : ((S.map Complex.ofReal) *ᵥ U 0) 0 = u x₀ := by simp [S, U]
    have h1' : ((S.map Complex.ofReal) *ᵥ U 0) 1 = -v x₀ := by simp [S, U]
    rw [h0, h1'] at hleft
    linear_combination -hleft
  have hzero_sol : IsHelmholtzSol c (ω.re : ℂ) (fun _ ↦ 0) (fun _ ↦ 0) :=
    fun _ _ _ ↦ ⟨continuousOn_const, continuousOn_const, fun _ _ ↦ ⟨by simp, by simp⟩⟩
  have hvx₀_ne : v x₀ ≠ 0 := by
    intro hv0
    have hv11_ne : v1 1 ≠ 0 := by
      intro h11
      have hr1 := congrFun hv1 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h11, mul_zero, add_zero,
        Pi.smul_apply, smul_eq_mul] at hr1
      have hT10 : T 1 0 ≠ 0 :=
        (exists_hyperbolic_eigenpairs_of_not_mem_blochSpectrum hmed.1 hnot_mem).2.2.2.1
      have hv10 : v1 0 = 0 := (mul_eq_zero.mp hr1).resolve_left hT10
      exact hv1_ne (by ext i; fin_cases i <;> simp [hv10, h11])
    have hu0 : u x₀ = 0 := by
      rw [hv0, mul_zero] at hinit_rel
      exact (mul_eq_zero.mp hinit_rel).resolve_left (Complex.ofReal_ne_zero.mpr hv11_ne)
    obtain ⟨x, hx⟩ := hloc.2.1
    have hzero := eq_of_isHelmholtzSol_eq_at hmed.2.2.1 hsol_re hzero_sol hu0 hv0
    rcases hx with hu | hv
    · exact hu (congrFun hzero.1 x)
    · exact hv (congrFun hzero.2 x)
  have hdisp_c : ((-v1 1 : ℂ) * ((DL 0 0 : ℂ) * (v1 0 : ℂ) + (DL 0 1 : ℂ) * (-v1 1 : ℂ)) +
      (v1 0 : ℂ) * ((DL 1 0 : ℂ) * (v1 0 : ℂ) + (DL 1 1 : ℂ) * (-v1 1 : ℂ))) = 0 := by
    have hr0 :
        ((DL.map Complex.ofReal) *ᵥ U 0) 0 = (DL 0 0 : ℂ) * u x₀ + (DL 0 1 : ℂ) * v x₀ := by
      simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hr1 :
        ((DL.map Complex.ofReal) *ᵥ U 0) 1 = (DL 1 0 : ℂ) * u x₀ + (DL 1 1 : ℂ) * v x₀ := by
      simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hr0, hr1] at hright
    apply mul_right_cancel₀ hvx₀_ne
    rw [zero_mul]
    calc ((-v1 1 : ℂ) * ((DL 0 0 : ℂ) * (v1 0 : ℂ) + (DL 0 1 : ℂ) * (-v1 1 : ℂ)) +
          (v1 0 : ℂ) * ((DL 1 0 : ℂ) * (v1 0 : ℂ) + (DL 1 1 : ℂ) * (-v1 1 : ℂ))) * v x₀
        = (-(v1 1 : ℂ) * ((DL 0 0 : ℂ) * (-(v1 1 : ℂ) * u x₀) +
            (DL 0 1 : ℂ) * (-(v1 1 : ℂ) * v x₀)) +
          (v1 0 : ℂ) * ((DL 1 0 : ℂ) * (-(v1 1 : ℂ) * u x₀) +
            (DL 1 1 : ℂ) * (-(v1 1 : ℂ) * v x₀))) := by
          rw [show -(v1 1 : ℂ) * u x₀ = (v1 0 : ℂ) * v x₀ by linear_combination -hinit_rel]
          ring
      _ = (-(v1 1 : ℂ)) * (-(v1 1 : ℂ) * ((DL 0 0 : ℂ) * u x₀ + (DL 0 1 : ℂ) * v x₀) +
            (v1 0 : ℂ) * ((DL 1 0 : ℂ) * u x₀ + (DL 1 1 : ℂ) * v x₀)) := by ring
      _ = (-(v1 1 : ℂ)) * 0 := by rw [hright]
      _ = 0 := mul_zero _
  have hdisp_r : (-v1 1) * (DL 0 0 * v1 0 + DL 0 1 * (-v1 1)) +
      v1 0 * (DL 1 0 * v1 0 + DL 1 1 * (-v1 1)) = 0 := by
    have hre := congrArg Complex.re hdisp_c
    simpa using hre
  exact ⟨hinit_rel, hdisp_c, hdisp_r⟩

private lemma tendsto_continuum_of_boundedDefect_mesh_tendsto {c c₀ : ℝ → ℝ} {x₀ x₁ h : ℝ}
    {ω : ℂ} {u v : ℝ → ℂ} (hmed : IsBoundedDefectMedium c c₀ x₀ x₁ h)
    (hsol : IsHelmholtzSol c ω u v)
    (hu_top : Tendsto (fun k : ℕ ↦ u (boundedDefectMesh x₀ x₁ h (k : ℤ))) atTop (𝓝 0))
    (hv_top : Tendsto (fun k : ℕ ↦ v (boundedDefectMesh x₀ x₁ h (k : ℤ))) atTop (𝓝 0))
    (hu_bot : Tendsto (fun k : ℕ ↦ u (boundedDefectMesh x₀ x₁ h (-(k : ℤ)))) atTop (𝓝 0))
    (hv_bot : Tendsto (fun k : ℕ ↦ v (boundedDefectMesh x₀ x₁ h (-(k : ℤ)))) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧
      Tendsto u atBot (𝓝 0) ∧ Tendsto v atBot (𝓝 0) := by
  have hx_mono : ∀ k : ℕ,
      boundedDefectMesh x₀ x₁ h (k : ℤ) ≤ boundedDefectMesh x₀ x₁ h ((k + 1 : ℕ) : ℤ) :=
    fun k ↦ boundedDefectMesh_mono hmed.2.1 hmed.1.1 (by omega)
  have hx_step_top : ∀ k : ℕ,
      boundedDefectMesh x₀ x₁ h ((k + 1 : ℕ) : ℤ) - boundedDefectMesh x₀ x₁ h (k : ℤ) ≤
        max (x₁ - x₀) h := fun k ↦ by
    cases k with
    | zero =>
      simp only [Nat.cast_zero, Nat.cast_one, zero_add, boundedDefectMesh_zero,
        boundedDefectMesh_one]
      exact le_max_left _ _
    | succ m =>
      have hm_ne : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [Nat.cast_add, Nat.cast_one, boundedDefectMesh_succ_of_ne_zero hm_ne, add_sub_cancel_left]
      exact le_max_right _ _
  have hc_bd_top : ∀ k : ℕ,
      ∫ s in boundedDefectMesh x₀ x₁ h (k : ℤ)..boundedDefectMesh x₀ x₁ h ((k + 1 : ℕ) : ℤ),
        (c s)⁻¹ ^ 2 ≤
      max (∫ s in x₀..x₁, (c s)⁻¹ ^ 2) (∫ s in (0 : ℝ)..h, (c₀ s)⁻¹ ^ 2) := fun k ↦ by
    cases k with
    | zero =>
      simp only [Nat.cast_zero, Nat.cast_one, zero_add, boundedDefectMesh_zero,
        boundedDefectMesh_one]
      exact le_max_left _ _
    | succ m =>
      have hm_ne : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [show ((m + 1 + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
        hmed.integral_invSq_cell hm_ne]
      exact le_max_right _ _
  have htop := tendsto_helmholtzSol_zero_atTop_of_mesh hmed.2.2.1 hsol hx_mono
    (tendsto_boundedDefectMesh_atTop hmed.1.1) hx_step_top hc_bd_top hu_top hv_top
  have hx_anti : ∀ k : ℕ,
      boundedDefectMesh x₀ x₁ h (-((k + 1 : ℕ) : ℤ)) ≤ boundedDefectMesh x₀ x₁ h (-(k : ℤ)) :=
    fun k ↦ boundedDefectMesh_mono hmed.2.1 hmed.1.1 (by omega)
  have hx_step_bot : ∀ k : ℕ,
      boundedDefectMesh x₀ x₁ h (-(k : ℤ)) - boundedDefectMesh x₀ x₁ h (-((k + 1 : ℕ) : ℤ)) ≤ h :=
    fun k ↦ by
      have hk_ne : -((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hs := boundedDefectMesh_succ_of_ne_zero (x₀ := x₀) (x₁ := x₁) (h := h) hk_ne
      rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring] at hs
      linarith
  have hc_bd_bot : ∀ k : ℕ,
      ∫ s in boundedDefectMesh x₀ x₁ h (-((k + 1 : ℕ) : ℤ))..boundedDefectMesh x₀ x₁ h (-(k : ℤ)),
        (c s)⁻¹ ^ 2 ≤ ∫ s in (0 : ℝ)..h, (c₀ s)⁻¹ ^ 2 := fun k ↦ by
    have hk_ne : -((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hint := hmed.integral_invSq_cell hk_ne
    rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring] at hint
    exact hint.le
  have hbot := tendsto_helmholtzSol_zero_atBot_of_mesh hmed.2.2.1 hsol hx_anti
    (tendsto_boundedDefectMesh_atBot hmed.1.1) hx_step_bot hc_bd_bot hu_bot hv_bot
  exact ⟨htop.1, htop.2, hbot.1, hbot.2⟩

private lemma finTwo_ext {α : Type*} {x y : Fin 2 → α} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i; fin_cases i <;> assumption

/-- **Theorem 1 (sufficiency).** If `ω ∉ blochSpectrum c₀ h` satisfies the defect dispersion
equation `(-V₂₁, V₁₁) D^L(ω) (V₁₁, -V₂₁)ᵀ = 0` for the decaying hyperbolic eigenvector
`v₁ = (V₁₁, V₂₁)ᵀ` (`|λ₁| < 1`), then the Carathéodory Helmholtz solution initialized at
`(u(x₀), u'(x₀)) = (V₁₁, -V₂₁)` is a localised eigenmode (`IsHelmholtzLocalizedSol`). -/
theorem thm_localised_sufficiency {c c₀ : ℝ → ℝ} {x₀ x₁ h ω : ℝ}
    (hmed : IsBoundedDefectMedium c c₀ x₀ x₁ h) (hω : ω ∉ blochSpectrum c₀ h)
    {lam1 : ℝ} {v1 : Fin 2 → ℝ}
    (h1 : |lam1| < 1)
    (hv1 : helmholtzTransferMatrix c₀ ω 0 h *ᵥ v1 = lam1 • v1)
    (hv1_ne : v1 ≠ 0)
    (hdisp : let DL := leftDefectMatrix c ω x₀ x₁
      (-v1 1) * (DL 0 0 * v1 0 + DL 0 1 * (-v1 1)) +
        v1 0 * (DL 1 0 * v1 0 + DL 1 1 * (-v1 1)) = 0) :
    ∃ u v : ℝ → ℂ, IsHelmholtzLocalizedSol c (ω : ℂ) u v ∧
      u x₀ = (v1 0 : ℂ) ∧ v x₀ = (-v1 1 : ℂ) := by
  let T := helmholtzTransferMatrix c₀ ω 0 h
  let DL := leftDefectMatrix c ω x₀ x₁
  let S := helmholtzSymmetryMat
  have hT01 : T 0 1 ≠ 0 :=
    (exists_hyperbolic_eigenpairs_of_not_mem_blochSpectrum hmed.1 hω).2.2.1
  have hv10_ne : v1 0 ≠ 0 := by
    intro h10
    have hr0 := congrFun hv1 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, mul_zero, zero_add,
      Pi.smul_apply, smul_eq_mul] at hr0
    have hv11 : v1 1 = 0 := (mul_eq_zero.mp hr0).resolve_left hT01
    exact hv1_ne (by ext i; fin_cases i <;> simp [h10, hv11])
  obtain ⟨u, v, hsol, hu0, hv0⟩ :=
    exists_isHelmholtzSol_ivp hmed.2.2.1 (ω : ℂ) x₀ (v1 0 : ℂ) (-v1 1 : ℂ)
  let U : ℤ → Fin 2 → ℂ := fun k i ↦
    if i = 0 then u (boundedDefectMesh x₀ x₁ h k) else v (boundedDefectMesh x₀ x₁ h k)
  let w₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then v1 0 else -v1 1
  have hU0_eq : U 0 = ofRealVec w₀ := by
    ext i; fin_cases i <;> simp [U, w₀, hu0, hv0]
  have hDL_w₀ : DL *ᵥ w₀ = ((DL 0 0 * v1 0 + DL 0 1 * (-v1 1)) / v1 0) • v1 := by
    apply finTwo_ext
    · simp only [w₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul]
      field_simp [hv10_ne]
    · simp only [w₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul]
      have hrel : (DL 1 0 * v1 0 + DL 1 1 * (-v1 1)) * v1 0 =
          (DL 0 0 * v1 0 + DL 0 1 * (-v1 1)) * v1 1 := by
        dsimp only [DL] at hdisp
        linear_combination hdisp
      field_simp [hv10_ne]
      linear_combination hrel
  have hSw₀ : S *ᵥ w₀ = v1 := by
    ext i; fin_cases i <;> simp [S, w₀]
  let α : ℝ := (DL 0 0 * v1 0 + DL 0 1 * (-v1 1)) / v1 0
  have hU_pos : ∀ k : ℕ, U ((k : ℤ) + 1) =
      ((α : ℂ) * (lam1 : ℂ) ^ k) • ofRealVec v1 := fun k ↦ by
    have hp := boundedDefect_state_of_pos hmed hsol (n := (k : ℤ) + 1) (by omega)
    change U ((k : ℤ) + 1) =
      (((T ^ ((k : ℤ) + 1 - 1).natAbs) * DL).map Complex.ofReal) *ᵥ U 0 at hp
    have hnat : (((k : ℤ) + 1 - 1).natAbs) = k := by omega
    rw [hnat, hU0_eq, map_ofReal_mul, map_ofReal_pow, ← Matrix.mulVec_mulVec,
      map_ofReal_mulVec_ofRealVec, hDL_w₀, ofRealVec_smul, Matrix.mulVec_smul,
      pow_map_ofReal_mulVec_eigenvector hv1 k, smul_smul] at hp
    exact hp
  have hU_neg : ∀ k : ℕ, U (-(k : ℤ)) =
      ((lam1 : ℂ) ^ k) • ofRealVec (S *ᵥ v1) := fun k ↦ by
    have hp := boundedDefect_state_of_nonpos hmed hsol (n := -(k : ℤ)) (by omega)
    change U (-(k : ℤ)) = ((S * (T ^ (-(k : ℤ)).natAbs) * S).map Complex.ofReal) *ᵥ U 0 at hp
    rw [Int.natAbs_neg, Int.natAbs_natCast, hU0_eq, map_ofReal_mul, map_ofReal_mul, map_ofReal_pow,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      map_ofReal_mulVec_ofRealVec, hSw₀,
      pow_map_ofReal_mulVec_eigenvector hv1 k, Matrix.mulVec_smul,
      map_ofReal_mulVec_ofRealVec] at hp
    exact hp
  have hpow1 : Tendsto (fun k : ℕ ↦ (lam1 : ℂ) ^ k) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg lam1) h1
  have hu_top : Tendsto (fun k : ℕ ↦ u (boundedDefectMesh x₀ x₁ h (k : ℤ))) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hlim :
        Tendsto (fun k : ℕ ↦ ((α : ℂ) * (lam1 : ℂ) ^ k) * (v1 0 : ℂ)) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hpow1).mul_const _
    refine hlim.congr fun k ↦ ?_
    have hk := congrFun (hU_pos k) 0
    simpa [U, Nat.cast_add, Nat.cast_one] using hk.symm
  have hv_top : Tendsto (fun k : ℕ ↦ v (boundedDefectMesh x₀ x₁ h (k : ℤ))) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hlim :
        Tendsto (fun k : ℕ ↦ ((α : ℂ) * (lam1 : ℂ) ^ k) * (v1 1 : ℂ)) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hpow1).mul_const _
    refine hlim.congr fun k ↦ ?_
    have hk := congrFun (hU_pos k) 1
    simpa [U, Nat.cast_add, Nat.cast_one] using hk.symm
  have hu_bot : Tendsto (fun k : ℕ ↦ u (boundedDefectMesh x₀ x₁ h (-(k : ℤ)))) atTop (𝓝 0) := by
    have hlim :
        Tendsto (fun k : ℕ ↦ ((lam1 : ℂ) ^ k) * (((S *ᵥ v1) 0 : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hpow1.mul_const _
    refine hlim.congr fun k ↦ ?_
    have hk := congrFun (hU_neg k) 0
    simpa [U] using hk.symm
  have hv_bot : Tendsto (fun k : ℕ ↦ v (boundedDefectMesh x₀ x₁ h (-(k : ℤ)))) atTop (𝓝 0) := by
    have hlim :
        Tendsto (fun k : ℕ ↦ ((lam1 : ℂ) ^ k) * (((S *ᵥ v1) 1 : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hpow1.mul_const _
    refine hlim.congr fun k ↦ ?_
    have hk := congrFun (hU_neg k) 1
    simpa [U] using hk.symm
  obtain ⟨ht1, ht2, hb1, hb2⟩ :=
    tendsto_continuum_of_boundedDefect_mesh_tendsto hmed hsol hu_top hv_top hu_bot hv_bot
  exact ⟨u, v, ⟨hsol, ⟨x₀, Or.inl (by simp [hu0, hv10_ne])⟩, ht1, ht2, hb1, hb2⟩, hu0, hv0⟩

end Theorem1

/-! ### 4. Corollary 1: Eigenvalue-Power Representation and Geometric Decay -/

section Corollary1

/-- **Corollary 1.** For any localised defect mode `(u, v)` on a
bounded-defect medium, `(u(x_n), u'(x_n))ᵀ` is proportional to `λ₁^{n-1} (V₁₁, V₂₁)ᵀ` for `n ≥ 1`
and to `λ₁^{-n} S (V₁₁, V₂₁)ᵀ` for `n ≤ 0`, yielding uniform geometric decay
`‖u(x_n)‖, ‖u'(x_n)‖ ≤ C |λ₁|^{|n|}` as `n → ±∞`. -/
theorem cor_eigenval_decay {c c₀ : ℝ → ℝ} {x₀ x₁ h : ℝ} {ω : ℂ} {u v : ℝ → ℂ}
    (hmed : IsBoundedDefectMedium c c₀ x₀ x₁ h) (hloc : IsHelmholtzLocalizedSol c ω u v) :
    let T := helmholtzTransferMatrix c₀ ω.re 0 h
    let DL := leftDefectMatrix c ω.re x₀ x₁
    ∀ (lam1 lam2 : ℝ) (v1 v2 : Fin 2 → ℝ),
      |lam1| < 1 → 1 < |lam2| → lam1 * lam2 = 1 →
      T *ᵥ v1 = lam1 • v1 → T *ᵥ v2 = lam2 • v2 →
      v1 0 * v2 1 - v1 1 * v2 0 ≠ 0 →
      let β : ℂ := u x₀ / (v1 0 : ℂ)
      let α : ℝ := (DL 0 0 * v1 0 + DL 0 1 * (-v1 1)) / v1 0
      (∀ n : ℤ, 1 ≤ n →
        u (boundedDefectMesh x₀ x₁ h n) =
          β * (α : ℂ) * (lam1 : ℂ) ^ (n - 1).natAbs * (v1 0 : ℂ) ∧
        v (boundedDefectMesh x₀ x₁ h n) =
          β * (α : ℂ) * (lam1 : ℂ) ^ (n - 1).natAbs * (v1 1 : ℂ)) ∧
      (∀ n : ℤ, n ≤ 0 →
        u (boundedDefectMesh x₀ x₁ h n) = β * (lam1 : ℂ) ^ n.natAbs * (v1 0 : ℂ) ∧
        v (boundedDefectMesh x₀ x₁ h n) = β * (lam1 : ℂ) ^ n.natAbs * (-v1 1 : ℂ)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℤ,
        ‖u (boundedDefectMesh x₀ x₁ h n)‖ ≤ C * |lam1| ^ n.natAbs ∧
        ‖v (boundedDefectMesh x₀ x₁ h n)‖ ≤ C * |lam1| ^ n.natAbs := by
  obtain ⟨hω_im, hnot_mem, hnec⟩ := thm_localised_necessity hmed hloc
  intro T DL lam1 lam2 v1 v2 h1 h2 hprod hv1 hv2 hbasis β α
  obtain ⟨hinit_rel, _, hdisp_r⟩ := hnec lam1 lam2 v1 v2 h1 h2 hprod hv1 hv2 hbasis
  have hω_eq : (ω.re : ℂ) = ω := Complex.ext rfl hω_im.symm
  have hsol_re : IsHelmholtzSol c (ω.re : ℂ) u v := hω_eq ▸ hloc.1
  have hv1_ne : v1 ≠ 0 := fun h0 ↦ hbasis (by simp [h0])
  have hT01 : T 0 1 ≠ 0 :=
    (exists_hyperbolic_eigenpairs_of_not_mem_blochSpectrum hmed.1 hnot_mem).2.2.1
  have hv10_ne : v1 0 ≠ 0 := by
    intro h10
    have hr0 := congrFun hv1 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, mul_zero, zero_add,
      Pi.smul_apply, smul_eq_mul] at hr0
    have hv11 : v1 1 = 0 := (mul_eq_zero.mp hr0).resolve_left hT01
    exact hv1_ne (by ext i; fin_cases i <;> simp [h10, hv11])
  have hv10C : (v1 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv10_ne
  let U : ℤ → Fin 2 → ℂ := fun k i ↦
    if i = 0 then u (boundedDefectMesh x₀ x₁ h k) else v (boundedDefectMesh x₀ x₁ h k)
  let w₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then v1 0 else -v1 1
  have hU0_prop : U 0 = β • ofRealVec w₀ := by
    apply finTwo_ext
    · simp only [U, w₀, boundedDefectMesh_zero, ↓reduceIte, Pi.smul_apply, ofRealVec_apply,
        smul_eq_mul, β]
      field_simp [hv10C]
    · simp only [U, w₀, boundedDefectMesh_zero, Fin.reduceEq, ↓reduceIte, Pi.smul_apply,
        ofRealVec_apply, smul_eq_mul, β]
      apply mul_right_cancel₀ hv10C
      calc v x₀ * (v1 0 : ℂ) = -(-(v1 0 : ℂ) * v x₀) := by ring
        _ = -((v1 1 : ℂ) * u x₀) := by rw [← hinit_rel]
        _ = u x₀ / (v1 0 : ℂ) * ((-v1 1 : ℝ) : ℂ) * (v1 0 : ℂ) := by
          rw [Complex.ofReal_neg]
          field_simp [hv10C]
  have hDL_w₀ : DL *ᵥ w₀ = α • v1 := by
    apply finTwo_ext
    · simp only [w₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul, α]
      field_simp [hv10_ne]
    · simp only [w₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq,
        Pi.smul_apply, smul_eq_mul, α]
      have hrel : (DL 1 0 * v1 0 + DL 1 1 * (-v1 1)) * v1 0 =
          (DL 0 0 * v1 0 + DL 0 1 * (-v1 1)) * v1 1 := by
        linear_combination hdisp_r
      field_simp [hv10_ne]
      linear_combination hrel
  have hSw₀ : helmholtzSymmetryMat *ᵥ w₀ = v1 := by
    ext i; fin_cases i <;> simp [w₀]
  have hpos_eq : ∀ n : ℤ, 1 ≤ n →
      u (boundedDefectMesh x₀ x₁ h n) =
        β * (α : ℂ) * (lam1 : ℂ) ^ (n - 1).natAbs * (v1 0 : ℂ) ∧
      v (boundedDefectMesh x₀ x₁ h n) =
        β * (α : ℂ) * (lam1 : ℂ) ^ (n - 1).natAbs * (v1 1 : ℂ) := fun n hn ↦ by
    have hp := boundedDefect_state_of_pos hmed hsol_re hn
    change U n = (((T ^ (n - 1).natAbs) * DL).map Complex.ofReal) *ᵥ U 0 at hp
    rw [hU0_prop, map_ofReal_mul, map_ofReal_pow, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_smul, map_ofReal_mulVec_ofRealVec, hDL_w₀, ofRealVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul,
      pow_map_ofReal_mulVec_eigenvector hv1 _, smul_smul, smul_smul] at hp
    refine ⟨?_, ?_⟩
    · have h0 := congrFun hp 0
      simpa [U, mul_assoc] using h0
    · have h1' := congrFun hp 1
      simpa [U, mul_assoc] using h1'
  have hnonpos_eq : ∀ n : ℤ, n ≤ 0 →
      u (boundedDefectMesh x₀ x₁ h n) = β * (lam1 : ℂ) ^ n.natAbs * (v1 0 : ℂ) ∧
      v (boundedDefectMesh x₀ x₁ h n) = β * (lam1 : ℂ) ^ n.natAbs * (-v1 1 : ℂ) := fun n hn ↦ by
    have hp := boundedDefect_state_of_nonpos hmed hsol_re hn
    change U n =
      ((helmholtzSymmetryMat * (T ^ n.natAbs) * helmholtzSymmetryMat).map Complex.ofReal) *ᵥ
        U 0 at hp
    rw [hU0_prop, map_ofReal_mul, map_ofReal_mul, map_ofReal_pow,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_smul, map_ofReal_mulVec_ofRealVec, hSw₀,
      Matrix.mulVec_smul, Matrix.mulVec_smul,
      pow_map_ofReal_mulVec_eigenvector hv1 _, Matrix.mulVec_smul, map_ofReal_mulVec_ofRealVec,
      smul_smul] at hp
    refine ⟨?_, ?_⟩
    · have h0 := congrFun hp 0
      simpa [U, mul_assoc] using h0
    · have h1' := congrFun hp 1
      simpa [U, mul_assoc, Complex.ofReal_neg] using h1'
  have hlam1_ne : lam1 ≠ 0 := fun h0 ↦ by simp [h0] at hprod
  have hlam1_pos : 0 < |lam1| := abs_pos.mpr hlam1_ne
  let M : ℝ := max (‖β * (α : ℂ)‖ * |lam1|⁻¹) ‖β‖ * max |v1 0| |v1 1| + 1
  refine ⟨hpos_eq, hnonpos_eq, M, by positivity, fun n ↦ ?_⟩
  by_cases hn : 1 ≤ n
  · obtain ⟨hu_n, hv_n⟩ := hpos_eq n hn
    have hnat : n.natAbs = (n - 1).natAbs + 1 := by omega
    have hpow_rel : |lam1| ^ (n - 1).natAbs = |lam1|⁻¹ * |lam1| ^ n.natAbs := by
      rw [hnat, pow_succ', inv_mul_cancel_left₀ hlam1_pos.ne']
    refine ⟨?_, ?_⟩
    · rw [hu_n, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, hpow_rel]
      calc ‖β * (α : ℂ)‖ * (|lam1|⁻¹ * |lam1| ^ n.natAbs) * |v1 0|
          = (‖β * (α : ℂ)‖ * |lam1|⁻¹ * |v1 0|) * |lam1| ^ n.natAbs := by ring
        _ ≤ M * |lam1| ^ n.natAbs := by
            gcongr
            exact le_add_of_le_of_nonneg (mul_le_mul (le_max_left _ _) (le_max_left _ _)
              (abs_nonneg _) (by positivity)) zero_le_one
    · rw [hv_n, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, hpow_rel]
      calc ‖β * (α : ℂ)‖ * (|lam1|⁻¹ * |lam1| ^ n.natAbs) * |v1 1|
          = (‖β * (α : ℂ)‖ * |lam1|⁻¹ * |v1 1|) * |lam1| ^ n.natAbs := by ring
        _ ≤ M * |lam1| ^ n.natAbs := by
            gcongr
            exact le_add_of_le_of_nonneg (mul_le_mul (le_max_left _ _) (le_max_right _ _)
              (abs_nonneg _) (by positivity)) zero_le_one
  · obtain ⟨hu_n, hv_n⟩ := hnonpos_eq n (by omega)
    refine ⟨?_, ?_⟩
    · rw [hu_n, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      calc ‖β‖ * |lam1| ^ n.natAbs * |v1 0|
          = (‖β‖ * |v1 0|) * |lam1| ^ n.natAbs := by ring
        _ ≤ M * |lam1| ^ n.natAbs := by
            gcongr
            exact le_add_of_le_of_nonneg (mul_le_mul (le_max_right _ _) (le_max_left _ _)
              (abs_nonneg _) (by positivity)) zero_le_one
    · rw [hv_n, norm_mul, norm_mul, norm_pow, Complex.norm_real, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      calc ‖β‖ * |lam1| ^ n.natAbs * |v1 1|
          = (‖β‖ * |v1 1|) * |lam1| ^ n.natAbs := by ring
        _ ≤ M * |lam1| ^ n.natAbs := by
            gcongr
            exact le_add_of_le_of_nonneg (mul_le_mul (le_max_right _ _) (le_max_right _ _)
              (abs_nonneg _) (by positivity)) zero_le_one

end Corollary1

end Papers.arxiv_2202_07324
