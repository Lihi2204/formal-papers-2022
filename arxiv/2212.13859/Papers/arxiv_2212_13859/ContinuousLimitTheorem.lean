module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Jolly, Giuseppe Di Molfetta,
   "Twisted quantum walks, generalised Dirac equation and Fermion doubling", arXiv:2212.13859,
   https://arxiv.org/abs/2212.13859, DOI: https://doi.org/10.1140/epjd/s10053-023-00659-9.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13859.ContinuousLimitExpansion
public import Papers.arxiv_2212_13859.HomogeneousYY
public import Papers.arxiv_2212_13859.Model
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification Theorem for Free-Twist Homogeneous `Y`-Twisted Quantum Walks

Formalization of Annex Subsection 5.1 Theorem `thm:homo_yy_constant_free`, Corollary, and
Subsection 5.2.3 (`main.tex:512-553, 771-846`) of Nicolas Jolly and Giuseppe Di Molfetta,
*Twisted quantum walks, generalised Dirac equation and Fermion doubling* (`arXiv:2212.13859`).

## Main definitions

- `Papers.arxiv_2212_13859.HasFreeContinuousLimit`: existence of a continuous limit for all
  momenta `k` and free twist angles `θ` (`(C_0)` and `(C_{1/2})`).
- `Papers.arxiv_2212_13859.PaperFreeConditions`: the explicit Euler-angle constraints of
  Theorem `thm:homo_yy_constant_free` (Eq. 518-529).

## Main results

- `hasFreeContinuousLimit_iff`: exact matrix-algebraic classification valid for all parameters
  (including Euler gimbal lock `sin θ_α^(0) = 0`).
- `paperFreeConditions_imp_hasFreeContinuousLimit`: sufficiency of Theorem
  `thm:homo_yy_constant_free` (Eq. 518-529).
- `hasFreeContinuousLimit_iff_paperFreeConditions_of_sin_ne_zero`: necessity and sufficiency
  of Eq. 518-529 away from Euler gimbal lock (`sin θ_α^(0) ≠ 0`).
- `paperFreeConditions_not_necessary_at_gimbal_lock`, `hasFreeContinuousLimit_iff_angles`:
  counterexample to necessity of Eq. 527-528 at gimbal lock `θ_α^(0) = 0`, and complete
  Euler-angle `iff` covering both generic and gimbal-lock regimes.
- `hamiltonian_of_hasFreeContinuousLimit`, `hamiltonian_of_paperFreeConditions_matched`,
  `thm_hamiltonian_unmatched_phi_half_false`: exact continuous-limit Hamiltonian `(i/2) • U1`
  for all free-`θ` solutions, matching Eq. 537-538 (up to overall sign) on the matched branch
  `θ_α^(1/2) sin φ_α + θ_β^(1/2) sin ζ_β = 0`, plus counterexample on the unmatched
  `φ_α = π/2` branch.
- `corollary_sin_phi_zero`, `corollary_sin_theta_zero`, `section3Params_paperFreeConditions`,
  `section3Params_hamiltonian_eq`: Corollary (`main.tex:543-553`) and non-degenerate witness
  recovering Section 3's `hamiltonianYY`.
-/

public section

namespace Papers.arxiv_2212_13859

open Complex Matrix

/-- A homogeneous `Y`-twisted quantum walk admits a continuous limit for all momenta `k` and
free twist angles `θ` iff `(C_0)` and `(C_{1/2})` hold identically in `(θ, k)`. -/
def HasFreeContinuousLimit (p : HomogeneousYParams) : Prop :=
  U0 p = 1 ∧ ∀ θ k : ℝ, U12 p θ k = 0

/-- Exact matrix-algebraic classification of `HasFreeContinuousLimit` (valid for ALL parameters,
including Euler gimbal lock `sin θ_α^(0) = 0`):
`G^(0) = ±σ_y ∧ sin φ_α sin θ_α^(0) = 0 ∧ θ_α^(1/2) cos φ_α + θ_β^(1/2) cos ζ_β = 0`. -/
theorem hasFreeContinuousLimit_iff (p : HomogeneousYParams) :
    HasFreeContinuousLimit p ↔
      (G0 p = sigmaY ∨ G0 p = -sigmaY) ∧
        Real.sin p.φa * Real.sin p.θa0 = 0 ∧
        p.θa12 * Real.cos p.φa + p.θb12 * Real.cos p.ζb = 0 := by
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  constructor
  · rintro ⟨hU0, hfree⟩
    have hdiff : ∀ θ : ℝ,
        (G0 p * (TzMat θ + Kmat p) + (TzMat θ + Kmat p) * G0 p) * G0 p = 0 := by
      intro θ
      have h : U12 p θ 1 - U12 p θ 0 = 0 := by rw [hfree θ 1, hfree θ 0, sub_self]
      rw [U12_eq_split_of_U0 hU0, U12_eq_split_of_U0 hU0] at h
      simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_smul, zero_add,
        add_sub_cancel_right, mul_one] at h
      ext i j
      have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) h
      simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij
      exact (mul_eq_zero.mp hij).resolve_left I_ne_zero
    have hmulG0 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M * G0 p = 0 → M = 0 := by
      intro M hM
      calc M = M * (G0 p * G0 p) := by rw [← sq, ← U0_eq, hU0, mul_one]
        _ = (M * G0 p) * G0 p := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hM, zero_mul]
    have hdiff' : ∀ θ : ℝ,
        (G0 p * TzMat θ + TzMat θ * G0 p) + (G0 p * Kmat p + Kmat p * G0 p) = 0 := by
      intro θ
      have h1 := hmulG0 _ (hdiff θ)
      simpa only [Matrix.mul_add, Matrix.add_mul, add_assoc, add_left_comm, add_comm] using h1
    have hTZ0 : TzMat 0 = sigmaZ := by rw [TzMat_eq, rotY_neg_mul_sigmaZ_mul_rotY]; simp
    have hTZpi : TzMat Real.pi = -sigmaZ := by rw [TzMat_eq, rotY_neg_mul_sigmaZ_mul_rotY]; simp
    have hTZhalf : TzMat (Real.pi / 2) = -sigmaX := by
      rw [TzMat_eq, rotY_neg_mul_sigmaZ_mul_rotY]; simp
    have hTZnhalf : TzMat (-(Real.pi / 2)) = sigmaX := by
      rw [TzMat_eq, rotY_neg_mul_sigmaZ_mul_rotY]; simp
    have hantiZ : G0 p * sigmaZ + sigmaZ * G0 p = 0 := by
      have h1 := hdiff' 0
      have h2 := hdiff' Real.pi
      rw [hTZ0] at h1
      rw [hTZpi] at h2
      ext i j
      have hij1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) h1
      have hij2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) h2
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.zero_apply] at hij1 hij2 ⊢
      linear_combination (hij1 - hij2) / 2
    have hantiX : G0 p * sigmaX + sigmaX * G0 p = 0 := by
      have h1 := hdiff' (-(Real.pi / 2))
      have h2 := hdiff' (Real.pi / 2)
      rw [hTZnhalf] at h1
      rw [hTZhalf] at h2
      ext i j
      have hij1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) h1
      have hij2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) h2
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.zero_apply] at hij1 hij2 ⊢
      linear_combination (hij1 - hij2) / 2
    have hantiK : G0 p * Kmat p + Kmat p * G0 p = 0 := by
      have h1 := hdiff' 0
      rw [hTZ0, hantiZ, zero_add] at h1
      exact h1
    have hG_pm : G0 p = sigmaY ∨ G0 p = -sigmaY := by
      have h00 : G0 p 0 0 = 0 := by
        have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hantiZ
        simp only [Matrix.add_apply, Matrix.mul_apply, sigmaZ_entries, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, mul_zero, zero_mul,
          add_zero, mul_one, one_mul, Matrix.zero_apply] at h
        linear_combination h / 2
      have h11 : G0 p 1 1 = 0 := by
        have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hantiZ
        simp only [Matrix.add_apply, Matrix.mul_apply, sigmaZ_entries, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, mul_zero, zero_mul,
          zero_add, mul_neg, neg_mul, mul_one, one_mul, Matrix.zero_apply] at h
        linear_combination -h / 2
      have h01 : G0 p 0 1 + G0 p 1 0 = 0 := by
        have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hantiX
        simp only [Matrix.add_apply, Matrix.mul_apply, sigmaX_entries, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, mul_zero, zero_mul,
          zero_add, mul_one, one_mul, Matrix.zero_apply] at h
        exact h
      have hsq00 : G0 p 0 1 * G0 p 1 0 = 1 := by
        have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hU0
        simp only [U0_eq, sq, Matrix.mul_apply, Fin.sum_univ_two, h00, zero_mul, zero_add,
          Matrix.one_apply_eq] at h
        exact h
      have h10sq : G0 p 1 0 ^ 2 = -1 := by
        have : G0 p 0 1 = -G0 p 1 0 := eq_neg_of_add_eq_zero_left h01
        rw [this] at hsq00
        linear_combination -hsq00
      have h10pm : G0 p 1 0 = I ∨ G0 p 1 0 = -I := by
        have hfac : (G0 p 1 0 - I) * (G0 p 1 0 + I) = 0 := by
          linear_combination h10sq - I_sq
        rcases mul_eq_zero.mp hfac with h | h
        · left; linear_combination h
        · right; linear_combination h
      rcases h10pm with h10 | h10
      · left
        have h01' : G0 p 0 1 = -I := by linear_combination h01 - h10
        ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaY_entries, h00, h11, h01', h10]
      · right
        have h01' : G0 p 0 1 = I := by linear_combination h01 - h10
        ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaY_entries, h00, h11, h01', h10]
    have hsin_prod : Real.sin p.φa * Real.sin p.θa0 = 0 := by
      have hKy : sigmaY * Kmat p + Kmat p * sigmaY =
          ((2 * (Real.sin p.θa0 * Real.sin p.φa) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [Kmat_eq]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply,
            Matrix.smul_apply, Matrix.mul_apply, sigmaY_entries, sigmaZ_entries, sigmaX_entries,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
            smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_zero, zero_sub,
            Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
            not_false_eq_true, Complex.ofReal_mul, Complex.ofReal_ofNat]
        · linear_combination -2 * (Real.sin p.θa0 : ℂ) * (Real.sin p.φa : ℂ) * I_sq
        · ring
        · ring
        · linear_combination -2 * (Real.sin p.θa0 : ℂ) * (Real.sin p.φa : ℂ) * I_sq
      have h0 : ((2 * (Real.sin p.θa0 * Real.sin p.φa) : ℝ) : ℂ) = 0 := by
        rcases hG_pm with hG | hG
        · rw [hG, hKy] at hantiK
          have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hantiK
          simpa using h00
        · rw [hG, neg_mul, mul_neg, ← neg_add, neg_eq_zero, hKy] at hantiK
          have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hantiK
          simpa using h00
      have hr : 2 * (Real.sin p.θa0 * Real.sin p.φa) = 0 := Complex.ofReal_eq_zero.mp h0
      linarith
    have hcos_sum : p.θa12 * Real.cos p.φa + p.θb12 * Real.cos p.ζb = 0 := by
      have h0 := hfree 0 0
      rw [U12_eq_split_of_U0 hU0] at h0
      simp only [Complex.ofReal_zero, mul_zero, zero_smul, zero_add] at h0
      have hnegI : -(I / 2 : ℂ) ≠ 0 := by simp [I_ne_zero]
      have hJ : G0 p * ((p.θa12 : ℂ) • (G0 p * JaMat p) + (p.θb12 : ℂ) • (JbMat p * G0 p)) +
          ((p.θa12 : ℂ) • (G0 p * JaMat p) + (p.θb12 : ℂ) • (JbMat p * G0 p)) * G0 p = 0 := by
        ext i j
        have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) h0
        simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij
        exact (mul_eq_zero.mp hij).resolve_left hnegI
      have hval : ∀ s : ℂ, s ^ 2 = 1 →
          (s • sigmaY) * ((p.θa12 : ℂ) • ((s • sigmaY) * JaMat p) +
              (p.θb12 : ℂ) • (JbMat p * (s • sigmaY))) +
            ((p.θa12 : ℂ) • ((s • sigmaY) * JaMat p) +
              (p.θb12 : ℂ) • (JbMat p * (s • sigmaY))) * (s • sigmaY) =
            ((2 * (p.θa12 * Real.cos p.φa + p.θb12 * Real.cos p.ζb) : ℝ) : ℂ) • sigmaY := by
        intro s hs
        rw [JaMat_eq, JbMat_eq]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply,
            Matrix.smul_apply, Matrix.mul_apply, sigmaY_entries, sigmaX_entries, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul,
            mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_zero,
            Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat]
        · ring_nf; rw [hs, hI3]; ring
        · ring_nf; rw [hs, hI3]; ring
      rcases hG_pm with hG | hG
      · have hv := hval 1 (by norm_num)
        simp only [one_smul] at hv
        rw [hG, hv] at hJ
        have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hJ
        simp only [Matrix.smul_apply, sigmaY_entries, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, smul_eq_mul, Matrix.zero_apply] at h10
        have hr := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h10).resolve_right I_ne_zero)
        linarith
      · have hv := hval (-1) (by norm_num)
        simp only [neg_smul, one_smul] at hv
        rw [hG, hv] at hJ
        have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hJ
        simp only [Matrix.smul_apply, sigmaY_entries, Matrix.of_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, smul_eq_mul, Matrix.zero_apply] at h10
        have hr := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h10).resolve_right I_ne_zero)
        linarith
    exact ⟨hG_pm, hsin_prod, hcos_sum⟩
  · rintro ⟨hG_pm, hsin_prod, hcos_sum⟩
    have hU0 : U0 p = 1 := by
      rcases hG_pm with hG | hG <;> simp [U0_eq, hG, sq, sigmaY_mul_self]
    refine ⟨hU0, fun θ k ↦ ?_⟩
    rw [U12_eq_split_of_U0 hU0]
    have hTZ : sigmaY * TzMat θ + TzMat θ * sigmaY = 0 := by
      rw [TzMat_eq, rotY_neg_mul_sigmaZ_mul_rotY]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sigmaY_entries, sigmaZ_entries, sigmaX_entries] <;> ring
    have hK : sigmaY * Kmat p + Kmat p * sigmaY = 0 := by
      rw [Kmat_eq, show Real.sin p.θa0 * Real.sin p.φa = 0 by linarith]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sigmaY_entries, sigmaZ_entries, sigmaX_entries] <;> ring
    have hJ : ∀ s : ℂ, s ^ 2 = 1 →
        (s • sigmaY) * ((p.θa12 : ℂ) • ((s • sigmaY) * JaMat p) +
            (p.θb12 : ℂ) • (JbMat p * (s • sigmaY))) +
          ((p.θa12 : ℂ) • ((s • sigmaY) * JaMat p) +
            (p.θb12 : ℂ) • (JbMat p * (s • sigmaY))) * (s • sigmaY) = 0 := by
      intro s hs
      rw [JaMat_eq, JbMat_eq]
      have hcsum : (p.θa12 : ℂ) * (Real.cos p.φa : ℂ) +
          (p.θb12 : ℂ) * (Real.cos p.ζb : ℂ) = 0 := by
        exact_mod_cast hcos_sum
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.mul_apply, sigmaY_entries, sigmaX_entries, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul, mul_zero, zero_mul, add_zero,
          zero_add, mul_one, sub_zero, Matrix.zero_apply]
      · ring_nf; rw [hs, hI3]; linear_combination -2 * I * hcsum
      · ring_nf; rw [hs, hI3]; linear_combination 2 * I * hcsum
    rcases hG_pm with hG | hG
    · have hj := hJ 1 (by norm_num)
      simp only [one_smul] at hj
      have hTK : sigmaY * (TzMat θ + Kmat p) + (TzMat θ + Kmat p) * sigmaY = 0 := by
        calc sigmaY * (TzMat θ + Kmat p) + (TzMat θ + Kmat p) * sigmaY
            = (sigmaY * TzMat θ + TzMat θ * sigmaY) + (sigmaY * Kmat p + Kmat p * sigmaY) := by
              rw [Matrix.mul_add, Matrix.add_mul]; abel
          _ = 0 := by rw [hTZ, hK, add_zero]
      rw [hG, hTK, hj]
      simp
    · have hj := hJ (-1) (by norm_num)
      simp only [neg_smul, one_smul] at hj
      have hTK : -sigmaY * (TzMat θ + Kmat p) + (TzMat θ + Kmat p) * -sigmaY = 0 := by
        calc -sigmaY * (TzMat θ + Kmat p) + (TzMat θ + Kmat p) * -sigmaY
            = -((sigmaY * TzMat θ + TzMat θ * sigmaY) + (sigmaY * Kmat p + Kmat p * sigmaY)) := by
              rw [neg_mul, mul_neg, Matrix.mul_add, Matrix.add_mul]; abel
          _ = 0 := by rw [hTZ, hK, add_zero, neg_zero]
      rw [hG, hTK, hj]
      simp

/-- The explicit angle constraints stated in Theorem `thm:homo_yy_constant_free`
(Annex, Eq. 518-529). -/
def PaperFreeConditions (p : HomogeneousYParams) : Prop :=
  ∃ r ℓ pInt q s : ℤ,
    ((∃ u : ℤ, p.φa = (u : ℝ) * Real.pi) ∨ (∃ u : ℤ, p.θa0 = (u : ℝ) * Real.pi)) ∧
    ((∃ v : ℤ, p.φa = Real.pi / 2 + (v : ℝ) * Real.pi) ∨ p.θa12 = (-1 : ℝ) ^ r * p.θb12) ∧
    p.δb = -p.δa + Real.pi / 2 + (ℓ : ℝ) * Real.pi ∧
    p.θb0 = (-1 : ℝ) ^ r * p.θa0 + Real.pi + 2 * (pInt : ℝ) * Real.pi ∧
    p.ζb = p.φa + ((r + 1 : ℤ) : ℝ) * Real.pi + 2 * (q : ℝ) * Real.pi ∧
    p.φb = -p.ζa + ((r + 1 : ℤ) : ℝ) * Real.pi + 2 * (s : ℝ) * Real.pi

/-- Characterization of `PaperFreeConditions` exposing the explicit congruence system. -/
theorem paperFreeConditions_iff (p : HomogeneousYParams) :
    PaperFreeConditions p ↔
      ∃ r ℓ pInt q s : ℤ,
        ((∃ u : ℤ, p.φa = (u : ℝ) * Real.pi) ∨ (∃ u : ℤ, p.θa0 = (u : ℝ) * Real.pi)) ∧
        ((∃ v : ℤ, p.φa = Real.pi / 2 + (v : ℝ) * Real.pi) ∨
          p.θa12 = (-1 : ℝ) ^ r * p.θb12) ∧
        p.δb = -p.δa + Real.pi / 2 + (ℓ : ℝ) * Real.pi ∧
        p.θb0 = (-1 : ℝ) ^ r * p.θa0 + Real.pi + 2 * (pInt : ℝ) * Real.pi ∧
        p.ζb = p.φa + ((r + 1 : ℤ) : ℝ) * Real.pi + 2 * (q : ℝ) * Real.pi ∧
        p.φb = -p.ζa + ((r + 1 : ℤ) : ℝ) * Real.pi + 2 * (s : ℝ) * Real.pi := by rfl

private theorem rotZ_add_int_mul_two_pi (x : ℝ) (n : ℤ) :
    rotZ (x + 2 * (n : ℝ) * Real.pi) = (-1 : ℂ) ^ n • rotZ x := by
  have h1 : rotZ (2 * (n : ℝ) * Real.pi) = (-1 : ℂ) ^ n • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hdiv : 2 * (n : ℝ) * Real.pi / 2 = (n : ℝ) * Real.pi := by ring
    rw [rotZ_eq, hdiv, Real.cos_int_mul_pi, Real.sin_int_mul_pi]
    simp only [Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
    congr 1
    push_cast; rfl
  rw [← rotZ_mul, h1, Matrix.mul_smul, mul_one]

private theorem rotY_add_int_mul_two_pi (x : ℝ) (n : ℤ) :
    rotY (x + 2 * (n : ℝ) * Real.pi) = (-1 : ℂ) ^ n • rotY x := by
  have h1 : rotY (2 * (n : ℝ) * Real.pi) = (-1 : ℂ) ^ n • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hdiv : 2 * (n : ℝ) * Real.pi / 2 = (n : ℝ) * Real.pi := by ring
    rw [rotY_eq, hdiv, Real.cos_int_mul_pi, Real.sin_int_mul_pi]
    simp only [Complex.ofReal_zero, mul_zero, zero_smul, sub_zero]
    congr 1
    push_cast; rfl
  rw [← rotY_mul, h1, Matrix.mul_smul, mul_one]

private theorem rotY_pi_eq : rotY Real.pi = (-I) • sigmaY := by
  rw [rotY_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private theorem rotZ_pi_eq : rotZ Real.pi = (-I) • sigmaZ := by
  rw [rotZ_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private theorem phase_eq_of_delta {p : HomogeneousYParams} {ℓ : ℤ}
    (hδb : p.δb = -p.δa + Real.pi / 2 + (ℓ : ℝ) * Real.pi) :
    Complex.exp (I * ((p.δb : ℂ) + (p.δa : ℂ))) = (-1 : ℂ) ^ ℓ * I := by
  have hsum : (p.δb : ℂ) + (p.δa : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) + (ℓ : ℂ) * (Real.pi : ℂ) := by
    rw [hδb]; push_cast; ring
  rw [hsum, mul_add, Complex.exp_add]
  have h1 : Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have h2 : Complex.exp (I * ((ℓ : ℂ) * (Real.pi : ℂ))) = (-1 : ℂ) ^ ℓ := by
    rw [show I * ((ℓ : ℂ) * (Real.pi : ℂ)) = (((ℓ : ℝ) * Real.pi : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_int_mul_pi, Real.sin_int_mul_pi]
    simp
  rw [h1, h2, mul_comm]

private theorem su2_eq_of_G0_eq_pm_sigmaY {p : HomogeneousYParams}
    (hG_pm : G0 p = sigmaY ∨ G0 p = -sigmaY) :
    ∃ (ℓ : ℤ) (εs : ℝ),
      p.δb = -p.δa + Real.pi / 2 + (ℓ : ℝ) * Real.pi ∧
      (εs = 1 ∨ εs = -1) ∧
      rotZ p.ζb * rotY p.θb0 * rotZ p.φb =
        (εs : ℂ) • (rotZ p.φa * rotY (Real.pi - p.θa0) * rotZ (-p.ζa)) := by
  have hdetG0 : (G0 p).det = -1 := by
    rcases hG_pm with hG | hG
    · simp [hG, det_sigmaY]
    · rw [hG, Matrix.det_neg, det_sigmaY]; norm_num
  rw [det_G0] at hdetG0
  have hneg1 : (-1 : ℂ) = Complex.exp (I * (Real.pi : ℂ)) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi, Real.sin_pi]; simp
  rw [hneg1, Complex.exp_eq_exp_iff_exists_int] at hdetG0
  obtain ⟨ℓ, hℓ⟩ := hdetG0
  have hδb : p.δb = -p.δa + Real.pi / 2 + (ℓ : ℝ) * Real.pi := by
    have him := congrArg Complex.im hℓ
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul] at him
    linarith
  have hphase := phase_eq_of_delta hδb
  have hG_exp : G0 p = ((-1 : ℂ) ^ ℓ * I) •
      ((rotZ p.ζb * rotY p.θb0 * rotZ p.φb) * (rotZ p.ζa * rotY p.θa0 * rotZ p.φa)) := by
    rw [G0_eq, Cb0_eq, Ca0_eq, coinOp_eq, coinOp_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Complex.exp_add, ← mul_add, hphase]
  have hmul_eq : ∃ εs : ℝ, (εs = 1 ∨ εs = -1) ∧
      (rotZ p.ζb * rotY p.θb0 * rotZ p.φb) * (rotZ p.ζa * rotY p.θa0 * rotZ p.φa) =
        (εs : ℂ) • ((-I) • sigmaY) := by
    rcases hG_pm with hG | hG <;> rcases Int.even_or_odd ℓ with hev | hodd
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [hG, hev.neg_one_zpow, one_mul] at hG_exp
      have h := congrArg ((-I) • ·) hG_exp
      simp only [smul_smul, show -I * I = 1 by rw [neg_mul, ← sq, I_sq, neg_neg],
        one_smul] at h
      simpa [Complex.ofReal_one] using h.symm
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [hG, hodd.neg_one_zpow, neg_one_mul] at hG_exp
      have h := congrArg (I • ·) hG_exp
      simp only [smul_smul, show I * -I = 1 by rw [mul_neg, ← sq, I_sq, neg_neg],
        one_smul] at h
      rw [← h, smul_smul]; simp
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [hG, hev.neg_one_zpow, one_mul] at hG_exp
      have h := congrArg ((-I) • ·) hG_exp
      simp only [smul_smul, show -I * I = 1 by rw [neg_mul, ← sq, I_sq, neg_neg],
        one_smul, smul_neg] at h
      rw [← h, smul_smul]; simp
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [hG, hodd.neg_one_zpow, neg_one_mul] at hG_exp
      have h := congrArg (I • ·) hG_exp
      simp only [smul_smul, show I * -I = 1 by rw [mul_neg, ← sq, I_sq, neg_neg],
        one_smul, smul_neg] at h
      rw [← h, Complex.ofReal_one, one_smul]; simp
  obtain ⟨εs, hεs, heq⟩ := hmul_eq
  refine ⟨ℓ, εs, hδb, hεs, ?_⟩
  have hinv : (rotZ p.ζa * rotY p.θa0 * rotZ p.φa) *
      (rotZ (-p.φa) * rotY (-p.θa0) * rotZ (-p.ζa)) = 1 := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (rotZ p.φa) (rotZ (-p.φa)), rotZ_mul, add_neg_cancel, rotZ_zero,
      one_mul, ← Matrix.mul_assoc (rotY p.θa0) (rotY (-p.θa0)), rotY_mul, add_neg_cancel,
      rotY_zero, one_mul, rotZ_mul, add_neg_cancel, rotZ_zero]
  have hRHS : ((-I) • sigmaY) * (rotZ (-p.φa) * rotY (-p.θa0) * rotZ (-p.ζa)) =
      rotZ p.φa * rotY (Real.pi - p.θa0) * rotZ (-p.ζa) := by
    calc ((-I) • sigmaY) * (rotZ (-p.φa) * rotY (-p.θa0) * rotZ (-p.ζa))
        = (-I) • ((sigmaY * rotZ (-p.φa)) * rotY (-p.θa0) * rotZ (-p.ζa)) := by
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = (-I) • ((rotZ p.φa * sigmaY) * rotY (-p.θa0) * rotZ (-p.ζa)) := by
          rw [rotZ_mul_sigmaY]
      _ = rotZ p.φa * (((-I) • sigmaY) * rotY (-p.θa0)) * rotZ (-p.ζa) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      _ = rotZ p.φa * (rotY Real.pi * rotY (-p.θa0)) * rotZ (-p.ζa) := by rw [rotY_pi_eq]
      _ = rotZ p.φa * rotY (Real.pi - p.θa0) * rotZ (-p.ζa) := by
          rw [rotY_mul, show Real.pi + -p.θa0 = Real.pi - p.θa0 by ring]
  calc rotZ p.ζb * rotY p.θb0 * rotZ p.φb
      = (rotZ p.ζb * rotY p.θb0 * rotZ p.φb) *
          ((rotZ p.ζa * rotY p.θa0 * rotZ p.φa) *
            (rotZ (-p.φa) * rotY (-p.θa0) * rotZ (-p.ζa))) := by rw [hinv, mul_one]
    _ = ((rotZ p.ζb * rotY p.θb0 * rotZ p.φb) * (rotZ p.ζa * rotY p.θa0 * rotZ p.φa)) *
          (rotZ (-p.φa) * rotY (-p.θa0) * rotZ (-p.ζa)) := by simp only [Matrix.mul_assoc]
    _ = (εs : ℂ) • (((-I) • sigmaY) * (rotZ (-p.φa) * rotY (-p.θa0) * rotZ (-p.ζa))) := by
          rw [heq, Matrix.smul_mul]
    _ = (εs : ℂ) • (rotZ p.φa * rotY (Real.pi - p.θa0) * rotZ (-p.ζa)) := by rw [hRHS]

private theorem rotZ_mul_rotY_mul_rotZ_eq_sigmaY_of_paper {p : HomogeneousYParams}
    {r ℓ pInt q s : ℤ}
    (hδb : p.δb = -p.δa + Real.pi / 2 + (ℓ : ℝ) * Real.pi)
    (hθb0 : p.θb0 = (-1 : ℝ) ^ r * p.θa0 + Real.pi + 2 * (pInt : ℝ) * Real.pi)
    (hζb : p.ζb = p.φa + ((r + 1 : ℤ) : ℝ) * Real.pi + 2 * (q : ℝ) * Real.pi)
    (hφb : p.φb = -p.ζa + ((r + 1 : ℤ) : ℝ) * Real.pi + 2 * (s : ℝ) * Real.pi) :
    G0 p = sigmaY ∨ G0 p = -sigmaY := by
  have hphase := phase_eq_of_delta hδb
  have hG0_eq : G0 p = ((-1 : ℂ) ^ (ℓ + pInt + q + s) * I) •
      (rotZ (p.φa + ((r + 1 : ℤ) : ℝ) * Real.pi) *
        rotY ((-1 : ℝ) ^ r * p.θa0 + Real.pi) *
        rotZ (-p.ζa + ((r + 1 : ℤ) : ℝ) * Real.pi) *
        rotZ p.ζa * rotY p.θa0 * rotZ p.φa) := by
    rw [G0_eq, Cb0_eq, Ca0_eq, coinOp_eq, coinOp_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Complex.exp_add, ← mul_add, hphase, hζb, hθb0, hφb,
      rotZ_add_int_mul_two_pi, rotY_add_int_mul_two_pi, rotZ_add_int_mul_two_pi]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    ring
  have hcore :
      rotZ (p.φa + ((r + 1 : ℤ) : ℝ) * Real.pi) *
        rotY ((-1 : ℝ) ^ r * p.θa0 + Real.pi) *
        rotZ (-p.ζa + ((r + 1 : ℤ) : ℝ) * Real.pi) *
        rotZ p.ζa * rotY p.θa0 * rotZ p.φa =
      (-I) • sigmaY := by
    rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hev : Even (k + k) := ⟨k, rfl⟩
      rw [hev.neg_one_zpow, one_mul]
      have harg1 : p.φa + (((k + k + 1 : ℤ) : ℝ) * Real.pi) =
          (p.φa + Real.pi) + 2 * (k : ℝ) * Real.pi := by push_cast; ring
      have harg2 : -p.ζa + (((k + k + 1 : ℤ) : ℝ) * Real.pi) =
          (-p.ζa + Real.pi) + 2 * (k : ℝ) * Real.pi := by push_cast; ring
      rw [harg1, harg2, rotZ_add_int_mul_two_pi, rotZ_add_int_mul_two_pi]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hkk : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        exact Even.neg_one_zpow ⟨k, rfl⟩
      rw [hkk, one_smul]
      rw [Matrix.mul_assoc (rotZ (p.φa + Real.pi) * rotY (p.θa0 + Real.pi)),
        rotZ_mul, show -p.ζa + Real.pi + p.ζa = Real.pi by ring,
        ← rotZ_mul (p.φa) Real.pi, rotZ_pi_eq]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      have hI2 : -I * -I = (-1 : ℂ) := by
        calc -I * -I = I ^ 2 := by ring
          _ = -1 := I_sq
      rw [hI2]
      have hszY : sigmaZ * rotY (p.θa0 + Real.pi) = rotY (-(p.θa0 + Real.pi)) * sigmaZ := by
        rw [rotY_mul_sigmaZ, neg_neg]
      have h2pi : rotY (-2 * Real.pi) = (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        have := rotY_add_int_mul_two_pi 0 (-1)
        simpa using this
      have hYneg : rotY (-Real.pi) = I • sigmaY := by
        calc rotY (-Real.pi) = rotY (Real.pi + -2 * Real.pi) := by congr 1; ring
          _ = rotY Real.pi * rotY (-2 * Real.pi) := (rotY_mul _ _).symm
          _ = ((-I) • sigmaY) * ((-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
                rw [rotY_pi_eq, h2pi]
          _ = I • sigmaY := by simp only [Matrix.mul_smul, mul_one, smul_smul]; simp
      calc (-1 : ℂ) • (rotZ p.φa * (sigmaZ * (rotY (p.θa0 + Real.pi) *
              (sigmaZ * (rotY p.θa0 * rotZ p.φa)))))
          = (-1 : ℂ) • (rotZ p.φa * ((sigmaZ * rotY (p.θa0 + Real.pi)) *
              (sigmaZ * (rotY p.θa0 * rotZ p.φa)))) := by simp only [Matrix.mul_assoc]
        _ = (-1 : ℂ) • (rotZ p.φa * (rotY (-(p.θa0 + Real.pi)) *
              ((sigmaZ * sigmaZ) * (rotY p.θa0 * rotZ p.φa)))) := by
              rw [hszY]; simp only [Matrix.mul_assoc]
        _ = (-1 : ℂ) • (rotZ p.φa * ((rotY (-(p.θa0 + Real.pi)) * rotY p.θa0) * rotZ p.φa)) := by
              rw [sigmaZ_mul_self, one_mul]; simp only [Matrix.mul_assoc]
        _ = (-1 : ℂ) • (rotZ p.φa * (rotY (-Real.pi) * rotZ p.φa)) := by
              rw [rotY_mul, show -(p.θa0 + Real.pi) + p.θa0 = -Real.pi by ring]
        _ = (-1 : ℂ) • (rotZ p.φa * ((I • sigmaY) * rotZ p.φa)) := by rw [hYneg]
        _ = (-I) • ((rotZ p.φa * rotZ (-p.φa)) * sigmaY) := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              rw [show sigmaY * rotZ p.φa = rotZ (-p.φa) * sigmaY by
                rw [rotZ_mul_sigmaY, neg_neg], ← Matrix.mul_assoc]
              congr 1; ring
        _ = (-I) • sigmaY := by rw [rotZ_mul, add_neg_cancel, rotZ_zero, one_mul]
    · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
      rw [hodd.neg_one_zpow, neg_one_mul]
      have harg1 : p.φa + (((2 * k + 1 + 1 : ℤ) : ℝ) * Real.pi) =
          p.φa + 2 * ((k + 1 : ℤ) : ℝ) * Real.pi := by push_cast; ring
      have harg2 : -p.ζa + (((2 * k + 1 + 1 : ℤ) : ℝ) * Real.pi) =
          -p.ζa + 2 * ((k + 1 : ℤ) : ℝ) * Real.pi := by push_cast; ring
      rw [harg1, harg2, rotZ_add_int_mul_two_pi, rotZ_add_int_mul_two_pi]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hkk : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1) = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        exact Even.neg_one_zpow ⟨k + 1, by ring⟩
      rw [hkk, one_smul]
      rw [Matrix.mul_assoc (rotZ p.φa * rotY (-p.θa0 + Real.pi)),
        rotZ_mul, neg_add_cancel, rotZ_zero, mul_one,
        Matrix.mul_assoc (rotZ p.φa), rotY_mul,
        show -p.θa0 + Real.pi + p.θa0 = Real.pi by ring,
        rotY_pi_eq]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
      rw [Matrix.mul_assoc (rotZ p.φa),
        show sigmaY * rotZ p.φa = rotZ (-p.φa) * sigmaY by rw [rotZ_mul_sigmaY, neg_neg],
        ← Matrix.mul_assoc (rotZ p.φa), rotZ_mul, add_neg_cancel, rotZ_zero, one_mul]
  rw [hG0_eq, hcore, smul_smul]
  rcases Int.even_or_odd (ℓ + pInt + q + s) with hev | hodd
  · left
    rw [hev.neg_one_zpow, one_mul, show I * -I = 1 by rw [mul_neg, ← sq, I_sq, neg_neg], one_smul]
  · right
    rw [hodd.neg_one_zpow, neg_one_mul, show -I * -I = -1 by rw [neg_mul_neg, ← sq, I_sq],
      neg_one_smul]

/-- Sufficiency direction of Theorem `thm:homo_yy_constant_free` (Annex, lines 512-531):
every walk satisfying `PaperFreeConditions` admits a continuous limit for all momenta `k` and
free twist angles `θ`. -/
theorem paperFreeConditions_imp_hasFreeContinuousLimit {p : HomogeneousYParams}
    (hp : PaperFreeConditions p) : HasFreeContinuousLimit p := by
  obtain ⟨r, ℓ, pInt, q, s, h1, h2, hδb, hθb0, hζb, hφb⟩ := hp
  rw [hasFreeContinuousLimit_iff]
  refine ⟨rotZ_mul_rotY_mul_rotZ_eq_sigmaY_of_paper hδb hθb0 hζb hφb, ?_, ?_⟩
  · rcases h1 with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [hu, Real.sin_int_mul_pi, zero_mul]
    · rw [hu, Real.sin_int_mul_pi, mul_zero]
  · have hcosζ : Real.cos p.ζb = -((-1 : ℝ) ^ r * Real.cos p.φa) := by
      rw [hζb, show p.φa + ((r + 1 : ℤ) : ℝ) * Real.pi + 2 * (q : ℝ) * Real.pi =
          (p.φa + ((r + 1 : ℤ) : ℝ) * Real.pi) + (q : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_pi,
        show (-1 : ℝ) ^ (r + 1) = -((-1 : ℝ) ^ r) by
          rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring]
      ring
    rw [hcosζ]
    rcases h2 with ⟨v, hv⟩ | hθ12
    · have hc0 : Real.cos p.φa = 0 := by
        rw [hv, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
      rw [hc0]; ring
    · rw [hθ12]; ring

/-- Necessity and sufficiency of Theorem `thm:homo_yy_constant_free` away from Euler gimbal lock
(`sin θ_α^(0) ≠ 0`): `HasFreeContinuousLimit p ↔ PaperFreeConditions p`. -/
theorem hasFreeContinuousLimit_iff_paperFreeConditions_of_sin_ne_zero {p : HomogeneousYParams}
    (hsin : Real.sin p.θa0 ≠ 0) :
    HasFreeContinuousLimit p ↔ PaperFreeConditions p := by
  refine ⟨?_, paperFreeConditions_imp_hasFreeContinuousLimit⟩
  intro hfree
  rw [hasFreeContinuousLimit_iff] at hfree
  obtain ⟨hG_pm, hsin_prod, hcos_sum⟩ := hfree
  have hsin_φa : Real.sin p.φa = 0 := (mul_eq_zero.mp hsin_prod).resolve_right hsin
  obtain ⟨u, hu⟩ := Real.sin_eq_zero_iff.mp hsin_φa
  obtain ⟨ℓ, εs, hδb, hεs, hmat⟩ := su2_eq_of_G0_eq_pm_sigmaY hG_pm
  have hLHS : rotZ p.ζb * rotY p.θb0 * rotZ p.φb = coinOp 0 p.θb0 p.φb p.ζb := by
    simp [coinOp_eq]
  have hRHS : rotZ p.φa * rotY (Real.pi - p.θa0) * rotZ (-p.ζa) =
      coinOp 0 (Real.pi - p.θa0) (-p.ζa) p.φa := by
    simp [coinOp_eq]
  rw [hLHS, hRHS, coinOp_entries, coinOp_entries] at hmat
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hmat
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hmat
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hmat
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul] at h00 h01
  have hsin_half_ne : Real.sin (p.θa0 / 2) ≠ 0 := by
    intro h0; apply hsin
    rw [show p.θa0 = 2 * (p.θa0 / 2) by ring, Real.sin_two_mul, h0]; ring
  have hcos_half_ne : Real.cos (p.θa0 / 2) ≠ 0 := by
    intro h0; apply hsin
    rw [show p.θa0 = 2 * (p.θa0 / 2) by ring, Real.sin_two_mul, h0]; ring
  have hc_pi : Real.cos ((Real.pi - p.θa0) / 2) = Real.sin (p.θa0 / 2) := by
    rw [show (Real.pi - p.θa0) / 2 = Real.pi / 2 - p.θa0 / 2 by ring, Real.cos_pi_div_two_sub]
  have hs_pi : Real.sin ((Real.pi - p.θa0) / 2) = Real.cos (p.θa0 / 2) := by
    rw [show (Real.pi - p.θa0) / 2 = Real.pi / 2 - p.θa0 / 2 by ring, Real.sin_pi_div_two_sub]
  rw [hc_pi] at h00
  rw [hs_pi] at h01
  have hnorm_exp : ∀ x : ℝ, ‖Complex.exp (I * (x : ℂ))‖ = 1 := fun x ↦ by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hnorm_nexp : ∀ x : ℝ, ‖Complex.exp (-I * (x : ℂ))‖ = 1 := fun x ↦ by
    rw [show -I * (x : ℂ) = ((-x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have habs_ε : |εs| = 1 := by rcases hεs with rfl | rfl <;> norm_num
  have hnorm00 : |Real.cos (p.θb0 / 2)| = |Real.sin (p.θa0 / 2)| := by
    have h := congrArg norm h00
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_nexp, mul_one, habs_ε,
      one_mul] at h
    exact h
  have hnorm01 : |Real.sin (p.θb0 / 2)| = |Real.cos (p.θa0 / 2)| := by
    have h := congrArg norm h01
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hnorm_exp, mul_one, habs_ε,
      one_mul] at h
    exact h
  have hsolve : ∀ (r : ℤ) (sC sS : ℝ),
      (sC = 1 ∨ sC = -1) → (sS = 1 ∨ sS = -1) →
      Real.cos (p.θb0 / 2) = sC * Real.sin (p.θa0 / 2) →
      Real.sin (p.θb0 / 2) = sS * Real.cos (p.θa0 / 2) →
      (-1 : ℝ) ^ r = -(sC * sS) →
      PaperFreeConditions p := by
    intro r sC sS hsC hsS hC hS hr_sign
    have hθ_exp : ∃ pInt : ℤ,
        p.θb0 = (-1 : ℝ) ^ r * p.θa0 + Real.pi + 2 * (pInt : ℝ) * Real.pi := by
      have hcos_t : Real.cos (p.θb0 / 2) =
          sS * Real.cos (((-1 : ℝ) ^ r * p.θa0 + Real.pi) / 2) := by
        rw [show ((-1 : ℝ) ^ r * p.θa0 + Real.pi) / 2 =
            (-1 : ℝ) ^ r * (p.θa0 / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
        rcases Int.even_or_odd r with hev | hodd
        · rw [hev.neg_one_zpow] at hr_sign ⊢
          rw [one_mul, hC]
          rcases hsC with rfl | rfl <;> rcases hsS with rfl | rfl <;> linarith
        · rw [hodd.neg_one_zpow] at hr_sign ⊢
          rw [neg_one_mul, Real.sin_neg, neg_neg, hC]
          rcases hsC with rfl | rfl <;> rcases hsS with rfl | rfl <;> linarith
      have hsin_t : Real.sin (p.θb0 / 2) =
          sS * Real.sin (((-1 : ℝ) ^ r * p.θa0 + Real.pi) / 2) := by
        rw [show ((-1 : ℝ) ^ r * p.θa0 + Real.pi) / 2 =
            (-1 : ℝ) ^ r * (p.θa0 / 2) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
        rcases Int.even_or_odd r with hev | hodd
        · rw [hev.neg_one_zpow, one_mul, hS]
        · rw [hodd.neg_one_zpow, neg_one_mul, Real.cos_neg, hS]
      have hexp : Complex.exp (I * (p.θb0 : ℂ)) =
          Complex.exp (I * (((-1 : ℝ) ^ r * p.θa0 + Real.pi : ℝ) : ℂ)) := by
        have h1 : Complex.exp (I * ((p.θb0 / 2 : ℝ) : ℂ)) =
            (sS : ℂ) * Complex.exp (I * ((((-1 : ℝ) ^ r * p.θa0 + Real.pi) / 2 : ℝ) : ℂ)) := by
          rw [mul_comm I, mul_comm I, Complex.exp_mul_I, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
            ← Complex.ofReal_sin, hcos_t, hsin_t]
          push_cast; ring
        have hsq : Complex.exp (I * (p.θb0 : ℂ)) =
            Complex.exp (I * ((p.θb0 / 2 : ℝ) : ℂ)) ^ 2 := by
          rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
        have hsq2 : Complex.exp (I * (((-1 : ℝ) ^ r * p.θa0 + Real.pi : ℝ) : ℂ)) =
            Complex.exp (I * ((((-1 : ℝ) ^ r * p.θa0 + Real.pi) / 2 : ℝ) : ℂ)) ^ 2 := by
          rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [hsq, hsq2, h1, mul_pow]
        have hs2 : (sS : ℂ) ^ 2 = 1 := by rcases hsS with rfl | rfl <;> norm_num
        rw [hs2, one_mul]
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      obtain ⟨pInt, hpInt⟩ := hexp
      refine ⟨pInt, ?_⟩
      have him := congrArg Complex.im hpInt
      simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, add_zero, zero_add,
        mul_one, one_mul] at him
      linarith
    obtain ⟨pInt, hθb0⟩ := hθ_exp
    have he00 : Complex.exp (-I * (((p.φb + p.ζb) / 2 : ℝ) : ℂ)) =
        ((εs * sC : ℝ) : ℂ) * Complex.exp (-I * (((-p.ζa + p.φa) / 2 : ℝ) : ℂ)) := by
      have h00' := h00
      rw [hC, Complex.ofReal_mul] at h00'
      have hnz : (Real.sin (p.θa0 / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_half_ne
      have hsC2 : (sC : ℂ) ^ 2 = 1 := by rcases hsC with rfl | rfl <;> norm_num
      apply mul_left_cancel₀ hnz
      rw [Complex.ofReal_mul]
      linear_combination (sC : ℂ) * h00' -
        (Real.sin (p.θa0 / 2) : ℂ) * Complex.exp (-I * (((p.φb + p.ζb) / 2 : ℝ) : ℂ)) * hsC2
    have he01 : Complex.exp (I * (((p.φb - p.ζb) / 2 : ℝ) : ℂ)) =
        ((εs * sS : ℝ) : ℂ) * Complex.exp (I * (((-p.ζa - p.φa) / 2 : ℝ) : ℂ)) := by
      have h01' := h01
      rw [hS, Complex.ofReal_mul] at h01'
      have hnz : (Real.cos (p.θa0 / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_half_ne
      have hsS2 : (sS : ℂ) ^ 2 = 1 := by rcases hsS with rfl | rfl <;> norm_num
      apply mul_left_cancel₀ hnz
      rw [Complex.ofReal_mul]
      linear_combination -(sS : ℂ) * h01' -
        (Real.cos (p.θa0 / 2) : ℂ) * Complex.exp (I * (((p.φb - p.ζb) / 2 : ℝ) : ℂ)) * hsS2
    have hi00 : Complex.exp (I * (((p.φb + p.ζb) / 2 : ℝ) : ℂ)) =
        ((εs * sC : ℝ) : ℂ) * Complex.exp (I * (((-p.ζa + p.φa) / 2 : ℝ) : ℂ)) := by
      have h := congrArg (fun z : ℂ ↦ z⁻¹) he00
      simp only [_root_.mul_inv_rev, ← Complex.exp_neg, neg_mul, neg_neg] at h
      have hinv1 : ((εs * sC : ℝ) : ℂ)⁻¹ = ((εs * sC : ℝ) : ℂ) := by
        rcases hεs with rfl | rfl <;> rcases hsC with rfl | rfl <;> norm_num
      rw [hinv1, mul_comm (Complex.exp _) ((εs * sC : ℝ) : ℂ)] at h
      exact h
    have hi01 : Complex.exp (I * (((p.ζb - p.φb) / 2 : ℝ) : ℂ)) =
        ((εs * sS : ℝ) : ℂ) * Complex.exp (I * (((p.ζa + p.φa) / 2 : ℝ) : ℂ)) := by
      have h := congrArg (fun z : ℂ ↦ z⁻¹) he01
      simp only [_root_.mul_inv_rev, ← Complex.exp_neg] at h
      have hinv2 : ((εs * sS : ℝ) : ℂ)⁻¹ = ((εs * sS : ℝ) : ℂ) := by
        rcases hεs with rfl | rfl <;> rcases hsS with rfl | rfl <;> norm_num
      rw [hinv2, mul_comm (Complex.exp _) ((εs * sS : ℝ) : ℂ)] at h
      have ha1 : -(I * (((p.φb - p.ζb) / 2 : ℝ) : ℂ)) =
          I * (((p.ζb - p.φb) / 2 : ℝ) : ℂ) := by push_cast; ring
      have ha2 : -(I * (((-p.ζa - p.φa) / 2 : ℝ) : ℂ)) =
          I * (((p.ζa + p.φa) / 2 : ℝ) : ℂ) := by push_cast; ring
      rwa [ha1, ha2] at h
    have hε2 : (εs : ℂ) ^ 2 = 1 := by rcases hεs with rfl | rfl <;> norm_num
    have hζ_exp : Complex.exp (I * (p.ζb : ℂ)) =
        ((sC * sS : ℝ) : ℂ) * Complex.exp (I * (p.φa : ℂ)) := by
      have hmul := congrArg₂ (· * ·) hi00 hi01
      simp only [← Complex.exp_add] at hmul
      have hL : I * (((p.φb + p.ζb) / 2 : ℝ) : ℂ) + I * (((p.ζb - p.φb) / 2 : ℝ) : ℂ) =
          I * (p.ζb : ℂ) := by push_cast; ring
      have hR : I * (((-p.ζa + p.φa) / 2 : ℝ) : ℂ) + I * (((p.ζa + p.φa) / 2 : ℝ) : ℂ) =
          I * (p.φa : ℂ) := by push_cast; ring
      rw [hL] at hmul
      calc Complex.exp (I * (p.ζb : ℂ))
          = ((εs * sC : ℝ) : ℂ) * ((εs * sS : ℝ) : ℂ) *
              (Complex.exp (I * (((-p.ζa + p.φa) / 2 : ℝ) : ℂ)) *
                Complex.exp (I * (((p.ζa + p.φa) / 2 : ℝ) : ℂ))) := by linear_combination hmul
        _ = ((εs : ℂ) ^ 2 * ((sC * sS : ℝ) : ℂ)) * Complex.exp (I * (p.φa : ℂ)) := by
              rw [← Complex.exp_add, hR]; push_cast; ring
        _ = ((sC * sS : ℝ) : ℂ) * Complex.exp (I * (p.φa : ℂ)) := by rw [hε2, one_mul]
    have hφ_exp : Complex.exp (I * (p.φb : ℂ)) =
        ((sC * sS : ℝ) : ℂ) * Complex.exp (I * ((-p.ζa : ℝ) : ℂ)) := by
      have hmul := congrArg₂ (· * ·) hi00 he01
      simp only [← Complex.exp_add] at hmul
      have hL : I * (((p.φb + p.ζb) / 2 : ℝ) : ℂ) + I * (((p.φb - p.ζb) / 2 : ℝ) : ℂ) =
          I * (p.φb : ℂ) := by push_cast; ring
      have hR : I * (((-p.ζa + p.φa) / 2 : ℝ) : ℂ) + I * (((-p.ζa - p.φa) / 2 : ℝ) : ℂ) =
          I * ((-p.ζa : ℝ) : ℂ) := by push_cast; ring
      rw [hL] at hmul
      calc Complex.exp (I * (p.φb : ℂ))
          = ((εs * sC : ℝ) : ℂ) * ((εs * sS : ℝ) : ℂ) *
              (Complex.exp (I * (((-p.ζa + p.φa) / 2 : ℝ) : ℂ)) *
                Complex.exp (I * (((-p.ζa - p.φa) / 2 : ℝ) : ℂ))) := by linear_combination hmul
        _ = ((εs : ℂ) ^ 2 * ((sC * sS : ℝ) : ℂ)) * Complex.exp (I * ((-p.ζa : ℝ) : ℂ)) := by
              rw [← Complex.exp_add, hR]; push_cast; ring
        _ = ((sC * sS : ℝ) : ℂ) * Complex.exp (I * ((-p.ζa : ℝ) : ℂ)) := by rw [hε2, one_mul]
    have hsCS_exp : ((sC * sS : ℝ) : ℂ) =
        Complex.exp (I * ((((r + 1 : ℤ) : ℝ) * Real.pi) : ℂ)) := by
      rw [show I * ((((r + 1 : ℤ) : ℝ) * Real.pi) : ℂ) =
          ((((r + 1 : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_int_mul_pi, Real.sin_int_mul_pi]
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      congr 1
      rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), hr_sign]
      ring
    rw [hsCS_exp, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at hζ_exp hφ_exp
    obtain ⟨q, hq⟩ := hζ_exp
    obtain ⟨s, hs⟩ := hφ_exp
    have hζb : p.ζb = p.φa + ((r + 1 : ℤ) : ℝ) * Real.pi + 2 * (q : ℝ) * Real.pi := by
      have him := congrArg Complex.im hq
      simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, add_zero, zero_add,
        mul_one, one_mul] at him
      linarith
    have hφb : p.φb = -p.ζa + ((r + 1 : ℤ) : ℝ) * Real.pi + 2 * (s : ℝ) * Real.pi := by
      have him := congrArg Complex.im hs
      simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, add_zero, zero_add,
        mul_one, one_mul] at him
      linarith
    have hθ12 : p.θa12 = (-1 : ℝ) ^ r * p.θb12 := by
      have hcosζ : Real.cos p.ζb = -((-1 : ℝ) ^ r * Real.cos p.φa) := by
        rw [hζb, show p.φa + ((r + 1 : ℤ) : ℝ) * Real.pi + 2 * (q : ℝ) * Real.pi =
            (p.φa + ((r + 1 : ℤ) : ℝ) * Real.pi) + (q : ℝ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_pi,
          zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        ring
      have hcs := hcos_sum
      rw [hcosζ] at hcs
      have hcp_ne : Real.cos p.φa ≠ 0 := by
        rw [← hu, Real.cos_int_mul_pi]
        exact zpow_ne_zero u (by norm_num)
      have hfac : (p.θa12 - (-1 : ℝ) ^ r * p.θb12) * Real.cos p.φa = 0 := by linarith
      linarith [(mul_eq_zero.mp hfac).resolve_right hcp_ne]
    exact ⟨r, ℓ, pInt, q, s, Or.inl ⟨u, hu.symm⟩, Or.inr hθ12, hδb, hθb0, hζb, hφb⟩
  rcases abs_eq_abs.mp hnorm00 with hc_pos | hc_neg <;>
    rcases abs_eq_abs.mp hnorm01 with hs_pos | hs_neg
  · exact hsolve 1 1 1 (Or.inl rfl) (Or.inl rfl) (by simpa using hc_pos) (by simpa using hs_pos)
      (by norm_num)
  · exact hsolve 0 1 (-1) (Or.inl rfl) (Or.inr rfl) (by simpa using hc_pos) (by simpa using hs_neg)
      (by norm_num)
  · exact hsolve 0 (-1) 1 (Or.inr rfl) (Or.inl rfl) (by simpa using hc_neg) (by simpa using hs_pos)
      (by norm_num)
  · exact hsolve 1 (-1) (-1) (Or.inr rfl) (Or.inr rfl) (by simpa using hc_neg)
      (by simpa using hs_neg) (by norm_num)

/-- Counterexample showing that the individual angle constraints Eq. 527-528 of
Theorem `thm:homo_yy_constant_free` are NOT necessary at Euler gimbal lock (`θ_α^(0) = 0`):
shifting both `ζ_β` and `φ_β` by `π/4` preserves `G^(0) = σ_y` and yields a valid free-`θ`
continuous limit while violating `∃ r q : ℤ, ζ_β = φ_α + (r + 1) π + 2 q π`. -/
theorem paperFreeConditions_not_necessary_at_gimbal_lock :
    let p : HomogeneousYParams :=
      { δa := 0, θa0 := 0, θa12 := 0, φa := 0, ζa := 0,
        δb := Real.pi / 2, θb0 := Real.pi, θb12 := 0,
        φb := Real.pi / 4, ζb := Real.pi / 4 }
    HasFreeContinuousLimit p ∧ ¬ PaperFreeConditions p := by
  intro p
  refine ⟨?_, ?_⟩
  · rw [hasFreeContinuousLimit_iff]
    refine ⟨?_, by simp [p], by simp [p]⟩
    left
    have hG : G0 p = Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ)) •
        (rotZ (Real.pi / 4) * rotY Real.pi * rotZ (Real.pi / 4)) := by
      simp [G0_eq, Cb0_eq, Ca0_eq, coinOp_eq, p]
    have hpi : Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ)) = I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    rw [hG, hpi, rotY_pi_eq, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      show I * -I = 1 by rw [mul_neg, ← sq, I_sq, neg_neg], one_smul,
      Matrix.mul_assoc (rotZ (Real.pi / 4)),
      show sigmaY * rotZ (Real.pi / 4) = rotZ (-(Real.pi / 4)) * sigmaY by
        rw [rotZ_mul_sigmaY, neg_neg],
      ← Matrix.mul_assoc (rotZ (Real.pi / 4)), rotZ_mul, add_neg_cancel, rotZ_zero, one_mul]
  · rintro ⟨r, _, _, q, _, _, _, _, _, hζb, _⟩
    dsimp only [p] at hζb
    have hpi : 0 < Real.pi := Real.pi_pos
    have hrat : (1 : ℝ) / 4 = (((r + 1 + 2 * q : ℤ) : ℝ)) := by
      have : (1 / 4 : ℝ) * Real.pi = (((r + 1 + 2 * q : ℤ) : ℝ)) * Real.pi := by
        push_cast at hζb ⊢; linarith
      exact mul_right_cancel₀ (ne_of_gt hpi) this
    set m : ℤ := r + 1 + 2 * q
    have h4 : (1 : ℝ) = 4 * (m : ℝ) := by linarith
    have hm : (1 : ℤ) = 4 * m := by exact_mod_cast h4
    omega

/-- Complete Euler-angle classification of `HasFreeContinuousLimit` covering both the generic
regime (`sin θ_α^(0) ≠ 0`, yielding Eq. 518-529) and the Euler gimbal-lock regime
(`θ_α^(0) = u π`, where only `ζ_β - (-1)^u (φ_β + ζ_α) - φ_α ∈ 2πℤ` is constrained). -/
theorem hasFreeContinuousLimit_iff_angles (p : HomogeneousYParams) :
    HasFreeContinuousLimit p ↔
      PaperFreeConditions p ∨
      (∃ u ℓ pInt q : ℤ,
        p.θa0 = (u : ℝ) * Real.pi ∧
        p.δb = -p.δa + Real.pi / 2 + (ℓ : ℝ) * Real.pi ∧
        p.θb0 = ((u + 1 : ℤ) : ℝ) * Real.pi + 2 * (pInt : ℝ) * Real.pi ∧
        p.ζb = p.φa + (-1 : ℝ) ^ u * (p.φb + p.ζa) + 2 * (q : ℝ) * Real.pi ∧
        p.θa12 * Real.cos p.φa + p.θb12 * Real.cos p.ζb = 0) := by
  constructor
  · intro hfree
    by_cases hsin : Real.sin p.θa0 = 0
    · right
      obtain ⟨u, hu⟩ := Real.sin_eq_zero_iff.mp hsin
      rw [hasFreeContinuousLimit_iff] at hfree
      obtain ⟨hG_pm, _, hcos_sum⟩ := hfree
      obtain ⟨ℓ, εs, hδb, hεs, hmat⟩ := su2_eq_of_G0_eq_pm_sigmaY hG_pm
      have hLHS : rotZ p.ζb * rotY p.θb0 * rotZ p.φb = coinOp 0 p.θb0 p.φb p.ζb := by
        simp [coinOp_eq]
      have hRHS : rotZ p.φa * rotY (Real.pi - p.θa0) * rotZ (-p.ζa) =
          coinOp 0 (Real.pi - p.θa0) (-p.ζa) p.φa := by
        simp [coinOp_eq]
      rw [hLHS, hRHS, coinOp_entries, coinOp_entries] at hmat
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hmat
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hmat
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hmat
      simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul] at h00 h01
      rcases Int.even_or_odd u with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hev : Even (m + m) := ⟨m, rfl⟩
        have hc0 : Real.cos ((Real.pi - p.θa0) / 2) = 0 := by
          rw [← hu, show (Real.pi - ((m + m : ℤ) : ℝ) * Real.pi) / 2 =
              Real.pi / 2 - (m : ℝ) * Real.pi by push_cast; ring,
            Real.cos_pi_div_two_sub, Real.sin_int_mul_pi]
        have hs1 : Real.sin ((Real.pi - p.θa0) / 2) = (-1 : ℝ) ^ m := by
          rw [← hu, show (Real.pi - ((m + m : ℤ) : ℝ) * Real.pi) / 2 =
              Real.pi / 2 - (m : ℝ) * Real.pi by push_cast; ring,
            Real.sin_pi_div_two_sub, Real.cos_int_mul_pi]
        rw [hc0] at h00
        simp only [Complex.ofReal_zero, zero_mul, mul_zero] at h00
        have hcb0 : Real.cos (p.θb0 / 2) = 0 :=
          Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h00).resolve_right (Complex.exp_ne_zero _))
        have hsb_pi : Real.sin (Real.pi / 2 - p.θb0 / 2) = 0 := by
          rw [Real.sin_pi_div_two_sub]; exact hcb0
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsb_pi
        have hθb0 : p.θb0 =
            (((m + m + 1 : ℤ) : ℝ)) * Real.pi + 2 * ((-k - m : ℤ) : ℝ) * Real.pi := by
          push_cast; linarith
        have hsb_sq : Real.sin (p.θb0 / 2) ^ 2 = 1 := by
          nlinarith [Real.cos_sq_add_sin_sq (p.θb0 / 2)]
        rw [hs1] at h01
        have hsq01 := congrArg (· ^ 2) h01
        simp only [mul_pow, neg_pow_two] at hsq01
        have hsb_c : (Real.sin (p.θb0 / 2) : ℂ) ^ 2 = 1 := by exact_mod_cast hsb_sq
        have hε2 : (εs : ℂ) ^ 2 = 1 := by rcases hεs with rfl | rfl <;> norm_num
        have hm2 : (((-1 : ℝ) ^ m : ℝ) : ℂ) ^ 2 = 1 := by
          rcases Int.even_or_odd m with hm' | hm'
          · rw [hm'.neg_one_zpow]; norm_num
          · rw [hm'.neg_one_zpow]; norm_num
        rw [hsb_c, hε2, hm2, one_mul, one_mul, one_mul, sq, sq,
          ← Complex.exp_add, ← Complex.exp_add,
          show I * (((p.φb - p.ζb) / 2 : ℝ) : ℂ) + I * (((p.φb - p.ζb) / 2 : ℝ) : ℂ) =
            I * ((p.φb - p.ζb : ℝ) : ℂ) by push_cast; ring,
          show I * (((-p.ζa - p.φa) / 2 : ℝ) : ℂ) + I * (((-p.ζa - p.φa) / 2 : ℝ) : ℂ) =
            I * ((-p.ζa - p.φa : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_eq_exp_iff_exists_int] at hsq01
        obtain ⟨q, hq⟩ := hsq01
        have hζb : p.ζb =
            p.φa + (-1 : ℝ) ^ (m + m) * (p.φb + p.ζa) + 2 * ((-q : ℤ) : ℝ) * Real.pi := by
          rw [hev.neg_one_zpow, one_mul]
          have him := congrArg Complex.im hq
          simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
            Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, add_zero, zero_add,
            mul_one, one_mul] at him
          push_cast; linarith
        exact ⟨m + m, ℓ, -k - m, -q, hu.symm, hδb, hθb0, hζb, hcos_sum⟩
      · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
        have hs0 : Real.sin ((Real.pi - p.θa0) / 2) = 0 := by
          rw [← hu, show (Real.pi - ((2 * m + 1 : ℤ) : ℝ) * Real.pi) / 2 =
              ((-m : ℤ) : ℝ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]
        have hc1 : Real.cos ((Real.pi - p.θa0) / 2) = (-1 : ℝ) ^ (-m) := by
          rw [← hu, show (Real.pi - ((2 * m + 1 : ℤ) : ℝ) * Real.pi) / 2 =
              ((-m : ℤ) : ℝ) * Real.pi by push_cast; ring, Real.cos_int_mul_pi]
        rw [hs0] at h01
        simp only [Complex.ofReal_zero, neg_zero, zero_mul, mul_zero] at h01
        have hsb0 : Real.sin (p.θb0 / 2) = 0 := by
          have := (mul_eq_zero.mp h01).resolve_right (Complex.exp_ne_zero _)
          exact Complex.ofReal_eq_zero.mp (neg_eq_zero.mp this)
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsb0
        have hθb0 : p.θb0 =
            (((2 * m + 1 + 1 : ℤ) : ℝ)) * Real.pi + 2 * ((k - m - 1 : ℤ) : ℝ) * Real.pi := by
          push_cast; linarith
        have hcb_sq : Real.cos (p.θb0 / 2) ^ 2 = 1 := by
          nlinarith [Real.cos_sq_add_sin_sq (p.θb0 / 2)]
        rw [hc1] at h00
        have hsq00 := congrArg (· ^ 2) h00
        simp only [mul_pow] at hsq00
        have hcb_c : (Real.cos (p.θb0 / 2) : ℂ) ^ 2 = 1 := by exact_mod_cast hcb_sq
        have hε2 : (εs : ℂ) ^ 2 = 1 := by rcases hεs with rfl | rfl <;> norm_num
        have hm2 : (((-1 : ℝ) ^ (-m) : ℝ) : ℂ) ^ 2 = 1 := by
          rcases Int.even_or_odd (-m) with hm' | hm'
          · rw [hm'.neg_one_zpow]; norm_num
          · rw [hm'.neg_one_zpow]; norm_num
        rw [hcb_c, hε2, hm2, one_mul, one_mul, one_mul, sq, sq,
          ← Complex.exp_add, ← Complex.exp_add,
          show -I * (((p.φb + p.ζb) / 2 : ℝ) : ℂ) + -I * (((p.φb + p.ζb) / 2 : ℝ) : ℂ) =
            -I * ((p.φb + p.ζb : ℝ) : ℂ) by push_cast; ring,
          show -I * (((-p.ζa + p.φa) / 2 : ℝ) : ℂ) + -I * (((-p.ζa + p.φa) / 2 : ℝ) : ℂ) =
            -I * ((-p.ζa + p.φa : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_eq_exp_iff_exists_int] at hsq00
        obtain ⟨q, hq⟩ := hsq00
        have hζb : p.ζb = p.φa + (-1 : ℝ) ^ (2 * m + 1) * (p.φb + p.ζa) +
            2 * ((-q : ℤ) : ℝ) * Real.pi := by
          rw [hodd.neg_one_zpow, neg_one_mul]
          have him := congrArg Complex.im hq
          simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.neg_im, Complex.neg_re,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
            mul_zero, zero_mul, add_zero, zero_add, mul_one] at him
          push_cast; linarith
        exact ⟨2 * m + 1, ℓ, k - m - 1, -q, hu.symm, hδb, hθb0, hζb, hcos_sum⟩
    · left
      exact (hasFreeContinuousLimit_iff_paperFreeConditions_of_sin_ne_zero hsin).mp hfree
  · rintro (hp | ⟨u, ℓ, pInt, q, hθa0, hδb, hθb0, hζb, hcos_sum⟩)
    · exact paperFreeConditions_imp_hasFreeContinuousLimit hp
    · rw [hasFreeContinuousLimit_iff]
      refine ⟨?_, by rw [hθa0, Real.sin_int_mul_pi, mul_zero], hcos_sum⟩
      have hphase := phase_eq_of_delta hδb
      have hG_exp : G0 p = ((-1 : ℂ) ^ (ℓ + pInt + q) * I) •
          (rotZ (p.φa + (-1 : ℝ) ^ u * (p.φb + p.ζa)) *
            rotY (((u + 1 : ℤ) : ℝ) * Real.pi) *
            rotZ (p.φb + p.ζa) * rotY ((u : ℝ) * Real.pi) * rotZ p.φa) := by
        rw [G0_eq, Cb0_eq, Ca0_eq, coinOp_eq, coinOp_eq, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, ← Complex.exp_add, ← mul_add, hphase, hζb, hθb0, hθa0,
          rotZ_add_int_mul_two_pi, rotY_add_int_mul_two_pi]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (rotZ p.φb) (rotZ p.ζa), rotZ_mul]
        congr 1
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        ring
      have hprod : ∃ sgn : ℂ, (sgn = 1 ∨ sgn = -1) ∧
          rotZ (p.φa + (-1 : ℝ) ^ u * (p.φb + p.ζa)) *
            rotY (((u + 1 : ℤ) : ℝ) * Real.pi) *
            rotZ (p.φb + p.ζa) * rotY ((u : ℝ) * Real.pi) * rotZ p.φa =
            sgn • ((-I) • sigmaY) := by
        rcases Int.even_or_odd u with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hev : Even (m + m) := ⟨m, rfl⟩
          rw [hev.neg_one_zpow, one_mul]
          have h1 : rotY (((m + m + 1 : ℤ) : ℝ) * Real.pi) = (-1 : ℂ) ^ m • ((-I) • sigmaY) := by
            rw [show ((m + m + 1 : ℤ) : ℝ) * Real.pi = Real.pi + 2 * (m : ℝ) * Real.pi by
              push_cast; ring, rotY_add_int_mul_two_pi, rotY_pi_eq]
          have h2 : rotY (((m + m : ℤ) : ℝ) * Real.pi) =
              (-1 : ℂ) ^ m • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [show ((m + m : ℤ) : ℝ) * Real.pi = 0 + 2 * (m : ℝ) * Real.pi by
              push_cast; ring, rotY_add_int_mul_two_pi, rotY_zero]
          rw [h1, h2]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one]
          have hmm : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
            rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
            exact Even.neg_one_zpow ⟨m, rfl⟩
          refine ⟨1, Or.inl rfl, ?_⟩
          rw [show (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m * -I) = 1 * (-I) by
            linear_combination -I * hmm]
          congr 1
          calc rotZ (p.φa + (p.φb + p.ζa)) * sigmaY * rotZ (p.φb + p.ζa) * rotZ p.φa
              = rotZ (p.φa + (p.φb + p.ζa)) * (sigmaY * rotZ (p.φb + p.ζa)) * rotZ p.φa := by
                simp only [Matrix.mul_assoc]
            _ = rotZ (p.φa + (p.φb + p.ζa)) * (rotZ (-(p.φb + p.ζa)) * sigmaY) * rotZ p.φa := by
                rw [show sigmaY * rotZ (p.φb + p.ζa) = rotZ (-(p.φb + p.ζa)) * sigmaY by
                  rw [rotZ_mul_sigmaY, neg_neg]]
            _ = (rotZ (p.φa + (p.φb + p.ζa)) * rotZ (-(p.φb + p.ζa))) * (sigmaY * rotZ p.φa) := by
                simp only [Matrix.mul_assoc]
            _ = (rotZ p.φa * rotZ (-p.φa)) * sigmaY := by
                rw [rotZ_mul, show p.φa + (p.φb + p.ζa) + -(p.φb + p.ζa) = p.φa by ring,
                  show sigmaY * rotZ p.φa = rotZ (-p.φa) * sigmaY by
                    rw [rotZ_mul_sigmaY, neg_neg], Matrix.mul_assoc]
            _ = sigmaY := by rw [rotZ_mul, add_neg_cancel, rotZ_zero, one_mul]
        · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
          rw [hodd.neg_one_zpow, neg_one_mul]
          have h1 : rotY (((2 * m + 1 + 1 : ℤ) : ℝ) * Real.pi) =
              (-1 : ℂ) ^ (m + 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [show ((2 * m + 1 + 1 : ℤ) : ℝ) * Real.pi = 0 + 2 * ((m + 1 : ℤ) : ℝ) * Real.pi by
              push_cast; ring, rotY_add_int_mul_two_pi, rotY_zero]
          have h2 : rotY (((2 * m + 1 : ℤ) : ℝ) * Real.pi) =
              (-1 : ℂ) ^ m • ((-I) • sigmaY) := by
            rw [show ((2 * m + 1 : ℤ) : ℝ) * Real.pi = Real.pi + 2 * (m : ℝ) * Real.pi by
              push_cast; ring, rotY_add_int_mul_two_pi, rotY_pi_eq]
          rw [h1, h2]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one]
          have hmm : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ m = -1 := by
            rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
            exact Odd.neg_one_zpow ⟨m, by ring⟩
          refine ⟨-1, Or.inr rfl, ?_⟩
          rw [show (-1 : ℂ) ^ m * -I * (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) * (-I) by
            linear_combination -I * hmm]
          congr 1
          calc rotZ (p.φa + -(p.φb + p.ζa)) * rotZ (p.φb + p.ζa) * sigmaY * rotZ p.φa
              = rotZ p.φa * (sigmaY * rotZ p.φa) := by
                rw [rotZ_mul, show p.φa + -(p.φb + p.ζa) + (p.φb + p.ζa) = p.φa by ring,
                  Matrix.mul_assoc]
            _ = (rotZ p.φa * rotZ (-p.φa)) * sigmaY := by
                rw [show sigmaY * rotZ p.φa = rotZ (-p.φa) * sigmaY by
                  rw [rotZ_mul_sigmaY, neg_neg], Matrix.mul_assoc]
            _ = sigmaY := by rw [rotZ_mul, add_neg_cancel, rotZ_zero, one_mul]
      obtain ⟨sgn, hsgn, hprod⟩ := hprod
      rw [hG_exp, hprod, smul_smul, smul_smul]
      rcases Int.even_or_odd (ℓ + pInt + q) with hev | hodd <;> rcases hsgn with rfl | rfl
      · left; rw [hev.neg_one_zpow]; simp [show I * -I = 1 by rw [mul_neg, ← sq, I_sq, neg_neg]]
      · right; rw [hev.neg_one_zpow]; simp
      · right; rw [hodd.neg_one_zpow]; simp [show -I * -I = -1 by rw [neg_mul_neg, ← sq, I_sq]]
      · left; rw [hodd.neg_one_zpow]; simp

/-! ### Exact Continuous-Limit Hamiltonian & Corollary (Annex, `main.tex:534-553, 836-845`) -/

/-- Exact continuous-limit Hamiltonian `(i / 2) • U1` for ANY homogeneous `Y`-twisted walk
admitting a free-`θ` continuous limit (generalizing Annex Theorem `thm:homo_yy_constant_free`,
Eq. 537-538 and Eq. 841-842, to all solutions including unmatched `φ_α = π/2` and gimbal lock). -/
theorem hamiltonian_of_hasFreeContinuousLimit {p : HomogeneousYParams}
    (hp : HasFreeContinuousLimit p) (θ k : ℝ) :
    (I / 2) • U1 p θ k =
      -((((p.θa12 * Real.sin p.φa - p.θb12 * Real.sin p.ζb) / 2 * Real.cos p.θa0 -
          (p.θa12 * Real.sin p.φa + p.θb12 * Real.sin p.ζb) / 2 * Real.cos θ) * k +
        (Real.cos p.θa0 * Real.sin θ -
          Real.cos θ * Real.sin p.θa0 * Real.cos p.φa) * k ^ 2 : ℝ) : ℂ) • sigmaY := by
  rw [hasFreeContinuousLimit_iff] at hp
  obtain ⟨hG_pm, hsin_prod, hcos_sum⟩ := hp
  have hK_prod := Cb0_mul_sigmaZ_mul_Ca0 p
  have hCa12_prod : Cb0 p * Ca12 p = (-(I * (p.θa12 : ℂ) / 2)) • (G0 p * JaMat p) := by
    rw [Ca12_eq, Matrix.mul_smul, ← Matrix.mul_assoc, ← G0_eq]
  have hCb12_prod : Cb12 p * Ca0 p = (-(I * (p.θb12 : ℂ) / 2)) • (JbMat p * G0 p) := by
    rw [Cb12_eq, Matrix.smul_mul, Matrix.mul_assoc, ← G0_eq]
  have hCb12_Ca12 : Cb12 p * Ca12 p =
      (-(I * (p.θb12 : ℂ) / 2) * -(I * (p.θa12 : ℂ) / 2)) • (JbMat p * G0 p * JaMat p) := by
    rw [Cb12_eq, Ca12_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Matrix.mul_assoc, G0_eq]
  have hCb12_sz : Cb12 p * sigmaZ * Ca0 p =
      (-(I * (p.θb12 : ℂ) / 2)) • (JbMat p * G0 p * Kmat p) := by
    rw [Cb12_eq, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (JbMat p),
      Matrix.mul_assoc (JbMat p), hK_prod, ← Matrix.mul_assoc]
  have hCb0_sz_Ca12 : Cb0 p * sigmaZ * Ca12 p =
      (-(I * (p.θa12 : ℂ) / 2)) • (G0 p * Kmat p * JaMat p) := by
    rw [Ca12_eq, Matrix.mul_smul, ← Matrix.mul_assoc (Cb0 p * sigmaZ), hK_prod]
  have hCb1_Ca0 : Cb1 p * Ca0 p = ((-(p.θb12 ^ 2 / 8) : ℝ) : ℂ) • G0 p := by
    rw [Cb1_eq, Matrix.smul_mul, G0_eq]
  have hCb0_Ca1 : Cb0 p * Ca1 p = ((-(p.θa12 ^ 2 / 8) : ℝ) : ℂ) • G0 p := by
    rw [Ca1_eq, Matrix.mul_smul, G0_eq]
  have hmain : ∀ s : ℂ, s ^ 2 = 1 → G0 p = s • sigmaY →
      (I / 2) • U1 p θ k =
        -((((p.θa12 * Real.sin p.φa - p.θb12 * Real.sin p.ζb) / 2 * Real.cos p.θa0 -
            (p.θa12 * Real.sin p.φa + p.θb12 * Real.sin p.ζb) / 2 * Real.cos θ) * k +
          (Real.cos p.θa0 * Real.sin θ -
            Real.cos θ * Real.sin p.θa0 * Real.cos p.φa) * k ^ 2 : ℝ) : ℂ) • sigmaY := by
    intro s hs hG
    have hsp0 : Real.sin p.θa0 * Real.sin p.φa = 0 := by linarith
    have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
    have hI4 : I ^ 4 = 1 := by calc I ^ 4 = (I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [I_sq]; ring
    have hI6 : I ^ 6 = -1 := by calc I ^ 6 = (I ^ 2) ^ 3 := by ring
      _ = -1 := by rw [I_sq]; ring
    have hG12_pauli : G12 p θ k = s •
        (((k * (Real.cos θ - Real.cos p.θa0) : ℝ) : ℂ) • sigmaX +
          ((k * (Real.sin θ - Real.sin p.θa0 * Real.cos p.φa) -
            (p.θa12 * Real.sin p.φa + p.θb12 * Real.sin p.ζb) / 2 : ℝ) : ℂ) • sigmaZ) := by
      rw [G12_eq, hK_prod, hCa12_prod, hCb12_prod, hG, TzMat_eq, rotY_neg_mul_sigmaZ_mul_rotY,
        Kmat_eq, hsp0, JaMat_eq, JbMat_eq]
      have hcsum_c : (p.θa12 : ℂ) * (Real.cos p.φa : ℂ) +
          (p.θb12 : ℂ) * (Real.cos p.ζb : ℂ) = 0 := by exact_mod_cast hcos_sum
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.mul_apply, sigmaX_entries, sigmaY_entries, sigmaZ_entries,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
          smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_zero,
          Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
          Complex.ofReal_div, Complex.ofReal_ofNat]
      · ring_nf; rw [hI3, I_sq]; linear_combination -I * s / 2 * hcsum_c
      · ring_nf; rw [I_sq]; ring
      · ring_nf; rw [I_sq]; ring
      · ring_nf; rw [hI3, I_sq]; linear_combination -I * s / 2 * hcsum_c
    have hG12_sq : (G12 p θ k) ^ 2 =
        ((((k * (Real.cos θ - Real.cos p.θa0)) ^ 2 +
          (k * (Real.sin θ - Real.sin p.θa0 * Real.cos p.φa) -
            (p.θa12 * Real.sin p.φa + p.θb12 * Real.sin p.ζb) / 2) ^ 2 : ℝ) : ℂ)) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hG12_pauli, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hs, one_smul]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
          sigmaX_entries, sigmaZ_entries, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul, mul_zero, add_zero, zero_add,
          mul_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
          not_false_eq_true, Complex.ofReal_add, Complex.ofReal_pow] <;> ring
    have hanti : G0 p * G1 p θ k + G1 p θ k * G0 p =
        -((((k * (Real.cos θ - Real.cos p.θa0)) ^ 2 +
          (k * (Real.sin θ - Real.sin p.θa0 * Real.cos p.φa) -
            (p.θa12 * Real.sin p.φa + p.θb12 * Real.sin p.ζb) / 2) ^ 2 : ℝ) : ℂ)) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (2 * I * (((p.θa12 * Real.sin p.φa - p.θb12 * Real.sin p.ζb) / 2 * Real.cos p.θa0 -
            (p.θa12 * Real.sin p.φa + p.θb12 * Real.sin p.ζb) / 2 * Real.cos θ) * k +
          (Real.cos p.θa0 * Real.sin θ -
            Real.cos θ * Real.sin p.θa0 * Real.cos p.φa) * k ^ 2 : ℝ)) • sigmaY := by
      rw [G1_eq, hK_prod, hCa12_prod, hCb12_prod, hCb12_Ca12, hCb12_sz, hCb0_sz_Ca12,
        hCb1_Ca0, hCb0_Ca1, hG, TzMat_eq, rotY_neg_mul_sigmaZ_mul_rotY, Kmat_eq, hsp0,
        JaMat_eq, JbMat_eq]
      have hcsum_c : (p.θa12 : ℂ) * (Real.cos p.φa : ℂ) +
          (p.θb12 : ℂ) * (Real.cos p.ζb : ℂ) = 0 := by exact_mod_cast hcos_sum
      have hcsk : (Real.cos p.θa0 : ℂ) ^ 2 + (Real.sin p.θa0 : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq p.θa0
      have hcsθ : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      have hcsφ : (Real.cos p.φa : ℂ) ^ 2 + (Real.sin p.φa : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq p.φa
      have hcsζ : (Real.cos p.ζb : ℂ) ^ 2 + (Real.sin p.ζb : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq p.ζb
      have hsp_c : (Real.sin p.θa0 : ℂ) * (Real.sin p.φa : ℂ) = 0 := by exact_mod_cast hsp0
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.mul_apply, sigmaX_entries, sigmaY_entries, sigmaZ_entries,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
          smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_zero,
          Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
          not_false_eq_true, Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_sub,
          Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_ofNat]
      · ring_nf
        rw [hs, hI6, hI4, I_sq]
        linear_combination
          (1 / 4 : ℂ) * (p.θa12 : ℂ) ^ 2 * hcsφ +
          (1 / 4 : ℂ) * (p.θb12 : ℂ) ^ 2 * hcsζ -
          (1 / 4 : ℂ) * ((p.θa12 : ℂ) * (Real.cos p.φa : ℂ) +
            (p.θb12 : ℂ) * (Real.cos p.ζb : ℂ)) * hcsum_c +
          (k : ℂ) ^ 2 * (hcsk + hcsθ + (Real.sin p.θa0 : ℂ) ^ 2 * hcsφ -
            (Real.sin p.θa0 : ℂ) * (Real.sin p.φa : ℂ) * hsp_c)
      · ring_nf
        rw [hs, hI4, I_sq]
        ring
      · ring_nf
        rw [hs, hI4, I_sq]
        ring
      · ring_nf
        rw [hs, hI6, hI4, I_sq]
        linear_combination
          (1 / 4 : ℂ) * (p.θa12 : ℂ) ^ 2 * hcsφ +
          (1 / 4 : ℂ) * (p.θb12 : ℂ) ^ 2 * hcsζ -
          (1 / 4 : ℂ) * ((p.θa12 : ℂ) * (Real.cos p.φa : ℂ) +
            (p.θb12 : ℂ) * (Real.cos p.ζb : ℂ)) * hcsum_c +
          (k : ℂ) ^ 2 * (hcsk + hcsθ + (Real.sin p.θa0 : ℂ) ^ 2 * hcsφ -
            (Real.sin p.θa0 : ℂ) * (Real.sin p.φa : ℂ) * hsp_c)
    rw [U1_eq, hanti, hG12_sq, neg_smul, add_assoc, add_comm ((2 * I * _) • sigmaY),
      ← add_assoc, neg_add_cancel, zero_add, smul_smul]
    congr 1
    set C : ℂ := ((((p.θa12 * Real.sin p.φa - p.θb12 * Real.sin p.ζb) / 2 * Real.cos p.θa0 -
        (p.θa12 * Real.sin p.φa + p.θb12 * Real.sin p.ζb) / 2 * Real.cos θ) * k +
      (Real.cos p.θa0 * Real.sin θ -
        Real.cos θ * Real.sin p.θa0 * Real.cos p.φa) * k ^ 2 : ℝ) : ℂ)
    calc I / 2 * (2 * I * C) = I ^ 2 * C := by ring
      _ = -C := by rw [I_sq]; ring
  rcases hG_pm with hG | hG
  · exact hmain 1 (by norm_num) (by simpa using hG)
  · exact hmain (-1) (by norm_num) (by simpa using hG)

/-- Specialization of `hamiltonian_of_hasFreeContinuousLimit` to Theorem `thm:homo_yy_constant_free`
(Annex, Eq. 537-538) under the matched-derivative condition
`θ_α^(1/2) sin φ_α + θ_β^(1/2) sin ζ_β = 0` (which holds automatically whenever Eq. 527 holds and
either `θ_α^(1/2) = (-1)^r θ_β^(1/2)` or `sin φ_α = 0`). Matches Eq. 537-538 up to the global sign
convention `+(i/2) U1` vs `-(i/2) U1`. -/
theorem hamiltonian_of_paperFreeConditions_matched {p : HomogeneousYParams}
    (hp : HasFreeContinuousLimit p)
    (hmatch : p.θa12 * Real.sin p.φa + p.θb12 * Real.sin p.ζb = 0) (θ k : ℝ) :
    (I / 2) • U1 p θ k =
      -((p.θa12 * Real.cos p.θa0 * Real.sin p.φa * k +
        (Real.cos p.θa0 * Real.sin θ -
          Real.cos θ * Real.sin p.θa0 * Real.cos p.φa) * k ^ 2 : ℝ) : ℂ) • sigmaY := by
  rw [hamiltonian_of_hasFreeContinuousLimit hp θ k]
  congr 3
  have hsub : p.θa12 * Real.sin p.φa - p.θb12 * Real.sin p.ζb = 2 * (p.θa12 * Real.sin p.φa) := by
    linarith
  rw [hmatch, hsub]
  ring

/-- Counterexample showing that on the unmatched `φ_α = π/2` branch allowed by Theorem
`thm:homo_yy_constant_free` Eq. 521 (`θ_α^(1/2) ≠ (-1)^r θ_β^(1/2)`), the literal Hamiltonian
formula Eq. 537-538 fails even up to overall sign `±`:
at `φ_α = π/2, θ_α^(0) = 0, θ_α^(1/2) = 1, θ_β^(1/2) = 0, r = 0, θ = 0, k = 1`,
`(i/2) • U1 = 0` (indeed `U(s) = I₂` identically) whereas Eq. 537 gives `±σ_y ≠ 0`. -/
theorem thm_hamiltonian_unmatched_phi_half_false :
    let p : HomogeneousYParams :=
      { δa := 0, θa0 := 0, θa12 := 1, φa := Real.pi / 2, ζa := 0,
        δb := Real.pi / 2, θb0 := Real.pi, θb12 := 0,
        φb := Real.pi, ζb := 3 * Real.pi / 2 }
    PaperFreeConditions p ∧
      (I / 2) • U1 p 0 1 ≠
        ((p.θa12 * Real.cos p.θa0 * Real.sin p.φa * 1 +
          (Real.cos p.θa0 * Real.sin 0 -
            Real.cos 0 * Real.sin p.θa0 * Real.cos p.φa) * 1 ^ 2 : ℝ) : ℂ) • sigmaY ∧
      (I / 2) • U1 p 0 1 ≠
        -((p.θa12 * Real.cos p.θa0 * Real.sin p.φa * 1 +
          (Real.cos p.θa0 * Real.sin 0 -
            Real.cos 0 * Real.sin p.θa0 * Real.cos p.φa) * 1 ^ 2 : ℝ) : ℂ) • sigmaY := by
  intro p
  have hp : PaperFreeConditions p := by
    refine ⟨0, 0, 0, 0, 0, Or.inr ⟨0, by simp [p]⟩, Or.inl ⟨0, by simp [p]⟩,
      by simp [p], by simp [p], by dsimp only [p]; push_cast; ring,
      by dsimp only [p]; push_cast; ring⟩
  have hfree := paperFreeConditions_imp_hasFreeContinuousLimit hp
  have hU := hamiltonian_of_hasFreeContinuousLimit hfree 0 1
  have hU0 : (I / 2) • U1 p 0 1 = 0 := by
    rw [hU]
    dsimp only [p]
    rw [Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
    norm_num
  refine ⟨hp, ?_, ?_⟩
  · rw [hU0]
    intro h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h
    simp only [Matrix.zero_apply, Matrix.smul_apply, sigmaY_entries, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, p, Real.sin_pi_div_two,
      Real.cos_zero, Real.sin_zero] at h10
    norm_num at h10
    exact Complex.I_ne_zero h10.symm
  · rw [hU0]
    intro h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h
    simp only [Matrix.zero_apply, Matrix.smul_apply, sigmaY_entries, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, p, Real.sin_pi_div_two,
      Real.cos_zero, Real.sin_zero] at h10
    norm_num at h10

/-- Corollary (`main.tex:543-548`), Family 1: when `sin φ_α = 0` and `sin ζ_β = 0` (so
`cos φ_α = s` with `s ∈ {+1, -1}`), the `k`-linear term vanishes and the continuous-limit
Hamiltonian is purely quadratic, `-(sin(θ - s θ_α^(0)) k²) σ_y`, surviving even at `θ = 0`
when `sin θ_α^(0) ≠ 0`. -/
theorem corollary_sin_phi_zero {p : HomogeneousYParams}
    (hp : HasFreeContinuousLimit p) (hφ : Real.sin p.φa = 0)
    (hζ : Real.sin p.ζb = 0) (s : ℝ) (hs : Real.cos p.φa = s) (θ k : ℝ) :
    (I / 2) • U1 p θ k =
      -(((Real.sin (θ - s * p.θa0) * k ^ 2 : ℝ) : ℂ)) • sigmaY := by
  have hmatch : p.θa12 * Real.sin p.φa + p.θb12 * Real.sin p.ζb = 0 := by rw [hφ, hζ]; ring
  rw [hamiltonian_of_paperFreeConditions_matched hp hmatch θ k, hφ, hs]
  congr 3
  have hs_pm : s = 1 ∨ s = -1 := by
    have h1 : s ^ 2 = 1 := by
      rw [← hs]; nlinarith [Real.cos_sq_add_sin_sq p.φa]
    rcases mul_eq_zero.mp (show (s - 1) * (s + 1) = 0 by linarith) with h | h
    · left; linarith
    · right; linarith
  rcases hs_pm with rfl | rfl
  · rw [one_mul, Real.sin_sub]; ring
  · rw [neg_one_mul, sub_neg_eq_add, Real.sin_add]; ring

/-- Corollary (`main.tex:548-553`), Family 2: when `sin θ_α^(0) = 0` (so `cos θ_α^(0) = s` with
`s ∈ {+1, -1}`) and `θ_α^(1/2) sin φ_α + θ_β^(1/2) sin ζ_β = 0`, the continuous-limit Hamiltonian
interpolates between Dirac (`θ = 0`) and Schrödinger (`θ_α^(1/2) sin φ_α = 0`):
`-s (θ_α^(1/2) sin φ_α k + sin θ k²) σ_y`. -/
theorem corollary_sin_theta_zero {p : HomogeneousYParams}
    (hp : HasFreeContinuousLimit p) (hθ0 : Real.sin p.θa0 = 0)
    (hmatch : p.θa12 * Real.sin p.φa + p.θb12 * Real.sin p.ζb = 0)
    (s : ℝ) (hs : Real.cos p.θa0 = s) (θ k : ℝ) :
    (I / 2) • U1 p θ k =
      -((s * (p.θa12 * Real.sin p.φa * k + Real.sin θ * k ^ 2) : ℝ) : ℂ) • sigmaY := by
  rw [hamiltonian_of_paperFreeConditions_matched hp hmatch θ k, hθ0, hs]
  congr 3; ring

/-- Non-degenerate off-gimbal-lock witness (`sin θ_α^(0) ≠ 0`) inhabiting `PaperFreeConditions`
and `HasFreeContinuousLimit`. -/
theorem exists_paperFreeConditions_sin_ne_zero :
    ∃ p : HomogeneousYParams, Real.sin p.θa0 ≠ 0 ∧ PaperFreeConditions p ∧
      HasFreeContinuousLimit p := by
  let p : HomogeneousYParams :=
    { δa := 0, θa0 := Real.pi / 2, θa12 := 1, φa := 0, ζa := 0,
      δb := Real.pi / 2, θb0 := 3 * Real.pi / 2, θb12 := 1,
      φb := Real.pi, ζb := Real.pi }
  have hsin : Real.sin p.θa0 ≠ 0 := by
    simp only [p, Real.sin_pi_div_two]; norm_num
  have hp : PaperFreeConditions p := by
    refine ⟨0, 0, 0, 0, 0, Or.inl ⟨0, by simp [p]⟩, Or.inr (by simp [p]),
      by simp [p], by dsimp only [p]; push_cast; ring,
      by dsimp only [p]; push_cast; ring, by dsimp only [p]; push_cast; ring⟩
  exact ⟨p, hsin, hp, paperFreeConditions_imp_hasFreeContinuousLimit hp⟩

/-- Non-degenerate intended-domain witness: `section3Params α₁` satisfies `PaperFreeConditions`
for every `α₁ ∈ ℝ`. -/
theorem section3Params_paperFreeConditions (α₁ : ℝ) :
    PaperFreeConditions (section3Params α₁) := by
  obtain ⟨hδa, hθa0, hθa12, hφa, hζa, hδb, hθb0, hθb12, hφb, hζb⟩ := section3Params_fields α₁
  refine ⟨0, 0, -1, -1, -1, Or.inr ⟨-1, by rw [hθa0]; push_cast; ring⟩,
    Or.inr (by rw [hθa12, hθb12]; norm_num), ?_, ?_, ?_, ?_⟩
  · rw [hδb, hδa]; push_cast; ring
  · rw [hθb0, hθa0]; push_cast; ring
  · rw [hζb, hφa]; push_cast; ring
  · rw [hφb, hζa]; push_cast; ring

/-- `section3Params α₁` recovers the exact massless Section 3 Hamiltonian `hamiltonianYY 0 α₁ θ k`
(Eq. 264) via `hamiltonian_of_paperFreeConditions_matched`. -/
theorem section3Params_hamiltonian_eq (α₁ θ k : ℝ) :
    (I / 2) • U1 (section3Params α₁) θ k = hamiltonianYY 0 α₁ θ k := by
  obtain ⟨_, hθa0, hθa12, hφa, _, _, _, hθb12, _, hζb⟩ := section3Params_fields α₁
  have hp := paperFreeConditions_imp_hasFreeContinuousLimit (section3Params_paperFreeConditions α₁)
  have hmatch : (section3Params α₁).θa12 * Real.sin (section3Params α₁).φa +
      (section3Params α₁).θb12 * Real.sin (section3Params α₁).ζb = 0 := by
    rw [hθa12, hφa, hθb12, hζb, neg_div, Real.sin_neg]; ring
  rw [hamiltonian_of_paperFreeConditions_matched hp hmatch θ k, hamiltonianYY_eq,
    hθa0, hθa12, hφa, Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi,
    Real.sin_pi_div_two]
  simp only [zero_div, neg_zero, Complex.ofReal_zero, zero_smul, zero_add]
  congr 1
  rw [← Complex.ofReal_neg]
  congr 1
  ring

end Papers.arxiv_2212_13859
