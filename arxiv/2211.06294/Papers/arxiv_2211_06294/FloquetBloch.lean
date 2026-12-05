module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Nassar, Andrew N. Norris, Guoliang
   Huang, "Waves over a periodic progressive modulation: A python tutorial", arXiv:2211.06294,
   https://arxiv.org/abs/2211.06294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2211_06294.ReducedMonodromy

import Mathlib.Analysis.PSeries

/-!
# Floquet–Bloch Wave Decomposition and Fourier Dispersion Locus

This module formalizes the Floquet–Bloch wave decomposition, the Bloch shift boundary condition
(together with the counterexample and repair for line 434), and the Fourier-series dispersion
diagram locus from Section 3.4 (lines 432--466) of Nassar, Norris, and Huang
(`arXiv:2211.06294v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_06294.erratum1Mass`, `Papers.arxiv_2211_06294.erratum1Stiff`,
  `Papers.arxiv_2211_06294.erratum1_counterexample`.
* `Papers.arxiv_2211_06294.phaseShift_transpose_pow_eig_iff_bloch`,
  `Papers.arxiv_2211_06294.bloch_multiplier_eq_exp`.
* `Papers.arxiv_2211_06294.blochEnvelope`,
  `Papers.arxiv_2211_06294.exists_eigenfrequency`,
  `Papers.arxiv_2211_06294.blochEnvelope_eq_zero_shift`,
  `Papers.arxiv_2211_06294.blochEnvelope_periodic_and_wave`.
* `Papers.arxiv_2211_06294.periodicLift`,
  `Papers.arxiv_2211_06294.blochFourierCoeff`,
  `Papers.arxiv_2211_06294.dispersionLocus`,
  `Papers.arxiv_2211_06294.hasSum_blochEnvelope_fourier`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.06294v1`), Section 3.4
(, lines 432--466):

* Bloch boundary condition and multiplier quantization (, lines 432--442):
  `erratum1_counterexample`, `phaseShift_transpose_pow_eig_iff_bloch`,
  `bloch_multiplier_eq_exp`.
* Floquet–Bloch wave envelope and `(T, Z)` periodicity (lines 442--458):
  `exists_eigenfrequency`, `blochEnvelope`, `blochEnvelope_eq_zero_shift`,
  `blochEnvelope_periodic_and_wave`.
* Fourier-series expansion and dispersion diagram locus (lines 459--466):
  `periodicLift`, `blochFourierCoeff`, `dispersionLocus`, `hasSum_blochEnvelope_fourier`.

## Formalization Notes

* **Section 3.4, line 434 (`arXiv:2211.06294v1`)**: `main.tex` writes `𝐒^Z φ(0) = Q φ(0)` and
  states that this means `u_{n+Z}(t) = Q u_n(t)`, `p_{n+Z}(t) = Q p_n(t)` (,
  lines 438--439). Because `(𝐒 *ᵥ u) n = u (n - 1)`, one has `(𝐒^Z *ᵥ u) (n + Z) = u n`, whereas
  `((𝐒ᵀ)^Z *ᵥ u) n = u (n + Z)`. On the constant positive chain `Z = 1, c = 3`, `m ≡ 1, k ≡ 1`,
  `τ = 2π / 3`, `Q = exp(2π i / 3)`, an explicit simultaneous eigenvector satisfies
  `𝐒^Z φ(0) = Q φ(0)` and `𝐒ᵀ 𝐦 φ(0) = μ φ(0)` while refuting both `u_0(0 + Z) = Q u_0(0)` and
  `T`-periodicity of `ũ_0` (`erratum1_counterexample`). Replacing `𝐒^Z` with `(𝐒ᵀ)^Z` restores
  `\eqref{eq:blo}` and all subsequent Floquet–Bloch identities
  (`phaseShift_transpose_pow_eig_iff_bloch`, `blochEnvelope_periodic_and_wave`,
  `hasSum_blochEnvelope_fourier`).
-/

public section

namespace Papers.arxiv_2211_06294

open Complex
open scoped Fin.NatCast Matrix Matrix.Norms.Operator Topology

attribute [local instance] Matrix.linftyOpTopologicalSpace

noncomputable section

private theorem exp_add_int_mul_two_pi_I (z : ℂ) (k : ℤ) :
    Complex.exp (z + (k : ℂ) * (2 * Real.pi * Complex.I)) = Complex.exp z :=
  Complex.exp_periodic.int_mul k z

private theorem exp_int_mul_two_pi_I (k : ℤ) :
    Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
  simpa only [zero_add, Complex.exp_zero] using exp_add_int_mul_two_pi_I 0 k

private theorem matrix_map_ofReal_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

private theorem matrix_map_ofReal_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (r : ℕ) :
    (A ^ r).map Complex.ofReal = (A.map Complex.ofReal) ^ r :=
  Matrix.map_pow A Complex.ofRealHom r

private theorem matrix_map_ofReal_fromBlocks {m n p q : Type*}
    (A : Matrix m p ℝ) (B : Matrix m q ℝ) (C : Matrix n p ℝ) (D : Matrix n q ℝ) :
    (Matrix.fromBlocks A B C D).map Complex.ofReal =
      Matrix.fromBlocks (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal) (D.map Complex.ofReal) :=
  Matrix.fromBlocks_map A B C D Complex.ofReal

/-! ### Erratum 1 Counterexample and Repaired Floquet–Bloch Decomposition -/

section Erratum1AndBloch

/-- Constant `Z = 1, c = 3` (`N = 3`) mass profile `m ≡ 1` witnessing the Bloch shift transpose
discrepancy. -/
def erratum1Mass : ℝ → Fin (1 * 3) → ℝ := fun _ _ ↦ 1

theorem erratum1Mass_def : erratum1Mass = fun _ _ ↦ (1 : ℝ) := by rfl

@[simp, grind =] theorem erratum1Mass_apply (t : ℝ) (n : Fin (1 * 3)) :
    erratum1Mass t n = 1 := by rfl

/-- Constant `Z = 1, c = 3` (`N = 3`) stiffness profile `k ≡ 1` witnessing the Bloch shift
transpose discrepancy. -/
def erratum1Stiff : ℝ → Fin (1 * 3) → ℝ := fun _ _ ↦ 1

theorem erratum1Stiff_def : erratum1Stiff = fun _ _ ↦ (1 : ℝ) := by rfl

@[simp, grind =] theorem erratum1Stiff_apply (t : ℝ) (n : Fin (1 * 3)) :
    erratum1Stiff t n = 1 := by rfl

/-- Explicit Bloch plane-wave state `(u, p)` on `Z = 1, c = 3` (`m ≡ 1, k ≡ 1`) with
`u t n = Q^(-n) * exp (-i √3 t)`. -/
private def erratum1WaveU (Q : ℂ) (t : ℝ) (n : Fin (1 * 3)) : ℂ :=
  Q⁻¹ ^ (n : ℕ) * Complex.exp (-Complex.I * Real.sqrt 3 * t)

private def erratum1WaveP (Q : ℂ) (t : ℝ) (n : Fin (1 * 3)) : ℂ :=
  (-Complex.I * Real.sqrt 3) * (Q⁻¹ ^ (n : ℕ) * Complex.exp (-Complex.I * Real.sqrt 3 * t))

private theorem erratum1_isComplexChainSol {Q : ℂ} (hQ3 : Q ^ 3 = 1) (hQ_sum : 1 + Q + Q⁻¹ = 0) :
    IsComplexChainSol erratum1Mass erratum1Stiff (erratum1WaveU Q) (erratum1WaveP Q) := by
  rw [isComplexChainSol_iff]
  intro t n
  have hQ0 : Q ≠ 0 := by intro h; rw [h, zero_pow (by norm_num)] at hQ3; norm_num at hQ3
  have hexp_d : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * Real.sqrt 3 * (s : ℂ)))
      ((-Complex.I * Real.sqrt 3) * Complex.exp (-Complex.I * Real.sqrt 3 * (t : ℂ))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (-Complex.I * Real.sqrt 3) * (s : ℂ))
        (-Complex.I * Real.sqrt 3) t := by
      simpa only [Complex.ofReal_one, mul_one, id_eq] using
        (hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I * Real.sqrt 3)
    simpa only [mul_comm] using h1.cexp
  constructor
  · simpa [erratum1WaveU, erratum1WaveP, erratum1Mass_apply, div_one, mul_left_comm] using
      hexp_d.const_mul (Q⁻¹ ^ (n : ℕ))
  · have hd2 : HasDerivAt (fun s ↦ erratum1WaveP Q s n)
        ((-Complex.I * Real.sqrt 3) * (Q⁻¹ ^ (n : ℕ) *
          ((-Complex.I * Real.sqrt 3) * Complex.exp (-Complex.I * Real.sqrt 3 * (t : ℂ))))) t :=
      (hexp_d.const_mul (Q⁻¹ ^ (n : ℕ))).const_mul (-Complex.I * Real.sqrt 3)
    have hcoeff : (-Complex.I * Real.sqrt 3) * (-Complex.I * Real.sqrt 3) = (-3 : ℂ) := by
      calc (-Complex.I * Real.sqrt 3) * (-Complex.I * Real.sqrt 3)
          = Complex.I ^ 2 * ((Real.sqrt 3 : ℂ) ^ 2) := by ring
        _ = (-1 : ℂ) * 3 := by
            rw [Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
        _ = -3 := by norm_num
    have hQ2_inv : Q⁻¹ ^ 2 = Q := by
      calc Q⁻¹ ^ 2 = Q⁻¹ ^ 2 * Q ^ 3 := by rw [hQ3, mul_one]
        _ = Q := by field_simp [hQ0]
    have hstiff : (erratum1Stiff t n : ℂ) * (erratum1WaveU Q t (n + 1) - erratum1WaveU Q t n) -
          (erratum1Stiff t (n - 1) : ℂ) * (erratum1WaveU Q t n - erratum1WaveU Q t (n - 1)) =
        (-3 : ℂ) * (Q⁻¹ ^ (n : ℕ) * Complex.exp (-Complex.I * Real.sqrt 3 * (t : ℂ))) := by
      simp only [erratum1Stiff_apply, Complex.ofReal_one, one_mul, erratum1WaveU]
      fin_cases n <;> dsimp only
      · have h01 : (((⟨0, by decide⟩ : Fin (1 * 3)) + 1 : Fin (1 * 3)) : ℕ) = 1 := by decide
        have h02 : (((⟨0, by decide⟩ : Fin (1 * 3)) - 1 : Fin (1 * 3)) : ℕ) = 2 := by decide
        rw [h01, h02, pow_zero, pow_one, hQ2_inv]
        linear_combination hQ_sum * Complex.exp (-Complex.I * Real.sqrt 3 * (t : ℂ))
      · have h12 : (((⟨1, by decide⟩ : Fin (1 * 3)) + 1 : Fin (1 * 3)) : ℕ) = 2 := by decide
        have h10 : (((⟨1, by decide⟩ : Fin (1 * 3)) - 1 : Fin (1 * 3)) : ℕ) = 0 := by decide
        rw [h12, h10, pow_zero, pow_one, hQ2_inv]
        linear_combination hQ_sum * Complex.exp (-Complex.I * Real.sqrt 3 * (t : ℂ))
      · have h20 : (((⟨2, by decide⟩ : Fin (1 * 3)) + 1 : Fin (1 * 3)) : ℕ) = 0 := by decide
        have h21 : (((⟨2, by decide⟩ : Fin (1 * 3)) - 1 : Fin (1 * 3)) : ℕ) = 1 := by decide
        rw [h20, h21, pow_zero, pow_one, hQ2_inv]
        linear_combination hQ_sum * Complex.exp (-Complex.I * Real.sqrt 3 * (t : ℂ))
    rw [hstiff]
    refine hd2.congr_deriv ?_
    calc (-Complex.I * Real.sqrt 3) * (Q⁻¹ ^ (n : ℕ) *
            ((-Complex.I * Real.sqrt 3) * Complex.exp (-Complex.I * Real.sqrt 3 * (t : ℂ))))
        = ((-Complex.I * Real.sqrt 3) * (-Complex.I * Real.sqrt 3)) *
            (Q⁻¹ ^ (n : ℕ) * Complex.exp (-Complex.I * Real.sqrt 3 * (t : ℂ))) := by ring
      _ = (-3 : ℂ) * (Q⁻¹ ^ (n : ℕ) * Complex.exp (-Complex.I * Real.sqrt 3 * (t : ℂ))) := by
            rw [hcoeff]

/-- **Bloch shift transpose counterexample**: on the constant positive chain `Z = 1, c = 3` with
`m ≡ 1`, `k ≡ 1`, `τ = 2π / 3`, and `Q = exp(2π i / 3)`, there exists a nonzero vector `φ₀` and
eigenvalue `μ ≠ 0` satisfying `𝐒^Z *ᵥ φ₀ = Q • φ₀` and `𝐒ᵀ 𝐦 *ᵥ φ₀ = μ • φ₀`, yet:
(1) `u 0 (0 + unitCellOffset 1 3) ≠ Q * u 0 0`, and
(2) for any `ω` with `exp (-i ω τ) = μ * exp (-i (2π / 3))`, the envelope
`u t 0 * exp (i ω t)` is not `Z * τ`-periodic in `t`. -/
theorem erratum1_counterexample :
    let τ : ℝ := 2 * Real.pi / 3
    let Q : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    ∃ (φ₀ : Fin (1 * 3) ⊕ Fin (1 * 3) → ℂ) (μ : ℂ),
      φ₀ ≠ 0 ∧ μ ≠ 0 ∧
      ((phaseShift (1 * 3) ^ 1).map Complex.ofReal) *ᵥ φ₀ = Q • φ₀ ∧
      ((shiftedReducedMonodromy erratum1Mass erratum1Stiff τ).map Complex.ofReal) *ᵥ φ₀ =
        μ • φ₀ ∧
      let u := fun t i ↦ ((chainFund erratum1Mass erratum1Stiff t).map Complex.ofReal *ᵥ φ₀)
        (Sum.inl i)
      u 0 (0 + unitCellOffset 1 3) ≠ Q * u 0 0 ∧
      ∀ ω : ℂ,
        Complex.exp (-Complex.I * ω * τ) = μ * Complex.exp (-Complex.I * (2 * Real.pi / 3)) →
          u (0 + (1 : ℕ) * τ) 0 * Complex.exp (Complex.I * ω * (0 + (1 : ℕ) * τ)) ≠
            u 0 0 * Complex.exp (Complex.I * ω * 0) := by
  intro τ Q
  have hQ0 : Q ≠ 0 := Complex.exp_ne_zero _
  have hQ3 : Q ^ 3 = 1 := by
    change Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1
    rw [← Complex.exp_nat_mul]
    have harg : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) =
        ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, exp_int_mul_two_pi_I]
  have hQ_ne_inv : Q ≠ Q⁻¹ := by
    intro h
    have him : Q.im = Q⁻¹.im := congrArg Complex.im h
    have hQ_im : Q.im = Real.sqrt 3 / 2 := by
      dsimp only [Q]
      rw [show (2 * (Real.pi : ℂ) * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_im,
        show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
    have hQinv_im : Q⁻¹.im = -(Real.sqrt 3 / 2) := by
      have hconj : Q⁻¹ = starRingEnd ℂ Q := by
        have hnorm : Complex.normSq Q = 1 := by
          dsimp only [Q]
          rw [show (2 * (Real.pi : ℂ) * Complex.I / 3 : ℂ) =
            ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
        rw [Complex.inv_def, hnorm]; simp
      rw [hconj, Complex.conj_im, hQ_im]
    rw [hQ_im, hQinv_im] at him
    have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hQ_sum : 1 + Q + Q⁻¹ = 0 := by
    have h1 : (Q - 1) * (Q ^ 2 + Q + 1) = 0 := by linear_combination hQ3
    have hQ_ne_one : Q ≠ 1 := by
      intro h1'
      rw [h1', inv_one] at hQ_ne_inv
      exact hQ_ne_inv rfl
    have h2 : Q ^ 2 + Q + 1 = 0 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hQ_ne_one)
    have hQ2 : Q ^ 2 = Q⁻¹ := by
      calc Q ^ 2 = Q ^ 3 * Q⁻¹ := by field_simp [hQ0]
        _ = Q⁻¹ := by rw [hQ3, one_mul]
    rw [hQ2] at h2; linear_combination h2
  have hQ2_inv : Q⁻¹ ^ 2 = Q := by
    calc Q⁻¹ ^ 2 = Q⁻¹ ^ 2 * Q ^ 3 := by rw [hQ3, mul_one]
      _ = Q := by field_simp [hQ0]
  have hQ3_inv : Q⁻¹ ^ 3 = 1 := by rw [inv_pow, hQ3, inv_one]
  have hm0 : (((⟨0, by decide⟩ : Fin (1 * 3)) - 1 : Fin (1 * 3)) : ℕ) = 2 := by decide
  have hm1 : (((⟨1, by decide⟩ : Fin (1 * 3)) - 1 : Fin (1 * 3)) : ℕ) = 0 := by decide
  have hm2 : (((⟨2, by decide⟩ : Fin (1 * 3)) - 1 : Fin (1 * 3)) : ℕ) = 1 := by decide
  have hp0 : (((⟨0, by decide⟩ : Fin (1 * 3)) + 1 : Fin (1 * 3)) : ℕ) = 1 := by decide
  have hp1 : (((⟨1, by decide⟩ : Fin (1 * 3)) + 1 : Fin (1 * 3)) : ℕ) = 2 := by decide
  have hp2 : (((⟨2, by decide⟩ : Fin (1 * 3)) + 1 : Fin (1 * 3)) : ℕ) = 0 := by decide
  let φ₀ := complexChainStateVec (erratum1WaveU Q) (erratum1WaveP Q) 0
  let μ : ℂ := Q⁻¹ * Complex.exp (-Complex.I * Real.sqrt 3 * τ)
  refine ⟨φ₀, μ, ?_, mul_ne_zero (inv_ne_zero hQ0) (Complex.exp_ne_zero _), ?_, ?_, ?_⟩
  · intro h0
    have h0' := congrFun h0 (Sum.inl 0)
    simp [φ₀, erratum1WaveU] at h0'
  · have hblk : ((phaseShift (1 * 3) ^ 1).map Complex.ofReal) =
        Matrix.fromBlocks ((shiftMatrix (1 * 3)).map Complex.ofReal) 0 0
          ((shiftMatrix (1 * 3)).map Complex.ofReal) := by
      rw [pow_one, phaseShift_def, matrix_map_ofReal_fromBlocks]; simp
    ext x
    rcases x with n | n <;> rw [hblk]
    · simp only [φ₀, complexChainStateVec_apply, Matrix.fromBlocks_mulVec, Function.comp_apply,
        Sum.elim_inl, Matrix.zero_mulVec, add_zero, shiftMatrix_map_ofReal_mulVec_apply,
        Pi.smul_apply, smul_eq_mul, erratum1WaveU, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one]
      fin_cases n <;> dsimp only
      · rw [hm0, hQ2_inv, pow_zero, mul_one]
      · rw [hm1, pow_zero, pow_one, mul_inv_cancel₀ hQ0]
      · rw [hm2, pow_one, hQ2_inv]
        calc Q⁻¹ = Q⁻¹ * Q ^ 3 := by rw [hQ3, mul_one]
          _ = Q * Q := by field_simp [hQ0]
    · simp only [φ₀, complexChainStateVec_apply, Matrix.fromBlocks_mulVec, Function.comp_apply,
        Sum.elim_inr, Matrix.zero_mulVec, zero_add, shiftMatrix_map_ofReal_mulVec_apply,
        Pi.smul_apply, smul_eq_mul, erratum1WaveP, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one]
      fin_cases n <;> dsimp only
      · rw [hm0, hQ2_inv, pow_zero, mul_one]; ring
      · rw [hm1, pow_zero, pow_one, mul_one]
        calc -Complex.I * ↑(Real.sqrt 3) = (Q * Q⁻¹) * (-Complex.I * ↑(Real.sqrt 3)) := by
              rw [mul_inv_cancel₀ hQ0, one_mul]
          _ = Q * (-Complex.I * ↑(Real.sqrt 3) * Q⁻¹) := by ring
      · rw [hm2, pow_one, hQ2_inv]
        have hQsq : Q⁻¹ = Q * Q := by
          calc Q⁻¹ = Q⁻¹ * Q ^ 3 := by rw [hQ3, mul_one]
            _ = Q * Q := by field_simp [hQ0]
        rw [hQsq]; ring
  · have hsol := erratum1_isComplexChainSol hQ3 hQ_sum
    have hprop := complexChainStateVec_eq_chainFund_mulVec
      (by rw [erratum1Mass_def]; exact continuous_const)
      (by rw [erratum1Stiff_def]; exact continuous_const)
      (fun _ _ ↦ by rw [erratum1Mass_apply]; exact one_ne_zero) hsol τ
    have hblkT : ((phaseShift (1 * 3))ᵀ).map Complex.ofReal =
        Matrix.fromBlocks (((shiftMatrix (1 * 3))ᵀ).map Complex.ofReal) 0 0
          (((shiftMatrix (1 * 3))ᵀ).map Complex.ofReal) := by
      rw [phaseShift_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        matrix_map_ofReal_fromBlocks]
      simp
    rw [shiftedReducedMonodromy_def, reducedMonodromy_def, matrix_map_ofReal_mul,
      ← Matrix.mulVec_mulVec, ← hprop, hblkT]
    ext x
    rcases x with n | n
    · simp only [Matrix.fromBlocks_mulVec, complexChainStateVec_apply, Function.comp_apply,
        Sum.elim_inl, Matrix.zero_mulVec, add_zero, shiftMatrix_transpose_map_ofReal_mulVec_apply,
        Pi.smul_apply, smul_eq_mul, φ₀, erratum1WaveU, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, μ]
      fin_cases n <;> dsimp only
      · rw [hp0, pow_one, pow_zero, mul_one]
      · rw [hp1, pow_two, pow_one]; ring
      · rw [hp2, pow_zero]
        calc 1 * Complex.exp (-Complex.I * ↑(Real.sqrt 3) * (τ : ℂ))
            = Q⁻¹ ^ 3 * Complex.exp (-Complex.I * ↑(Real.sqrt 3) * (τ : ℂ)) := by rw [hQ3_inv]
          _ = Q⁻¹ * Complex.exp (-Complex.I * ↑(Real.sqrt 3) * (τ : ℂ)) * Q⁻¹ ^ 2 := by ring
    · simp only [Matrix.fromBlocks_mulVec, complexChainStateVec_apply, Function.comp_apply,
        Sum.elim_inr, Matrix.zero_mulVec, zero_add, shiftMatrix_transpose_map_ofReal_mulVec_apply,
        Pi.smul_apply, smul_eq_mul, φ₀, erratum1WaveP, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, μ]
      fin_cases n <;> dsimp only
      · rw [hp0, pow_one, pow_zero]; ring
      · rw [hp1, pow_two, pow_one]; ring
      · rw [hp2, pow_zero]
        calc -Complex.I * ↑(Real.sqrt 3) *
              (1 * Complex.exp (-Complex.I * ↑(Real.sqrt 3) * (τ : ℂ)))
            = -Complex.I * ↑(Real.sqrt 3) *
              (Q⁻¹ ^ 3 * Complex.exp (-Complex.I * ↑(Real.sqrt 3) * (τ : ℂ))) := by rw [hQ3_inv]
          _ = Q⁻¹ * Complex.exp (-Complex.I * ↑(Real.sqrt 3) * (τ : ℂ)) *
              (-Complex.I * ↑(Real.sqrt 3) * Q⁻¹ ^ 2) := by ring
  · have hsol := erratum1_isComplexChainSol hQ3 hQ_sum
    have hu : ∀ t i,
        ((chainFund erratum1Mass erratum1Stiff t).map Complex.ofReal *ᵥ φ₀) (Sum.inl i) =
          erratum1WaveU Q t i := fun t i ↦ by
      have hprop := complexChainStateVec_eq_chainFund_mulVec
        (by rw [erratum1Mass_def]; exact continuous_const)
        (by rw [erratum1Stiff_def]; exact continuous_const)
        (fun _ _ ↦ by rw [erratum1Mass_apply]; exact one_ne_zero) hsol t
      have h := congrFun hprop.symm (Sum.inl i)
      dsimp only [φ₀]
      rw [h, complexChainStateVec_apply, Sum.elim_inl]
    dsimp only
    simp_rw [hu]
    refine ⟨?_, fun ω hω ↦ ?_⟩
    · have h01 : ((0 + unitCellOffset 1 3 : Fin (1 * 3)) : ℕ) = 1 := by
        rw [zero_add, val_unitCellOffset]
      simp only [erratum1WaveU, h01, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
        pow_one, Fin.val_zero, pow_zero, ne_eq]
      exact hQ_ne_inv.symm
    · simp only [erratum1WaveU, Fin.val_zero, pow_zero, one_mul, Nat.cast_one, zero_add,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      have hexp_neg : Complex.exp (Complex.I * ω * (τ : ℂ)) =
          (Complex.exp (-Complex.I * ω * (τ : ℂ)))⁻¹ := by
        rw [← Complex.exp_neg]; congr 1; ring
      have hQ_eq : Complex.exp (-Complex.I * (2 * (Real.pi : ℂ) / 3)) = Q⁻¹ := by
        dsimp only [Q]; rw [← Complex.exp_neg]; congr 1; ring
      have hmul : Complex.exp (-Complex.I * Real.sqrt 3 * (τ : ℂ)) *
            Complex.exp (Complex.I * ω * (τ : ℂ)) = Q ^ 2 := by
        rw [hexp_neg, hω, hQ_eq]
        dsimp only [μ]
        rw [mul_inv, mul_inv, inv_inv]
        calc Complex.exp (-Complex.I * Real.sqrt 3 * (τ : ℂ)) *
              (Q * (Complex.exp (-Complex.I * Real.sqrt 3 * (τ : ℂ)))⁻¹ * Q)
            = (Complex.exp (-Complex.I * Real.sqrt 3 * (τ : ℂ)) *
                (Complex.exp (-Complex.I * Real.sqrt 3 * (τ : ℂ)))⁻¹) * (Q * Q) := by ring
          _ = Q ^ 2 := by rw [mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul, pow_two]
      rw [hmul]
      intro h1
      have hQ2_eq : Q = Q⁻¹ := by
        calc Q = Q ^ 2 * Q⁻¹ := by field_simp [hQ0]
          _ = Q⁻¹ := by rw [h1, one_mul]
      exact hQ_ne_inv hQ2_eq

/-- **Repaired Bloch boundary equivalence**:
`(((phaseShift (Z * c))ᵀ ^ Z)_ℂ) *ᵥ φ₀ = Q • φ₀` holds if and only if the trajectory satisfies
`u t (n + unitCellOffset Z c) = Q * u t n` and `p t (n + unitCellOffset Z c) = Q * p t n`
for all `t : ℝ` and `n : Fin (Z * c)`. -/
theorem phaseShift_transpose_pow_eig_iff_bloch (Z c : ℕ) [NeZero Z] [NeZero c]
    {m k : ℝ → Fin (Z * c) → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) (hmc : IsCellPeriodic Z c m) (hkc : IsCellPeriodic Z c k)
    (φ₀ : Fin (Z * c) ⊕ Fin (Z * c) → ℂ) (Q : ℂ) :
    (((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) *ᵥ φ₀ = Q • φ₀ ↔
      ∀ t n,
        let u := fun s i ↦ ((chainFund m k s).map Complex.ofReal *ᵥ φ₀) (Sum.inl i)
        let p := fun s i ↦ ((chainFund m k s).map Complex.ofReal *ᵥ φ₀) (Sum.inr i)
        u t (n + unitCellOffset Z c) = Q * u t n ∧
          p t (n + unitCellOffset Z c) = Q * p t n := by
  have hblk : (((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) =
      Matrix.fromBlocks (((shiftMatrix (Z * c))ᵀ ^ Z).map Complex.ofReal) 0 0
        (((shiftMatrix (Z * c))ᵀ ^ Z).map Complex.ofReal) := by
    rw [phaseShift_transpose_pow_eq_fromBlocks, matrix_map_ofReal_fromBlocks]; simp
  have hid : ((1 : Matrix (Fin (Z * c) ⊕ Fin (Z * c)) (Fin (Z * c) ⊕ Fin (Z * c)) ℝ).map
      Complex.ofReal) = 1 :=
    Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one
  constructor
  · intro heig t n u p
    have hcomm : (chainFund m k t * ((phaseShift (Z * c))ᵀ ^ Z)).map Complex.ofReal *ᵥ φ₀ =
        (((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) *ᵥ
          ((chainFund m k t).map Complex.ofReal *ᵥ φ₀) := by
      rw [← phaseShift_transpose_pow_comm_chainFund Z c hm hk hm0 hmc hkc t,
        matrix_map_ofReal_mul, Matrix.mulVec_mulVec]
    have h2 : (((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) *ᵥ
          ((chainFund m k t).map Complex.ofReal *ᵥ φ₀) =
        Q • ((chainFund m k t).map Complex.ofReal *ᵥ φ₀) := by
      rw [← hcomm, matrix_map_ofReal_mul, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
    have hl := congrFun h2 (Sum.inl n)
    have hr := congrFun h2 (Sum.inr n)
    rw [hblk] at hl hr
    simp only [Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero,
      zero_add, shiftMatrix_transpose_pow_map_ofReal_mulVec_apply, Pi.smul_apply,
      smul_eq_mul] at hl hr
    rw [natCast_eq_unitCellOffset] at hl hr
    exact ⟨hl, hr⟩
  · intro hbloch
    ext x
    have h0 := hbloch 0
    rcases x with n | n <;> rw [hblk]
    · have hl := (h0 n).1
      dsimp only at hl
      rw [chainFund_zero, hid, Matrix.one_mulVec] at hl
      simp only [Matrix.fromBlocks_mulVec, Function.comp_apply, Sum.elim_inl, Matrix.zero_mulVec,
        add_zero, shiftMatrix_transpose_pow_map_ofReal_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [natCast_eq_unitCellOffset]
      exact hl
    · have hr := (h0 n).2
      dsimp only at hr
      rw [chainFund_zero, hid, Matrix.one_mulVec] at hr
      simp only [Matrix.fromBlocks_mulVec, Function.comp_apply, Sum.elim_inr, Matrix.zero_mulVec,
        zero_add, shiftMatrix_transpose_pow_map_ofReal_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [natCast_eq_unitCellOffset]
      exact hr

/-- Any eigenvalue `Q` of `((phaseShift (Z * c))ᵀ ^ Z)_ℂ` satisfies `Q ^ c = 1` and hence has
the form `Q = exp (i * (2π ℓ / (Z * c)) * Z)` for some `ℓ : Fin c`. -/
theorem bloch_multiplier_eq_exp (Z c : ℕ) [NeZero Z] [NeZero c]
    {φ₀ : Fin (Z * c) ⊕ Fin (Z * c) → ℂ} (hφ₀ : φ₀ ≠ 0) {Q : ℂ}
    (heig : (((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) *ᵥ φ₀ = Q • φ₀) :
    Q ^ c = 1 ∧
      ∃ ℓ : Fin c,
        Q = Complex.exp (Complex.I * (2 * Real.pi * (ℓ : ℕ) / (Z * c : ℕ)) * (Z : ℕ)) := by
  have hstep : ∀ k : ℕ,
      ((((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) ^ k) *ᵥ φ₀ = Q ^ k • φ₀ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ihk =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihk, Matrix.mulVec_smul, heig, smul_smul,
          ← pow_succ]
  have hpow := hstep c
  have h1 : ((((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) ^ c) = 1 := by
    rw [← matrix_map_ofReal_pow, ← pow_mul, phaseShift_transpose_pow_self]
    exact Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one
  rw [h1, Matrix.one_mulVec] at hpow
  have hQc : Q ^ c = 1 := by
    obtain ⟨idx, hidx⟩ : ∃ idx, φ₀ idx ≠ 0 := Function.ne_iff.1 hφ₀
    have hv := congrFun hpow idx
    simp only [Pi.smul_apply, smul_eq_mul] at hv
    exact mul_right_cancel₀ hidx (by linear_combination -hv)
  refine ⟨hQc, ?_⟩
  have hc_pos : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc_pos.ne'
  have hZ_ne : (Z : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne Z)
  have hQnorm : ‖Q‖ = 1 := by
    have hn : ‖Q‖ ^ c = 1 := by simpa only [norm_pow, norm_one] using congrArg norm hQc
    have hnn : 0 ≤ ‖Q‖ := norm_nonneg Q
    exact (pow_eq_one_iff_of_nonneg hnn hc_pos.ne').1 hn
  have hQexp : Complex.exp (Complex.I * (Complex.arg Q : ℝ)) = Q := by
    simpa [hQnorm, mul_comm] using Complex.norm_mul_exp_arg_mul_I Q
  have h1_exp : Complex.exp (Complex.I * ((c : ℕ) * Complex.arg Q : ℝ)) = 1 := by
    have harg : Complex.I * (((c : ℕ) : ℂ) * Complex.arg Q) =
        (c : ℕ) * (Complex.I * (Complex.arg Q : ℂ)) := by ring
    rw [show ((c : ℕ) * Complex.arg Q : ℝ) = ((c : ℕ) : ℂ) * Complex.arg Q by push_cast; rfl,
      harg, Complex.exp_nat_mul, hQexp, hQc]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1_exp
  have hm_re : (c : ℝ) * Complex.arg Q = m * (2 * Real.pi) := by
    have him := congrArg Complex.im hm
    simpa using him
  let ℓ : Fin c := ⟨(m % (c : ℤ)).toNat, by
    have h0 : 0 ≤ m % (c : ℤ) := Int.emod_nonneg m (by exact_mod_cast hc_pos.ne')
    have hlt : m % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast hc_pos)
    omega⟩
  refine ⟨ℓ, ?_⟩
  let k : ℤ := m / (c : ℤ)
  have hm_eq : m = (c : ℤ) * k + (ℓ : ℕ) := by
    have h0 : 0 ≤ m % (c : ℤ) := Int.emod_nonneg m (by exact_mod_cast hc_pos.ne')
    have h2 : ((ℓ : ℕ) : ℤ) = m % (c : ℤ) := Int.toNat_of_nonneg h0
    have hdiv := Int.mul_ediv_add_emod m (c : ℤ)
    dsimp only [k]
    linarith
  have hargQ : (Complex.arg Q : ℂ) =
      (2 * Real.pi * (ℓ : ℕ) / (Z * c : ℕ) : ℂ) * (Z : ℕ) + (k : ℂ) * (2 * Real.pi) := by
    have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc_ne
    have hZ_c : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hZ_ne
    have hm_c : (c : ℂ) * (Complex.arg Q : ℂ) =
        ((c : ℂ) * (k : ℂ) + ((ℓ : ℕ) : ℂ)) * (2 * Real.pi) := by
      exact_mod_cast (by rw [hm_re, hm_eq]; push_cast; ring :
        (c : ℝ) * Complex.arg Q = ((c : ℝ) * (k : ℝ) + ((ℓ : ℕ) : ℝ)) * (2 * Real.pi))
    calc (Complex.arg Q : ℂ) = ((c : ℂ) * (k : ℂ) + ((ℓ : ℕ) : ℂ)) * (2 * Real.pi) / (c : ℂ) := by
          rw [← hm_c]; field_simp [hc_c]
      _ = (2 * Real.pi * (ℓ : ℕ) / (Z * c : ℕ) : ℂ) * (Z : ℕ) + (k : ℂ) * (2 * Real.pi) := by
          push_cast; field_simp [hc_c, hZ_c]; ring
  rw [← hQexp, hargQ, mul_add, Complex.exp_add]
  have hk2pi : Complex.exp (Complex.I * ((k : ℂ) * (2 * Real.pi))) = 1 := by
    rw [show Complex.I * ((k : ℂ) * (2 * Real.pi)) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
    exact exp_int_mul_two_pi_I k
  rw [hk2pi, mul_one]
  congr 1; ring

/-- Floquet–Bloch wave envelope `ũ_n(t) = u_n(t) * exp(-i q n) * exp(i ω t)`. -/
def blochEnvelope (q ω : ℂ) {N : ℕ} (u : ℝ → Fin N → ℂ) (t : ℝ) (n : Fin N) : ℂ :=
  u t n * Complex.exp (-Complex.I * q * (n : ℕ)) * Complex.exp (Complex.I * ω * t)

theorem blochEnvelope_def (q ω : ℂ) {N : ℕ} (u : ℝ → Fin N → ℂ) :
    blochEnvelope q ω u =
      fun t n ↦ u t n * Complex.exp (-Complex.I * q * (n : ℕ)) * Complex.exp (Complex.I * ω * t) :=
  by rfl

@[simp, grind =] theorem blochEnvelope_apply (q ω : ℂ) {N : ℕ} (u : ℝ → Fin N → ℂ) (t : ℝ)
    (n : Fin N) :
    blochEnvelope q ω u t n =
      u t n * Complex.exp (-Complex.I * q * (n : ℕ)) * Complex.exp (Complex.I * ω * t) := by rfl

/-- Given `μ ≠ 0`, `q : ℂ`, and `τ ≠ 0`, there exists an eigenfrequency `ω : ℂ` satisfying
`exp (-i ω τ) = μ * exp (-i q)`. -/
theorem exists_eigenfrequency {μ : ℂ} (hμ : μ ≠ 0) (q : ℂ) {τ : ℝ} (hτ : τ ≠ 0) :
    ∃ ω : ℂ, Complex.exp (-Complex.I * ω * τ) = μ * Complex.exp (-Complex.I * q) := by
  have hne : μ * Complex.exp (-Complex.I * q) ≠ 0 := mul_ne_zero hμ (Complex.exp_ne_zero _)
  let z : ℂ := Complex.log (μ * Complex.exp (-Complex.I * q))
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ
  refine ⟨z / (-Complex.I * τ), ?_⟩
  have harg : -Complex.I * (z / (-Complex.I * (τ : ℂ))) * (τ : ℂ) = z := by
    field_simp [Complex.I_ne_zero, hτc]
  rw [harg, Complex.exp_log hne]

/-- **Bloch envelope shift-invariance**:
`blochEnvelope q ω u t n = blochEnvelope q ω u (t - n τ) 0`. -/
theorem blochEnvelope_eq_zero_shift {N : ℕ} [NeZero N] {m k : ℝ → Fin N → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) {τ : ℝ} (hmc : IsProgCovariant m τ)
    (hkc : IsProgCovariant k τ) {φ₀ : Fin N ⊕ Fin N → ℂ} {μ q ω : ℂ}
    (heig : (shiftedReducedMonodromy m k τ).map Complex.ofReal *ᵥ φ₀ = μ • φ₀)
    (hω : Complex.exp (-Complex.I * ω * τ) = μ * Complex.exp (-Complex.I * q))
    (t : ℝ) (n : Fin N) :
    let u := fun s i ↦ ((chainFund m k s).map Complex.ofReal *ᵥ φ₀) (Sum.inl i)
    blochEnvelope q ω u t n = blochEnvelope q ω u (t - (n : ℕ) * τ) 0 := by
  intro u
  have hprof : u t n = μ ^ (n : ℕ) * u (t - (n : ℕ) * τ) 0 :=
    (reduced_mode_progressive_profile hm hk hm0 hmc hkc heig t n).1
  simp only [blochEnvelope_apply, Fin.val_zero, Nat.cast_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [hprof]
  have hexp_ω : Complex.exp (Complex.I * ω * (t : ℂ)) =
      Complex.exp (Complex.I * ω * ((t - (n : ℕ) * τ : ℝ) : ℂ)) *
        (Complex.exp (-Complex.I * ω * (τ : ℂ)))⁻¹ ^ (n : ℕ) := by
    rw [inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hμ_pow : μ ^ (n : ℕ) * Complex.exp (-Complex.I * q * (n : ℕ)) =
      (Complex.exp (-Complex.I * ω * (τ : ℂ))) ^ (n : ℕ) := by
    have hq : Complex.exp (-Complex.I * q * (n : ℕ)) = Complex.exp (-Complex.I * q) ^ (n : ℕ) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hq, ← mul_pow, ← hω]
  calc (μ ^ (n : ℕ) * u (t - (n : ℕ) * τ) 0) * Complex.exp (-Complex.I * q * (n : ℕ)) *
        Complex.exp (Complex.I * ω * (t : ℂ))
      = u (t - (n : ℕ) * τ) 0 * (μ ^ (n : ℕ) * Complex.exp (-Complex.I * q * (n : ℕ))) *
          Complex.exp (Complex.I * ω * (t : ℂ)) := by ring
    _ = u (t - (n : ℕ) * τ) 0 * (Complex.exp (-Complex.I * ω * (τ : ℂ))) ^ (n : ℕ) *
          (Complex.exp (Complex.I * ω * ((t - (n : ℕ) * τ : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * ω * (τ : ℂ)))⁻¹ ^ (n : ℕ)) := by rw [hμ_pow, hexp_ω]
    _ = u (t - (n : ℕ) * τ) 0 * Complex.exp (Complex.I * ω * ((t - (n : ℕ) * τ : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * ω * (τ : ℂ)) *
            (Complex.exp (-Complex.I * ω * (τ : ℂ)))⁻¹) ^ (n : ℕ) := by
          rw [mul_pow]; ring
    _ = u (t - (n : ℕ) * τ) 0 * Complex.exp (Complex.I * ω * ((t - (n : ℕ) * τ : ℝ) : ℂ)) := by
          rw [mul_inv_cancel₀ (Complex.exp_ne_zero _), one_pow, mul_one]

/-- **Bloch envelope periodicity and wave formula**: under the simultaneous eigenvector assumptions,
the envelope `t ↦ blochEnvelope q ω u t 0` is `(Z * τ)`-periodic in `t`,
`blochEnvelope q ω u t (n + unitCellOffset Z c) = blochEnvelope q ω u t n`, and
`u t n = blochEnvelope q ω u (t - n τ) 0 * exp(i q n) * exp(-i ω t)`. -/
theorem blochEnvelope_periodic_and_wave (Z c : ℕ) [NeZero Z] [NeZero c]
    {m k : ℝ → Fin (Z * c) → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) {τ : ℝ} (hmc : IsProgCovariant m τ) (hkc : IsProgCovariant k τ)
    (hmcell : IsCellPeriodic Z c m) (hkcell : IsCellPeriodic Z c k)
    {φ₀ : Fin (Z * c) ⊕ Fin (Z * c) → ℂ} {μ Q : ℂ} (ℓ : Fin c)
    (heigY : (shiftedReducedMonodromy m k τ).map Complex.ofReal *ᵥ φ₀ = μ • φ₀)
    (heigX : (((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) *ᵥ φ₀ = Q • φ₀)
    {q ω : ℂ} (hq : q = ((2 * Real.pi * (ℓ : ℕ) / (Z * c : ℕ) : ℝ) : ℂ))
    (hQ : Q = Complex.exp (Complex.I * q * (Z : ℕ)))
    (hω : Complex.exp (-Complex.I * ω * τ) = μ * Complex.exp (-Complex.I * q)) :
    let u := fun s i ↦ ((chainFund m k s).map Complex.ofReal *ᵥ φ₀) (Sum.inl i)
    Function.Periodic (fun t ↦ blochEnvelope q ω u t 0) (Z * τ) ∧
    (∀ t n, blochEnvelope q ω u t (n + unitCellOffset Z c) = blochEnvelope q ω u t n) ∧
    (∀ t n, u t n = blochEnvelope q ω u (t - (n : ℕ) * τ) 0 *
      Complex.exp (Complex.I * q * (n : ℕ)) * Complex.exp (-Complex.I * ω * t)) := by
  intro u
  have hcomp := reduced_mode_shift_components hm hk hm0 hmc hkc heigY
  have hbloch := (phaseShift_transpose_pow_eig_iff_bloch Z c hm hk hm0 hmcell hkcell φ₀ Q).1 heigX
  refine ⟨fun t ↦ ?_, fun t n ↦ ?_, fun t n ↦ ?_⟩
  · have hstepZ := progressive_profile_nat_step (u := u) (τ := τ) (μ := μ)
      (fun s i ↦ (hcomp s i).1) Z (t + Z * τ) (unitCellOffset Z c)
    have hsub0 : (unitCellOffset Z c : Fin (Z * c)) - (Nat.cast Z : Fin (Z * c)) = 0 := by
      rw [natCast_eq_unitCellOffset, sub_self]
    have hshift : u (t + Z * τ) (0 + unitCellOffset Z c) = Q * u (t + Z * τ) 0 :=
      (hbloch (t + Z * τ) 0).1
    rw [zero_add] at hshift
    rw [hsub0, add_sub_cancel_right] at hstepZ
    have hQne : Q ≠ 0 := by rw [hQ]; exact Complex.exp_ne_zero _
    have hu_per : u (t + Z * τ) 0 = Q⁻¹ * μ ^ Z * u t 0 := by
      calc u (t + Z * τ) 0 = Q⁻¹ * (Q * u (t + Z * τ) 0) := by field_simp [hQne]
        _ = Q⁻¹ * μ ^ Z * u t 0 := by rw [← hshift, hstepZ, mul_assoc]
    simp only [blochEnvelope_apply, Fin.val_zero, Nat.cast_zero, mul_zero, Complex.exp_zero,
      mul_one, hu_per]
    have hexp_per : Complex.exp (Complex.I * ω * ((t + (Z : ℝ) * τ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ω * (t : ℂ)) *
          (Complex.exp (-Complex.I * ω * (τ : ℂ)))⁻¹ ^ Z := by
      rw [inv_pow, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hμ_eq : Q⁻¹ * μ ^ Z * (Complex.exp (-Complex.I * ω * (τ : ℂ)))⁻¹ ^ Z = 1 := by
      rw [hω, mul_inv, mul_pow, hQ, ← Complex.exp_neg]
      have hexp_qZ : Complex.exp (-(Complex.I * q * (Z : ℕ))) =
          Complex.exp (-Complex.I * q) ^ Z := by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      have hne1 : μ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hω
        exact Complex.exp_ne_zero _ hω
      rw [hexp_qZ]
      calc Complex.exp (-Complex.I * q) ^ Z * μ ^ Z *
            (μ⁻¹ ^ Z * (Complex.exp (-Complex.I * q))⁻¹ ^ Z)
          = (μ * μ⁻¹) ^ Z * (Complex.exp (-Complex.I * q) *
              (Complex.exp (-Complex.I * q))⁻¹) ^ Z := by rw [mul_pow, mul_pow]; ring
        _ = 1 := by
            rw [mul_inv_cancel₀ hne1, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_pow, mul_one]
    rw [hexp_per]
    calc (Q⁻¹ * μ ^ Z * u t 0) *
          (Complex.exp (Complex.I * ω * (t : ℂ)) * (Complex.exp (-Complex.I * ω * (τ : ℂ)))⁻¹ ^ Z)
        = (Q⁻¹ * μ ^ Z * (Complex.exp (-Complex.I * ω * (τ : ℂ)))⁻¹ ^ Z) *
            (u t 0 * Complex.exp (Complex.I * ω * (t : ℂ))) := by ring
      _ = u t 0 * Complex.exp (Complex.I * ω * (t : ℂ)) := by rw [hμ_eq, one_mul]
  · simp only [blochEnvelope_apply]
    have hbu : u t (n + unitCellOffset Z c) = Q * u t n := (hbloch t n).1
    rw [hbu]
    let q0 : ℕ := ((n : ℕ) + Z) / (Z * c)
    have hmod : (((n + unitCellOffset Z c : Fin (Z * c)) : ℕ) : ℂ) =
        (n : ℕ) + Z - (q0 : ℂ) * (Z * c : ℕ) := by
      have hval : ((n + unitCellOffset Z c : Fin (Z * c)) : ℕ) = ((n : ℕ) + Z) % (Z * c) := by
        rw [Fin.val_add, val_unitCellOffset, Nat.add_mod_mod]
      have hle : (Z * c) * q0 ≤ (n : ℕ) + Z := Nat.mul_div_le ((n : ℕ) + Z) (Z * c)
      have hsub : ((n : ℕ) + Z) % (Z * c) = (n : ℕ) + Z - (Z * c) * q0 :=
        Nat.mod_def ((n : ℕ) + Z) (Z * c)
      rw [hval, hsub, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul]; ring
    have hexp_shift :
        Q * Complex.exp (-Complex.I * q * (((n + unitCellOffset Z c : Fin (Z * c)) : ℕ) : ℂ)) =
          Complex.exp (-Complex.I * q * (n : ℕ)) := by
      rw [hQ, hmod, ← Complex.exp_add]
      have hZ_ne : (Z : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne Z)
      have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne c)
      have harg : Complex.I * q * (Z : ℕ) +
            -Complex.I * q * ((n : ℕ) + (Z : ℂ) - (q0 : ℂ) * (Z * c : ℕ)) =
          -Complex.I * q * (n : ℕ) + ((q0 * (ℓ : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hq]
        push_cast
        field_simp [hZ_ne, hc_ne]
        ring
      rw [harg, exp_add_int_mul_two_pi_I]
    calc (Q * u t n) *
          Complex.exp (-Complex.I * q * ((n + unitCellOffset Z c : Fin (Z * c)) : ℕ)) *
          Complex.exp (Complex.I * ω * (t : ℂ))
        = u t n *
            (Q * Complex.exp (-Complex.I * q *
              ((n + unitCellOffset Z c : Fin (Z * c)) : ℕ))) *
            Complex.exp (Complex.I * ω * (t : ℂ)) := by ring
      _ = u t n * Complex.exp (-Complex.I * q * (n : ℕ)) *
            Complex.exp (Complex.I * ω * (t : ℂ)) := by rw [hexp_shift]
  · have henv := blochEnvelope_eq_zero_shift hm hk hm0 hmc hkc heigY hω t n
    change blochEnvelope q ω u t n = blochEnvelope q ω u (t - (n : ℕ) * τ) 0 at henv
    rw [← henv, blochEnvelope_apply]
    have h1 :
        Complex.exp (-Complex.I * q * (n : ℕ)) * Complex.exp (Complex.I * q * (n : ℕ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have h2 :
        Complex.exp (Complex.I * ω * (t : ℂ)) * Complex.exp (-Complex.I * ω * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc u t n = u t n *
          (Complex.exp (-Complex.I * q * (n : ℕ)) * Complex.exp (Complex.I * q * (n : ℕ))) *
          (Complex.exp (Complex.I * ω * (t : ℂ)) * Complex.exp (-Complex.I * ω * (t : ℂ))) := by
          rw [h1, h2, mul_one, mul_one]
      _ = (u t n * Complex.exp (-Complex.I * q * (n : ℕ)) * Complex.exp (Complex.I * ω * (t : ℂ))) *
            Complex.exp (Complex.I * q * (n : ℕ)) *
            Complex.exp (-Complex.I * ω * (t : ℂ)) := by ring

end Erratum1AndBloch

/-! ### Fourier-Series Expansion and Dispersion Locus -/

section FourierDispersion

/-- Periodic lift of a `T`-periodic continuous function `g : ℝ → ℂ` to `C(AddCircle T, ℂ)`. -/
def periodicLift {T : ℝ} (g : ℝ → ℂ) (hper : Function.Periodic g T) (hg : Continuous g) :
    C(AddCircle T, ℂ) where
  toFun := hper.lift
  continuous_toFun := continuous_coinduced_dom.2 hg

theorem periodicLift_coe {T : ℝ} (g : ℝ → ℂ) (hper : Function.Periodic g T) (hg : Continuous g)
    (t : ℝ) :
    periodicLift g hper hg (t : AddCircle T) = g t :=
  Function.Periodic.lift_coe hper t

/-- Fourier mode coefficients `U₀^j = fourierCoeff (periodicLift g) (-j)` matching
`exp (i j ν (n τ - t)) = exp (-i 2π j (t - n τ) / T)`. -/
def blochFourierCoeff {T : ℝ} [Fact (0 < T)] (g : ℝ → ℂ) (hper : Function.Periodic g T)
    (hg : Continuous g) (j : ℤ) : ℂ :=
  fourierCoeff (T := T) (periodicLift g hper hg) (-j)

theorem blochFourierCoeff_def {T : ℝ} [Fact (0 < T)] (g : ℝ → ℂ) (hper : Function.Periodic g T)
    (hg : Continuous g) (j : ℤ) :
    blochFourierCoeff g hper hg j = fourierCoeff (T := T) (periodicLift g hper hg) (-j) := by rfl

@[simp, grind =] theorem blochFourierCoeff_apply {T : ℝ} [Fact (0 < T)] (g : ℝ → ℂ)
    (hper : Function.Periodic g T) (hg : Continuous g) (j : ℤ) :
    blochFourierCoeff g hper hg j = fourierCoeff (T := T) (periodicLift g hper hg) (-j) := by rfl

/-- Dispersion diagram locus: pairs `(q + j ν τ, ω + j ν)` whose Fourier amplitude `U₀^j` is
nonzero. -/
def dispersionLocus (q ω : ℂ) (ν τ : ℝ) (U₀ : ℤ → ℂ) : Set (ℂ × ℂ) :=
  {p | ∃ j : ℤ, U₀ j ≠ 0 ∧ p = (q + (j : ℂ) * ν * τ, ω + (j : ℂ) * ν)}

theorem dispersionLocus_def (q ω : ℂ) (ν τ : ℝ) (U₀ : ℤ → ℂ) :
    dispersionLocus q ω ν τ U₀ =
      {p | ∃ j : ℤ, U₀ j ≠ 0 ∧ p = (q + (j : ℂ) * ν * τ, ω + (j : ℂ) * ν)} := by rfl

@[simp, grind =] theorem mem_dispersionLocus_iff (q ω : ℂ) (ν τ : ℝ) (U₀ : ℤ → ℂ)
    (p : ℂ × ℂ) :
    p ∈ dispersionLocus q ω ν τ U₀ ↔
      ∃ j : ℤ, U₀ j ≠ 0 ∧ p = (q + (j : ℂ) * ν * τ, ω + (j : ℂ) * ν) := by rfl

private theorem summable_fourierCoeff_of_periodic_c1 {T : ℝ} [hT : Fact (0 < T)]
    {g g' : ℝ → ℂ} (hper : Function.Periodic g T) (hg : Continuous g)
    (hdiff : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') :
    Summable (fourierCoeff (T := T) (periodicLift g hper hg)) := by
  have hT_pos : 0 < T := hT.out
  have h0T : (0 : ℝ) < 0 + T := by linarith
  let G := periodicLift g hper hg
  have hG_coeff (n : ℤ) : fourierCoeff G n = fourierCoeffOn h0T g n := by
    rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral G n 0]
    have hint :
        (∫ x in (0 : ℝ)..0 + T, @fourier (0 + T - 0) (-n) (x : AddCircle (0 + T - 0)) • g x) =
          ∫ x in (0 : ℝ)..0 + T, @fourier T (-n) (x : AddCircle T) • G (x : AddCircle T) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x _ ↦ ?_)
      have hf : @fourier (0 + T - 0) (-n) (x : AddCircle (0 + T - 0)) =
          @fourier T (-n) (x : AddCircle T) := by
        simp only [fourier_coe_apply, zero_add, sub_zero]
      dsimp only [G]
      simp only [smul_eq_mul, hf, periodicLift_coe]
    rw [← hint]
    congr 2
    ring
  have hderiv_rel : ∀ n : ℤ, n ≠ 0 →
      fourierCoeff G n = (T : ℂ) / (2 * Real.pi * Complex.I * n) * fourierCoeffOn h0T g' n := by
    intro n hn
    rw [hG_coeff n, fourierCoeffOn_of_hasDerivAt h0T hn (fun x _ ↦ hdiff x)
      (hg'.intervalIntegrable 0 (0 + T))]
    have hper0 : g (0 + T) - g 0 = 0 := by rw [hper 0, sub_self]
    rw [hper0, mul_zero, zero_sub]
    push_cast
    ring
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg'.continuousOn (s := Set.Icc 0 (0 + T)))
  have hL2 : MeasureTheory.MemLp g' 2 (MeasureTheory.volume.restrict (Set.Ioc 0 (0 + T))) := by
    refine MeasureTheory.MemLp.of_bound hg'.aestronglyMeasurable M ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun x hx ↦ hM x (Set.Ioc_subset_Icc_self hx)
  have hsum_g' : Summable fun n : ℤ ↦ ‖fourierCoeffOn h0T g' n‖ ^ 2 :=
    (hasSum_sq_fourierCoeffOn h0T hL2).summable
  have hsum_inv : Summable fun n : ℤ ↦ 1 / ((n : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.2 (by norm_num)
  let C : ℝ := T / (2 * Real.pi)
  have hC : 0 ≤ C := by positivity
  have hmaj : Summable fun n : ℤ ↦ C / 2 * (1 / ((n : ℝ) ^ 2) + ‖fourierCoeffOn h0T g' n‖ ^ 2) :=
    (hsum_inv.add hsum_g').mul_left (C / 2)
  refine Summable.of_norm_bounded_eventually hmaj ?_
  rw [Filter.eventually_cofinite]
  refine (Set.finite_singleton (0 : ℤ)).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hn
  simp only [Set.mem_singleton_iff]
  by_contra hne
  have hnorm : ‖fourierCoeff G n‖ = C * (1 / |(n : ℝ)| * ‖fourierCoeffOn h0T g' n‖) := by
    rw [hderiv_rel n hne, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hT_pos]
    have hden : ‖(2 : ℂ) * Real.pi * Complex.I * (n : ℂ)‖ = 2 * Real.pi * |(n : ℝ)| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]
    rw [hden]
    dsimp only [C]
    ring
  have hamgm : 1 / |(n : ℝ)| * ‖fourierCoeffOn h0T g' n‖ ≤
      (1 / ((n : ℝ) ^ 2) + ‖fourierCoeffOn h0T g' n‖ ^ 2) / 2 := by
    have hsq : 0 ≤ (1 / |(n : ℝ)| - ‖fourierCoeffOn h0T g' n‖) ^ 2 := sq_nonneg _
    have hsq_abs : (1 / |(n : ℝ)|) ^ 2 = 1 / ((n : ℝ) ^ 2) := by
      rw [div_pow, one_pow, sq_abs]
    nlinarith [hsq, hsq_abs]
  have hle : ‖fourierCoeff G n‖ ≤
      C / 2 * (1 / ((n : ℝ) ^ 2) + ‖fourierCoeffOn h0T g' n‖ ^ 2) := by
    rw [hnorm]
    calc C * (1 / |(n : ℝ)| * ‖fourierCoeffOn h0T g' n‖)
        ≤ C * ((1 / ((n : ℝ) ^ 2) + ‖fourierCoeffOn h0T g' n‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hamgm hC
      _ = C / 2 * (1 / ((n : ℝ) ^ 2) + ‖fourierCoeffOn h0T g' n‖ ^ 2) := by ring
  linarith

/-- **Fourier-series convergence for the Bloch envelope**: for `T = Z * τ > 0` (`ν = 2π / T`),
the lifted periodic envelope `t ↦ blochEnvelope q ω u t 0` has a pointwise convergent Fourier
series expanding `u t n` into the plane-wave harmonics in `dispersionLocus q ω ν τ U₀`. -/
theorem hasSum_blochEnvelope_fourier (Z c : ℕ) [NeZero Z] [NeZero c]
    {m k : ℝ → Fin (Z * c) → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    (hmc : IsProgCovariant m τ) (hkc : IsProgCovariant k τ)
    (hmcell : IsCellPeriodic Z c m) (hkcell : IsCellPeriodic Z c k)
    {φ₀ : Fin (Z * c) ⊕ Fin (Z * c) → ℂ} {μ Q : ℂ} (ℓ : Fin c)
    (heigY : (shiftedReducedMonodromy m k τ).map Complex.ofReal *ᵥ φ₀ = μ • φ₀)
    (heigX : (((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) *ᵥ φ₀ = Q • φ₀)
    {q ω : ℂ} (hq : q = ((2 * Real.pi * (ℓ : ℕ) / (Z * c : ℕ) : ℝ) : ℂ))
    (hQ : Q = Complex.exp (Complex.I * q * (Z : ℕ)))
    (hω : Complex.exp (-Complex.I * ω * τ) = μ * Complex.exp (-Complex.I * q)) :
    let u := fun s i ↦ ((chainFund m k s).map Complex.ofReal *ᵥ φ₀) (Sum.inl i)
    let T : ℝ := (Z : ℝ) * τ
    let ν : ℝ := 2 * Real.pi / T
    have : Fact (0 < T) := ⟨mul_pos (Nat.cast_pos.2 (NeZero.pos Z)) hτ⟩
    ∃ (hg : Continuous (fun t ↦ blochEnvelope q ω u t 0)),
      let hper := (blochEnvelope_periodic_and_wave Z c hm hk hm0 hmc hkc hmcell hkcell ℓ heigY
        heigX hq hQ hω).1
      let U₀ : ℤ → ℂ := blochFourierCoeff (fun t ↦ blochEnvelope q ω u t 0) hper hg
      (∀ t : ℝ, ∀ n : Fin (Z * c),
        HasSum (fun j : ℤ ↦ U₀ j * Complex.exp (Complex.I * (j : ℂ) * ν * ((n : ℕ) * τ - t)))
          (blochEnvelope q ω u (t - (n : ℕ) * τ) 0)) ∧
      (∀ t : ℝ, ∀ n : Fin (Z * c),
        HasSum (fun j : ℤ ↦ U₀ j *
          (Complex.exp (Complex.I * (q + (j : ℂ) * ν * τ) * (n : ℕ)) *
            Complex.exp (-Complex.I * (ω + (j : ℂ) * ν) * t)))
          (u t n)) := by
  intro u T ν
  have hT_pos : 0 < T := mul_pos (Nat.cast_pos.2 (NeZero.pos Z)) hτ
  have : Fact (0 < T) := ⟨hT_pos⟩
  let p := fun s i ↦ ((chainFund m k s).map Complex.ofReal *ᵥ φ₀) (Sum.inr i)
  have hsol := (isComplexChainSol_iff _ _ _ _).1 (isComplexChainSol_chainFund_mulVec hm hk hm0 φ₀)
  let g : ℝ → ℂ := fun t ↦ blochEnvelope q ω u t 0
  let g' : ℝ → ℂ := fun t ↦
    (p t 0 / (m t 0 : ℂ) + (Complex.I * ω) * u t 0) * Complex.exp (Complex.I * ω * t)
  have hdiff : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hu0 : HasDerivAt (fun s ↦ u s 0) (p t 0 / (m t 0 : ℂ)) t := (hsol t 0).1
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ω * (s : ℂ)))
        ((Complex.I * ω) * Complex.exp (Complex.I * ω * (t : ℂ))) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ω * (s : ℂ)) (Complex.I * ω) t := by
        simpa only [Complex.ofReal_one, mul_one, id_eq] using
          (hasDerivAt_id t).ofReal_comp.const_mul (Complex.I * ω)
      simpa only [mul_comm] using hlin.cexp
    have hmul := hu0.mul hexp
    have hg_eq : g = fun s ↦ u s 0 * Complex.exp (Complex.I * ω * s) := funext fun s ↦ by
      simp [g, blochEnvelope_apply]
    rw [hg_eq]
    refine hmul.congr_deriv ?_
    dsimp only [g']; ring
  have hg : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hdiff t).continuousAt
  have hu_cont : Continuous (fun t ↦ u t 0) :=
    continuous_iff_continuousAt.2 fun t ↦ (hsol t 0).1.continuousAt
  have hp_cont : Continuous (fun t ↦ p t 0) :=
    continuous_iff_continuousAt.2 fun t ↦ (hsol t 0).2.continuousAt
  have hm_cont : Continuous (fun t ↦ (m t 0 : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_apply 0).comp hm)
  have hg' : Continuous g' := by
    refine Continuous.mul ?_ (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
    exact (hp_cont.div hm_cont fun t ↦ Complex.ofReal_ne_zero.2 (hm0 t 0)).add
      (continuous_const.mul hu_cont)
  have hbw := blochEnvelope_periodic_and_wave Z c hm hk hm0 hmc hkc hmcell hkcell ℓ heigY heigX
    hq hQ hω
  let hper := hbw.1
  let hwave := hbw.2.2
  let U₀ : ℤ → ℂ := blochFourierCoeff g hper hg
  have hsum_coeff : Summable (fourierCoeff (T := T) (periodicLift g hper hg)) :=
    summable_fourierCoeff_of_periodic_c1 hper hg hdiff hg'
  refine ⟨hg, ?_, ?_⟩
  · intro t n
    let s : ℝ := t - (n : ℕ) * τ
    have hpt := has_pointwise_sum_fourier_series_of_summable hsum_coeff (s : AddCircle T)
    rw [periodicLift_coe] at hpt
    have hneg := (Equiv.neg ℤ).hasSum_iff.2 hpt
    refine hneg.congr_fun fun j ↦ ?_
    dsimp only [Function.comp_apply, U₀, blochFourierCoeff, smul_eq_mul]
    rw [Equiv.neg_apply, fourier_coe_apply]
    congr 2
    have hT_c : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT_pos.ne'
    dsimp only [ν, s]
    push_cast
    field_simp [hT_c]
    ring
  · intro t n
    let s : ℝ := t - (n : ℕ) * τ
    have hpt := has_pointwise_sum_fourier_series_of_summable hsum_coeff (s : AddCircle T)
    rw [periodicLift_coe] at hpt
    have hneg := (Equiv.neg ℤ).hasSum_iff.2 hpt
    have hbase : HasSum (fun j : ℤ ↦ U₀ j *
        Complex.exp (Complex.I * (j : ℂ) * ν * ((n : ℕ) * τ - t))) (g s) := by
      refine hneg.congr_fun fun j ↦ ?_
      dsimp only [Function.comp_apply, U₀, blochFourierCoeff, smul_eq_mul]
      rw [Equiv.neg_apply, fourier_coe_apply]
      congr 2
      have hT_c : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT_pos.ne'
      dsimp only [ν, s]
      push_cast
      field_simp [hT_c]
      ring
    have hmul := hbase.mul_right
      (Complex.exp (Complex.I * q * (n : ℕ)) * Complex.exp (-Complex.I * ω * t))
    rw [← mul_assoc] at hmul
    have hw := (hwave t n).symm
    change g s * Complex.exp (Complex.I * q * (n : ℕ)) * Complex.exp (-Complex.I * ω * t) = u t n
      at hw
    rw [hw] at hmul
    refine hmul.congr_fun fun j ↦ ?_
    have hexp_eq :
        Complex.exp (Complex.I * (j : ℂ) * ν * ((n : ℕ) * τ - t)) *
            (Complex.exp (Complex.I * q * (n : ℕ)) * Complex.exp (-Complex.I * ω * t)) =
          Complex.exp (Complex.I * (q + (j : ℂ) * ν * τ) * (n : ℕ)) *
            Complex.exp (-Complex.I * (ω + (j : ℂ) * ν) * t) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    dsimp only [U₀]
    rw [← hexp_eq, ← mul_assoc]

end FourierDispersion

end

end Papers.arxiv_2211_06294
