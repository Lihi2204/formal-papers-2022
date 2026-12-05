module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Optimal exact
   quantum algorithm for the promised element distinctness problem", arXiv:2211.05443,
   https://arxiv.org/abs/2211.05443, DOI: https://doi.org/10.1016/j.tcs.2024.114551. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05443.InnerWalkSVD
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inner Quantum Walk Analysis and Phase Rotation About `|ψ₀⟩` (Lemma 1)

This module formalizes Section 3.2 (Eqs. (19)–(28), Lemma 1 `lem:inner_effect`) of Guanzhong Li
and Lvzhou Li, *Optimal exact quantum algorithm for the promised element distinctness problem*
(`arXiv:2211.05443`), building on the closed-form discriminant SVD in `InnerWalkSVD.lean`.

## Main definitions

* `Papers.arxiv_2211_05443.blochRot`: Bloch-sphere rotation
  `R_n(φ) = cos φ I - i sin φ (n · σ)` using `TauCeti.pauli` (Eq. (22)).
* `Papers.arxiv_2211_05443.jordanQ`: `5 × 5` unitary Jordan basis decomposing `u5` into the
  three common invariant subspaces `span{|ψ₀⟩}`, `span{A|w₁⟩, B|v₁⟩}`, `span{A|w₂⟩, B|v₂⟩}`.
* `Papers.arxiv_2211_05443.phaseRotPsiZero5`: reduced phase rotation
  `R_{ψ₀}(β) = I - (1 - e^{i β}) |ψ₀⟩⟨ψ₀|` on `ℂ⁵` (Eq. (19)).

## Main results

* `Papers.arxiv_2211_05443.blochRot_pow`: `R_n(φ)^k = R_n(k φ)` (Eq. (26)).
* `Papers.arxiv_2211_05443.u5_pow_eq_phaseRot`: **Lemma 1 (`lem:inner_effect`)** on `ℂ⁵`,
  proving that under Eqs. (6)–(7), `u^(c t₂) = e^{i c t₂ (θ₁+θ₂)/2} R_{ψ₀}(c t₂ (θ₁+θ₂)/2)`.
* `Papers.arxiv_2211_05443.inner_walk_effect`: **Lemma 1 (`lem:inner_effect`)** lifted to the
  5-dimensional invariant subspace `ℋ₀ ⊆ ℂ^V` of the quasi-Johnson graph `G`.
-/

public section

namespace Papers.arxiv_2211_05443

open Finset Matrix
open scoped Matrix

/-! ### Bloch Rotations and `SU(2)` Power Identity (Eqs. (22)–(26)) -/

/-- Bloch-sphere rotation `R_n(φ) = cos φ I - i sin φ (n · σ)` (Eq. (22), `eq:rotate_def`) built
on `TauCeti.pauli`. -/
@[expose] noncomputable def blochRot (n : Fin 3 → ℝ) (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos φ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * Real.sin φ) • TauCeti.pauli n

/-- Composition of two Bloch rotations about the same unit axis `n`. -/
theorem blochRot_mul_blochRot {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ₁ φ₂ : ℝ) :
    blochRot n φ₁ * blochRot n φ₂ = blochRot n (φ₁ + φ₂) := by
  have hsq : TauCeti.pauli n * TauCeti.pauli n = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [TauCeti.pauli_mul_self, hn, Complex.ofReal_one, one_smul]
  dsimp only [blochRot]
  rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, one_mul, one_mul, mul_one, hsq]
  have hcos : ((Real.cos (φ₁ + φ₂) : ℝ) : ℂ) =
      (Real.cos φ₁ : ℂ) * (Real.cos φ₂ : ℂ) +
        (Complex.I * (Real.sin φ₁ : ℂ)) * (Complex.I * (Real.sin φ₂ : ℂ)) := by
    rw [Real.cos_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
    linear_combination -((Real.sin φ₁ : ℂ) * (Real.sin φ₂ : ℂ)) * Complex.I_sq
  have hsin : Complex.I * ((Real.sin (φ₁ + φ₂) : ℝ) : ℂ) =
      (Real.cos φ₁ : ℂ) * (Complex.I * (Real.sin φ₂ : ℂ)) +
        (Complex.I * (Real.sin φ₁ : ℂ)) * (Real.cos φ₂ : ℂ) := by
    rw [Real.sin_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  rw [hcos, hsin, add_smul, add_smul]
  abel

/-- **Eq. (26) (`eq:rotate_composition`)**: Iterated Bloch rotation `R_n(φ)^k = R_n(k φ)`. -/
theorem blochRot_pow {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ : ℝ) (k : ℕ) :
    blochRot n φ ^ k = blochRot n ((k : ℝ) * φ) := by
  induction k with
  | zero =>
    simp [blochRot]
  | succ k ih =>
    rw [pow_succ, ih, blochRot_mul_blochRot hn]
    congr 1
    push_cast
    ring

/-- Any `2 × 2` matrix `R` with `det R = 1` and `tr R = 2 cos φ` satisfies Cayley–Hamilton
`R² = (2 cos φ) R - I`. -/
theorem su2_sq_eq {R : Matrix (Fin 2) (Fin 2) ℂ} {φ : ℝ}
    (hdet : R.det = 1) (htr : R.trace = 2 * (Real.cos φ : ℂ)) :
    R ^ 2 = (2 * (Real.cos φ : ℂ)) • R - 1 := by
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
      Fin.reduceEq]
  · linear_combination -hdet + R 0 0 * htr
  · linear_combination R 0 1 * htr
  · linear_combination R 1 0 * htr
  · linear_combination -hdet + R 1 1 * htr

/-- Singularity-free Chebyshev power identity for `R ∈ SL(2, ℂ)` with `tr R = 2 cos φ`:
`(sin φ) R^n = sin(n φ) R - sin((n - 1) φ) I`. -/
theorem su2_sin_mul_pow {R : Matrix (Fin 2) (Fin 2) ℂ} {φ : ℝ}
    (hdet : R.det = 1) (htr : R.trace = 2 * (Real.cos φ : ℂ)) (n : ℕ) :
    ((Real.sin φ : ℝ) : ℂ) • R ^ n =
      ((Real.sin ((n : ℝ) * φ) : ℝ) : ℂ) • R -
        ((Real.sin (((n : ℝ) - 1) * φ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction n with
  | zero =>
    simp [Real.sin_neg]
  | succ n ih =>
    have htrig : ∀ k : ℕ,
        Real.sin (((k + 1 : ℕ) : ℝ) * φ) =
          2 * Real.cos φ * Real.sin ((k : ℝ) * φ) - Real.sin (((k : ℝ) - 1) * φ) := by
      intro k
      have h1 : Real.sin (((k + 1 : ℕ) : ℝ) * φ) = Real.sin ((k : ℝ) * φ + φ) := by
        congr 1; push_cast; ring
      have h2 : Real.sin (((k : ℝ) - 1) * φ) = Real.sin ((k : ℝ) * φ - φ) := by
        congr 1; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    calc ((Real.sin φ : ℝ) : ℂ) • R ^ (n + 1)
        = (((Real.sin φ : ℝ) : ℂ) • R ^ n) * R := by rw [pow_succ, smul_mul_assoc]
      _ = (((Real.sin ((n : ℝ) * φ) : ℝ) : ℂ) • R -
            ((Real.sin (((n : ℝ) - 1) * φ) : ℝ) : ℂ) • 1) * R := by rw [ih]
      _ = ((Real.sin ((n : ℝ) * φ) : ℝ) : ℂ) • R ^ 2 -
            ((Real.sin (((n : ℝ) - 1) * φ) : ℝ) : ℂ) • R := by
          rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, sq]
      _ = ((Real.sin ((n : ℝ) * φ) : ℝ) : ℂ) • ((2 * (Real.cos φ : ℂ)) • R - 1) -
            ((Real.sin (((n : ℝ) - 1) * φ) : ℝ) : ℂ) • R := by
          rw [su2_sq_eq hdet htr]
      _ = ((Real.sin (((n + 1 : ℕ) : ℝ) * φ) : ℝ) : ℂ) • R -
            ((Real.sin ((((n + 1 : ℕ) : ℝ) - 1) * φ) : ℝ) : ℂ) • 1 := by
          rw [smul_sub, smul_smul, htrig n]
          have hsub : ((((n + 1 : ℕ) : ℝ) - 1) * φ) = (n : ℝ) * φ := by push_cast; ring
          rw [hsub]
          ext i j
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
            Complex.ofReal_mul, Complex.ofReal_ofNat]
          ring

/-- If `det R = 1`, `tr R = 2 cos φ`, `sin φ ≠ 0`, and `n φ ∈ 2πℤ`, then `R ^ n = 1`. -/
theorem su2_pow_eq_one {R : Matrix (Fin 2) (Fin 2) ℂ} {φ : ℝ} {n : ℕ}
    (hdet : R.det = 1) (htr : R.trace = 2 * (Real.cos φ : ℂ))
    (hsin_ne : Real.sin φ ≠ 0) (hsin_n : Real.sin ((n : ℝ) * φ) = 0)
    (hcos_n : Real.cos ((n : ℝ) * φ) = 1) :
    R ^ n = 1 := by
  have h := su2_sin_mul_pow hdet htr n
  have hnm1 : Real.sin (((n : ℝ) - 1) * φ) = -Real.sin φ := by
    have heq : ((n : ℝ) - 1) * φ = (n : ℝ) * φ - φ := by ring
    rw [heq, Real.sin_sub, hsin_n, hcos_n]
    ring
  rw [hsin_n, hnm1, Complex.ofReal_zero, zero_smul, zero_sub, Complex.ofReal_neg, neg_smul,
    neg_neg] at h
  have hne : ((Real.sin φ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
  exact smul_right_injective _ hne h

/-- Elementary 2D block of `u = U_B(θ₂) U_A(θ₁)` in the orthonormal basis `{A|w_i⟩, A|w_i⟩^⊥}`
with `c = cos(γ_i/2)`, `s = sin(γ_i/2)` (Eqs. (21)–(24)). -/
noncomputable def walkBlock2 (θ₁ θ₂ c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 - (1 - Complex.exp (Complex.I * θ₂)) •
      !![((c ^ 2 : ℝ) : ℂ), ((c * s : ℝ) : ℂ); ((c * s : ℝ) : ℂ), ((s ^ 2 : ℝ) : ℂ)]) *
    !![Complex.exp (Complex.I * θ₁), 0; 0, 1]

/-- **Eq. (24) (`eq:phi_i`)**: After removing the global phase `e^{i(θ₁+θ₂)/2}`, `walkBlock2` has
determinant `1` and trace `2 (cos((θ₁+θ₂)/2) + 2 sin(θ₁/2) sin(θ₂/2) s²)`. -/
theorem walkBlock2_det_trace (θ₁ θ₂ c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    let R := Complex.exp (-(Complex.I * ((θ₁ + θ₂) / 2 : ℝ))) • walkBlock2 θ₁ θ₂ c s
    R.det = 1 ∧
    R.trace = 2 * ((Real.cos ((θ₁ + θ₂) / 2) +
      2 * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) * s ^ 2 : ℝ) : ℂ) := by
  intro R
  have hexp_add : ∀ x y : ℝ,
      Complex.exp (Complex.I * (x + y : ℝ)) =
        Complex.exp (Complex.I * x) * Complex.exp (Complex.I * y) := fun x y ↦ by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have hexp_mul_neg : ∀ x : ℝ,
      Complex.exp (-(Complex.I * x)) * Complex.exp (Complex.I * x) = 1 := fun x ↦ by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hc2 : ((c ^ 2 : ℝ) : ℂ) = 1 - ((s ^ 2 : ℝ) : ℂ) := by
    have : c ^ 2 = 1 - s ^ 2 := by linarith
    rw [this, Complex.ofReal_sub, Complex.ofReal_one]
  constructor
  · -- Determinant = 1
    dsimp only [R, walkBlock2]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul]
    have hdetA : (!![Complex.exp (Complex.I * θ₁), 0; 0, (1 : ℂ)]).det =
        Complex.exp (Complex.I * θ₁) := by
      simp [Matrix.det_fin_two]
    have hdetB : (1 - (1 - Complex.exp (Complex.I * θ₂)) •
        !![((c ^ 2 : ℝ) : ℂ), ((c * s : ℝ) : ℂ); ((c * s : ℝ) : ℂ), ((s ^ 2 : ℝ) : ℂ)]).det =
        Complex.exp (Complex.I * θ₂) := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      have hcsC : ((c ^ 2 : ℝ) : ℂ) + ((s ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hcs
      have hcs2 : ((c * s : ℝ) : ℂ) * ((c * s : ℝ) : ℂ) =
          ((c ^ 2 : ℝ) : ℂ) * ((s ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      linear_combination -(1 - Complex.exp (Complex.I * θ₂)) ^ 2 * hcs2 -
        (1 - Complex.exp (Complex.I * θ₂)) * hcsC
    rw [hdetA, hdetB]
    have hsq : Complex.exp (-(Complex.I * ((θ₁ + θ₂) / 2 : ℝ))) ^ 2 =
        Complex.exp (-(Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ))) := by
      rw [sq, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hsq, ← Complex.exp_add, ← Complex.exp_add]
    have hz : -(Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ)) + (Complex.I * θ₂ + Complex.I * θ₁) = 0 := by
      push_cast; ring
    rw [hz, Complex.exp_zero]
  · -- Trace = 2 (cos((θ₁+θ₂)/2) + 2 sin(θ₁/2) sin(θ₂/2) s²)
    dsimp only [R, walkBlock2]
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add, mul_one]
    have hcos_sum : (2 : ℂ) * (Real.cos ((θ₁ + θ₂) / 2) : ℂ) =
        Complex.exp (Complex.I * ((θ₁ + θ₂) / 2 : ℝ)) +
          Complex.exp (-(Complex.I * ((θ₁ + θ₂) / 2 : ℝ))) := by
      rw [Complex.ofReal_cos, Complex.cos]
      have h1 : (((θ₁ + θ₂) / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((θ₁ + θ₂) / 2 : ℝ) :=
        mul_comm _ _
      rw [h1, ← neg_mul]
      ring
    have hcos_diff : (2 : ℂ) * (Real.cos ((θ₁ - θ₂) / 2) : ℂ) =
        Complex.exp (Complex.I * ((θ₁ - θ₂) / 2 : ℝ)) +
          Complex.exp (-(Complex.I * ((θ₁ - θ₂) / 2 : ℝ))) := by
      rw [Complex.ofReal_cos, Complex.cos]
      have h1 : (((θ₁ - θ₂) / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((θ₁ - θ₂) / 2 : ℝ) :=
        mul_comm _ _
      rw [h1, ← neg_mul]
      ring
    have htrig : Real.cos ((θ₁ + θ₂) / 2) + 2 * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) * s ^ 2 =
        c ^ 2 * Real.cos ((θ₁ + θ₂) / 2) + s ^ 2 * Real.cos ((θ₁ - θ₂) / 2) := by
      have hdiff : Real.cos ((θ₁ - θ₂) / 2) - Real.cos ((θ₁ + θ₂) / 2) =
          2 * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) := by
        have h1 : (θ₁ - θ₂) / 2 = θ₁ / 2 - θ₂ / 2 := by ring
        have h2 : (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 := by ring
        rw [h1, h2, Real.cos_sub, Real.cos_add]
        ring
      have hc2R : c ^ 2 = 1 - s ^ 2 := by linarith
      rw [hc2R]
      linear_combination -s ^ 2 * hdiff
    rw [htrig]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
    have he1 : Complex.exp (-(Complex.I * ((θ₁ + θ₂) / 2 : ℝ))) *
        Complex.exp (Complex.I * θ₁) = Complex.exp (Complex.I * ((θ₁ - θ₂) / 2 : ℝ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (-(Complex.I * ((θ₁ + θ₂) / 2 : ℝ))) *
        Complex.exp (Complex.I * θ₂) = Complex.exp (-(Complex.I * ((θ₁ - θ₂) / 2 : ℝ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he12 : Complex.exp (-(Complex.I * ((θ₁ + θ₂) / 2 : ℝ))) *
        (Complex.exp (Complex.I * θ₂) * Complex.exp (Complex.I * θ₁)) =
        Complex.exp (Complex.I * ((θ₁ + θ₂) / 2 : ℝ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (-(Complex.I * ((θ₁ + θ₂) / 2 : ℝ))) *
          ((1 - (1 - Complex.exp (Complex.I * θ₂)) * (c : ℂ) ^ 2) * Complex.exp (Complex.I * θ₁) +
            (1 - (1 - Complex.exp (Complex.I * θ₂)) * (s : ℂ) ^ 2))
        = (c : ℂ) ^ 2 * (Complex.exp (-(Complex.I * ((θ₁ + θ₂) / 2 : ℝ))) *
              (Complex.exp (Complex.I * θ₂) * Complex.exp (Complex.I * θ₁)) +
              Complex.exp (-(Complex.I * ((θ₁ + θ₂) / 2 : ℝ)))) +
          (s : ℂ) ^ 2 * (Complex.exp (-(Complex.I * ((θ₁ + θ₂) / 2 : ℝ))) *
              Complex.exp (Complex.I * θ₁) +
              Complex.exp (-(Complex.I * ((θ₁ + θ₂) / 2 : ℝ))) *
              Complex.exp (Complex.I * θ₂)) := by
            have hc2' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
            linear_combination
              -(Complex.exp (-(Complex.I * ((θ₁ + θ₂) / 2 : ℝ))) *
                (Complex.exp (Complex.I * θ₁) + 1)) * hc2'
      _ = (c : ℂ) ^ 2 * (2 * (Real.cos ((θ₁ + θ₂) / 2) : ℂ)) +
          (s : ℂ) ^ 2 * (2 * (Real.cos ((θ₁ - θ₂) / 2) : ℂ)) := by
            rw [he1, he2, he12, ← hcos_sum, ← hcos_diff]
      _ = 2 * ((c : ℂ) ^ 2 * (Real.cos ((θ₁ + θ₂) / 2) : ℂ) +
            (s : ℂ) ^ 2 * (Real.cos ((θ₁ - θ₂) / 2) : ℂ)) := by ring

/-- Under the periodicity condition on `φ`, `(walkBlock2 θ₁ θ₂ c s) ^ n` is the scalar matrix
`e^{i n (θ₁ + θ₂)/2} I`. -/
theorem walkBlock2_pow_eq_scalar {θ₁ θ₂ c s φ : ℝ} {n : ℕ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hcos : Real.cos φ =
      Real.cos ((θ₁ + θ₂) / 2) + 2 * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) * s ^ 2)
    (hsin_ne : Real.sin φ ≠ 0) (hsin_n : Real.sin ((n : ℝ) * φ) = 0)
    (hcos_n : Real.cos ((n : ℝ) * φ) = 1) :
    walkBlock2 θ₁ θ₂ c s ^ n =
      Complex.exp (Complex.I * (n : ℝ) * ((θ₁ + θ₂) / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have ⟨hdet, htr⟩ := walkBlock2_det_trace θ₁ θ₂ c s hcs
  rw [← hcos] at htr
  have hpow := su2_pow_eq_one hdet htr hsin_ne hsin_n hcos_n
  rw [smul_pow] at hpow
  have hphase : Complex.exp (Complex.I * (n : ℝ) * ((θ₁ + θ₂) / 2 : ℝ)) *
      Complex.exp (-(Complex.I * ((θ₁ + θ₂) / 2 : ℝ))) ^ n = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have hz : Complex.I * (n : ℝ) * ((θ₁ + θ₂) / 2 : ℝ) +
        (n : ℂ) * -(Complex.I * ((θ₁ + θ₂) / 2 : ℝ)) = 0 := by push_cast; ring
    rw [hz, Complex.exp_zero]
  calc walkBlock2 θ₁ θ₂ c s ^ n
      = (1 : ℂ) • walkBlock2 θ₁ θ₂ c s ^ n := (one_smul _ _).symm
    _ = Complex.exp (Complex.I * (n : ℝ) * ((θ₁ + θ₂) / 2 : ℝ)) •
          (Complex.exp (-(Complex.I * ((θ₁ + θ₂) / 2 : ℝ))) ^ n • walkBlock2 θ₁ θ₂ c s ^ n) := by
        rw [smul_smul, hphase]
    _ = Complex.exp (Complex.I * (n : ℝ) * ((θ₁ + θ₂) / 2 : ℝ)) • 1 := by rw [hpow]

/-! ### 5D Jordan Basis `jordanQ` and Proof of Lemma 1 (`lem:inner_effect`) -/

/-- The `5 × 5` unitary matrix `Q` whose columns form the orthonormal Jordan basis of `ℋ₀`:
`[|ψ₀⟩, A|w₁⟩, A|w₁⟩^⊥, A|w₂⟩, A|w₂⟩^⊥]`. -/
noncomputable def jordanQ (N r : ℕ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j ↦
    match j.val with
    | 0 => (matA N r *ᵥ fun k ↦ (svdW N r 0 k : ℂ)) i
    | 1 => (matA N r *ᵥ fun k ↦ (svdW N r 1 k : ℂ)) i
    | 2 =>
      ((Real.sqrt (innerLambda N r 1))⁻¹ : ℝ) *
        ((matB r *ᵥ fun k ↦ (svdV N r 1 k : ℂ)) i -
          (sigmaVal N r 1 : ℂ) * (matA N r *ᵥ fun k ↦ (svdW N r 1 k : ℂ)) i)
    | 3 => (matA N r *ᵥ fun k ↦ (svdW N r 2 k : ℂ)) i
    | _ =>
      ((Real.sqrt (innerLambda N r 2))⁻¹ : ℝ) *
        ((matB r *ᵥ fun k ↦ (svdV N r 2 k : ℂ)) i -
          (sigmaVal N r 2 : ℂ) * (matA N r *ᵥ fun k ↦ (svdW N r 2 k : ℂ)) i)

/-- Helper: conjugation of a vector-matrix product `dotProduct (star (M *ᵥ x)) (N *ᵥ y)`. -/
private lemma star_mulVec_dotProduct {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (M : Matrix m n ℂ) (K : Matrix m p ℂ) (x : n → ℂ) (y : p → ℂ) :
    star (M *ᵥ x) ⬝ᵥ (K *ᵥ y) = star x ⬝ᵥ ((Mᴴ * K) *ᵥ y) := by
  calc star (M *ᵥ x) ⬝ᵥ (K *ᵥ y)
      = ∑ i : m, ∑ j : n, ∑ k : p, star (x j) * star (M i j) * (K i k * y k) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
          Finset.sum_mul, Finset.mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
    _ = ∑ j : n, ∑ k : p, ∑ i : m, star (x j) * (star (M i j) * K i k * y k) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun k _ ↦ sum_congr rfl fun i _ ↦ by ring
    _ = star x ⬝ᵥ ((Mᴴ * K) *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, Finset.sum_mul, Finset.mul_sum]

/-- `jordanQ` is unitary (`Qᴴ * Q = 1`). -/
theorem jordanQ_conjTranspose_mul {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) :
    (jordanQ N r)ᴴ * jordanQ N r = 1 := by
  let wC : Fin 3 → (Fin 3 → ℂ) := fun a k ↦ (svdW N r a k : ℂ)
  let vC : Fin 3 → (Fin 3 → ℂ) := fun a k ↦ (svdV N r a k : ℂ)
  let Aw : Fin 3 → (Fin 5 → ℂ) := fun a ↦ matA N r *ᵥ wC a
  let Bv : Fin 3 → (Fin 5 → ℂ) := fun a ↦ matB r *ᵥ vC a
  have hAA := matA_conjTranspose_mul hN
  have hBB := matB_conjTranspose_mul hr
  have hw_dot : ∀ a b : Fin 3, star (wC a) ⬝ᵥ wC b = if a = b then 1 else 0 := by
    intro a b
    simp only [dotProduct, Pi.star_apply, wC, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    have := svdW_orthonormal hr hN a b
    rw [dotProduct] at this; rw [this]; split_ifs <;> simp
  have hv_dot : ∀ a b : Fin 3, star (vC a) ⬝ᵥ vC b = if a = b then 1 else 0 := by
    intro a b
    simp only [dotProduct, Pi.star_apply, vC, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    have := svdV_orthonormal hr hN a b
    rw [dotProduct] at this; rw [this]; split_ifs <;> simp
  have hAwAw : ∀ a b : Fin 3, star (Aw a) ⬝ᵥ Aw b = if a = b then 1 else 0 := by
    intro a b
    dsimp only [Aw]; rw [star_mulVec_dotProduct, hAA, Matrix.one_mulVec, hw_dot]
  have hBvBv : ∀ a b : Fin 3, star (Bv a) ⬝ᵥ Bv b = if a = b then 1 else 0 := by
    intro a b
    dsimp only [Bv]; rw [star_mulVec_dotProduct, hBB, Matrix.one_mulVec, hv_dot]
  have hAwBv : ∀ a b : Fin 3, star (Aw a) ⬝ᵥ Bv b =
      (sigmaVal N r b : ℂ) * (if a = b then 1 else 0) := by
    intro a b
    dsimp only [Aw, Bv]
    rw [star_mulVec_dotProduct]
    change star (wC a) ⬝ᵥ (discMat N r *ᵥ vC b) = _
    rw [discMat_mulVec_svdV hr hN b, dotProduct_smul, smul_eq_mul, hw_dot]
  have hBvAw : ∀ a b : Fin 3, star (Bv a) ⬝ᵥ Aw b =
      (sigmaVal N r b : ℂ) * (if a = b then 1 else 0) := by
    intro a b
    dsimp only [Aw, Bv]
    rw [star_mulVec_dotProduct]
    have hD : (matB r)ᴴ * matA N r = (discMat N r)ᴴ := (discMat_conjTranspose N r).symm
    rw [hD, discMat_conjTranspose_mulVec_svdW hr hN b, dotProduct_smul, smul_eq_mul, hv_dot]
  have hlam1_pos := innerLambda_pos hr hN (i := 1) (by omega) (by omega)
  have hlam2_pos := innerLambda_pos hr hN (i := 2) (by omega) (by omega)
  have h1s1 : (1 : ℂ) - (sigmaVal N r 1 : ℂ) ^ 2 = (innerLambda N r 1 : ℂ) := by
    exact_mod_cast one_sub_sigmaVal_sq hr hN 1
  have h1s2 : (1 : ℂ) - (sigmaVal N r 2 : ℂ) ^ 2 = (innerLambda N r 2 : ℂ) := by
    exact_mod_cast one_sub_sigmaVal_sq hr hN 2
  have hcol : ∀ j : Fin 5, (fun i ↦ jordanQ N r i j) =
      match j.val with
      | 0 => Aw 0
      | 1 => Aw 1
      | 2 => (((Real.sqrt (innerLambda N r 1))⁻¹ : ℝ) : ℂ) •
          (Bv 1 - (sigmaVal N r 1 : ℂ) • Aw 1)
      | 3 => Aw 2
      | _ => (((Real.sqrt (innerLambda N r 2))⁻¹ : ℝ) : ℂ) •
          (Bv 2 - (sigmaVal N r 2 : ℂ) • Aw 2) := by
    intro j; fin_cases j <;> rfl
  ext a b
  have hentry : ((jordanQ N r)ᴴ * jordanQ N r) a b =
      star (fun i ↦ jordanQ N r i a) ⬝ᵥ (fun i ↦ jordanQ N r i b) := by
    simp [Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply]
  rw [hentry, hcol a, hcol b]
  have hsq1 : (((Real.sqrt (innerLambda N r 1))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (innerLambda N r 1))⁻¹ : ℝ) : ℂ) * (innerLambda N r 1 : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hlam1_pos.le,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hlam1_pos.ne', Complex.ofReal_one]
  have hsq2 : (((Real.sqrt (innerLambda N r 2))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (innerLambda N r 2))⁻¹ : ℝ) : ℂ) * (innerLambda N r 2 : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hlam2_pos.le,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hlam2_pos.ne', Complex.ofReal_one]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.isValue, Matrix.one_apply, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte,
      Fin.reduceEq, star_smul, star_sub, smul_dotProduct, dotProduct_smul, sub_dotProduct,
      dotProduct_sub, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, hAwAw, hBvBv, hAwBv,
      hBvAw]
  all_goals first
    | ring1
    | linear_combination hsq1 + (((Real.sqrt (innerLambda N r 1))⁻¹ : ℝ) : ℂ) ^ 2 * h1s1
    | linear_combination hsq2 + (((Real.sqrt (innerLambda N r 2))⁻¹ : ℝ) : ℂ) ^ 2 * h1s2

/-- Block-diagonalization of `u5` in the Jordan basis `jordanQ`! -/
theorem jordanQ_conj_u5 {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) (θ₁ θ₂ : ℝ) :
    (jordanQ N r)ᴴ * u5 N r θ₁ θ₂ * jordanQ N r =
      Matrix.of fun i j : Fin 5 ↦
        match i.val, j.val with
        | 0, 0 => Complex.exp (Complex.I * θ₁) * Complex.exp (Complex.I * θ₂)
        | 1, 1 => walkBlock2 θ₁ θ₂ (sigmaVal N r 1) (Real.sqrt (innerLambda N r 1)) 0 0
        | 1, 2 => walkBlock2 θ₁ θ₂ (sigmaVal N r 1) (Real.sqrt (innerLambda N r 1)) 0 1
        | 2, 1 => walkBlock2 θ₁ θ₂ (sigmaVal N r 1) (Real.sqrt (innerLambda N r 1)) 1 0
        | 2, 2 => walkBlock2 θ₁ θ₂ (sigmaVal N r 1) (Real.sqrt (innerLambda N r 1)) 1 1
        | 3, 3 => walkBlock2 θ₁ θ₂ (sigmaVal N r 2) (Real.sqrt (innerLambda N r 2)) 0 0
        | 3, 4 => walkBlock2 θ₁ θ₂ (sigmaVal N r 2) (Real.sqrt (innerLambda N r 2)) 0 1
        | 4, 3 => walkBlock2 θ₁ θ₂ (sigmaVal N r 2) (Real.sqrt (innerLambda N r 2)) 1 0
        | 4, 4 => walkBlock2 θ₁ θ₂ (sigmaVal N r 2) (Real.sqrt (innerLambda N r 2)) 1 1
        | _, _ => 0 := by
  have hQ_orth := jordanQ_conjTranspose_mul hr hN
  have hAA := matA_conjTranspose_mul hN
  have hBB := matB_conjTranspose_mul hr
  let wC : Fin 3 → (Fin 3 → ℂ) := fun a k ↦ (svdW N r a k : ℂ)
  let vC : Fin 3 → (Fin 3 → ℂ) := fun a k ↦ (svdV N r a k : ℂ)
  let Aw : Fin 3 → (Fin 5 → ℂ) := fun a ↦ matA N r *ᵥ wC a
  let Bv : Fin 3 → (Fin 5 → ℂ) := fun a ↦ matB r *ᵥ vC a
  have hcol0 : (fun i ↦ jordanQ N r i 0) = Aw 0 := rfl
  have hcol1 : (fun i ↦ jordanQ N r i 1) = Aw 1 := rfl
  have hcol2 : (fun i ↦ jordanQ N r i 2) =
      (((Real.sqrt (innerLambda N r 1))⁻¹ : ℝ) : ℂ) •
        (Bv 1 - (sigmaVal N r 1 : ℂ) • Aw 1) := rfl
  have hcol3 : (fun i ↦ jordanQ N r i 3) = Aw 2 := rfl
  have hcol4 : (fun i ↦ jordanQ N r i 4) =
      (((Real.sqrt (innerLambda N r 2))⁻¹ : ℝ) : ℂ) •
        (Bv 2 - (sigmaVal N r 2 : ℂ) • Aw 2) := rfl
  have hlam1_pos := innerLambda_pos hr hN (i := 1) (by omega) (by omega)
  have hlam2_pos := innerLambda_pos hr hN (i := 2) (by omega) (by omega)
  have h1s1 : (1 : ℂ) - (sigmaVal N r 1 : ℂ) ^ 2 = (innerLambda N r 1 : ℂ) := by
    exact_mod_cast one_sub_sigmaVal_sq hr hN 1
  have h1s2 : (1 : ℂ) - (sigmaVal N r 2 : ℂ) ^ 2 = (innerLambda N r 2 : ℂ) := by
    exact_mod_cast one_sub_sigmaVal_sq hr hN 2
  have hAw_A : ∀ a : Fin 3, (matA N r * (matA N r)ᴴ) *ᵥ Aw a = Aw a := by
    intro a; dsimp only [Aw]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hAA, Matrix.mul_one]
  have hBv_A : ∀ a : Fin 3, (matA N r * (matA N r)ᴴ) *ᵥ Bv a = (sigmaVal N r a : ℂ) • Aw a := by
    intro a; dsimp only [Aw, Bv]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    change (matA N r * discMat N r) *ᵥ vC a = _
    rw [← Matrix.mulVec_mulVec, discMat_mulVec_svdV hr hN a, Matrix.mulVec_smul]
  have hBv_B : ∀ a : Fin 3, (matB r * (matB r)ᴴ) *ᵥ Bv a = Bv a := by
    intro a; dsimp only [Bv]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hBB, Matrix.mul_one]
  have hAw_B : ∀ a : Fin 3, (matB r * (matB r)ᴴ) *ᵥ Aw a = (sigmaVal N r a : ℂ) • Bv a := by
    intro a; dsimp only [Aw, Bv]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hD : (matB r)ᴴ * matA N r = (discMat N r)ᴴ := (discMat_conjTranspose N r).symm
    rw [hD, ← Matrix.mulVec_mulVec, discMat_conjTranspose_mulVec_svdW hr hN a, Matrix.mulVec_smul]
  have hUA0 : uA5 N r θ₁ *ᵥ (fun i ↦ jordanQ N r i 0) =
      Complex.exp (Complex.I * θ₁) • (fun i ↦ jordanQ N r i 0) := by
    rw [hcol0, uA5_mulVec, hAw_A 0]
    ext i; simp; ring
  have hUA1 : uA5 N r θ₁ *ᵥ (fun i ↦ jordanQ N r i 1) =
      Complex.exp (Complex.I * θ₁) • (fun i ↦ jordanQ N r i 1) := by
    rw [hcol1, uA5_mulVec, hAw_A 1]
    ext i; simp; ring
  have hUA2 : uA5 N r θ₁ *ᵥ (fun i ↦ jordanQ N r i 2) = (fun i ↦ jordanQ N r i 2) := by
    rw [hcol2, uA5_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_sub, Matrix.mulVec_smul, hBv_A 1, hAw_A 1, sub_self, smul_zero, smul_zero,
      sub_zero]
  have hUA3 : uA5 N r θ₁ *ᵥ (fun i ↦ jordanQ N r i 3) =
      Complex.exp (Complex.I * θ₁) • (fun i ↦ jordanQ N r i 3) := by
    rw [hcol3, uA5_mulVec, hAw_A 2]
    ext i; simp; ring
  have hUA4 : uA5 N r θ₁ *ᵥ (fun i ↦ jordanQ N r i 4) = (fun i ↦ jordanQ N r i 4) := by
    rw [hcol4, uA5_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_sub, Matrix.mulVec_smul, hBv_A 2, hAw_A 2, sub_self, smul_zero, smul_zero,
      sub_zero]
  have hBv0_eq : Bv 0 = Aw 0 := by
    have hdiff : star (Bv 0 - Aw 0) ⬝ᵥ (Bv 0 - Aw 0) = 0 := by
      have hw0 : star (wC 0) ⬝ᵥ wC 0 = 1 := by
        simp only [dotProduct, Pi.star_apply, wC, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul, ← Complex.ofReal_sum]
        have := svdW_orthonormal hr hN 0 0; rw [dotProduct] at this; simp [this]
      have hv0 : star (vC 0) ⬝ᵥ vC 0 = 1 := by
        simp only [dotProduct, Pi.star_apply, vC, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul, ← Complex.ofReal_sum]
        have := svdV_orthonormal hr hN 0 0; rw [dotProduct] at this; simp [this]
      have hAA0 : star (Aw 0) ⬝ᵥ Aw 0 = 1 := by
        dsimp only [Aw]; rw [star_mulVec_dotProduct, hAA, Matrix.one_mulVec, hw0]
      have hBB0 : star (Bv 0) ⬝ᵥ Bv 0 = 1 := by
        dsimp only [Bv]; rw [star_mulVec_dotProduct, hBB, Matrix.one_mulVec, hv0]
      have hAB0 : star (Aw 0) ⬝ᵥ Bv 0 = 1 := by
        dsimp only [Aw, Bv]; rw [star_mulVec_dotProduct]
        change star (wC 0) ⬝ᵥ (discMat N r *ᵥ vC 0) = 1
        rw [discMat_mulVec_svdV hr hN 0, dotProduct_smul, smul_eq_mul, hw0, sigmaVal_zero]
        simp
      have hBA0 : star (Bv 0) ⬝ᵥ Aw 0 = 1 := by
        dsimp only [Aw, Bv]; rw [star_mulVec_dotProduct]
        have hD : (matB r)ᴴ * matA N r = (discMat N r)ᴴ := (discMat_conjTranspose N r).symm
        rw [hD, discMat_conjTranspose_mulVec_svdW hr hN 0, dotProduct_smul, smul_eq_mul, hv0,
          sigmaVal_zero]
        simp
      simp [star_sub, sub_dotProduct, dotProduct_sub, hAA0, hBB0, hAB0, hBA0]
    ext i
    have hsum : ∑ k : Fin 5, Complex.normSq ((Bv 0 - Aw 0) k) = 0 := by
      have hre := congrArg Complex.re hdiff
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
      rw [← hre]
      refine sum_congr rfl fun k _ ↦ ?_
      have h := Complex.mul_conj ((Bv 0 - Aw 0) k)
      rw [mul_comm] at h; rw [Complex.star_def, h, Complex.ofReal_re]
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg fun k _ ↦ Complex.normSq_nonneg _).mp hsum i (mem_univ i)))
  have hBv1_eq : Bv 1 = (sigmaVal N r 1 : ℂ) • (fun i ↦ jordanQ N r i 1) +
      (Real.sqrt (innerLambda N r 1) : ℂ) • (fun i ↦ jordanQ N r i 2) := by
    rw [hcol1, hcol2, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hlam1_pos).ne', Complex.ofReal_one, one_smul]
    ext i; simp
  have hBv2_eq : Bv 2 = (sigmaVal N r 2 : ℂ) • (fun i ↦ jordanQ N r i 3) +
      (Real.sqrt (innerLambda N r 2) : ℂ) • (fun i ↦ jordanQ N r i 4) := by
    rw [hcol3, hcol4, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hlam2_pos).ne', Complex.ofReal_one, one_smul]
    ext i; simp
  have hUB0 : uB5 r θ₂ *ᵥ (fun i ↦ jordanQ N r i 0) =
      Complex.exp (Complex.I * θ₂) • (fun i ↦ jordanQ N r i 0) := by
    rw [uB5_mulVec, hcol0, hAw_B 0, hBv0_eq, sigmaVal_zero]
    ext i; simp; ring
  have hUB1 : uB5 r θ₂ *ᵥ (fun i ↦ jordanQ N r i 1) =
      (1 - (1 - Complex.exp (Complex.I * θ₂)) * (sigmaVal N r 1 : ℂ) ^ 2) •
        (fun i ↦ jordanQ N r i 1) -
      ((1 - Complex.exp (Complex.I * θ₂)) * (sigmaVal N r 1 : ℂ) *
        (Real.sqrt (innerLambda N r 1) : ℂ)) • (fun i ↦ jordanQ N r i 2) := by
    rw [uB5_mulVec, hcol1, hAw_B 1, hBv1_eq, ← hcol1]
    ext i; simp; ring
  have hUB2 : uB5 r θ₂ *ᵥ (fun i ↦ jordanQ N r i 2) =
      -((1 - Complex.exp (Complex.I * θ₂)) * (sigmaVal N r 1 : ℂ) *
        (Real.sqrt (innerLambda N r 1) : ℂ)) • (fun i ↦ jordanQ N r i 1) +
      (1 - (1 - Complex.exp (Complex.I * θ₂)) * (Real.sqrt (innerLambda N r 1) : ℂ) ^ 2) •
        (fun i ↦ jordanQ N r i 2) := by
    have hBBq : (matB r * (matB r)ᴴ) *ᵥ (fun i ↦ jordanQ N r i 2) =
        (Real.sqrt (innerLambda N r 1) : ℂ) • Bv 1 := by
      rw [hcol2, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hBv_B 1, hAw_B 1]
      have hcoeff : (((Real.sqrt (innerLambda N r 1))⁻¹ : ℝ) : ℂ) *
          ((1 : ℂ) - (sigmaVal N r 1 : ℂ) * (sigmaVal N r 1 : ℂ)) =
          (Real.sqrt (innerLambda N r 1) : ℂ) := by
        rw [← sq, h1s1, ← Complex.ofReal_mul]; congr 1
        rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hlam1_pos).ne',
          Real.mul_self_sqrt hlam1_pos.le]
      ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination (Bv 1 i) * hcoeff
    rw [uB5_mulVec, hBBq, hBv1_eq]
    ext i; simp; ring
  have hUB3 : uB5 r θ₂ *ᵥ (fun i ↦ jordanQ N r i 3) =
      (1 - (1 - Complex.exp (Complex.I * θ₂)) * (sigmaVal N r 2 : ℂ) ^ 2) •
        (fun i ↦ jordanQ N r i 3) -
      ((1 - Complex.exp (Complex.I * θ₂)) * (sigmaVal N r 2 : ℂ) *
        (Real.sqrt (innerLambda N r 2) : ℂ)) • (fun i ↦ jordanQ N r i 4) := by
    rw [uB5_mulVec, hcol3, hAw_B 2, hBv2_eq, ← hcol3]
    ext i; simp; ring
  have hUB4 : uB5 r θ₂ *ᵥ (fun i ↦ jordanQ N r i 4) =
      -((1 - Complex.exp (Complex.I * θ₂)) * (sigmaVal N r 2 : ℂ) *
        (Real.sqrt (innerLambda N r 2) : ℂ)) • (fun i ↦ jordanQ N r i 3) +
      (1 - (1 - Complex.exp (Complex.I * θ₂)) * (Real.sqrt (innerLambda N r 2) : ℂ) ^ 2) •
        (fun i ↦ jordanQ N r i 4) := by
    have hBBq : (matB r * (matB r)ᴴ) *ᵥ (fun i ↦ jordanQ N r i 4) =
        (Real.sqrt (innerLambda N r 2) : ℂ) • Bv 2 := by
      rw [hcol4, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hBv_B 2, hAw_B 2]
      have hcoeff : (((Real.sqrt (innerLambda N r 2))⁻¹ : ℝ) : ℂ) *
          ((1 : ℂ) - (sigmaVal N r 2 : ℂ) * (sigmaVal N r 2 : ℂ)) =
          (Real.sqrt (innerLambda N r 2) : ℂ) := by
        rw [← sq, h1s2, ← Complex.ofReal_mul]; congr 1
        rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hlam2_pos).ne',
          Real.mul_self_sqrt hlam2_pos.le]
      ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination (Bv 2 i) * hcoeff
    rw [uB5_mulVec, hBBq, hBv2_eq]
    ext i; simp; ring
  have hQ_col_orth : ∀ a b : Fin 5,
      star (fun i ↦ jordanQ N r i a) ⬝ᵥ (fun i ↦ jordanQ N r i b) = if a = b then 1 else 0 := by
    intro a b
    have h := congrFun (congrFun hQ_orth a) b
    simpa [Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  ext a b
  have hentry : ((jordanQ N r)ᴴ * u5 N r θ₁ θ₂ * jordanQ N r) a b =
      star (fun i ↦ jordanQ N r i a) ⬝ᵥ
        (uB5 r θ₂ *ᵥ (uA5 N r θ₁ *ᵥ (fun i ↦ jordanQ N r i b))) := by
    rw [Matrix.mul_assoc, u5_eq_mul]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply]
    refine sum_congr rfl fun k _ ↦ ?_
    congr 1
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ by ring
  rw [hentry]
  fin_cases b
  · change star (fun i ↦ jordanQ N r i a) ⬝ᵥ
      (uB5 r θ₂ *ᵥ (uA5 N r θ₁ *ᵥ (fun i ↦ jordanQ N r i 0))) = _
    rw [hUA0, Matrix.mulVec_smul, hUB0, smul_smul, dotProduct_smul, smul_eq_mul, hQ_col_orth]
    fin_cases a <;> simp
  · change star (fun i ↦ jordanQ N r i a) ⬝ᵥ
      (uB5 r θ₂ *ᵥ (uA5 N r θ₁ *ᵥ (fun i ↦ jordanQ N r i 1))) = _
    rw [hUA1, Matrix.mulVec_smul, hUB1, smul_sub, smul_smul, smul_smul, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hQ_col_orth, hQ_col_orth]
    fin_cases a <;>
      simp [walkBlock2, Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_pow,
        Complex.ofReal_mul] <;> ring
  · change star (fun i ↦ jordanQ N r i a) ⬝ᵥ
      (uB5 r θ₂ *ᵥ (uA5 N r θ₁ *ᵥ (fun i ↦ jordanQ N r i 2))) = _
    rw [hUA2, hUB2, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hQ_col_orth, hQ_col_orth]
    fin_cases a <;>
      simp [walkBlock2, Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_pow,
        Complex.ofReal_mul]; ring
  · change star (fun i ↦ jordanQ N r i a) ⬝ᵥ
      (uB5 r θ₂ *ᵥ (uA5 N r θ₁ *ᵥ (fun i ↦ jordanQ N r i 3))) = _
    rw [hUA3, Matrix.mulVec_smul, hUB3, smul_sub, smul_smul, smul_smul, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hQ_col_orth, hQ_col_orth]
    fin_cases a <;>
      simp [walkBlock2, Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_pow,
        Complex.ofReal_mul] <;> ring
  · change star (fun i ↦ jordanQ N r i a) ⬝ᵥ
      (uB5 r θ₂ *ᵥ (uA5 N r θ₁ *ᵥ (fun i ↦ jordanQ N r i 4))) = _
    rw [hUA4, hUB4, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hQ_col_orth, hQ_col_orth]
    fin_cases a <;>
      simp [walkBlock2, Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_pow,
        Complex.ofReal_mul]; ring

/-- Reduced phase rotation operator `R_{ψ₀}(β) = I - (1 - e^{i β}) |ψ₀⟩⟨ψ₀|` on `ℂ⁵` (Eq. (19)). -/
@[expose] noncomputable def phaseRotPsiZero5 (N r : ℕ) (β : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  1 - (1 - Complex.exp (Complex.I * β)) •
    Matrix.vecMulVec (psiZero5 N r).ofLp (star (psiZero5 N r).ofLp)

/-- Action of `phaseRotPsiZero5` on a vector `v : Fin 5 → ℂ`. -/
theorem phaseRotPsiZero5_mulVec (N r : ℕ) (β : ℝ) (v : Fin 5 → ℂ) :
    phaseRotPsiZero5 N r β *ᵥ v =
      v - (1 - Complex.exp (Complex.I * β)) •
        (Matrix.vecMulVec (psiZero5 N r).ofLp (star (psiZero5 N r).ofLp) *ᵥ v) := by
  rw [phaseRotPsiZero5, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

/-- Helper: powers of a `1 + 2 + 2` block-diagonal `5 × 5` matrix. -/
private theorem blockDiag122_pow (a : ℂ) (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    (Matrix.of fun i j : Fin 5 ↦
      match i.val, j.val with
      | 0, 0 => a
      | 1, 1 => B₁ 0 0 | 1, 2 => B₁ 0 1 | 2, 1 => B₁ 1 0 | 2, 2 => B₁ 1 1
      | 3, 3 => B₂ 0 0 | 3, 4 => B₂ 0 1 | 4, 3 => B₂ 1 0 | 4, 4 => B₂ 1 1
      | _, _ => 0) ^ n =
    Matrix.of fun i j : Fin 5 ↦
      match i.val, j.val with
      | 0, 0 => a ^ n
      | 1, 1 => (B₁ ^ n) 0 0 | 1, 2 => (B₁ ^ n) 0 1 | 2, 1 => (B₁ ^ n) 1 0 | 2, 2 => (B₁ ^ n) 1 1
      | 3, 3 => (B₂ ^ n) 0 0 | 3, 4 => (B₂ ^ n) 0 1 | 4, 3 => (B₂ ^ n) 1 0 | 4, 4 => (B₂ ^ n) 1 1
      | _, _ => 0 := by
  have hv3 : (3 : Fin 5).val = 3 := rfl
  have hv4 : (4 : Fin 5).val = 4 := rfl
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [pow_zero, Matrix.one_apply, Matrix.of_apply, Fin.mk.injEq, Nat.reduceEqDiff,
        zero_ne_one, one_ne_zero, ↓reduceIte]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_five, pow_succ, Fin.sum_univ_two,
        Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4, zero_mul, mul_zero, add_zero, zero_add]

/-- **Lemma 1 (`lem:inner_effect`) on `ℂ⁵`**: For `c` even (`2 ∣ c`), `2 ≤ r`, `r + 2 ≤ N`,
`2 ≤ t₂`, and `(θ₁, θ₂)` satisfying Eq. (7) (`innerCosPhi N r 1 θ₁ θ₂ = -cos((1 - 2/c) π / t₂)`
and `innerCosPhi N r 2 θ₁ θ₂ = -cos(π / t₂)`), the `(c * t₂)`-th power of `u5` equals
`e^{i c t₂ (θ₁ + θ₂)/2} R_{ψ₀}(c t₂ (θ₁ + θ₂)/2)`. -/
theorem u5_pow_eq_phaseRot {N r c t₂ : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N)
    (hc_even : Even c) (hc_pos : 2 < c) (ht₂ : 2 ≤ t₂) {θ₁ θ₂ : ℝ}
    (h1 : innerCosPhi N r 1 θ₁ θ₂ = -Real.cos ((1 - 2 / (c : ℝ)) * Real.pi / t₂))
    (h2 : innerCosPhi N r 2 θ₁ θ₂ = -Real.cos (Real.pi / t₂)) :
    u5 N r θ₁ θ₂ ^ (c * t₂) =
      Complex.exp (Complex.I * ((c * t₂ : ℕ) : ℝ) * ((θ₁ + θ₂) / 2)) •
        phaseRotPsiZero5 N r (((c * t₂ : ℕ) : ℝ) * ((θ₁ + θ₂) / 2)) := by
  obtain ⟨m, rfl⟩ := hc_even
  have hm_pos : 1 < m := by omega
  have ht₂_pos : (0 : ℝ) < t₂ := Nat.cast_pos.mpr (by omega)
  have hm_cast : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let n : ℕ := (m + m) * t₂
  let φ₁ : ℝ := Real.pi - (1 - 2 / ((m + m : ℕ) : ℝ)) * Real.pi / t₂
  let φ₂ : ℝ := Real.pi - Real.pi / t₂
  have hcos1 : Real.cos φ₁ =
      Real.cos ((θ₁ + θ₂) / 2) + 2 * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) *
        (Real.sqrt (innerLambda N r 1)) ^ 2 := by
    have hlam1 := (innerLambda_pos hr hN (i := 1) (by omega) (by omega)).le
    rw [Real.sq_sqrt hlam1]
    change Real.cos (Real.pi - _) = innerCosPhi N r 1 θ₁ θ₂
    rw [Real.cos_pi_sub, h1]
  have hcos2 : Real.cos φ₂ =
      Real.cos ((θ₁ + θ₂) / 2) + 2 * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) *
        (Real.sqrt (innerLambda N r 2)) ^ 2 := by
    have hlam2 := (innerLambda_pos hr hN (i := 2) (by omega) (by omega)).le
    rw [Real.sq_sqrt hlam2]
    change Real.cos (Real.pi - _) = innerCosPhi N r 2 θ₁ θ₂
    rw [Real.cos_pi_sub, h2]
  have hsin1_ne : Real.sin φ₁ ≠ 0 := by
    rw [show φ₁ = Real.pi - (1 - 2 / ((m + m : ℕ) : ℝ)) * Real.pi / t₂ from rfl, Real.sin_pi_sub]
    refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
    · have hcoef : 0 < 1 - 2 / ((m + m : ℕ) : ℝ) := by
        have : (2 : ℝ) < ((m + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < m + m)
        rw [sub_pos, div_lt_one (by linarith)]; exact this
      exact div_pos (mul_pos hcoef Real.pi_pos) ht₂_pos
    · have hcoef : 1 - 2 / ((m + m : ℕ) : ℝ) < 1 := by
        linarith [div_pos (by norm_num : (0 : ℝ) < 2) (by positivity : (0 : ℝ) < ((m + m : ℕ) : ℝ))]
      have ht2_ge : (1 : ℝ) ≤ t₂ := by exact_mod_cast (by omega : 1 ≤ t₂)
      rw [div_lt_iff₀ ht₂_pos]
      nlinarith [Real.pi_pos]
  have hsin2_ne : Real.sin φ₂ ≠ 0 := by
    rw [show φ₂ = Real.pi - Real.pi / t₂ from rfl, Real.sin_pi_sub]
    refine (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos ht₂_pos) ?_).ne'
    have ht2_gt : (1 : ℝ) < t₂ := by exact_mod_cast (by omega : 1 < t₂)
    rw [div_lt_iff₀ ht₂_pos]
    nlinarith [Real.pi_pos]
  have hnφ1 : (n : ℝ) * φ₁ = ((m * t₂ - (m - 1) : ℤ) : ℝ) * (2 * Real.pi) := by
    dsimp only [n, φ₁]
    push_cast
    have hm_ne : (m : ℝ) + m ≠ 0 := by linarith
    field_simp [ht₂_pos.ne', hm_ne]
    ring
  have hnφ2 : (n : ℝ) * φ₂ = ((m * t₂ - m : ℤ) : ℝ) * (2 * Real.pi) := by
    dsimp only [n, φ₂]
    push_cast
    field_simp [ht₂_pos.ne']
    ring
  have hcs1 : sigmaVal N r 1 ^ 2 + Real.sqrt (innerLambda N r 1) ^ 2 = 1 := by
    rw [Real.sq_sqrt (innerLambda_pos hr hN (i := 1) (by omega) (by omega)).le]
    have h := one_sub_sigmaVal_sq hr hN 1
    rw [Fin.val_one] at h
    linarith
  have hcs2 : sigmaVal N r 2 ^ 2 + Real.sqrt (innerLambda N r 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (innerLambda_pos hr hN (i := 2) (by omega) (by omega)).le]
    have h := one_sub_sigmaVal_sq hr hN 2
    rw [Fin.val_two] at h
    linarith
  have hsin_2pi : ∀ z : ℤ, Real.sin ((z : ℝ) * (2 * Real.pi)) = 0 := fun z ↦ by
    rw [show (z : ℝ) * (2 * Real.pi) = 0 + (z : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_zero]
  have hcos_2pi : ∀ z : ℤ, Real.cos ((z : ℝ) * (2 * Real.pi)) = 1 := fun z ↦ by
    rw [show (z : ℝ) * (2 * Real.pi) = 0 + (z : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
  have hB1 := walkBlock2_pow_eq_scalar (n := n) hcs1 hcos1 hsin1_ne
    (by rw [hnφ1]; exact hsin_2pi _) (by rw [hnφ1]; exact hcos_2pi _)
  have hB2 := walkBlock2_pow_eq_scalar (n := n) hcs2 hcos2 hsin2_ne
    (by rw [hnφ2]; exact hsin_2pi _) (by rw [hnφ2]; exact hcos_2pi _)
  -- Conjugate u5^n by jordanQ!
  have hQ_orth := jordanQ_conjTranspose_mul hr hN
  have hQ_mul : jordanQ N r * (jordanQ N r)ᴴ = 1 := mul_eq_one_comm.mp hQ_orth
  have hconj_pow : ∀ k : ℕ,
      (jordanQ N r)ᴴ * u5 N r θ₁ θ₂ ^ k * jordanQ N r =
        ((jordanQ N r)ᴴ * u5 N r θ₁ θ₂ * jordanQ N r) ^ k := by
    intro k
    induction k with
    | zero => simp [hQ_orth]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      calc (jordanQ N r)ᴴ * (u5 N r θ₁ θ₂ ^ k * u5 N r θ₁ θ₂) * jordanQ N r
          = ((jordanQ N r)ᴴ * u5 N r θ₁ θ₂ ^ k * (jordanQ N r * (jordanQ N r)ᴴ)) *
              u5 N r θ₁ θ₂ * jordanQ N r := by
            rw [hQ_mul, mul_one]; simp only [Matrix.mul_assoc]
        _ = ((jordanQ N r)ᴴ * u5 N r θ₁ θ₂ ^ k * jordanQ N r) *
              ((jordanQ N r)ᴴ * u5 N r θ₁ θ₂ * jordanQ N r) := by
            simp only [Matrix.mul_assoc]
  set γ : ℂ := Complex.exp (Complex.I * (n : ℝ) * ((θ₁ + θ₂) / 2 : ℝ))
  have hγ_sq : (Complex.exp (Complex.I * θ₁) * Complex.exp (Complex.I * θ₂)) ^ n = γ * γ := by
    dsimp only [γ]
    rw [← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hdiag : (jordanQ N r)ᴴ * u5 N r θ₁ θ₂ ^ n * jordanQ N r =
      γ • (1 - (1 - γ) • Matrix.of fun i j : Fin 5 ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0) := by
    rw [hconj_pow n, jordanQ_conj_u5 hr hN θ₁ θ₂, blockDiag122_pow, hB1, hB2, hγ_sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [γ]
  -- Multiply on left by jordanQ and on right by (jordanQ)ᴴ!
  have hrecon : u5 N r θ₁ θ₂ ^ n =
      jordanQ N r * ((jordanQ N r)ᴴ * u5 N r θ₁ θ₂ ^ n * jordanQ N r) * (jordanQ N r)ᴴ := by
    calc u5 N r θ₁ θ₂ ^ n
        = (jordanQ N r * (jordanQ N r)ᴴ) * u5 N r θ₁ θ₂ ^ n * (jordanQ N r * (jordanQ N r)ᴴ) := by
          rw [hQ_mul, one_mul, mul_one]
      _ = jordanQ N r * ((jordanQ N r)ᴴ * u5 N r θ₁ θ₂ ^ n * jordanQ N r) * (jordanQ N r)ᴴ := by
          simp only [Matrix.mul_assoc]
  rw [hrecon, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, hQ_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hproj0 : jordanQ N r *
      (Matrix.of fun i j : Fin 5 ↦ if i = 0 ∧ j = 0 then (1 : ℂ) else 0) * (jordanQ N r)ᴴ =
      Matrix.vecMulVec (psiZero5 N r).ofLp (star (psiZero5 N r).ofLp) := by
    have hq0 : ∀ i : Fin 5, jordanQ N r i 0 = (psiZero5 N r).ofLp i := by
      intro i
      change (matA N r *ᵥ fun k ↦ (svdW N r 0 k : ℂ)) i = (psiZero5 N r).ofLp i
      rw [matA_mulVec_svdW_zero hr hN]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Fin.sum_univ_five, Fin.isValue, ↓reduceIte, Fin.reduceEq, and_false, false_and,
      and_self, add_zero, hq0]
  have hphase_eq : phaseRotPsiZero5 N r ((((m + m) * t₂ : ℕ) : ℝ) * ((θ₁ + θ₂) / 2)) =
      1 - (1 - γ) • Matrix.vecMulVec (psiZero5 N r).ofLp (star (psiZero5 N r).ofLp) := by
    dsimp only [phaseRotPsiZero5, γ, n]
    congr 1; congr 1; congr 1; congr 1; push_cast; ring
  rw [hproj0, hphase_eq]
  dsimp only [γ, n]
  congr 1; congr 1; push_cast; ring

/-- **Lemma 1 (`lem:inner_effect`) on `ℋ₀ ⊆ ℂ^V`**: Under Eqs. (6)–(7), `u^(c t₂)` acts on every
state `|φ⟩ ∈ ℋ₀` as `e^{i c t₂ (θ₁ + θ₂)/2} (|φ⟩ - (1 - e^{i c t₂ (θ₁ + θ₂)/2}) ⟨ψ₀ | φ⟩ |ψ₀⟩)`. -/
theorem inner_walk_effect {N r c t₂ : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (hr : 2 ≤ r) (hN : r + 3 ≤ N) (hc_even : Even c) (hc_pos : 2 < c) (ht₂ : 2 ≤ t₂)
    {θ₁ θ₂ : ℝ}
    (h1 : innerCosPhi N r 1 θ₁ θ₂ = -Real.cos ((1 - 2 / (c : ℝ)) * Real.pi / t₂))
    (h2 : innerCosPhi N r 2 θ₁ θ₂ = -Real.cos (Real.pi / t₂))
    (w : EuclideanSpace ℂ (Fin 5)) :
    (walkStep (by omega : r < N) θ₁ θ₂)^[c * t₂] (embedH0 r i₁ i₂ w) =
      Complex.exp (Complex.I * ((c * t₂ : ℕ) : ℝ) * ((θ₁ + θ₂) / 2)) •
        (embedH0 r i₁ i₂ w -
          (1 - Complex.exp (Complex.I * ((c * t₂ : ℕ) : ℝ) * ((θ₁ + θ₂) / 2))) •
            (inner ℂ (psiZero N r) (embedH0 r i₁ i₂ w) • psiZero N r)) := by
  rw [walkStep_iterate_embedH0 r hne hr hN,
    u5_pow_eq_phaseRot hr (by omega) hc_even hc_pos ht₂ h1 h2]
  rw [← embedH0_psiZero5 r i₁ i₂ hr hN, inner_embedH0 r hne hr hN]
  have hinner : inner ℂ (psiZero5 N r) w = star (psiZero5 N r).ofLp ⬝ᵥ w.ofLp := by
    rw [PiLp.inner_apply, dotProduct]
    refine sum_congr rfl fun k _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  rw [hinner, ← map_smul, ← map_smul, ← map_sub, ← map_smul]
  congr 1
  ext k
  simp only [phaseRotPsiZero5, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, Pi.sub_apply, PiLp.smul_apply, WithLp.ofLp_sub, smul_eq_mul]
  have hbeta : Complex.I * (((c * t₂ : ℕ) : ℝ) * ((θ₁ + θ₂) / 2) : ℝ) =
      Complex.I * ((c * t₂ : ℕ) : ℝ) * ((θ₁ + θ₂) / 2) := by
    push_cast; ring
  have hvmv : (Matrix.vecMulVec (psiZero5 N r).ofLp (star (psiZero5 N r).ofLp) *ᵥ w.ofLp) k =
      (star (psiZero5 N r).ofLp ⬝ᵥ w.ofLp) * (psiZero5 N r).ofLp k := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
    ring
  rw [hbeta, hvmv]

end Papers.arxiv_2211_05443
