module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Quantum vs classical birth and
   death processes; exactly solvable examples", arXiv:2212.10710,
   https://arxiv.org/abs/2212.10710v1, DOI: https://doi.org/10.1063/5.0161779. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10710.ClassicalPolynomials
public import Papers.arxiv_2212_10710.CharlierProcess
public import Papers.arxiv_2212_10710.ExplicitFormulas

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exactly Solvable Classical Birth and Death Examples: Krawtchouk, Hahn, and Charlier

Formalization of Sections 5.4.1 (`\label{Kr}`, lines 1036–1083), 5.4.2 (`\label{Hn}`, lines
1085–1122), and 5.4.5 (`\label{Ch}`, lines 1220–1249, with lines 871–873) of
`main.tex` (`arXiv:2212.10710v1`) under standard Lean axioms.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2212_10710

open Finset Complex
open scoped BigOperators

/-! ### Private Algebraic, Trigonometric, and Spectral Helpers -/

private lemma krawMono {N : ℕ} : StrictMono (fun n : Fin (N + 1) ↦ (n.1 : ℝ)) :=
  fun _ _ hab ↦ Nat.cast_lt.mpr hab
private lemma krawOrtho (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : Fin (N + 1)) :
    (∑ x : Fin (N + 1), finPhi0 (krawtchoukB N p) (krawtchoukD N p) x ^ 2 *
      krawtchoukPoly N p n x * krawtchoukPoly N p n x) = (krawtchoukNormSq N p n)⁻¹ := by
  simpa using krawtchoukPoly_orthogonality N hp0 hp1 n n
private lemma fin_sum_choose_neg_pow {R : Type*} [CommRing R] (N : ℕ) (z : R) :
    (∑ n : Fin (N + 1), (N.choose n.1 : R) * (-1 : R) ^ n.1 * z ^ n.1) = (1 - z) ^ N := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (N.choose k : R) * (-1 : R) ^ k * z ^ k),
    show (1 - z : R) ^ N = (-z + 1) ^ N by ring, add_pow]
  exact sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, neg_eq_neg_one_mul z, mul_pow]; ring
private lemma krawLastTerm (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : Fin (N + 1)) :
    krawtchoukNormSq N p n * krawtchoukPoly N p n (Fin.last N) =
      (1 - p) ^ N * ((N.choose n.1 : ℝ) * (-1 : ℝ) ^ n.1) := by
  have hc : p / (1 - p) * (1 - p⁻¹) = -1 := by
    field_simp [hp0.ne', (sub_pos.mpr hp1).ne']; ring
  rw [krawtchoukNormSq_def, krawtchoukPoly_last, ← hc, mul_pow]; ring
private lemma krawLastReal (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : Fin (N + 1) → ℝ) :
    finPhi0 (krawtchoukB N p) (krawtchoukD N p) (Fin.last N) ^ 2 *
        ∑ n : Fin (N + 1), krawtchoukNormSq N p n * f n * krawtchoukPoly N p n (Fin.last N) =
      p ^ N * ∑ n : Fin (N + 1), (N.choose n.1 : ℝ) * (-1 : ℝ) ^ n.1 * f n := by
  rw [krawtchouk_finPhi0_sq N hp0 hp1 (Fin.last N), Fin.val_last, Nat.choose_self, Nat.cast_one,
    one_mul, div_pow, mul_sum, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [mul_right_comm _ (f n), krawLastTerm N hp0 hp1]; field_simp [(sub_pos.mpr hp1).ne']
private lemma krawLastSumC (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : Fin (N + 1) → ℂ) :
    (∑ n : Fin (N + 1), (krawtchoukNormSq N p n : ℂ) * f n *
        (krawtchoukPoly N p n (Fin.last N) : ℂ)) =
      ((1 - p : ℝ) : ℂ) ^ N * ∑ n : Fin (N + 1), (N.choose n.1 : ℂ) * (-1 : ℂ) ^ n.1 * f n := by
  rw [mul_sum]; refine sum_congr rfl fun n _ ↦ ?_
  rw [mul_right_comm, ← ofReal_mul, krawLastTerm N hp0 hp1 n]; push_cast; ring
private lemma normSqOneSub (t : ℝ) :
    ‖1 - Complex.exp (-Complex.I * (t : ℂ))‖ ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
  have hexp : Complex.exp (-I * (t : ℂ)) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * I := by
    rw [show -I * (t : ℂ) = ((-t : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at h
    linear_combination h + 2 * Real.cos_sq_add_sin_sq (t / 2)
  rw [hexp, ← normSq_eq_norm_sq, normSq_apply]
  simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, mul_one, sub_zero, zero_sub, ← sq]
  linear_combination Real.cos_sq_add_sin_sq t - 2 * hcos
private lemma expNegIOddPi (n : ℕ) (k : ℤ) :
    Complex.exp (-Complex.I * (n : ℂ) * ((((2 * k + 1 : ℤ) : ℝ) : ℂ) * (Real.pi : ℂ))) =
      ((-1 : ℝ) ^ n : ℂ) := by
  rw [show -I * (n : ℂ) * ((((2 * k + 1 : ℤ) : ℝ) : ℂ) * (Real.pi : ℂ)) =
      ((-(2 * k + 1) * (n : ℤ) : ℤ) : ℂ) * ((Real.pi : ℂ) * I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I,
    show -(2 * k + 1) * (n : ℤ) = (n : ℤ) + 2 * (-(k + 1) * n) by ring,
    zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num]
  simp
private lemma pochPos {c : ℝ} (hc : 0 < c) (k : ℕ) : 0 < (ascPochhammer ℝ k).eval c := by
  induction k with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)
private lemma hahnOrtho (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : Fin (N + 1)) :
    (∑ x : Fin (N + 1), finPhi0 (hahnB N a) (hahnD N b) x ^ 2 *
      hahnPoly N a b n x * hahnPoly N a b n x) = (hahnNormSq N a b n)⁻¹ := by
  simpa using hahnPoly_orthogonality N ha hb n n

/-! ### Section 1: Krawtchouk Process (`\label{Kr}`, `main.tex:1036–1083`) -/

/-- Exact linear spectrum `ℰ(n) = n` for the Krawtchouk process (`0 < p < 1`). -/
theorem krawtchouk_finEigenvalue_eq (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n : Fin (N + 1)) :
    finEigenvalue (krawtchoukB N p) (krawtchoukD N p)
      (krawtchouk_isFinBirthDeathRates N hp0 hp1) n = (n.1 : ℝ) :=
  congrFun (fin_poly_eigensystem_eigenvalue_eq (krawtchouk_isFinBirthDeathRates N hp0 hp1)
    (krawtchoukPoly_zero_right N p) krawMono (krawtchoukPoly_finDiffOp N hp0.ne')) n

/-- Orthonormal Krawtchouk eigenmodes `φ̂_n(x) = d_n φ₀(x) P̌_n(x)`. -/
theorem krawtchouk_finPhiHat_eq (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n x : Fin (N + 1)) :
    finPhiHat (krawtchoukB N p) (krawtchoukD N p)
        (krawtchouk_isFinBirthDeathRates N hp0 hp1) n x =
      √(krawtchoukNormSq N p n) * finPhi0 (krawtchoukB N p) (krawtchoukD N p) x *
        krawtchoukPoly N p n x :=
  fin_poly_eigensystem_phiHat_eq (krawtchouk_isFinBirthDeathRates N hp0 hp1)
    (krawtchoukPoly_zero_right N p) krawMono (krawtchoukPoly_finDiffOp N hp0.ne')
    (krawtchoukNormSq_pos N hp0 hp1) (krawOrtho N hp0 hp1) n x

/-- Product identity `φ̂_n(x) φ̂_n(y) = φ₀(x) φ₀(y) d_n² P̌_n(x) P̌_n(y)` for Krawtchouk. -/
theorem krawtchouk_finPhiHat_mul_eq (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n x y : Fin (N + 1)) :
    finPhiHat (krawtchoukB N p) (krawtchoukD N p) (krawtchouk_isFinBirthDeathRates N hp0 hp1) n x *
        finPhiHat (krawtchoukB N p) (krawtchoukD N p)
          (krawtchouk_isFinBirthDeathRates N hp0 hp1) n y =
      finPhi0 (krawtchoukB N p) (krawtchoukD N p) x *
        finPhi0 (krawtchoukB N p) (krawtchoukD N p) y *
        (krawtchoukNormSq N p n * krawtchoukPoly N p n x * krawtchoukPoly N p n y) :=
  fin_poly_eigensystem_phiHat_mul_eq (krawtchouk_isFinBirthDeathRates N hp0 hp1)
    (krawtchoukPoly_zero_right N p) krawMono (krawtchoukPoly_finDiffOp N hp0.ne')
    (krawtchoukNormSq_pos N hp0 hp1) (krawOrtho N hp0 hp1) n x y

/-- Explicit polynomial expansion of the Krawtchouk continuous-time quantum amplitude `Ψ`. -/
theorem krawtchouk_finQuantumAmplitude_eq (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (t : ℝ) (x y : Fin (N + 1)) :
    finQuantumAmplitude (krawtchoukB N p) (krawtchoukD N p) t x y =
      (finPhi0 (krawtchoukB N p) (krawtchoukD N p) x : ℂ) *
        (finPhi0 (krawtchoukB N p) (krawtchoukD N p) y : ℂ) * ∑ n : Fin (N + 1),
          (krawtchoukNormSq N p n : ℂ) * Complex.exp (-Complex.I * (n.1 : ℂ) * (t : ℂ)) *
            (krawtchoukPoly N p n x : ℂ) * (krawtchoukPoly N p n y : ℂ) := by
  simpa using finQuantumAmplitude_eq_poly (krawtchouk_isFinBirthDeathRates N hp0 hp1)
    (krawtchoukPoly_zero_right N p) krawMono (krawtchoukPoly_finDiffOp N hp0.ne')
    (krawtchoukNormSq_pos N hp0 hp1) (krawOrtho N hp0 hp1) t x y

/-- Explicit polynomial expansion of the `t_S`-rescaled Krawtchouk discrete quantum amplitude. -/
theorem krawtchouk_finDiscreteQuantumAmplitude_rescale_eq (N : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) (x y : Fin (N + 1)) :
    finDiscreteQuantumAmplitude (fun z ↦ tS * krawtchoukB N p z)
        (fun z ↦ tS * krawtchoukD N p z) ℓ x y =
      (finPhi0 (krawtchoukB N p) (krawtchoukD N p) x : ℂ) *
        (finPhi0 (krawtchoukB N p) (krawtchoukD N p) y : ℂ) * ∑ n : Fin (N + 1),
          (krawtchoukNormSq N p n : ℂ) *
            Complex.exp (-Complex.I * (n.1 : ℂ) * (tS : ℂ) * (ℓ : ℂ)) *
            (krawtchoukPoly N p n x : ℂ) * (krawtchoukPoly N p n y : ℂ) := by
  rw [finDiscreteQuantumAmplitude_rescale_eq (krawtchouk_isFinBirthDeathRates N hp0 hp1) htS,
    krawtchouk_finQuantumAmplitude_eq N hp0 hp1]
  simp only [ofReal_mul, ofReal_natCast, mul_assoc]

/-- Explicit polynomial expansion of the Krawtchouk continuous-time transition kernel `𝒫`. -/
theorem krawtchouk_finClassicalTransition_eq (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (t : ℝ) (x y : Fin (N + 1)) :
    finClassicalTransition (krawtchoukB N p) (krawtchoukD N p) t x y =
      finPhi0 (krawtchoukB N p) (krawtchoukD N p) x ^ 2 * ∑ n : Fin (N + 1),
        krawtchoukNormSq N p n * Real.exp (-(n.1 : ℝ) * t) *
          krawtchoukPoly N p n x * krawtchoukPoly N p n y :=
  finClassicalTransition_eq_poly (krawtchouk_isFinBirthDeathRates N hp0 hp1)
    (krawtchoukPoly_zero_right N p) krawMono (krawtchoukPoly_finDiffOp N hp0.ne')
    (krawtchoukNormSq_pos N hp0 hp1) (krawOrtho N hp0 hp1) t x y

/-- Explicit polynomial expansion of the `t_S`-rescaled Krawtchouk discrete transition kernel. -/
theorem krawtchouk_finDiscreteTransition_rescale_eq (N : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) (x y : Fin (N + 1)) :
    finDiscreteTransition (fun z ↦ tS * krawtchoukB N p z) (fun z ↦ tS * krawtchoukD N p z)
        ℓ x y =
      finPhi0 (krawtchoukB N p) (krawtchoukD N p) x ^ 2 * ∑ n : Fin (N + 1),
        krawtchoukNormSq N p n * (1 - tS * (n.1 : ℝ)) ^ ℓ *
          krawtchoukPoly N p n x * krawtchoukPoly N p n y :=
  finDiscreteTransition_rescale_eq_poly (krawtchouk_isFinBirthDeathRates N hp0 hp1)
    (krawtchoukPoly_zero_right N p) krawMono (krawtchoukPoly_finDiffOp N hp0.ne')
    (krawtchoukNormSq_pos N hp0 hp1) (krawOrtho N hp0 hp1) htS ℓ x y

/-- Closed-form Krawtchouk amplitude `Ψ(N, 0; t) = (√(p(1-p)))^N (1 - e^{-it})^N`. -/
theorem krawtchouk_finQuantumAmplitude_last_zero (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (t : ℝ) :
    finQuantumAmplitude (krawtchoukB N p) (krawtchoukD N p) t (Fin.last N) 0 =
      ((√(p * (1 - p)) : ℝ) : ℂ) ^ N * (1 - Complex.exp (-Complex.I * (t : ℂ))) ^ N := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hpre : finPhi0 (krawtchoukB N p) (krawtchoukD N p) (Fin.last N) * (1 - p) ^ N =
      √(p * (1 - p)) ^ N := by
    refine (sq_eq_sq₀ (mul_nonneg (finPhi0_pos (krawtchouk_isFinBirthDeathRates N hp0 hp1) _).le
      (by positivity)) (by positivity)).mp ?_
    rw [mul_pow, krawtchouk_finPhi0_sq N hp0 hp1 (Fin.last N), Fin.val_last, Nat.choose_self,
      Nat.cast_one, one_mul, div_pow, ← pow_mul (√_), mul_comm N 2, pow_mul (√_),
      Real.sq_sqrt (by positivity), mul_pow, sq ((1 - p) ^ N)]
    field_simp [h1p.ne']
  rw [krawtchouk_finQuantumAmplitude_eq N hp0 hp1 t (Fin.last N) 0, finPhi0_zero, ofReal_one,
    mul_one]
  simp_rw [krawtchoukPoly_zero_right, ofReal_one, mul_one,
    show ∀ n : Fin (N + 1), Complex.exp (-I * (n.1 : ℂ) * (t : ℂ)) =
      Complex.exp (-I * (t : ℂ)) ^ n.1 from fun n ↦ by rw [← Complex.exp_nat_mul]; ring]
  rw [krawLastSumC N hp0 hp1, fin_sum_choose_neg_pow, ← mul_assoc, ← ofReal_pow, ← ofReal_mul,
    hpre, ofReal_pow]

/-- Literal real-power form `Ψ(N, 0; t) = (p(1-p))^{N/2} (1 - e^{-it})^N` (`main.tex:1062`). -/
theorem krawtchouk_finQuantumAmplitude_last_zero_rpow (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (t : ℝ) :
    finQuantumAmplitude (krawtchoukB N p) (krawtchoukD N p) t (Fin.last N) 0 =
      (((p * (1 - p)) ^ ((N : ℝ) / 2) : ℝ) : ℂ) *
        (1 - Complex.exp (-Complex.I * (t : ℂ))) ^ N := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [krawtchouk_finQuantumAmplitude_last_zero N hp0 hp1 t, ← ofReal_pow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div, inv_mul_eq_div]

/-- Closed-form Krawtchouk branching probability `‖Ψ(N, 0; t)‖²` (`main.tex:1063`). -/
theorem krawtchouk_finQuantumAmplitude_last_zero_norm_sq (N : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (t : ℝ) :
    ‖finQuantumAmplitude (krawtchoukB N p) (krawtchoukD N p) t (Fin.last N) 0‖ ^ 2 =
      (p * (1 - p)) ^ N * (2 : ℝ) ^ (2 * N) * Real.sin (t / 2) ^ (2 * N) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [krawtchouk_finQuantumAmplitude_last_zero N hp0 hp1 t, norm_mul, norm_pow, norm_pow,
    norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← pow_mul, mul_comm N 2, pow_mul,
    Real.sq_sqrt (by positivity), ← pow_mul, mul_comm N 2, pow_mul, normSqOneSub t,
    show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
  simp only [mul_pow, ← pow_mul]; ring

/-- Closed-form Krawtchouk classical transition `𝒫(N, 0; t) = p^N (1 - e^{-t})^N`. -/
theorem krawtchouk_finClassicalTransition_last_zero (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (t : ℝ) :
    finClassicalTransition (krawtchoukB N p) (krawtchoukD N p) t (Fin.last N) 0 =
      p ^ N * (1 - Real.exp (-t)) ^ N := by
  rw [krawtchouk_finClassicalTransition_eq N hp0 hp1 t (Fin.last N) 0]
  simp_rw [krawtchoukPoly_zero_right, mul_one,
    show ∀ n : Fin (N + 1), Real.exp (-(n.1 : ℝ) * t) = Real.exp (-t) ^ n.1 from
      fun n ↦ by rw [← Real.exp_nat_mul]; ring_nf]
  rw [krawLastReal N hp0 hp1, fin_sum_choose_neg_pow]

/-- Closed-form `t_S`-rescaled discrete Krawtchouk amplitude `Ψᵈ(N, 0; ℓ)`. -/
theorem krawtchouk_finDiscreteQuantumAmplitude_rescale_last_zero (N : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) :
    finDiscreteQuantumAmplitude (fun z ↦ tS * krawtchoukB N p z)
        (fun z ↦ tS * krawtchoukD N p z) ℓ (Fin.last N) 0 =
      ((√(p * (1 - p)) : ℝ) : ℂ) ^ N *
        (1 - Complex.exp (-Complex.I * ((tS * (ℓ : ℝ) : ℝ) : ℂ))) ^ N := by
  rw [finDiscreteQuantumAmplitude_rescale_eq (krawtchouk_isFinBirthDeathRates N hp0 hp1) htS]
  exact krawtchouk_finQuantumAmplitude_last_zero N hp0 hp1 (tS * (ℓ : ℝ))

/-- Closed-form `t_S`-rescaled discrete Krawtchouk branching probability `‖Ψᵈ(N, 0; ℓ)‖²`. -/
theorem krawtchouk_finDiscreteQuantumAmplitude_rescale_last_zero_norm_sq (N : ℕ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) :
    ‖finDiscreteQuantumAmplitude (fun z ↦ tS * krawtchoukB N p z)
        (fun z ↦ tS * krawtchoukD N p z) ℓ (Fin.last N) 0‖ ^ 2 =
      (p * (1 - p)) ^ N * (2 : ℝ) ^ (2 * N) * Real.sin (tS * (ℓ : ℝ) / 2) ^ (2 * N) := by
  rw [finDiscreteQuantumAmplitude_rescale_eq (krawtchouk_isFinBirthDeathRates N hp0 hp1) htS]
  exact krawtchouk_finQuantumAmplitude_last_zero_norm_sq N hp0 hp1 (tS * (ℓ : ℝ))

/-- Closed-form `t_S`-rescaled discrete Krawtchouk classical transition `𝒫ᵈ(N, 0; ℓ)`. -/
theorem krawtchouk_finDiscreteTransition_rescale_last_zero (N : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) :
    finDiscreteTransition (fun z ↦ tS * krawtchoukB N p z) (fun z ↦ tS * krawtchoukD N p z)
        ℓ (Fin.last N) 0 =
      p ^ N * ∑ n : Fin (N + 1),
        (Nat.choose N n.1 : ℝ) * (-1 : ℝ) ^ n.1 * (1 - tS * (n.1 : ℝ)) ^ ℓ := by
  rw [krawtchouk_finDiscreteTransition_rescale_eq N hp0 hp1 htS ℓ (Fin.last N) 0]
  simp_rw [krawtchoukPoly_zero_right, mul_one]; exact krawLastReal N hp0 hp1 _

/-- Symmetry `φ₀(N - x) = φ₀(x)` of the symmetric `p = 1/2` Krawtchouk ground-state weight. -/
theorem krawtchouk_half_finPhi0_rev (N : ℕ) (x : Fin (N + 1)) :
    finPhi0 (krawtchoukB N (1 / 2)) (krawtchoukD N (1 / 2)) (Fin.rev x) =
      finPhi0 (krawtchoukB N (1 / 2)) (krawtchoukD N (1 / 2)) x := by
  have hBD := krawtchouk_isFinBirthDeathRates N (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  refine (sq_eq_sq₀ (finPhi0_pos hBD _).le (finPhi0_pos hBD _).le).mp ?_
  rw [krawtchouk_finPhi0_sq N (by norm_num) (by norm_num),
    krawtchouk_finPhi0_sq N (by norm_num) (by norm_num),
    show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, one_pow, one_pow, mul_one, mul_one,
    Fin.val_rev, Nat.succ_sub_succ_eq_sub, Nat.choose_symm (Nat.le_of_lt_succ x.2)]

/-- Unit upper-boundary ground-state weight `φ₀(N) = 1` for symmetric `p = 1/2` Krawtchouk. -/
theorem krawtchouk_half_finPhi0_last (N : ℕ) :
    finPhi0 (krawtchoukB N (1 / 2)) (krawtchoukD N (1 / 2)) (Fin.last N) = 1 := by
  rw [← Fin.rev_zero, krawtchouk_half_finPhi0_rev, finPhi0_zero]

/-- Perfect reflection `Ψ(x, y; (2k+1)π) = δ_{N-x, y}` for `p = 1/2` Krawtchouk. -/
theorem krawtchouk_half_reflection (N : ℕ) (k : ℤ) (x y : Fin (N + 1)) :
    finQuantumAmplitude (krawtchoukB N (1 / 2)) (krawtchoukD N (1 / 2))
        (((2 * k + 1 : ℤ) : ℝ) * Real.pi) x y =
      if Fin.rev x = y then 1 else 0 := by
  have hBD := krawtchouk_isFinBirthDeathRates N (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  have hcomp := congrArg Complex.ofReal (finPhiHat_complete hBD (Fin.rev x) y)
  simp only [apply_ite Complex.ofReal, ofReal_one, ofReal_zero, ofReal_sum] at hcomp
  rw [krawtchouk_finQuantumAmplitude_eq N (by norm_num) (by norm_num),
    ← krawtchouk_half_finPhi0_rev N x, mul_sum, ← hcomp]
  refine sum_congr rfl fun n _ ↦ ?_
  have hrev : (krawtchoukPoly N (1 / 2) n (Fin.rev x) : ℂ) =
      ((-1 : ℝ) ^ n.1 : ℂ) * (krawtchoukPoly N (1 / 2) n x : ℂ) := by
    exact_mod_cast (krawtchoukPoly_half_rev N n x).symm
  rw [← ofReal_mul, krawtchouk_finPhiHat_mul_eq N (by norm_num) (by norm_num),
    ofReal_mul ((2 * k + 1 : ℤ) : ℝ) Real.pi, expNegIOddPi]
  push_cast; rw [hrev]; push_cast; ring

/-- Perfect state transfer `Ψ(N, 0; (2k+1)π) = 1` independent of `N` for `p = 1/2`. -/
theorem krawtchouk_half_last_zero_odd_pi (N : ℕ) (k : ℤ) :
    finQuantumAmplitude (krawtchoukB N (1 / 2)) (krawtchoukD N (1 / 2))
        (((2 * k + 1 : ℤ) : ℝ) * Real.pi) (Fin.last N) 0 = 1 := by
  rw [krawtchouk_half_reflection, Fin.rev_last]; simp

/-- Exact `2π`-periodicity of the Krawtchouk quantum amplitude (`main.tex:1076–1083`). -/
theorem krawtchouk_periodic (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (t : ℝ) (m : ℤ)
    (x y : Fin (N + 1)) :
    finQuantumAmplitude (krawtchoukB N p) (krawtchoukD N p) (t + (m : ℝ) * (2 * Real.pi)) x y =
      finQuantumAmplitude (krawtchoukB N p) (krawtchoukD N p) t x y :=
  finQuantumAmplitude_periodic_of_int (krawtchouk_isFinBirthDeathRates N hp0 hp1)
    (fun n ↦ ⟨(n.1 : ℤ), by simp [krawtchouk_finEigenvalue_eq N hp0 hp1 n]⟩) t m x y

/-- Exact perfect return `Ψ(x, y; 2mπ) = δ_{x,y}` for Krawtchouk (`\eqref{perio1}`). -/
theorem krawtchouk_two_pi_mul_int (N : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℤ)
    (x y : Fin (N + 1)) :
    finQuantumAmplitude (krawtchoukB N p) (krawtchoukD N p) ((m : ℝ) * (2 * Real.pi)) x y =
      if x = y then 1 else 0 :=
  finQuantumAmplitude_two_pi_mul_int (krawtchouk_isFinBirthDeathRates N hp0 hp1)
    (fun n ↦ ⟨(n.1 : ℤ), by simp [krawtchouk_finEigenvalue_eq N hp0 hp1 n]⟩) m x y

/-- Concrete `N = 2, p = 1/3` Krawtchouk instantiation on `Fin 3`. -/
theorem krawtchouk_two_oneThird_instance (t : ℝ) :
    IsFinBirthDeathRates (krawtchoukB 2 (1 / 3)) (krawtchoukD 2 (1 / 3)) ∧
      finQuantumAmplitude (krawtchoukB 2 (1 / 3)) (krawtchoukD 2 (1 / 3)) t (Fin.last 2) 0 =
        (2 / 9 : ℂ) * (1 - Complex.exp (-Complex.I * (t : ℂ))) ^ 2 ∧
      ‖finQuantumAmplitude (krawtchoukB 2 (1 / 3)) (krawtchoukD 2 (1 / 3)) t (Fin.last 2) 0‖ ^ 2 =
        (64 / 81 : ℝ) * Real.sin (t / 2) ^ 4 ∧
      finClassicalTransition (krawtchoukB 2 (1 / 3)) (krawtchoukD 2 (1 / 3)) t (Fin.last 2) 0 =
        (1 / 9 : ℝ) * (1 - Real.exp (-t)) ^ 2 ∧
      ∀ (m : ℤ) (x y : Fin 3),
        finQuantumAmplitude (krawtchoukB 2 (1 / 3)) (krawtchoukD 2 (1 / 3))
          ((m : ℝ) * (2 * Real.pi)) x y = if x = y then 1 else 0 := by
  have hp0 : (0 : ℝ) < 1 / 3 := by norm_num
  have hp1 : (1 / 3 : ℝ) < 1 := by norm_num
  refine ⟨krawtchouk_isFinBirthDeathRates 2 hp0 hp1, ?_, ?_, ?_,
    krawtchouk_two_pi_mul_int 2 hp0 hp1⟩
  · rw [krawtchouk_finQuantumAmplitude_last_zero 2 hp0 hp1 t, ← ofReal_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  · rw [krawtchouk_finQuantumAmplitude_last_zero_norm_sq 2 hp0 hp1 t]; norm_num
  · rw [krawtchouk_finClassicalTransition_last_zero 2 hp0 hp1 t]; norm_num

/-- Concrete `N = 2, p = 1/2, t_S = π/4` discrete Krawtchouk instantiation (`8`-periodicity). -/
theorem krawtchouk_two_half_discrete_instance :
    IsFinDiscreteBirthDeathRates (fun z ↦ (Real.pi / 4) * krawtchoukB 2 (1 / 2) z)
        (fun z ↦ (Real.pi / 4) * krawtchoukD 2 (1 / 2) z) ∧
      (∀ (ℓ : ℕ) (x y : Fin 3),
        finDiscreteQuantumAmplitude (fun z ↦ (Real.pi / 4) * krawtchoukB 2 (1 / 2) z)
            (fun z ↦ (Real.pi / 4) * krawtchoukD 2 (1 / 2) z) (ℓ + 8) x y =
          finDiscreteQuantumAmplitude (fun z ↦ (Real.pi / 4) * krawtchoukB 2 (1 / 2) z)
            (fun z ↦ (Real.pi / 4) * krawtchoukD 2 (1 / 2) z) ℓ x y) ∧
      finDiscreteQuantumAmplitude (fun z ↦ (Real.pi / 4) * krawtchoukB 2 (1 / 2) z)
        (fun z ↦ (Real.pi / 4) * krawtchoukD 2 (1 / 2) z) 4 (Fin.last 2) 0 = 1 := by
  have hBD := krawtchouk_isFinBirthDeathRates 2 (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  have htS : 0 < Real.pi / 4 := by positivity
  have hbound : ∀ x : Fin 3, (Real.pi / 4) *
      (krawtchoukB 2 (1 / 2) x + krawtchoukD 2 (1 / 2) x) < 1 := fun x ↦ by
    rw [show krawtchoukB 2 (1 / 2) x + krawtchoukD 2 (1 / 2) x = 1 by
      simp only [krawtchoukB_apply, krawtchoukD_apply]; ring, mul_one, div_lt_one (by norm_num)]
    exact Real.pi_lt_four
  refine ⟨isFinDiscreteBirthDeathRates_rescale hBD (by omega) htS hbound, fun ℓ x y ↦ ?_, ?_⟩
  · refine finDiscreteQuantumAmplitude_rescale_periodic hBD htS
      (by field_simp; ring : ((8 : ℕ) : ℝ) = (2 * Real.pi) / (Real.pi / 4))
      (fun t ↦ by simpa using krawtchouk_periodic 2 (by norm_num) (by norm_num) t 1 x y) ℓ
  · rw [finDiscreteQuantumAmplitude_rescale_eq hBD htS 4 (Fin.last 2) 0,
      show (Real.pi / 4) * ((4 : ℕ) : ℝ) = (((2 * (0 : ℤ) + 1 : ℤ) : ℝ) * Real.pi) by norm_num]
    exact krawtchouk_half_last_zero_odd_pi 2 0

/-! ### Section 2: Hahn Process (`\label{Hn}`, `main.tex:1085–1122`) -/

/-- Exact quadratic spectrum `ℰ(n) = n (n + a + b - 1)` for the Hahn process (`0 < a, b`). -/
theorem hahn_finEigenvalue_eq (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : Fin (N + 1)) :
    finEigenvalue (hahnB N a) (hahnD N b) (hahn_isFinBirthDeathRates N ha hb) n =
      (n.1 : ℝ) * ((n.1 : ℝ) + a + b - 1) := by
  simpa [hahnEigenvalue_apply] using congrFun (fin_poly_eigensystem_eigenvalue_eq
    (hahn_isFinBirthDeathRates N ha hb) (hahnPoly_zero_right N a b)
    (hahnEigenvalue_strictMono ha hb) (hahnPoly_finDiffOp N ha b)) n

/-- Orthonormal Hahn eigenmodes `φ̂_n(x) = d_n φ₀(x) P̌_n(x)` (`0 < a, b`). -/
theorem hahn_finPhiHat_eq (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n x : Fin (N + 1)) :
    finPhiHat (hahnB N a) (hahnD N b) (hahn_isFinBirthDeathRates N ha hb) n x =
      √(hahnNormSq N a b n) * finPhi0 (hahnB N a) (hahnD N b) x * hahnPoly N a b n x :=
  fin_poly_eigensystem_phiHat_eq (hahn_isFinBirthDeathRates N ha hb) (hahnPoly_zero_right N a b)
    (hahnEigenvalue_strictMono ha hb) (hahnPoly_finDiffOp N ha b) (hahnNormSq_pos N ha hb)
    (hahnOrtho N ha hb) n x

/-- Product identity `φ̂_n(x) φ̂_n(y) = φ₀(x) φ₀(y) d_n² P̌_n(x) P̌_n(y)` for Hahn. -/
theorem hahn_finPhiHat_mul_eq (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (n x y : Fin (N + 1)) :
    finPhiHat (hahnB N a) (hahnD N b) (hahn_isFinBirthDeathRates N ha hb) n x *
        finPhiHat (hahnB N a) (hahnD N b) (hahn_isFinBirthDeathRates N ha hb) n y =
      finPhi0 (hahnB N a) (hahnD N b) x * finPhi0 (hahnB N a) (hahnD N b) y *
        (hahnNormSq N a b n * hahnPoly N a b n x * hahnPoly N a b n y) :=
  fin_poly_eigensystem_phiHat_mul_eq (hahn_isFinBirthDeathRates N ha hb)
    (hahnPoly_zero_right N a b) (hahnEigenvalue_strictMono ha hb) (hahnPoly_finDiffOp N ha b)
    (hahnNormSq_pos N ha hb) (hahnOrtho N ha hb) n x y

/-- Explicit polynomial expansion of the Hahn continuous-time quantum amplitude `Ψ(x, y; t)`. -/
theorem hahn_finQuantumAmplitude_eq (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (t : ℝ) (x y : Fin (N + 1)) :
    finQuantumAmplitude (hahnB N a) (hahnD N b) t x y =
      (finPhi0 (hahnB N a) (hahnD N b) x : ℂ) * (finPhi0 (hahnB N a) (hahnD N b) y : ℂ) *
        ∑ n : Fin (N + 1), (hahnNormSq N a b n : ℂ) *
          Complex.exp (-Complex.I * (((n.1 : ℝ) * ((n.1 : ℝ) + a + b - 1) : ℝ) : ℂ) * (t : ℂ)) *
          (hahnPoly N a b n x : ℂ) * (hahnPoly N a b n y : ℂ) := by
  simpa [hahnEigenvalue_apply] using finQuantumAmplitude_eq_poly
    (hahn_isFinBirthDeathRates N ha hb) (hahnPoly_zero_right N a b)
    (hahnEigenvalue_strictMono ha hb) (hahnPoly_finDiffOp N ha b) (hahnNormSq_pos N ha hb)
    (hahnOrtho N ha hb) t x y

/-- Explicit polynomial expansion of the `t_S`-rescaled Hahn discrete quantum amplitude. -/
theorem hahn_finDiscreteQuantumAmplitude_rescale_eq (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) (x y : Fin (N + 1)) :
    finDiscreteQuantumAmplitude (fun z ↦ tS * hahnB N a z) (fun z ↦ tS * hahnD N b z) ℓ x y =
      (finPhi0 (hahnB N a) (hahnD N b) x : ℂ) * (finPhi0 (hahnB N a) (hahnD N b) y : ℂ) *
        ∑ n : Fin (N + 1), (hahnNormSq N a b n : ℂ) *
          Complex.exp (-Complex.I * (((n.1 : ℝ) * ((n.1 : ℝ) + a + b - 1) : ℝ) : ℂ) *
            (tS : ℂ) * (ℓ : ℂ)) *
          (hahnPoly N a b n x : ℂ) * (hahnPoly N a b n y : ℂ) := by
  rw [finDiscreteQuantumAmplitude_rescale_eq (hahn_isFinBirthDeathRates N ha hb) htS,
    hahn_finQuantumAmplitude_eq N ha hb]
  simp only [ofReal_mul, ofReal_natCast, mul_assoc]

/-- Explicit polynomial expansion of the Hahn continuous-time classical transition kernel. -/
theorem hahn_finClassicalTransition_eq (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (t : ℝ) (x y : Fin (N + 1)) :
    finClassicalTransition (hahnB N a) (hahnD N b) t x y =
      finPhi0 (hahnB N a) (hahnD N b) x ^ 2 * ∑ n : Fin (N + 1),
        hahnNormSq N a b n * Real.exp (-((n.1 : ℝ) * ((n.1 : ℝ) + a + b - 1)) * t) *
          hahnPoly N a b n x * hahnPoly N a b n y := by
  simpa [hahnEigenvalue_apply] using finClassicalTransition_eq_poly
    (hahn_isFinBirthDeathRates N ha hb) (hahnPoly_zero_right N a b)
    (hahnEigenvalue_strictMono ha hb) (hahnPoly_finDiffOp N ha b) (hahnNormSq_pos N ha hb)
    (hahnOrtho N ha hb) t x y

/-- Explicit polynomial expansion of the `t_S`-rescaled Hahn discrete transition kernel. -/
theorem hahn_finDiscreteTransition_rescale_eq (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) (x y : Fin (N + 1)) :
    finDiscreteTransition (fun z ↦ tS * hahnB N a z) (fun z ↦ tS * hahnD N b z) ℓ x y =
      finPhi0 (hahnB N a) (hahnD N b) x ^ 2 * ∑ n : Fin (N + 1),
        hahnNormSq N a b n * (1 - tS * ((n.1 : ℝ) * ((n.1 : ℝ) + a + b - 1))) ^ ℓ *
          hahnPoly N a b n x * hahnPoly N a b n y := by
  simpa [hahnEigenvalue_apply] using finDiscreteTransition_rescale_eq_poly
    (hahn_isFinBirthDeathRates N ha hb) (hahnPoly_zero_right N a b)
    (hahnEigenvalue_strictMono ha hb) (hahnPoly_finDiffOp N ha b) (hahnNormSq_pos N ha hb)
    (hahnOrtho N ha hb) htS ℓ x y

/-- Pole-free Hahn quantum amplitude `Ψ(N, 0; t)` valid for all `a, b > 0` (`a + b = 1` incl.). -/
theorem hahn_finQuantumAmplitude_last_zero_poleFree (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (t : ℝ) :
    finQuantumAmplitude (hahnB N a) (hahnD N b) t (Fin.last N) 0 =
      (finPhi0 (hahnB N a) (hahnD N b) (Fin.last N) : ℂ) *
        ∑ n : Fin (N + 1), (hahnNormSq N a b n : ℂ) *
          Complex.exp (-Complex.I * (((n.1 : ℝ) * ((n.1 : ℝ) + a + b - 1) : ℝ) : ℂ) * (t : ℂ)) *
          (hahnPoly N a b n (Fin.last N) : ℂ) := by
  rw [hahn_finQuantumAmplitude_eq N ha hb t (Fin.last N) 0, finPhi0_zero, ofReal_one, mul_one]
  simp [hahnPoly_zero_right]

/-- Pole-free Hahn classical transition `𝒫(N, 0; t)` valid for all `a, b > 0`. -/
theorem hahn_finClassicalTransition_last_zero_poleFree (N : ℕ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (t : ℝ) :
    finClassicalTransition (hahnB N a) (hahnD N b) t (Fin.last N) 0 =
      finPhi0 (hahnB N a) (hahnD N b) (Fin.last N) ^ 2 * ∑ n : Fin (N + 1),
        hahnNormSq N a b n * Real.exp (-((n.1 : ℝ) * ((n.1 : ℝ) + a + b - 1)) * t) *
          hahnPoly N a b n (Fin.last N) := by
  rw [hahn_finClassicalTransition_eq N ha hb t (Fin.last N) 0]; simp [hahnPoly_zero_right]

private lemma hahnNormLast (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≠ 1)
    (n : Fin (N + 1)) :
    hahnNormSq N a b n * hahnPoly N a b n (Fin.last N) =
      (ascPochhammer ℝ N).eval b * ((N.choose n.1 : ℝ) * (-1 : ℝ) ^ n.1 *
        ((2 * (n.1 : ℝ) + a + b - 1) /
          (ascPochhammer ℝ (N + 1)).eval ((n.1 : ℝ) + a + b - 1))) := by
  rw [hahnNormSq_eq_div N ha hb n (Or.inl hab), hahnPoly_last N ha b n]
  field_simp [(pochPos ha n.1).ne', (pochPos hb n.1).ne', (pochPos (add_pos ha hb) N).ne']
private lemma hahnPhi0LastSq (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    finPhi0 (hahnB N a) (hahnD N b) (Fin.last N) ^ 2 =
      (ascPochhammer ℝ N).eval a / (ascPochhammer ℝ N).eval b := by
  rw [hahn_finPhi0_sq N ha hb (Fin.last N), Fin.val_last, Nat.choose_self, Nat.cast_one,
    one_mul, Nat.sub_self, ascPochhammer_zero, Polynomial.eval_one, mul_one]
private lemma hahnLastReal (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b ≠ 1)
    (f : Fin (N + 1) → ℝ) :
    finPhi0 (hahnB N a) (hahnD N b) (Fin.last N) ^ 2 *
        ∑ n : Fin (N + 1), hahnNormSq N a b n * f n * hahnPoly N a b n (Fin.last N) =
      (ascPochhammer ℝ N).eval a * ∑ n : Fin (N + 1), (N.choose n.1 : ℝ) * (-1 : ℝ) ^ n.1 *
        ((2 * (n.1 : ℝ) + a + b - 1) /
          (ascPochhammer ℝ (N + 1)).eval ((n.1 : ℝ) + a + b - 1)) * f n := by
  rw [hahnPhi0LastSq N ha hb, mul_sum, mul_sum]; refine sum_congr rfl fun n _ ↦ ?_
  have hb_N := pochPos hb N
  rw [mul_right_comm _ (f n), hahnNormLast N ha hb hab n]; field_simp [hb_N.ne']

/-- Closed-form Hahn quantum amplitude `Ψ(N, 0; t)` (`main.tex:1115`) under `a + b ≠ 1`. -/
theorem hahn_finQuantumAmplitude_last_zero (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≠ 1) (t : ℝ) :
    finQuantumAmplitude (hahnB N a) (hahnD N b) t (Fin.last N) 0 =
      (√((ascPochhammer ℝ N).eval a * (ascPochhammer ℝ N).eval b) : ℂ) * ∑ n : Fin (N + 1),
        (((Nat.choose N n.1 : ℝ) * (-1 : ℝ) ^ n.1 * ((2 * (n.1 : ℝ) + a + b - 1) /
          (ascPochhammer ℝ (N + 1)).eval ((n.1 : ℝ) + a + b - 1)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((n.1 : ℝ) * ((n.1 : ℝ) + a + b - 1) : ℝ) : ℂ) * (t : ℂ)) := by
  have ha_N := pochPos ha N; have hb_N := pochPos hb N
  have hpre : finPhi0 (hahnB N a) (hahnD N b) (Fin.last N) * (ascPochhammer ℝ N).eval b =
      √((ascPochhammer ℝ N).eval a * (ascPochhammer ℝ N).eval b) := by
    refine (sq_eq_sq₀ (mul_nonneg (finPhi0_pos (hahn_isFinBirthDeathRates N ha hb) _).le
      hb_N.le) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, hahnPhi0LastSq N ha hb, Real.sq_sqrt (mul_nonneg ha_N.le hb_N.le)]
    field_simp [hb_N.ne']
  rw [hahn_finQuantumAmplitude_last_zero_poleFree N ha hb t, ← hpre, ofReal_mul, mul_assoc]
  congr 1; rw [mul_sum]; refine sum_congr rfl fun n _ ↦ ?_
  rw [mul_right_comm, ← ofReal_mul, hahnNormLast N ha hb hab n, ofReal_mul]; ring

/-- Closed-form Hahn classical transition `𝒫(N, 0; t)` (`main.tex:1120`) under `a + b ≠ 1`. -/
theorem hahn_finClassicalTransition_last_zero (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≠ 1) (t : ℝ) :
    finClassicalTransition (hahnB N a) (hahnD N b) t (Fin.last N) 0 =
      (ascPochhammer ℝ N).eval a * ∑ n : Fin (N + 1),
        (Nat.choose N n.1 : ℝ) * (-1 : ℝ) ^ n.1 * ((2 * (n.1 : ℝ) + a + b - 1) /
          (ascPochhammer ℝ (N + 1)).eval ((n.1 : ℝ) + a + b - 1)) *
          Real.exp (-((n.1 : ℝ) * ((n.1 : ℝ) + a + b - 1)) * t) := by
  rw [hahn_finClassicalTransition_last_zero_poleFree N ha hb t]; exact hahnLastReal N ha hb hab _

/-- Closed-form `t_S`-rescaled discrete Hahn amplitude `Ψᵈ(N, 0; ℓ)` under `a + b ≠ 1`. -/
theorem hahn_finDiscreteQuantumAmplitude_rescale_last_zero (N : ℕ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a + b ≠ 1) {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) :
    finDiscreteQuantumAmplitude (fun z ↦ tS * hahnB N a z) (fun z ↦ tS * hahnD N b z)
        ℓ (Fin.last N) 0 =
      (√((ascPochhammer ℝ N).eval a * (ascPochhammer ℝ N).eval b) : ℂ) * ∑ n : Fin (N + 1),
        (((Nat.choose N n.1 : ℝ) * (-1 : ℝ) ^ n.1 * ((2 * (n.1 : ℝ) + a + b - 1) /
          (ascPochhammer ℝ (N + 1)).eval ((n.1 : ℝ) + a + b - 1)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((n.1 : ℝ) * ((n.1 : ℝ) + a + b - 1) : ℝ) : ℂ) *
            ((tS * (ℓ : ℝ) : ℝ) : ℂ)) := by
  rw [finDiscreteQuantumAmplitude_rescale_eq (hahn_isFinBirthDeathRates N ha hb) htS]
  exact hahn_finQuantumAmplitude_last_zero N ha hb hab (tS * (ℓ : ℝ))

/-- Closed-form `t_S`-rescaled discrete Hahn transition `𝒫ᵈ(N, 0; ℓ)` under `a + b ≠ 1`. -/
theorem hahn_finDiscreteTransition_rescale_last_zero (N : ℕ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a + b ≠ 1) {tS : ℝ} (htS : 0 < tS) (ℓ : ℕ) :
    finDiscreteTransition (fun z ↦ tS * hahnB N a z) (fun z ↦ tS * hahnD N b z)
        ℓ (Fin.last N) 0 =
      (ascPochhammer ℝ N).eval a * ∑ n : Fin (N + 1),
        (Nat.choose N n.1 : ℝ) * (-1 : ℝ) ^ n.1 * ((2 * (n.1 : ℝ) + a + b - 1) /
          (ascPochhammer ℝ (N + 1)).eval ((n.1 : ℝ) + a + b - 1)) *
          (1 - tS * ((n.1 : ℝ) * ((n.1 : ℝ) + a + b - 1))) ^ ℓ := by
  rw [hahn_finDiscreteTransition_rescale_eq N ha hb htS ℓ (Fin.last N) 0]
  simp_rw [hahnPoly_zero_right, mul_one]; exact hahnLastReal N ha hb hab _

private lemma hahnEigInt (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k : ℤ}
    (hk : a + b = (k : ℝ)) (n : Fin (N + 1)) :
    ∃ j : ℤ, finEigenvalue (hahnB N a) (hahnD N b) (hahn_isFinBirthDeathRates N ha hb) n =
      (j : ℝ) :=
  ⟨(n.1 : ℤ) * ((n.1 : ℤ) + k - 1), by
    rw [hahn_finEigenvalue_eq N ha hb n, show (n.1 : ℝ) + a + b - 1 = (n.1 : ℝ) + (k : ℝ) - 1 by
      linarith]; push_cast; ring⟩
private lemma hahnEigEven (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 2)
    (n : Fin (N + 1)) :
    ∃ k : ℤ, finEigenvalue (hahnB N a) (hahnD N b) (hahn_isFinBirthDeathRates N ha hb) n =
      2 * (k : ℝ) := by
  rcases Nat.even_mul_succ_self n.1 with ⟨k, hk⟩
  refine ⟨(k : ℤ), ?_⟩
  rw [hahn_finEigenvalue_eq N ha hb n, show (n.1 : ℝ) + a + b - 1 = (n.1 : ℝ) + 1 by linarith]
  have hcast : ((n.1 * (n.1 + 1) : ℕ) : ℝ) = ((k + k : ℕ) : ℝ) := by rw [hk]
  push_cast at hcast ⊢; linarith

/-- Exact `2π`-periodicity of the Hahn quantum amplitude whenever `a + b ∈ ℤ` (`main.tex:1111`). -/
theorem hahn_int_add_periodic (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : ∃ k : ℤ, a + b = (k : ℝ)) (t : ℝ) (m : ℤ) (x y : Fin (N + 1)) :
    finQuantumAmplitude (hahnB N a) (hahnD N b) (t + (m : ℝ) * (2 * Real.pi)) x y =
      finQuantumAmplitude (hahnB N a) (hahnD N b) t x y :=
  let ⟨_, hk⟩ := hab
  finQuantumAmplitude_periodic_of_int (hahn_isFinBirthDeathRates N ha hb)
    (hahnEigInt N ha hb hk) t m x y

/-- Exact perfect return `Ψ(x, y; 2mπ) = δ_{x,y}` for Hahn whenever `a + b ∈ ℤ`. -/
theorem hahn_int_add_two_pi_mul_int (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : ∃ k : ℤ, a + b = (k : ℝ)) (m : ℤ) (x y : Fin (N + 1)) :
    finQuantumAmplitude (hahnB N a) (hahnD N b) ((m : ℝ) * (2 * Real.pi)) x y =
      if x = y then 1 else 0 :=
  let ⟨_, hk⟩ := hab
  finQuantumAmplitude_two_pi_mul_int (hahn_isFinBirthDeathRates N ha hb)
    (hahnEigInt N ha hb hk) m x y

/-- Exact `π`-periodicity of the Hahn quantum amplitude when `a + b = 2` (`main.tex:1112`). -/
theorem hahn_add_eq_two_pi_periodic (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 2) (t : ℝ) (m : ℤ) (x y : Fin (N + 1)) :
    finQuantumAmplitude (hahnB N a) (hahnD N b) (t + (m : ℝ) * Real.pi) x y =
      finQuantumAmplitude (hahnB N a) (hahnD N b) t x y :=
  finQuantumAmplitude_pi_periodic_of_even (hahn_isFinBirthDeathRates N ha hb)
    (hahnEigEven N ha hb hab) t m x y

/-- Exact perfect return `Ψ(x, y; mπ) = δ_{x,y}` for Hahn when `a + b = 2` (`main.tex:1112`). -/
theorem hahn_add_eq_two_pi_mul_int (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 2) (m : ℤ) (x y : Fin (N + 1)) :
    finQuantumAmplitude (hahnB N a) (hahnD N b) ((m : ℝ) * Real.pi) x y =
      if x = y then 1 else 0 :=
  finQuantumAmplitude_pi_mul_int_of_even (hahn_isFinBirthDeathRates N ha hb)
    (hahnEigEven N ha hb hab) m x y

/-- Concrete `N = 2, a = 1, b = 1, t_S = 1/12` Hahn instantiation (`π`-periodicity & return). -/
theorem hahn_two_one_one_instance :
    IsFinBirthDeathRates (hahnB 2 1) (hahnD 2 1) ∧
      IsFinDiscreteBirthDeathRates (fun z ↦ (1 / 12 : ℝ) * hahnB 2 1 z)
        (fun z ↦ (1 / 12 : ℝ) * hahnD 2 1 z) ∧
      (∀ (t : ℝ) (m : ℤ) (x y : Fin 3),
        finQuantumAmplitude (hahnB 2 1) (hahnD 2 1) (t + (m : ℝ) * Real.pi) x y =
          finQuantumAmplitude (hahnB 2 1) (hahnD 2 1) t x y) ∧
      ∀ x y : Fin 3,
        finQuantumAmplitude (hahnB 2 1) (hahnD 2 1) Real.pi x y = if x = y then 1 else 0 := by
  have hBD := hahn_isFinBirthDeathRates 2 zero_lt_one zero_lt_one
  have hbound : ∀ x : Fin 3, (1 / 12 : ℝ) * (hahnB 2 1 x + hahnD 2 1 x) < 1 := fun x ↦ by
    fin_cases x <;> norm_num [hahnB_apply, hahnD_apply]
  refine ⟨hBD, isFinDiscreteBirthDeathRates_rescale hBD (by omega) (by norm_num) hbound,
    hahn_add_eq_two_pi_periodic 2 zero_lt_one zero_lt_one (by norm_num), fun x y ↦ ?_⟩
  simpa using hahn_add_eq_two_pi_mul_int 2 zero_lt_one zero_lt_one (by norm_num) 1 x y

/-! ### Section 3: Charlier Process (`\label{Ch}`, `main.tex:1220–1249`) -/

/-- Ground-state compatibility `charlierHilbertBasis a ha 0 x = d₀ φ₀(x)` on `ℕ` (`0 < a`). -/
theorem charlierPhiHatFn_zero_eq {a : ℝ} (ha : 0 < a) (x : ℕ) :
    charlierHilbertBasis a ha 0 x =
      natNormConst0 (charlierB a) charlierD * natPhi0 (charlierB a) charlierD x := by
  have hd0 : √(charlierNormSq a 0) = natNormConst0 (charlierB a) charlierD := by
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _)
      (natNormConst0_pos (charlier_isSummableNatBirthDeathRates ha)).le).mp ?_
    rw [Real.sq_sqrt (charlierNormSq_pos ha 0).le, charlierNormSq_zero,
      charlier_natNormConst0_sq ha]
  rw [charlierHilbertBasis_apply, charlierPhiHatFn_def, charlierCheckP_zero_left, mul_one, hd0]

/-- Convergent `${}_2 F_0` series for the Charlier end-to-end quantum amplitude `Ψ(x, 0; t)`. -/
theorem charlier_natQuantumAmplitude_zero_right_hasSum {a : ℝ} (ha : 0 < a) (t : ℝ) (x : ℕ) :
    HasSum (fun n : ℕ ↦ ((a ^ n / (Nat.factorial n : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(a : ℂ) - Complex.I * (n : ℂ) * (t : ℂ)) *
        ((Hypergeometric.generalized ![-(n : ℝ), -(x : ℝ)] ![] (-a⁻¹) : ℝ) : ℂ))
      (natQuantumAmplitude (charlierHilbertBasis a ha) (fun n : ℕ ↦ (n : ℝ)) t x 0 /
        (√(a ^ x / (Nat.factorial x : ℝ)) : ℂ)) := by
  have hBD := charlier_isNatBirthDeathRates ha
  have hs := natQuantumAmplitude_zero_right_poly_hasSum (E := fun n : ℕ ↦ (n : ℝ)) hBD
    (charlierHilbertBasis a ha) (charlierCheckP_zero_right a)
    (fun n ↦ (charlierNormSq_pos ha n).le)
    (fun n y ↦ by rw [charlierHilbertBasis_apply, charlierPhiHatFn_def]) t x
  rw [show natPhi0 (charlierB a) charlierD x = √(a ^ x / (Nat.factorial x : ℝ)) by
    rw [← charlier_natPhi0_sq ha x, Real.sqrt_sq (natPhi0_pos hBD x).le]] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [charlierNormSq_def, charlierCheckP_eq_generalized ha, ofReal_mul, ofReal_exp, ofReal_neg,
    show -(a : ℂ) - I * (n : ℂ) * (t : ℂ) = -(a : ℂ) + -I * ((n : ℝ) : ℂ) * (t : ℂ) by
      simp only [ofReal_natCast]; ring, Complex.exp_add]; ring

/-- Closed-form Charlier quantum transition amplitude `Ψ(x, 0; t)` (`main.tex:1242`). -/
theorem charlier_natQuantumAmplitude_zero_right {a : ℝ} (ha : 0 < a) (t : ℝ) (x : ℕ) :
    natQuantumAmplitude (charlierHilbertBasis a ha) (fun n : ℕ ↦ (n : ℝ)) t x 0 =
      (√(a ^ x / (Nat.factorial x : ℝ)) : ℂ) * ∑' n : ℕ,
        ((a ^ n / (Nat.factorial n : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(a : ℂ) - Complex.I * (n : ℂ) * (t : ℂ)) *
          ((Hypergeometric.generalized ![-(n : ℝ), -(x : ℝ)] ![] (-a⁻¹) : ℝ) : ℂ) := by
  rw [(charlier_natQuantumAmplitude_zero_right_hasSum ha t x).tsum_eq]
  have hden : (√(a ^ x / (Nat.factorial x : ℝ)) : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (div_pos (pow_pos ha x) (Nat.cast_pos.mpr (Nat.factorial_pos x)))).ne'
  exact (mul_div_cancel₀ _ hden).symm

/-- Summability of the `${}_2 F_0` series for the Charlier classical transition `𝒫(x, 0; t)`. -/
theorem charlier_natClassicalTransition_zero_right_summable {a : ℝ} (ha : 0 < a) {t : ℝ}
    (ht : 0 ≤ t) (x : ℕ) :
    Summable fun n : ℕ ↦ (a ^ n / (Nat.factorial n : ℝ)) * Real.exp (-a - (n : ℝ) * t) *
      Hypergeometric.generalized ![-(n : ℝ), -(x : ℝ)] ![] (-a⁻¹) := by
  refine (natClassicalTransition_zero_right_poly_summable (charlier_isNatBirthDeathRates ha)
    (charlierHilbertBasis a ha) (charlierCheckP_zero_right a) (fun n ↦ Nat.cast_nonneg n)
    (fun n ↦ (charlierNormSq_pos ha n).le)
    (fun n y ↦ by rw [charlierHilbertBasis_apply, charlierPhiHatFn_def]) ht x).congr fun n ↦ ?_
  rw [charlierNormSq_def, charlierCheckP_eq_generalized ha,
    show -a - (n : ℝ) * t = -a + -(n : ℝ) * t by ring, Real.exp_add]; ring

/-- Closed-form Charlier classical transition probability `𝒫(x, 0; t)` (`main.tex:1247`). -/
theorem charlier_natClassicalTransition_zero_right {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t)
    (x : ℕ) :
    natClassicalTransition (charlierHilbertBasis a ha) (fun n : ℕ ↦ (n : ℝ)) t x 0 =
      (a ^ x / (Nat.factorial x : ℝ)) * ∑' n : ℕ,
        (a ^ n / (Nat.factorial n : ℝ)) * Real.exp (-a - (n : ℝ) * t) *
          Hypergeometric.generalized ![-(n : ℝ), -(x : ℝ)] ![] (-a⁻¹) := by
  rw [natClassicalTransition_zero_right_eq_poly (charlier_isSummableNatBirthDeathRates ha)
    (charlierHilbertBasis a ha) (charlierCheckP_zero_right a) (charlierPhiHatFn_zero_eq ha)
    (fun n ↦ Nat.cast_nonneg n) (fun n ↦ (charlierNormSq_pos ha n).le)
    (fun n y ↦ by rw [charlierHilbertBasis_apply, charlierPhiHatFn_def]) ht x,
    charlier_natPhi0_sq ha x]
  refine congrArg ((a ^ x / (Nat.factorial x : ℝ)) * ·) (tsum_congr fun n ↦ ?_)
  rw [charlierNormSq_def, charlierCheckP_eq_generalized ha,
    show -a - (n : ℝ) * t = -a + -(n : ℝ) * t by ring, Real.exp_add]; ring

/-- Exact `2π`-periodicity of the Charlier quantum amplitude on `ℕ` (`main.tex:1238`). -/
theorem charlier_periodic {a : ℝ} (ha : 0 < a) (t : ℝ) (m : ℤ) (x y : ℕ) :
    natQuantumAmplitude (charlierHilbertBasis a ha) (fun n : ℕ ↦ (n : ℝ))
        (t + (m : ℝ) * (2 * Real.pi)) x y =
      natQuantumAmplitude (charlierHilbertBasis a ha) (fun n : ℕ ↦ (n : ℝ)) t x y :=
  natQuantumAmplitude_periodic_of_int (charlierHilbertBasis a ha) (fun n ↦ ⟨(n : ℤ), by simp⟩)
    t m x y

/-- Exact perfect return `Ψ(x, y; 2mπ) = δ_{x,y}` for Charlier on `ℕ`. -/
theorem charlier_two_pi_mul_int {a : ℝ} (ha : 0 < a) (m : ℤ) (x y : ℕ) :
    natQuantumAmplitude (charlierHilbertBasis a ha) (fun n : ℕ ↦ (n : ℝ))
        ((m : ℝ) * (2 * Real.pi)) x y = if x = y then 1 else 0 :=
  natQuantumAmplitude_two_pi_mul_int (charlierHilbertBasis a ha) (fun n ↦ ⟨(n : ℤ), by simp⟩)
    m x y

/-- Nonexistence of any positive discrete-time rescaling `t_S > 0` for Charlier (`main.tex:871`). -/
theorem charlier_no_discrete_rescale (a : ℝ) :
    ¬ ∃ tS : ℝ, 0 < tS ∧
      IsNatDiscreteBirthDeathRates (fun _ : ℕ ↦ tS * a) (fun x : ℕ ↦ tS * (x : ℝ)) :=
  charlier_rates_no_discrete_rescale a

/-- Concrete `a = 1` Charlier instantiation on `ℕ`. -/
theorem charlier_one_instance (t : ℝ) (ht : 0 ≤ t) (x : ℕ) :
    IsSummableNatBirthDeathRates (charlierB 1) charlierD ∧
      (∀ (m : ℤ) (y z : ℕ),
        natQuantumAmplitude (charlierHilbertBasis 1 zero_lt_one) (fun n : ℕ ↦ (n : ℝ))
          ((m : ℝ) * (2 * Real.pi)) y z = if y = z then 1 else 0) ∧
      natQuantumAmplitude (charlierHilbertBasis 1 zero_lt_one) (fun n : ℕ ↦ (n : ℝ)) t x 0 =
        (√((1 : ℝ) / (Nat.factorial x : ℝ)) : ℂ) * ∑' n : ℕ,
          (((1 : ℝ) / (Nat.factorial n : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(1 : ℂ) - Complex.I * (n : ℂ) * (t : ℂ)) *
            ((Hypergeometric.generalized ![-(n : ℝ), -(x : ℝ)] ![] (-(1 : ℝ)) : ℝ) : ℂ) ∧
      natClassicalTransition (charlierHilbertBasis 1 zero_lt_one) (fun n : ℕ ↦ (n : ℝ)) t x 0 =
        ((1 : ℝ) / (Nat.factorial x : ℝ)) * ∑' n : ℕ,
          ((1 : ℝ) / (Nat.factorial n : ℝ)) * Real.exp (-(1 : ℝ) - (n : ℝ) * t) *
            Hypergeometric.generalized ![-(n : ℝ), -(x : ℝ)] ![] (-(1 : ℝ)) := by
  refine ⟨charlier_isSummableNatBirthDeathRates zero_lt_one, charlier_two_pi_mul_int zero_lt_one,
    ?_, ?_⟩
  · simpa using charlier_natQuantumAmplitude_zero_right zero_lt_one t x
  · simpa using charlier_natClassicalTransition_zero_right zero_lt_one ht x

end Papers.arxiv_2212_10710
