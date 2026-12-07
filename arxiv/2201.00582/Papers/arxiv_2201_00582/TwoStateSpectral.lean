module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Carugno, Pierpaolo Vivo, Francesco
   Coghi, "Graph-combinatorial approach for large deviations of Markov chains", arXiv:2201.00582
   (v1), https://arxiv.org/abs/2201.00582, DOI: https://doi.org/10.1088/1751-8121/ac79e6.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2201_00582.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Two-State Markov Chain Model: Setup, Spectral Decomposition, and SCGF Limit

Formalizes the two-state discrete-time Markov chain setup (`Π = [[1 - p, p], [q, 1 - q]]`),
stationary measure and typical flux `c* = p q / (p + q)`, exact spectral decomposition of the
tilted matrix `Π_s` (eigenvalues `Λ_±`, bi-orthonormal left and right eigenvectors, dominant
eigenvalue property), exact finite-time moment generating function `twoStateSpectralMGF`, and the
scaled cumulant generating function limit `λ(s) = log Λ_+`.

## Main declarations

* `Papers.arxiv_2201_00582.twoStateMatrix`,
  `Papers.arxiv_2201_00582.twoStateMatrix_isStochasticMatrix`,
  `Papers.arxiv_2201_00582.twoStateInit0`,
  `Papers.arxiv_2201_00582.twoStateTilt`,
  `Papers.arxiv_2201_00582.twoStateTypicalFlux`,
  `Papers.arxiv_2201_00582.twoStateStationary_isStationaryMeasure`.
* `Papers.arxiv_2201_00582.twoStateDiscriminant`,
  `Papers.arxiv_2201_00582.twoStateLambdaPlus`,
  `Papers.arxiv_2201_00582.twoStateLambdaMinus`,
  `Papers.arxiv_2201_00582.twoStateTiltedMatrix_isDominantEigenvalue`,
  `Papers.arxiv_2201_00582.twoStateSpectralMGF`,
  `Papers.arxiv_2201_00582.twoState_trajMGF_eq_spectral`.
* `Papers.arxiv_2201_00582.twoStateSCGF`,
  `Papers.arxiv_2201_00582.twoStateSCGF_eq_log_spectralBound`,
  `Papers.arxiv_2201_00582.twoState_tendsto_scgf`.

## Source correspondence

* `arXiv:2201.00582v2` (`Main_Combinatorial.tex`), Sections 4 & 4.1: `eq:Observable2states`,
  `eq:2stateMomentSpectral`, `eq:2stateSCGF`, and spectral decomposition lines 425–488.

## Formalization Notes

* In `Main_Combinatorial.tex` `eq:2stateMomentSpectral` (line 486), the factor
  `√((p - q)² + 4 p q e^s)` multiplying `(2 - p - q + √(...))^n` (and the `+` before the
  second bracketed line) is omitted; `twoStateSpectralMGF` includes the exact factor (see
  `ErrataWitnesses.lean` for the counterexample at `n = 0`).
-/

namespace Papers.arxiv_2201_00582

open Filter Finset Matrix ProbabilityTheory Real Topology

@[expose] public section

section ModelSetup

/-- Two-state Markov chain transition matrix
`Π = [[1 - p, p], [q, 1 - q]]` on `Fin 2`. -/
def twoStateMatrix (p q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 - p else p)
    else (if j = 0 then q else 1 - q)

theorem twoStateMatrix_def (p q : ℝ) :
    twoStateMatrix p q =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 - p else p)
        else (if j = 0 then q else 1 - q) :=
  rfl

@[simp]
theorem twoStateMatrix_apply (p q : ℝ) (i j : Fin 2) :
    twoStateMatrix p q i j =
      if i = 0 then (if j = 0 then 1 - p else p)
      else (if j = 0 then q else 1 - q) :=
  rfl

/-- For `0 ≤ p ≤ 1` and `0 ≤ q ≤ 1`, `twoStateMatrix p q` is a row-stochastic matrix. -/
theorem twoStateMatrix_isStochasticMatrix {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsStochasticMatrix (twoStateMatrix p q) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [twoStateMatrix_apply] <;> linarith
  · fin_cases i <;> simp [twoStateMatrix_apply, Fin.sum_univ_two]

/-- Initial state distribution concentrated at state `0`: `P₀ = (1, 0)`. -/
def twoStateInit0 : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 1 else 0

theorem twoStateInit0_def :
    twoStateInit0 = fun i : Fin 2 ↦ if i = 0 then 1 else 0 :=
  rfl

@[simp]
theorem twoStateInit0_apply (i : Fin 2) :
    twoStateInit0 i = if i = 0 then 1 else 0 :=
  rfl

/-- Tilting matrix `s_{ij} = s δ_{i,0} δ_{j,1}` conjugating the bond flux from state `0` to
state `1`. -/
def twoStateTilt (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then s else 0

theorem twoStateTilt_def (s : ℝ) :
    twoStateTilt s = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then s else 0 :=
  rfl

@[simp]
theorem twoStateTilt_apply (s : ℝ) (i j : Fin 2) :
    twoStateTilt s i j = if i = 0 ∧ j = 1 then s else 0 :=
  rfl

/-- Explicit entries of the tilted two-state matrix `Π_s = [[1 - p, p e^s], [q, 1 - q]]`. -/
theorem twoState_tiltedMatrix_apply (p q s : ℝ) (i j : Fin 2) :
    tiltedMatrix (twoStateMatrix p q) (twoStateTilt s) i j =
      if i = 0 then (if j = 0 then 1 - p else p * Real.exp s)
      else (if j = 0 then q else 1 - q) := by
  fin_cases i <;> fin_cases j <;> simp [tiltedMatrix_apply]

/-- Contraction of the two-state flux observable `C_n = t_{12} / n`. -/
theorem twoStateObservable_eq_jumpCount {n : ℕ} (X : Fin (n + 1) → Fin 2) :
    observable (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0) X =
      (jumpCount X 0 1 : ℝ) / (n : ℝ) := by
  rw [observable_def, jumpCount_apply, Finset.card_filter, Nat.cast_sum, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs <;> simp

/-- Asymptotic typical flux `c^* = p q / (p + q)` of the two-state Markov chain. -/
noncomputable def twoStateTypicalFlux (p q : ℝ) : ℝ :=
  p * q / (p + q)

theorem twoStateTypicalFlux_def (p q : ℝ) :
    twoStateTypicalFlux p q = p * q / (p + q) :=
  rfl

/-- Stationary probability distribution `π = (q / (p + q), p / (p + q))` of `twoStateMatrix p q`
when `p + q ≠ 0`. -/
noncomputable def twoStateStationary (p q : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then q / (p + q) else p / (p + q)

theorem twoStateStationary_def (p q : ℝ) :
    twoStateStationary p q = fun i : Fin 2 ↦ if i = 0 then q / (p + q) else p / (p + q) :=
  rfl

@[simp]
theorem twoStateStationary_apply (p q : ℝ) (i : Fin 2) :
    twoStateStationary p q i = if i = 0 then q / (p + q) else p / (p + q) :=
  rfl

/-- `twoStateStationary p q` is stationary for `twoStateMatrix p q` whenever `p + q ≠ 0`. -/
theorem twoStateStationary_isStationaryMeasure {p q : ℝ} (hpq : p + q ≠ 0) :
    IsStationaryMeasure (twoStateMatrix p q) (twoStateStationary p q) := by
  rw [isStationaryMeasure_iff]
  ext j
  fin_cases j <;>
    simp only [vecMul, dotProduct, Fin.sum_univ_two, twoStateStationary_apply,
      twoStateMatrix_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one, one_ne_zero] <;>
    field_simp [hpq] <;> ring

/-- The stationary flux `π(0) Π_{0,1}` equals `twoStateTypicalFlux p q`. -/
theorem twoStateStationary_flux (p q : ℝ) :
    twoStateStationary p q 0 * twoStateMatrix p q 0 1 = twoStateTypicalFlux p q := by
  simp only [twoStateStationary_apply, twoStateMatrix_apply, twoStateTypicalFlux_def,
    ↓reduceIte, one_ne_zero]
  ring

end ModelSetup

section SpectralApproach

/-- Discriminant `Δ(p, q, s) = (p - q)^2 + 4 p q e^s` of the tilted two-state matrix `Π_s`. -/
noncomputable def twoStateDiscriminant (p q s : ℝ) : ℝ :=
  (p - q) ^ 2 + 4 * p * q * Real.exp s

theorem twoStateDiscriminant_def (p q s : ℝ) :
    twoStateDiscriminant p q s = (p - q) ^ 2 + 4 * p * q * Real.exp s :=
  rfl

/-- For `0 ≤ p` and `0 ≤ q`, `twoStateDiscriminant p q s` is nonnegative. -/
theorem twoStateDiscriminant_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (s : ℝ) :
    0 ≤ twoStateDiscriminant p q s := by
  rw [twoStateDiscriminant_def]
  have h1 : 0 ≤ (p - q) ^ 2 := sq_nonneg (p - q)
  have h2 : 0 ≤ 4 * p * q * Real.exp s := by positivity
  linarith

/-- For `0 < p` and `0 < q`, `twoStateDiscriminant p q s` is strictly positive. -/
theorem twoStateDiscriminant_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (s : ℝ) :
    0 < twoStateDiscriminant p q s := by
  rw [twoStateDiscriminant_def]
  have h1 : 0 ≤ (p - q) ^ 2 := sq_nonneg (p - q)
  have h2 : 0 < 4 * p * q * Real.exp s := by positivity
  linarith

/-- Dominant eigenvalue `Λ_+ = (2 - p - q + √Δ) / 2` of the tilted two-state matrix `Π_s`. -/
noncomputable def twoStateLambdaPlus (p q s : ℝ) : ℝ :=
  (2 - p - q + Real.sqrt (twoStateDiscriminant p q s)) / 2

theorem twoStateLambdaPlus_def (p q s : ℝ) :
    twoStateLambdaPlus p q s = (2 - p - q + Real.sqrt (twoStateDiscriminant p q s)) / 2 :=
  rfl

/-- Subdominant eigenvalue `Λ_- = (2 - p - q - √Δ) / 2` of the tilted two-state matrix `Π_s`. -/
noncomputable def twoStateLambdaMinus (p q s : ℝ) : ℝ :=
  (2 - p - q - Real.sqrt (twoStateDiscriminant p q s)) / 2

theorem twoStateLambdaMinus_def (p q s : ℝ) :
    twoStateLambdaMinus p q s = (2 - p - q - Real.sqrt (twoStateDiscriminant p q s)) / 2 :=
  rfl

/-- For `0 ≤ p ≤ 1` and `0 ≤ q ≤ 1`, the dominant eigenvalue `Λ_+` is strictly positive. -/
theorem twoStateLambdaPlus_pos {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (s : ℝ) :
    0 < twoStateLambdaPlus p q s := by
  rw [twoStateLambdaPlus_def]
  by_cases hpq : p + q < 2
  · have hsqrt : 0 ≤ Real.sqrt (twoStateDiscriminant p q s) := Real.sqrt_nonneg _
    linarith
  · have hp : p = 1 := by linarith
    have hq : q = 1 := by linarith
    subst hp hq
    have hΔ : 0 < twoStateDiscriminant 1 1 s := twoStateDiscriminant_pos zero_lt_one zero_lt_one s
    have hsqrt : 0 < Real.sqrt (twoStateDiscriminant 1 1 s) := Real.sqrt_pos.mpr hΔ
    linarith

/-- Sum of eigenvalues `Λ_+ + Λ_- = 2 - p - q = tr(Π_s)`. -/
theorem twoStateLambdaPlus_add_twoStateLambdaMinus (p q s : ℝ) :
    twoStateLambdaPlus p q s + twoStateLambdaMinus p q s = 2 - p - q := by
  rw [twoStateLambdaPlus_def, twoStateLambdaMinus_def]; ring

/-- Product of eigenvalues `Λ_+ * Λ_- = 1 - p - q + p q - p q e^s = det(Π_s)` when `Δ ≥ 0`. -/
theorem twoStateLambdaPlus_mul_twoStateLambdaMinus {p q s : ℝ}
    (hΔ : 0 ≤ twoStateDiscriminant p q s) :
    twoStateLambdaPlus p q s * twoStateLambdaMinus p q s =
      1 - p - q + p * q - p * q * Real.exp s := by
  rw [twoStateLambdaPlus_def, twoStateLambdaMinus_def]
  have hsq : Real.sqrt (twoStateDiscriminant p q s) ^ 2 = twoStateDiscriminant p q s :=
    Real.sq_sqrt hΔ
  have halg : ((2 - p - q + Real.sqrt (twoStateDiscriminant p q s)) / 2) *
      ((2 - p - q - Real.sqrt (twoStateDiscriminant p q s)) / 2) =
      ((2 - p - q) ^ 2 - Real.sqrt (twoStateDiscriminant p q s) ^ 2) / 4 := by ring
  rw [halg, hsq, twoStateDiscriminant_def]; ring

/-- Characteristic quadratic identity for `Λ_+`. -/
theorem twoStateLambdaPlus_sq {p q s : ℝ} (hΔ : 0 ≤ twoStateDiscriminant p q s) :
    twoStateLambdaPlus p q s ^ 2 =
      (2 - p - q) * twoStateLambdaPlus p q s - (1 - p - q + p * q - p * q * Real.exp s) := by
  have hsum := twoStateLambdaPlus_add_twoStateLambdaMinus p q s
  have hprod := twoStateLambdaPlus_mul_twoStateLambdaMinus hΔ
  linear_combination twoStateLambdaPlus p q s * hsum - hprod

/-- Characteristic quadratic identity for `Λ_-`. -/
theorem twoStateLambdaMinus_sq {p q s : ℝ} (hΔ : 0 ≤ twoStateDiscriminant p q s) :
    twoStateLambdaMinus p q s ^ 2 =
      (2 - p - q) * twoStateLambdaMinus p q s - (1 - p - q + p * q - p * q * Real.exp s) := by
  have hsum := twoStateLambdaPlus_add_twoStateLambdaMinus p q s
  have hprod := twoStateLambdaPlus_mul_twoStateLambdaMinus hΔ
  linear_combination twoStateLambdaMinus p q s * hsum - hprod

/-- For `0 < p` and `0 < q`, `twoStateLambdaPlus p q s` is a strictly dominant eigenvalue of the
tilted two-state matrix `tiltedMatrix (twoStateMatrix p q) (twoStateTilt s)`. -/
theorem twoStateTiltedMatrix_isDominantEigenvalue {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (s : ℝ) :
    IsDominantEigenvalue (tiltedMatrix (twoStateMatrix p q) (twoStateTilt s))
      (twoStateLambdaPlus p q s) := by
  set M := tiltedMatrix (twoStateMatrix p q) (twoStateTilt s)
  have hΔ : 0 < twoStateDiscriminant p q s := twoStateDiscriminant_pos hp hq s
  have hsum := twoStateLambdaPlus_add_twoStateLambdaMinus p q s
  have hprod := twoStateLambdaPlus_mul_twoStateLambdaMinus hΔ.le
  have heig : ∀ r : ℝ, r ^ 2 = (2 - p - q) * r - (1 - p - q + p * q - p * q * Real.exp s) →
      ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (M.map Complex.ofReal) *ᵥ v = (r : ℂ) • v := by
    intro r hr
    refine ⟨![((p * Real.exp s : ℝ) : ℂ), ((r - (1 - p) : ℝ) : ℂ)], ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply, Complex.ofReal_eq_zero] at h0
      have : 0 < p * Real.exp s := by positivity
      linarith
    · ext i; fin_cases i
      · simp only [M, twoState_tiltedMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.map_apply, ↓reduceIte, one_ne_zero, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_mul, Complex.ofReal_exp, Fin.zero_eta, Fin.isValue, Pi.smul_apply,
          cons_val_zero, cons_val_one, cons_val_fin_one, smul_eq_mul]
        exact_mod_cast (by ring :
          (1 - p) * (p * Real.exp s) + p * Real.exp s * (r - (1 - p)) = r * (p * Real.exp s))
      · simp only [M, twoState_tiltedMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.map_apply, one_ne_zero, ↓reduceIte, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_mul, Complex.ofReal_exp, Fin.mk_one, Fin.isValue, Pi.smul_apply,
          cons_val_zero, cons_val_one, cons_val_fin_one, smul_eq_mul]
        exact_mod_cast (by linear_combination -hr :
          q * (p * Real.exp s) + (1 - q) * (r - (1 - p)) = r * (r - (1 - p)))
  have hchar : ∀ μ : ℂ, μ ∈ spectrum ℂ (M.map Complex.ofReal) ↔
      (μ - (twoStateLambdaPlus p q s : ℂ)) * (μ - (twoStateLambdaMinus p q s : ℂ)) = 0 := by
    intro μ
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    constructor
    · rintro ⟨v, hv0, hv⟩
      have h0 := congrFun hv 0
      have h1 := congrFun hv 1
      simp only [M, tiltedMatrix_apply, twoStateMatrix_apply, twoStateTilt_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, Pi.smul_apply,
        smul_eq_mul, ↓reduceIte, one_ne_zero, zero_ne_one, and_true, and_false,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_exp] at h0 h1
      simp only [Complex.ofReal_zero, Complex.exp_zero, mul_one] at h0 h1
      have hv0_or : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv0
        ext i; fin_cases i <;> simp [hall.1, hall.2]
      have hquad : μ ^ 2 - ((2 - p - q : ℝ) : ℂ) * μ +
          ((1 - p - q + p * q - p * q * Real.exp s : ℝ) : ℂ) = 0 := by
        have hpol : ((μ - (1 - (p : ℂ))) * (μ - (1 - (q : ℂ))) -
            (p : ℂ) * Complex.exp (s : ℂ) * (q : ℂ)) =
            μ ^ 2 - ((2 - p - q : ℝ) : ℂ) * μ +
              ((1 - p - q + p * q - p * q * Real.exp s : ℝ) : ℂ) := by
          push_cast; ring
        rw [← hpol]
        rcases hv0_or with hv0' | hv1'
        · exact mul_right_cancel₀ hv0' (by
            rw [zero_mul]
            linear_combination (μ - (1 - (q : ℂ))) * (-h0) + (p : ℂ) * Complex.exp (s : ℂ) * (-h1))
        · exact mul_right_cancel₀ hv1' (by
            rw [zero_mul]
            linear_combination (q : ℂ) * (-h0) + (μ - (1 - (p : ℂ))) * (-h1))
      have hsumC : ((twoStateLambdaPlus p q s : ℂ) + (twoStateLambdaMinus p q s : ℂ)) =
          ((2 - p - q : ℝ) : ℂ) := by exact_mod_cast hsum
      have hprodC : ((twoStateLambdaPlus p q s : ℂ) * (twoStateLambdaMinus p q s : ℂ)) =
          ((1 - p - q + p * q - p * q * Real.exp s : ℝ) : ℂ) := by exact_mod_cast hprod
      rw [← hsumC, ← hprodC] at hquad
      linear_combination hquad
    · intro hroot
      rcases mul_eq_zero.mp hroot with hplus | hminus
      · rw [sub_eq_zero.mp hplus]; exact heig _ (twoStateLambdaPlus_sq hΔ.le)
      · rw [sub_eq_zero.mp hminus]; exact heig _ (twoStateLambdaMinus_sq hΔ.le)
  refine ⟨(hchar _).mpr (by simp), fun μ hμ hne ↦ ?_⟩
  rcases mul_eq_zero.mp ((hchar μ).mp hμ) with hplus | hminus
  · exact absurd (sub_eq_zero.mp hplus) hne
  · rw [sub_eq_zero.mp hminus, Complex.ofReal_re, twoStateLambdaMinus_def, twoStateLambdaPlus_def]
    have hsqrt : 0 < Real.sqrt (twoStateDiscriminant p q s) := Real.sqrt_pos.mpr hΔ
    linarith

/-- Explicit bi-orthonormal spectral decomposition of the tilted two-state matrix `Π_s` for
`Δ > 0`: defining `r^± = (p e^s, Λ_± - (1 - p))` and
`l^± = (± 1 / (√Δ · p e^s)) • (-(Λ_∓ - (1 - p)), p e^s)`, we have `Π_s *ᵥ r^± = Λ_± • r^±`,
`l^± ᵥ* Π_s = Λ_± • l^±`, `l^a ⬝ᵥ r^b = δ_{ab}`, and
`Π_s^n = Λ_+^n • vecMulVec r^+ l^+ + Λ_-^n • vecMulVec r^- l^-`. -/
theorem twoState_spectral_decomposition {p q s : ℝ} (hp : p ≠ 0)
    (hΔ : 0 < twoStateDiscriminant p q s) (n : ℕ) :
    let d := Real.sqrt (twoStateDiscriminant p q s)
    let lp := twoStateLambdaPlus p q s
    let lm := twoStateLambdaMinus p q s
    let rp : Fin 2 → ℝ := ![p * Real.exp s, lp - (1 - p)]
    let rm : Fin 2 → ℝ := ![p * Real.exp s, lm - (1 - p)]
    let lpv : Fin 2 → ℝ := ![-(lm - (1 - p)) / (d * (p * Real.exp s)), 1 / d]
    let lmv : Fin 2 → ℝ := ![(lp - (1 - p)) / (d * (p * Real.exp s)), -1 / d]
    let M := tiltedMatrix (twoStateMatrix p q) (twoStateTilt s)
    (M *ᵥ rp = lp • rp) ∧ (M *ᵥ rm = lm • rm) ∧
      (lpv ᵥ* M = lp • lpv) ∧ (lmv ᵥ* M = lm • lmv) ∧
      (lpv ⬝ᵥ rp = 1) ∧ (lmv ⬝ᵥ rm = 1) ∧ (lpv ⬝ᵥ rm = 0) ∧ (lmv ⬝ᵥ rp = 0) ∧
      (M ^ n = lp ^ n • Matrix.vecMulVec rp lpv + lm ^ n • Matrix.vecMulVec rm lmv) := by
  intro d lp lm rp rm lpv lmv M
  have hd : d ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  have hpe : p * Real.exp s ≠ 0 := mul_ne_zero hp (Real.exp_ne_zero s)
  have hdiff : lp - lm = d := by
    simp only [lp, lm, twoStateLambdaPlus_def, twoStateLambdaMinus_def, d]; ring
  have hlp2 : lp ^ 2 = (2 - p - q) * lp - (1 - p - q + p * q - p * q * Real.exp s) :=
    twoStateLambdaPlus_sq hΔ.le
  have hlm2 : lm ^ 2 = (2 - p - q) * lm - (1 - p - q + p * q - p * q * Real.exp s) :=
    twoStateLambdaMinus_sq hΔ.le
  have hsum : lp + lm = 2 - p - q := twoStateLambdaPlus_add_twoStateLambdaMinus p q s
  have hprod : (lp - (1 - p)) * (lm - (1 - p)) = -(p * q * Real.exp s) := by
    have hmul := twoStateLambdaPlus_mul_twoStateLambdaMinus hΔ.le
    change lp * lm = 1 - p - q + p * q - p * q * Real.exp s at hmul
    linear_combination hmul - (1 - p) * hsum
  have hrp : M *ᵥ rp = lp • rp := by
    ext i; fin_cases i <;>
      simp only [M, rp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoState_tiltedMatrix_apply,
        Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, Pi.smul_apply, smul_eq_mul,
        cons_val_zero, cons_val_one, cons_val_fin_one]
    · ring
    · linear_combination -hlp2
  have hrm : M *ᵥ rm = lm • rm := by
    ext i; fin_cases i <;>
      simp only [M, rm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoState_tiltedMatrix_apply,
        Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, Pi.smul_apply, smul_eq_mul,
        cons_val_zero, cons_val_one, cons_val_fin_one]
    · ring
    · linear_combination -hlm2
  have hlpv : lpv ᵥ* M = lp • lpv := by
    ext j; fin_cases j <;>
      simp only [M, lpv, Matrix.vecMul, dotProduct, Fin.sum_univ_two, twoState_tiltedMatrix_apply,
        Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, Pi.smul_apply, smul_eq_mul,
        cons_val_zero, cons_val_one, cons_val_fin_one] <;>
      field_simp [hd, hpe]
    · linear_combination hprod
    · linarith [hsum]
  have hlmv : lmv ᵥ* M = lm • lmv := by
    ext j; fin_cases j <;>
      simp only [M, lmv, Matrix.vecMul, dotProduct, Fin.sum_univ_two, twoState_tiltedMatrix_apply,
        Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, Pi.smul_apply, smul_eq_mul,
        cons_val_zero, cons_val_one, cons_val_fin_one] <;>
      field_simp [hd, hpe]
    · linear_combination -hprod
    · linarith [hsum]
  have hbior1 : lpv ⬝ᵥ rp = 1 := by
    simp only [lpv, rp, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]
    field_simp [hd, hpe]; linarith [hdiff]
  have hbior2 : lmv ⬝ᵥ rm = 1 := by
    simp only [lmv, rm, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]
    field_simp [hd, hpe]; linarith [hdiff]
  have hbior3 : lpv ⬝ᵥ rm = 0 := by
    simp only [lpv, rm, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]
    field_simp [hd, hpe]; ring
  have hbior4 : lmv ⬝ᵥ rp = 0 := by
    simp only [lmv, rp, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]
    field_simp [hd, hpe]; ring
  refine ⟨hrp, hrm, hlpv, hlmv, hbior1, hbior2, hbior3, hbior4, ?_⟩
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, one_smul, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.one_apply, Matrix.add_apply, Matrix.vecMulVec_apply, rp, rm, lpv, lmv,
        Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero, cons_val_zero,
        cons_val_one, cons_val_fin_one] <;>
      field_simp [hd, hpe]
    · linarith [hdiff]
    · ring
    · ring
    · linarith [hdiff]
  | succ m ih =>
    rw [pow_succ', ih, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    have hmp : M * Matrix.vecMulVec rp lpv = lp • Matrix.vecMulVec rp lpv := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
      calc ∑ k : Fin 2, M i k * (rp k * lpv j)
          = (∑ k : Fin 2, M i k * rp k) * lpv j := by simp only [Fin.sum_univ_two]; ring
        _ = (M *ᵥ rp) i * lpv j := rfl
        _ = (lp * rp i) * lpv j := by rw [hrp]; rfl
        _ = lp * (rp i * lpv j) := by ring
    have hmm : M * Matrix.vecMulVec rm lmv = lm • Matrix.vecMulVec rm lmv := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
      calc ∑ k : Fin 2, M i k * (rm k * lmv j)
          = (∑ k : Fin 2, M i k * rm k) * lmv j := by simp only [Fin.sum_univ_two]; ring
        _ = (M *ᵥ rm) i * lmv j := rfl
        _ = (lm * rm i) * lmv j := by rw [hrm]; rfl
        _ = lm * (rm i * lmv j) := by ring
    rw [hmp, hmm, smul_smul, smul_smul, pow_succ', pow_succ', mul_comm lp, mul_comm lm]

/-- Closed-form spectral moment generating function `Z_{2,n}(s)`, including the factor `√Δ`
multiplying `(2 - p - q + √Δ)^n`. -/
noncomputable def twoStateSpectralMGF (p q s : ℝ) (n : ℕ) : ℝ :=
  let Δ := twoStateDiscriminant p q s
  (1 / (2 ^ (n + 1) * Real.sqrt Δ)) *
    (((1 - 2 * Real.exp s) * p - q) *
        ((2 - p - q - Real.sqrt Δ) ^ n - (2 - p - q + Real.sqrt Δ) ^ n) +
      Real.sqrt Δ * ((2 - p - q - Real.sqrt Δ) ^ n + (2 - p - q + Real.sqrt Δ) ^ n))

theorem twoStateSpectralMGF_def (p q s : ℝ) (n : ℕ) :
    twoStateSpectralMGF p q s n =
      let Δ := twoStateDiscriminant p q s
      (1 / (2 ^ (n + 1) * Real.sqrt Δ)) *
        (((1 - 2 * Real.exp s) * p - q) *
            ((2 - p - q - Real.sqrt Δ) ^ n - (2 - p - q + Real.sqrt Δ) ^ n) +
          Real.sqrt Δ * ((2 - p - q - Real.sqrt Δ) ^ n + (2 - p - q + Real.sqrt Δ) ^ n)) :=
  rfl

lemma twoStateSpectralMGF_eq_linear_comb {p q s : ℝ}
    (hΔ : 0 < twoStateDiscriminant p q s) (n : ℕ) :
    twoStateSpectralMGF p q s n =
      ((1 / 2) - ((1 - 2 * Real.exp s) * p - q) /
          (2 * Real.sqrt (twoStateDiscriminant p q s))) *
        twoStateLambdaPlus p q s ^ n +
      ((1 / 2) + ((1 - 2 * Real.exp s) * p - q) /
          (2 * Real.sqrt (twoStateDiscriminant p q s))) *
        twoStateLambdaMinus p q s ^ n := by
  have hsqrt : Real.sqrt (twoStateDiscriminant p q s) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  rw [twoStateSpectralMGF_def, twoStateLambdaPlus_def, twoStateLambdaMinus_def]
  dsimp only
  rw [div_pow, div_pow]
  have h2pow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
  rw [h2pow]
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [hsqrt, h2n]
  ring

/-- `twoStateSpectralMGF p q s` satisfies the second-order characteristic recurrence of `Π_s`. -/
theorem twoStateSpectralMGF_recurrence {p q s : ℝ} (hΔ : 0 < twoStateDiscriminant p q s)
    (n : ℕ) :
    twoStateSpectralMGF p q s (n + 2) =
      (2 - p - q) * twoStateSpectralMGF p q s (n + 1) -
        (1 - p - q + p * q - p * q * Real.exp s) * twoStateSpectralMGF p q s n := by
  rw [twoStateSpectralMGF_eq_linear_comb hΔ (n + 2),
    twoStateSpectralMGF_eq_linear_comb hΔ (n + 1),
    twoStateSpectralMGF_eq_linear_comb hΔ n]
  have hp2 : twoStateLambdaPlus p q s ^ (n + 2) =
      twoStateLambdaPlus p q s ^ 2 * twoStateLambdaPlus p q s ^ n := by ring
  have hm2 : twoStateLambdaMinus p q s ^ (n + 2) =
      twoStateLambdaMinus p q s ^ 2 * twoStateLambdaMinus p q s ^ n := by ring
  have hp1 : twoStateLambdaPlus p q s ^ (n + 1) =
      twoStateLambdaPlus p q s * twoStateLambdaPlus p q s ^ n := by ring
  have hm1 : twoStateLambdaMinus p q s ^ (n + 1) =
      twoStateLambdaMinus p q s * twoStateLambdaMinus p q s ^ n := by ring
  rw [hp2, hm2, hp1, hm1, twoStateLambdaPlus_sq hΔ.le, twoStateLambdaMinus_sq hΔ.le]
  ring

private noncomputable def tiltedEndpointWeight (p q s : ℝ) : ℕ → Fin 2 → Fin 2 → ℝ
  | 0, i, j => if i = j then 1 else 0
  | n + 1, i, j =>
    ∑ k : Fin 2, tiltedEndpointWeight p q s n i k *
      tiltedMatrix (twoStateMatrix p q) (twoStateTilt s) k j

private lemma sum_paths_eq_tiltedEndpointWeight (p q s : ℝ) (n : ℕ) (i j : Fin 2) :
    (∑ X ∈ Finset.univ.filter
        (fun X : Fin (n + 1) → Fin 2 ↦ X 0 = i ∧ X (Fin.last n) = j),
      ∏ ℓ : Fin n,
        tiltedMatrix (twoStateMatrix p q) (twoStateTilt s) (X ℓ.castSucc) (X ℓ.succ)) =
      tiltedEndpointWeight p q s n i j := by
  induction n generalizing j with
  | zero =>
    simp only [tiltedEndpointWeight]
    by_cases hij : i = j
    · subst hij
      have huniq : (Finset.univ.filter
          (fun X : Fin 1 → Fin 2 ↦ X 0 = i ∧ X (Fin.last 0) = i)) = {fun _ ↦ i} := by
        ext X
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨h0, _⟩ ↦ funext fun x ↦ by fin_cases x; exact h0,
          fun h ↦ ⟨congrFun h 0, congrFun h 0⟩⟩
      rw [huniq]; simp
    · have hemp : (Finset.univ.filter
          (fun X : Fin 1 → Fin 2 ↦ X 0 = i ∧ X (Fin.last 0) = j)) = ∅ := by
        ext X
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h0, hj⟩
        exact hij (h0.symm.trans hj)
      rw [hemp]; simp [hij]
  | succ n ih =>
    let M := tiltedMatrix (twoStateMatrix p q) (twoStateTilt s)
    let splitFn : (Fin (n + 2) → Fin 2) → (Fin (n + 1) → Fin 2) × Fin 2 :=
      fun X ↦ (fun ℓ ↦ X ℓ.castSucc, X (Fin.last (n + 1)))
    have hsum_equiv :
        (∑ X ∈ Finset.univ.filter
            (fun X : Fin (n + 2) → Fin 2 ↦ X 0 = i ∧ X (Fin.last (n + 1)) = j),
          ∏ ℓ : Fin (n + 1), M (X ℓ.castSucc) (X ℓ.succ)) =
        ∑ p' ∈ Finset.univ.filter
            (fun p' : (Fin (n + 1) → Fin 2) × Fin 2 ↦ p'.1 0 = i ∧ p'.2 = j),
          (∏ ℓ : Fin n, M (p'.1 ℓ.castSucc) (p'.1 ℓ.succ)) * M (p'.1 (Fin.last n)) p'.2 := by
      refine Finset.sum_nbij splitFn (fun X hX ↦ ?_) (fun X₁ _ X₂ _ h ↦ ?_)
        (fun p' hp' ↦ ?_) (fun X _ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitFn] at hX ⊢
        exact ⟨hX.1, hX.2⟩
      · have h1 : (fun ℓ : Fin (n + 1) ↦ X₁ ℓ.castSucc) = fun ℓ ↦ X₂ ℓ.castSucc :=
          (Prod.ext_iff.mp h).1
        have h2 : X₁ (Fin.last (n + 1)) = X₂ (Fin.last (n + 1)) := (Prod.ext_iff.mp h).2
        refine funext fun ℓ ↦ ?_
        exact Fin.lastCases h2 (fun r ↦ congrFun h1 r) ℓ
      · refine ⟨@Fin.snoc (n + 1) (fun _ ↦ Fin 2) p'.1 p'.2, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · change @Fin.snoc (n + 1) (fun _ ↦ Fin 2) p'.1 p'.2 (0 : Fin (n + 1)).castSucc = i
            rw [@Fin.snoc_castSucc (n + 1) (fun _ ↦ Fin 2)]
            exact hp'.1
          · exact (@Fin.snoc_last (n + 1) (fun _ ↦ Fin 2) p'.2 p'.1).trans hp'.2
        · refine Prod.ext (funext fun r ↦ ?_) ?_
          · exact @Fin.snoc_castSucc (n + 1) (fun _ ↦ Fin 2) p'.2 p'.1 r
          · exact @Fin.snoc_last (n + 1) (fun _ ↦ Fin 2) p'.2 p'.1
      · rw [Fin.prod_univ_castSucc]; rfl
    rw [hsum_equiv]
    have hprod_filter :
        (Finset.univ.filter
          (fun p' : (Fin (n + 1) → Fin 2) × Fin 2 ↦ p'.1 0 = i ∧ p'.2 = j)) =
        (Finset.univ.filter (fun X' : Fin (n + 1) → Fin 2 ↦ X' 0 = i)) ×ˢ {j} := by
      ext ⟨X', y⟩; simp [eq_comm]
    rw [hprod_filter, Finset.sum_product]
    simp_rw [Finset.sum_singleton]
    have hfiber :
        (Finset.univ.filter (fun X' : Fin (n + 1) → Fin 2 ↦ X' 0 = i)) =
        Finset.univ.biUnion (fun k : Fin 2 ↦
          Finset.univ.filter (fun X' : Fin (n + 1) → Fin 2 ↦ X' 0 = i ∧ X' (Fin.last n) = k)) := by
      ext X'; simp
    rw [hfiber, Finset.sum_biUnion]
    · simp only [tiltedEndpointWeight, M]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← ih k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun X' hX' ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX'
      rw [hX'.2]
    · intro k₁ _ k₂ _ hne
      refine Finset.disjoint_left.mpr fun X' h1 h2 ↦ hne ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1.2.symm.trans h2.2

/-- Partition of `trajMGF` for the two-state model into cycle trajectories (`X_n = 0`) and
path trajectories (`X_n = 1`). -/
theorem twoState_trajMGF_eq_sum_cycles_add_paths (p q s : ℝ) (n : ℕ) :
    trajMGF twoStateInit0 (twoStateMatrix p q) (twoStateTilt s) n =
      (∑ X ∈ Finset.univ.filter (fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 0 ∧ X (Fin.last n) = 0),
        pathProb twoStateInit0 (tiltedMatrix (twoStateMatrix p q) (twoStateTilt s)) X) +
      (∑ X ∈ Finset.univ.filter (fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 0 ∧ X (Fin.last n) = 1),
        pathProb twoStateInit0 (tiltedMatrix (twoStateMatrix p q) (twoStateTilt s)) X) := by
  rw [trajMGF_eq_sum_pathProb_tilted]
  let M := tiltedMatrix (twoStateMatrix p q) (twoStateTilt s)
  have hpart : (Finset.univ : Finset (Fin (n + 1) → Fin 2)) =
      (Finset.univ.filter fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 0 ∧ X (Fin.last n) = 0) ∪
      (Finset.univ.filter fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 0 ∧ X (Fin.last n) = 1) ∪
      (Finset.univ.filter fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 1) := by
    ext X
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    generalize X 0 = a0
    generalize X (Fin.last n) = a1
    fin_cases a0 <;> fin_cases a1 <;> simp
  have hdisj12 : Disjoint
      (Finset.univ.filter fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 0 ∧ X (Fin.last n) = 0)
      (Finset.univ.filter fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 0 ∧ X (Fin.last n) = 1) := by
    refine Finset.disjoint_left.mpr fun X h1 h2 ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact zero_ne_one (h1.2.symm.trans h2.2)
  have hdisj123 : Disjoint
      ((Finset.univ.filter fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 0 ∧ X (Fin.last n) = 0) ∪
       (Finset.univ.filter fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 0 ∧ X (Fin.last n) = 1))
      (Finset.univ.filter fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 1) := by
    refine Finset.disjoint_left.mpr fun X h1 h2 ↦ ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1 <;> exact zero_ne_one (h1.1.symm.trans h2)
  have hzero :
      (∑ X ∈ Finset.univ.filter (fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 1),
        pathProb twoStateInit0 M X) = 0 := by
    refine Finset.sum_eq_zero fun X hX ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
    simp [pathProb_def, twoStateInit0_apply, hX]
  conv_lhs => rw [hpart, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
  rw [show ∑ X ∈ Finset.univ.filter (fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 1),
      pathProb twoStateInit0 (tiltedMatrix (twoStateMatrix p q) (twoStateTilt s)) X = 0 from hzero,
    add_zero]

private lemma twoState_trajMGF_eq_tiltedEndpointWeight (p q s : ℝ) (n : ℕ) :
    trajMGF twoStateInit0 (twoStateMatrix p q) (twoStateTilt s) n =
      tiltedEndpointWeight p q s n 0 0 + tiltedEndpointWeight p q s n 0 1 := by
  rw [twoState_trajMGF_eq_sum_cycles_add_paths]
  let M := tiltedMatrix (twoStateMatrix p q) (twoStateTilt s)
  have h00 :
      (∑ X ∈ Finset.univ.filter (fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 0 ∧ X (Fin.last n) = 0),
        pathProb twoStateInit0 M X) = tiltedEndpointWeight p q s n 0 0 := by
    rw [← sum_paths_eq_tiltedEndpointWeight p q s n 0 0]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
    simp [pathProb_def, twoStateInit0_apply, hX.1, M]
  have h01 :
      (∑ X ∈ Finset.univ.filter (fun X : Fin (n + 1) → Fin 2 ↦ X 0 = 0 ∧ X (Fin.last n) = 1),
        pathProb twoStateInit0 M X) = tiltedEndpointWeight p q s n 0 1 := by
    rw [← sum_paths_eq_tiltedEndpointWeight p q s n 0 1]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
    simp [pathProb_def, twoStateInit0_apply, hX.1, M]
  rw [h00, h01]

private lemma tiltedEndpointWeight_recurrence (p q s : ℝ) (n : ℕ) (i j : Fin 2) :
    tiltedEndpointWeight p q s (n + 2) i j =
      (2 - p - q) * tiltedEndpointWeight p q s (n + 1) i j -
        (1 - p - q + p * q - p * q * Real.exp s) * tiltedEndpointWeight p q s n i j := by
  simp only [tiltedEndpointWeight, Fin.sum_univ_two, tiltedMatrix_apply, twoStateMatrix_apply,
    twoStateTilt_apply, ↓reduceIte, one_ne_zero, zero_ne_one, and_true, and_false,
    Real.exp_zero, mul_one]
  fin_cases j <;> simp <;> ring

/-- Exact equivalence between the finite-time trajectory moment generating function `trajMGF` and
the closed-form spectral formula `twoStateSpectralMGF` for all `n : ℕ` whenever
`twoStateDiscriminant p q s > 0`. -/
theorem twoState_trajMGF_eq_spectral {p q s : ℝ} (hΔ : 0 < twoStateDiscriminant p q s)
    (n : ℕ) :
    trajMGF twoStateInit0 (twoStateMatrix p q) (twoStateTilt s) n =
      twoStateSpectralMGF p q s n := by
  have hsqrt : Real.sqrt (twoStateDiscriminant p q s) ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [twoState_trajMGF_eq_tiltedEndpointWeight, tiltedEndpointWeight, tiltedEndpointWeight,
      twoStateSpectralMGF_def]
    dsimp only
    simp only [↓reduceIte, zero_ne_one, add_zero, pow_zero, sub_self, mul_zero, zero_add]
    field_simp [hsqrt]
    ring
  | one =>
    rw [twoState_trajMGF_eq_tiltedEndpointWeight]
    simp only [tiltedEndpointWeight, Fin.sum_univ_two, tiltedMatrix_apply, twoStateMatrix_apply,
      twoStateTilt_apply, ↓reduceIte, one_ne_zero, zero_ne_one, and_true, and_false,
      Real.exp_zero, mul_one, twoStateSpectralMGF_def, pow_one]
    have h2 : (2 : ℝ) ^ (1 + 1) = 4 := by norm_num
    rw [h2]
    field_simp [hsqrt]
    ring
  | more n ih0 ih1 =>
    rw [twoState_trajMGF_eq_tiltedEndpointWeight,
      tiltedEndpointWeight_recurrence p q s n 0 0,
      tiltedEndpointWeight_recurrence p q s n 0 1,
      twoStateSpectralMGF_recurrence hΔ n, ← ih0, ← ih1,
      twoState_trajMGF_eq_tiltedEndpointWeight,
      twoState_trajMGF_eq_tiltedEndpointWeight]
    ring

/-- Scaled cumulant generating function `λ(s) = log Λ_+(s)` of the two-state model. -/
noncomputable def twoStateSCGF (p q s : ℝ) : ℝ :=
  Real.log (twoStateLambdaPlus p q s)

theorem twoStateSCGF_def (p q s : ℝ) :
    twoStateSCGF p q s = Real.log (twoStateLambdaPlus p q s) :=
  rfl

/-- For `0 < p` and `0 < q`, `twoStateSCGF p q s` equals `log (spectralBound Π_s)`. -/
theorem twoStateSCGF_eq_log_spectralBound {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (s : ℝ) :
    twoStateSCGF p q s =
      Real.log (spectralBound (tiltedMatrix (twoStateMatrix p q) (twoStateTilt s))) := by
  have hdom := twoStateTiltedMatrix_isDominantEigenvalue hp hq s
  rw [twoStateSCGF_def, hdom.isWeaklyDominantEigenvalue.spectralBound_eq]

/-- Large-deviation limit theorem: for an ergodic two-state Markov chain
(`0 < p ≤ 1`, `0 < q ≤ 1`, with `p < 1 ∨ q < 1` ensuring aperiodicity),
`lim_{n → ∞} n⁻¹ log Z_{2,n}(s) = λ(s)`. -/
theorem twoState_tendsto_scgf {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (haper : p < 1 ∨ q < 1) (s : ℝ) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (trajMGF twoStateInit0 (twoStateMatrix p q)
        (twoStateTilt s) n))
      atTop (nhds (twoStateSCGF p q s)) := by
  have hΔ : 0 < twoStateDiscriminant p q s := twoStateDiscriminant_pos hp0 hq0 s
  have hsqrt_pos : 0 < Real.sqrt (twoStateDiscriminant p q s) := Real.sqrt_pos.mpr hΔ
  have hΛp_pos : 0 < twoStateLambdaPlus p q s :=
    twoStateLambdaPlus_pos hp0.le hp1 hq0.le hq1 s
  have h2pq : 0 < 2 - p - q := by rcases haper with h | h <;> linarith
  have hratio_abs : |twoStateLambdaMinus p q s / twoStateLambdaPlus p q s| < 1 := by
    rw [abs_div, abs_of_pos hΛp_pos, div_lt_one hΛp_pos, abs_lt]
    rw [twoStateLambdaMinus_def, twoStateLambdaPlus_def]
    constructor <;> linarith
  have hpow0 : Tendsto (fun n : ℕ ↦ (twoStateLambdaMinus p q s / twoStateLambdaPlus p q s) ^ n)
      atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hratio_abs
  set d := Real.sqrt (twoStateDiscriminant p q s)
  set c_p : ℝ := (1 / 2) - ((1 - 2 * Real.exp s) * p - q) / (2 * d)
  set c_m : ℝ := (1 / 2) + ((1 - 2 * Real.exp s) * p - q) / (2 * d)
  have hcp_pos : 0 < c_p := by
    have hsq : |p - q| < d := by
      have h1 : |p - q| ^ 2 < twoStateDiscriminant p q s := by
        rw [sq_abs, twoStateDiscriminant_def]
        have hpos : 0 < 4 * p * q * Real.exp s := by positivity
        linarith
      exact Real.lt_sqrt_of_sq_lt h1
    have hpq : p - q < d := (abs_lt.mp hsq).2
    have hpe : 0 < 2 * p * Real.exp s := by positivity
    have hnum : 0 < d - ((1 - 2 * Real.exp s) * p - q) := by linarith
    have hc : c_p = (d - ((1 - 2 * Real.exp s) * p - q)) / (2 * d) := by
      simp only [c_p]; field_simp [hsqrt_pos.ne']
    rw [hc]
    exact div_pos hnum (by positivity)
  have hrescaled : Tendsto (fun n : ℕ ↦
      c_p + c_m * (twoStateLambdaMinus p q s / twoStateLambdaPlus p q s) ^ n)
      atTop (nhds c_p) := by
    simpa using tendsto_const_nhds.add (hpow0.const_mul c_m)
  have hlog_rescaled : Tendsto (fun n : ℕ ↦
      Real.log (c_p + c_m * (twoStateLambdaMinus p q s / twoStateLambdaPlus p q s) ^ n))
      atTop (nhds (Real.log c_p)) :=
    (Real.continuousAt_log hcp_pos.ne').tendsto.comp hrescaled
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have htail : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ * Real.log (c_p + c_m * (twoStateLambdaMinus p q s / twoStateLambdaPlus p q s) ^ n))
      atTop (nhds (0 * Real.log c_p)) :=
    hinv.mul hlog_rescaled
  rw [zero_mul] at htail
  have hlim : Tendsto (fun n : ℕ ↦
      twoStateSCGF p q s + (n : ℝ)⁻¹ *
        Real.log (c_p + c_m * (twoStateLambdaMinus p q s / twoStateLambdaPlus p q s) ^ n))
      atTop (nhds (twoStateSCGF p q s)) := by
    simpa using htail.const_add (twoStateSCGF p q s)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1, (hrescaled.eventually (Ioi_mem_nhds hcp_pos))]
    with n hn1 hpos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [twoState_trajMGF_eq_spectral hΔ n, twoStateSpectralMGF_eq_linear_comb hΔ n]
  have hfact : c_p * twoStateLambdaPlus p q s ^ n + c_m * twoStateLambdaMinus p q s ^ n =
      twoStateLambdaPlus p q s ^ n *
        (c_p + c_m * (twoStateLambdaMinus p q s / twoStateLambdaPlus p q s) ^ n) := by
    rw [div_pow]
    have hΛn : twoStateLambdaPlus p q s ^ n ≠ 0 := pow_ne_zero n hΛp_pos.ne'
    field_simp [hΛn]
  rw [hfact, Real.log_mul (pow_ne_zero n hΛp_pos.ne') hpos.ne', Real.log_pow, twoStateSCGF_def]
  field_simp [hn0]

end SpectralApproach

end

end Papers.arxiv_2201_00582
