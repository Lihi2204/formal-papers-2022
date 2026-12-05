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

public import PaperLib.Analysis.ODE.Floquet
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Mathieu's Equation, Monodromy Propagation, and Stability Trichotomy

This module formalizes Mathieu's equation, its fundamental and monodromy matrices, Wronskian
conservation, boundedness characterizations, eigenvalue configurations, Jordan linear growth,
trace stability trichotomy, and unmodulated explicit benchmarks from Section 2 (lines 116--232)
of Nassar, Norris, and Huang (`main.tex`, `arXiv:2211.06294v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_06294.IsDrivenOscillator`, `Papers.arxiv_2211_06294.IsMathieuSol`,
  `Papers.arxiv_2211_06294.isDrivenOscillator_rescale_iff`,
  `Papers.arxiv_2211_06294.isMathieuSol_invRescale_iff`.
* `Papers.arxiv_2211_06294.mathieuPot`, `Papers.arxiv_2211_06294.mathieuMatrix`,
  `Papers.arxiv_2211_06294.mathieuStateVec`, `Papers.arxiv_2211_06294.mathieuFund`,
  `Papers.arxiv_2211_06294.mathieuBasis1`, `Papers.arxiv_2211_06294.mathieuBasis2`,
  `Papers.arxiv_2211_06294.mathieuMonodromy`, `Papers.arxiv_2211_06294.mathieuWronskian`.
* `Papers.arxiv_2211_06294.IsMathieuStable`,
  `Papers.arxiv_2211_06294.isMathieuStable_iff_forward_bounded`,
  `Papers.arxiv_2211_06294.isMathieuStable_iff_period_bounded`,
  `Papers.arxiv_2211_06294.isMathieuStable_iff_monodromy_pow_bounded`.
* `Papers.arxiv_2211_06294.map_ofReal_pow_eq_of_diagonalizable`,
  `Papers.arxiv_2211_06294.pow_bounded_iff_norm_eq_one_of_diagonalizable`,
  `Papers.arxiv_2211_06294.unimodular_eigenvalue_configurations`,
  `Papers.arxiv_2211_06294.jordan_double_eigenvalue_linear_growth`.
* `Papers.arxiv_2211_06294.isMathieuStable_of_abs_trace_lt_two`,
  `Papers.arxiv_2211_06294.exists_exp_growth_of_two_lt_abs_trace`,
  `Papers.arxiv_2211_06294.not_isMathieuStable_of_two_lt_abs_trace`,
  `Papers.arxiv_2211_06294.isMathieuStable_iff_eq_one_of_trace_eq_two`,
  `Papers.arxiv_2211_06294.isMathieuStable_iff_linearIndependent_eigenvectors_of_trace_eq_two`,
  `Papers.arxiv_2211_06294.isMathieuStable_iff_eq_neg_one_of_trace_eq_neg_two`,
  `Papers.arxiv_2211_06294.isMathieuStable_iff_eigenvectors_of_trace_eq_neg_two`.
* `Papers.arxiv_2211_06294.mathieuFund_unmodulated_pos`,
  `Papers.arxiv_2211_06294.isMathieuStable_unmodulated_pos`,
  `Papers.arxiv_2211_06294.mathieuMonodromy_unmodulated_transition`,
  `Papers.arxiv_2211_06294.mathieuFund_zero_zero`,
  `Papers.arxiv_2211_06294.not_isMathieuStable_zero_zero`,
  `Papers.arxiv_2211_06294.mathieuFund_neg_one_zero`,
  `Papers.arxiv_2211_06294.not_isMathieuStable_neg_one_zero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.06294v1`), Section 2
(lines 116--232):

* Driven oscillator and dimensionless Mathieu equation (, lines 117--134):
  `IsDrivenOscillator`, `IsMathieuSol`, `isDrivenOscillator_rescale_iff`,
  `isMathieuSol_invRescale_iff`.
* Section 2.1, The monodromy matrix (lines 135--171): `mathieuPot`, `mathieuMatrix`,
  `mathieuStateVec`, `isMathieuSol_iff_hasDerivAt_mathieuStateVec`, `mathieuFund`,
  `mathieuBasis1`, `mathieuBasis2`, `mathieuStateVec_eq_linear_combination`,
  `mathieuStateVec_eq_mathieuFund_mulVec`, `mathieuMonodromy`, `mathieuStateVec_two_pi`,
  `IsMathieuSol.shift_two_pi`, `mathieuStateVec_four_pi`, `mathieuStateVec_two_pi_mul_nat`,
  `mem_spectrum_mathieuMonodromy_conj_iff`, `mathieuWronskian`, `hasDerivAt_mathieuWronskian`,
  `mathieuWronskian_eq_one`, `det_mathieuMonodromy`.
* Section 2.2, Stability (, ,
  lines 179--231): `IsMathieuStable`, `isMathieuStable_iff_forward_bounded`,
  `isMathieuStable_iff_period_bounded`, `isMathieuStable_iff_monodromy_pow_bounded`,
  `map_ofReal_pow_eq_of_diagonalizable`, `pow_bounded_iff_norm_eq_one_of_diagonalizable`,
  `unimodular_eigenvalue_configurations`, `jordan_double_eigenvalue_linear_growth`,
  `isMathieuStable_of_abs_trace_lt_two`, `not_isMathieuStable_of_two_lt_abs_trace`,
  `isMathieuStable_iff_eq_one_of_trace_eq_two`,
  `isMathieuStable_iff_eq_neg_one_of_trace_eq_neg_two`, `isMathieuStable_unmodulated_pos`,
  `mathieuMonodromy_unmodulated_transition`, `not_isMathieuStable_zero_zero`,
  `not_isMathieuStable_neg_one_zero`.

## Formalization Notes

Source discrepancies: None in this module.
-/

public section

open Set Polynomial
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2211_06294

/-! ### Driven Harmonic Oscillator and Dimensionless Rescaling -/

section Rescaling

/-- Undamped harmonic oscillator of mass `m` with stiffness `kBar + kMod * cos (ν * t)`. -/
def IsDrivenOscillator (m kBar kMod ν : ℝ) (uPhys pPhys : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt uPhys (pPhys t / m) t ∧
    HasDerivAt pPhys (-(kBar + kMod * Real.cos (ν * t)) * uPhys t) t

/-- Unapplied propositional definition of `IsDrivenOscillator`. -/
theorem isDrivenOscillator_def (m kBar kMod ν : ℝ) (uPhys pPhys : ℝ → ℝ) :
    IsDrivenOscillator m kBar kMod ν uPhys pPhys =
      ∀ t : ℝ, HasDerivAt uPhys (pPhys t / m) t ∧
        HasDerivAt pPhys (-(kBar + kMod * Real.cos (ν * t)) * uPhys t) t := by rfl

/-- Pointwise derivative characterization of `IsDrivenOscillator`. -/
@[simp, grind =] theorem isDrivenOscillator_iff (m kBar kMod ν : ℝ) (uPhys pPhys : ℝ → ℝ) :
    IsDrivenOscillator m kBar kMod ν uPhys pPhys ↔
      ∀ t : ℝ, HasDerivAt uPhys (pPhys t / m) t ∧
        HasDerivAt pPhys (-(kBar + kMod * Real.cos (ν * t)) * uPhys t) t := by rfl

/-- Dimensionless first-order Mathieu ODE system `u̇ = p`, `ṗ = -(δ + ε cos t) u`. -/
def IsMathieuSol (δ ε : ℝ) (u p : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt u (p t) t ∧ HasDerivAt p (-(δ + ε * Real.cos t) * u t) t

/-- Unapplied propositional definition of `IsMathieuSol`. -/
theorem isMathieuSol_def (δ ε : ℝ) (u p : ℝ → ℝ) :
    IsMathieuSol δ ε u p =
      ∀ t : ℝ, HasDerivAt u (p t) t ∧ HasDerivAt p (-(δ + ε * Real.cos t) * u t) t := by rfl

/-- Pointwise derivative characterization of `IsMathieuSol`. -/
@[simp, grind =] theorem isMathieuSol_iff (δ ε : ℝ) (u p : ℝ → ℝ) :
    IsMathieuSol δ ε u p ↔
      ∀ t : ℝ, HasDerivAt u (p t) t ∧ HasDerivAt p (-(δ + ε * Real.cos t) * u t) t := by rfl

/-- **Dimensionless rescaling equivalence** (`uPhys(t) = u(ν t) / (m ν)`, `pPhys(t) = p(ν t)`). -/
theorem isDrivenOscillator_rescale_iff {m kBar kMod ν : ℝ} (hm : m ≠ 0) (hν : ν ≠ 0)
    (u p : ℝ → ℝ) :
    IsDrivenOscillator m kBar kMod ν (fun t ↦ u (ν * t) / (m * ν)) (fun t ↦ p (ν * t)) ↔
      IsMathieuSol (kBar / (m * ν ^ 2)) (kMod / (m * ν ^ 2)) u p := by
  have hlin (t : ℝ) : HasDerivAt (fun s ↦ ν * s) ν t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul ν
  constructor
  · intro h τ
    obtain ⟨hu, hp⟩ := h (τ / ν)
    have hτ : ν * (τ / ν) = τ := mul_div_cancel₀ τ hν
    have hinv : HasDerivAt (fun r ↦ r / ν) (1 / ν) τ := (hasDerivAt_id τ).div_const ν
    have hu_raw := (hu.comp τ hinv).const_mul (m * ν)
    dsimp only [Function.comp_def] at hu_raw
    have hu_fn : (fun r ↦ m * ν * (u (ν * (r / ν)) / (m * ν))) = u := by
      ext r; rw [mul_div_cancel₀ r hν, mul_div_cancel₀ _ (mul_ne_zero hm hν)]
    rw [hu_fn] at hu_raw
    have hp_raw := hp.comp τ hinv
    dsimp only [Function.comp_def] at hp_raw
    have hp_fn : (fun r ↦ p (ν * (r / ν))) = p := by ext r; rw [mul_div_cancel₀ r hν]
    rw [hp_fn] at hp_raw
    exact ⟨hu_raw.congr_deriv (by rw [hτ]; field_simp [hm, hν]),
      hp_raw.congr_deriv (by rw [hτ]; field_simp [hm, hν])⟩
  · intro h t
    obtain ⟨hu, hp⟩ := h (ν * t)
    exact ⟨((hu.comp t (hlin t)).div_const (m * ν)).congr_deriv (by field_simp [hm, hν]),
      (hp.comp t (hlin t)).congr_deriv (by field_simp [hm, hν])⟩

/-- **Inverse dimensionless rescaling bijection** (`u(τ) = m ν uPhys(τ / ν)`,
`p(τ) = pPhys(τ / ν)`). -/
theorem isMathieuSol_invRescale_iff {m kBar kMod ν : ℝ} (hm : m ≠ 0) (hν : ν ≠ 0)
    (uPhys pPhys : ℝ → ℝ) :
    IsMathieuSol (kBar / (m * ν ^ 2)) (kMod / (m * ν ^ 2))
      (fun τ ↦ m * ν * uPhys (τ / ν)) (fun τ ↦ pPhys (τ / ν)) ↔
      IsDrivenOscillator m kBar kMod ν uPhys pPhys := by
  rw [← isDrivenOscillator_rescale_iff hm hν]
  have hu : (fun t ↦ m * ν * uPhys (ν * t / ν) / (m * ν)) = uPhys := by
    ext t; rw [mul_div_cancel_left₀ t hν, mul_div_cancel_left₀ _ (mul_ne_zero hm hν)]
  have hp : (fun t ↦ pPhys (ν * t / ν)) = pPhys := by ext t; rw [mul_div_cancel_left₀ t hν]
  rw [hu, hp]

end Rescaling

/-! ### Fundamental Matrix, Monodromy Matrix, Period Iteration, and Wronskian -/

section MonodromyAndWronskian

/-- Periodic Hill potential `q(t) = δ + ε * cos t` of Mathieu's equation. -/
noncomputable def mathieuPot (δ ε t : ℝ) : ℝ := δ + ε * Real.cos t

/-- Unapplied definition of `mathieuPot`. -/
theorem mathieuPot_def (δ ε : ℝ) : mathieuPot δ ε = fun t ↦ δ + ε * Real.cos t := by rfl

/-- Pointwise evaluation of `mathieuPot`. -/
@[simp, grind =] theorem mathieuPot_apply (δ ε t : ℝ) :
    mathieuPot δ ε t = δ + ε * Real.cos t := by rfl

/-- Periodicity of `mathieuPot δ ε` with period `2π`. -/
theorem periodic_mathieuPot (δ ε : ℝ) : Function.Periodic (mathieuPot δ ε) (2 * Real.pi) :=
  fun t ↦ by simp [mathieuPot_apply, Real.cos_add_two_pi]

/-- Continuity of `mathieuPot δ ε` on `ℝ`. -/
theorem continuous_mathieuPot (δ ε : ℝ) : Continuous (mathieuPot δ ε) :=
  continuous_const.add (continuous_const.mul Real.continuous_cos)

/-- Planar companion matrix `Matrix.hillCompanionMatrix (mathieuPot δ ε) t`. -/
noncomputable def mathieuMatrix (δ ε t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.hillCompanionMatrix (mathieuPot δ ε) t

/-- Unapplied definition of `mathieuMatrix`. -/
theorem mathieuMatrix_def (δ ε : ℝ) :
    mathieuMatrix δ ε = Matrix.hillCompanionMatrix (mathieuPot δ ε) := by rfl

/-- Entrywise evaluation of `mathieuMatrix`. -/
@[simp, grind =] theorem mathieuMatrix_apply (δ ε t : ℝ) (i j : Fin 2) :
    mathieuMatrix δ ε t i j =
      if i = 0 then (if j = 0 then 0 else 1) else
        (if j = 0 then -(δ + ε * Real.cos t) else 0) := by simp [mathieuMatrix_def]

/-- Zero trace of `mathieuMatrix δ ε t`. -/
@[simp, grind =] theorem trace_mathieuMatrix (δ ε t : ℝ) : (mathieuMatrix δ ε t).trace = 0 :=
  Matrix.trace_hillCompanionMatrix (mathieuPot δ ε) t

/-- Periodicity of `mathieuMatrix δ ε` with period `2π`. -/
theorem periodic_mathieuMatrix (δ ε : ℝ) : Function.Periodic (mathieuMatrix δ ε) (2 * Real.pi) :=
  Matrix.periodic_hillCompanionMatrix (periodic_mathieuPot δ ε)

/-- Continuity of `mathieuMatrix δ ε` on `ℝ`. -/
theorem continuous_mathieuMatrix (δ ε : ℝ) : Continuous (mathieuMatrix δ ε) :=
  Matrix.continuous_hillCompanionMatrix (continuous_mathieuPot δ ε)

/-- Phase-space state vector `φ(t) = ![u(t), p(t)]`. -/
def mathieuStateVec (u p : ℝ → ℝ) (t : ℝ) : Fin 2 → ℝ := ![u t, p t]

/-- Unapplied definition of `mathieuStateVec`. -/
theorem mathieuStateVec_def (u p : ℝ → ℝ) : mathieuStateVec u p = fun t ↦ ![u t, p t] := by rfl

/-- Pointwise evaluation of `mathieuStateVec`. -/
@[simp, grind =] theorem mathieuStateVec_apply (u p : ℝ → ℝ) (t : ℝ) :
    mathieuStateVec u p t = ![u t, p t] := by rfl

/-- Equivalence between `IsMathieuSol δ ε u p` and `φ̇(t) = mathieuMatrix δ ε t *ᵥ φ(t)`. -/
theorem isMathieuSol_iff_hasDerivAt_mathieuStateVec (δ ε : ℝ) (u p : ℝ → ℝ) :
    IsMathieuSol δ ε u p ↔
      ∀ t, HasDerivAt (mathieuStateVec u p) (mathieuMatrix δ ε t *ᵥ mathieuStateVec u p t) t := by
  have hmul (t : ℝ) : mathieuMatrix δ ε t *ᵥ mathieuStateVec u p t =
      ![p t, -(δ + ε * Real.cos t) * u t] := by
    ext i; revert i; rw [Fin.forall_fin_two]
    simp only [mathieuStateVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mathieuMatrix_apply, Fin.isValue, ↓reduceIte, zero_mul, one_mul, zero_add, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero]
    exact ⟨trivial, trivial⟩
  simp_rw [isMathieuSol_iff, hmul, hasDerivAt_pi, Fin.forall_fin_two, mathieuStateVec_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Fundamental matrix `Φ(t) = dysonSeriesLeft (mathieuMatrix δ ε) t`. -/
noncomputable def mathieuFund (δ ε t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.dysonSeriesLeft (mathieuMatrix δ ε) t

/-- Unapplied definition of `mathieuFund`. -/
theorem mathieuFund_def (δ ε : ℝ) :
    mathieuFund δ ε = TauCeti.dysonSeriesLeft (mathieuMatrix δ ε) := by rfl

/-- Initial value `Φ(0) = 1` of `mathieuFund`. -/
@[simp, grind =] theorem mathieuFund_zero (δ ε : ℝ) : mathieuFund δ ε 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero (mathieuMatrix δ ε)

/-- Continuity of `mathieuFund δ ε`. -/
theorem continuous_mathieuFund (δ ε : ℝ) : Continuous (mathieuFund δ ε) :=
  TauCeti.continuous_dysonSeriesLeft (continuous_mathieuMatrix δ ε)

/-- Matrix ODE `Φ̇(t) = mathieuMatrix δ ε t * Φ(t)`. -/
theorem hasDerivAt_mathieuFund (δ ε t : ℝ) :
    HasDerivAt (mathieuFund δ ε) (mathieuMatrix δ ε t * mathieuFund δ ε t) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft (continuous_mathieuMatrix δ ε) t

/-- Vector trajectory ODE for `t ↦ mathieuFund δ ε t *ᵥ v`. -/
theorem hasDerivAt_mathieuFund_mulVec (δ ε : ℝ) (v : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ mathieuFund δ ε s *ᵥ v)
      (mathieuMatrix δ ε t *ᵥ (mathieuFund δ ε t *ᵥ v)) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft_mulVec (continuous_mathieuMatrix δ ε) v t

/-- First canonical basis solution `Φ¹(t) = Φ(t) ![1, 0]` (`u(0) = 1, p(0) = 0`). -/
noncomputable def mathieuBasis1 (δ ε t : ℝ) : Fin 2 → ℝ := mathieuFund δ ε t *ᵥ ![1, 0]

/-- Unapplied definition of `mathieuBasis1`. -/
theorem mathieuBasis1_def (δ ε : ℝ) :
    mathieuBasis1 δ ε = fun t ↦ mathieuFund δ ε t *ᵥ ![1, 0] := by rfl

/-- Pointwise evaluation of `mathieuBasis1`. -/
@[simp, grind =] theorem mathieuBasis1_apply (δ ε t : ℝ) :
    mathieuBasis1 δ ε t = mathieuFund δ ε t *ᵥ ![1, 0] := by rfl

/-- Second canonical basis solution `Φ²(t) = Φ(t) ![0, 1]` (`u(0) = 0, p(0) = 1`). -/
noncomputable def mathieuBasis2 (δ ε t : ℝ) : Fin 2 → ℝ := mathieuFund δ ε t *ᵥ ![0, 1]

/-- Unapplied definition of `mathieuBasis2`. -/
theorem mathieuBasis2_def (δ ε : ℝ) :
    mathieuBasis2 δ ε = fun t ↦ mathieuFund δ ε t *ᵥ ![0, 1] := by rfl

/-- Pointwise evaluation of `mathieuBasis2`. -/
@[simp, grind =] theorem mathieuBasis2_apply (δ ε t : ℝ) :
    mathieuBasis2 δ ε t = mathieuFund δ ε t *ᵥ ![0, 1] := by rfl

/-- Initial state `Φ¹(0) = ![1, 0]` of the first canonical basis solution. -/
theorem mathieuBasis1_at_zero (δ ε : ℝ) : mathieuBasis1 δ ε 0 = ![1, 0] := by simp

/-- Initial state `Φ²(0) = ![0, 1]` of the second canonical basis solution. -/
theorem mathieuBasis2_at_zero (δ ε : ℝ) : mathieuBasis2 δ ε 0 = ![0, 1] := by simp

/-- First column identity `Φ(t)_{i, 0} = Φ¹_i(t)`. -/
theorem mathieuFund_col_zero (δ ε t : ℝ) (i : Fin 2) :
    mathieuFund δ ε t i 0 = mathieuBasis1 δ ε t i := by
  simp only [mathieuBasis1_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]

/-- Second column identity `Φ(t)_{i, 1} = Φ²_i(t)`. -/
theorem mathieuFund_col_one (δ ε t : ℝ) (i : Fin 2) :
    mathieuFund δ ε t i 1 = mathieuBasis2 δ ε t i := by
  simp only [mathieuBasis2_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add]

/-- The components of `mathieuBasis1 δ ε` solve Mathieu's equation with initial state `![1, 0]`. -/
theorem isMathieuSol_mathieuBasis1 (δ ε : ℝ) :
    IsMathieuSol δ ε (fun t ↦ mathieuBasis1 δ ε t 0) (fun t ↦ mathieuBasis1 δ ε t 1) := by
  rw [isMathieuSol_iff_hasDerivAt_mathieuStateVec]
  have heq : mathieuStateVec (fun t ↦ mathieuBasis1 δ ε t 0) (fun t ↦ mathieuBasis1 δ ε t 1) =
      mathieuBasis1 δ ε := by ext t i; revert i; rw [Fin.forall_fin_two]; exact ⟨rfl, rfl⟩
  rw [heq]; exact hasDerivAt_mathieuFund_mulVec δ ε ![1, 0]

/-- The components of `mathieuBasis2 δ ε` solve Mathieu's equation with initial state `![0, 1]`. -/
theorem isMathieuSol_mathieuBasis2 (δ ε : ℝ) :
    IsMathieuSol δ ε (fun t ↦ mathieuBasis2 δ ε t 0) (fun t ↦ mathieuBasis2 δ ε t 1) := by
  rw [isMathieuSol_iff_hasDerivAt_mathieuStateVec]
  have heq : mathieuStateVec (fun t ↦ mathieuBasis2 δ ε t 0) (fun t ↦ mathieuBasis2 δ ε t 1) =
      mathieuBasis2 δ ε := by ext t i; revert i; rw [Fin.forall_fin_two]; exact ⟨rfl, rfl⟩
  rw [heq]; exact hasDerivAt_mathieuFund_mulVec δ ε ![0, 1]

/-- **Fundamental-matrix propagation**: `φ(t) = Φ(t) φ(0)` for every Mathieu solution. -/
theorem mathieuStateVec_eq_mathieuFund_mulVec {δ ε : ℝ} {u p : ℝ → ℝ}
    (h : IsMathieuSol δ ε u p) (t : ℝ) :
    mathieuStateVec u p t = mathieuFund δ ε t *ᵥ mathieuStateVec u p 0 :=
  TauCeti.eq_dysonSeriesLeft_mulVec (continuous_mathieuMatrix δ ε)
    ((isMathieuSol_iff_hasDerivAt_mathieuStateVec δ ε u p).1 h) t

/-- **Superposition identity**: `φ(t) = u(0) • Φ¹(t) + p(0) • Φ²(t)`. -/
theorem mathieuStateVec_eq_linear_combination {δ ε : ℝ} {u p : ℝ → ℝ}
    (h : IsMathieuSol δ ε u p) (t : ℝ) :
    mathieuStateVec u p t = u 0 • mathieuBasis1 δ ε t + p 0 • mathieuBasis2 δ ε t := by
  rw [mathieuStateVec_eq_mathieuFund_mulVec h t]
  have h0 : mathieuStateVec u p 0 = u 0 • ![1, 0] + p 0 • ![0, 1] := by
    ext i; revert i; rw [Fin.forall_fin_two]; simp
  rw [h0, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← mathieuBasis1_apply,
    ← mathieuBasis2_apply]

/-- Monodromy matrix `M = Φ(2π)` propagating initial conditions across one period `2π`. -/
noncomputable def mathieuMonodromy (δ ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mathieuFund δ ε (2 * Real.pi)

/-- Unapplied definition of `mathieuMonodromy`. -/
theorem mathieuMonodromy_def (δ ε : ℝ) :
    mathieuMonodromy δ ε = mathieuFund δ ε (2 * Real.pi) := by rfl

/-- Identification of `(mathieuMonodromy δ ε).trace` with `TauCeti.hillDiscriminant`. -/
theorem trace_mathieuMonodromy_eq_hillDiscriminant (δ ε : ℝ) :
    (mathieuMonodromy δ ε).trace = TauCeti.hillDiscriminant (mathieuMatrix δ ε) (2 * Real.pi) := by
  rw [mathieuMonodromy_def, mathieuFund_def, TauCeti.hillDiscriminant_def]

/-- Single-period propagation `φ(2π) = M φ(0)`. -/
theorem mathieuStateVec_two_pi {δ ε : ℝ} {u p : ℝ → ℝ} (h : IsMathieuSol δ ε u p) :
    mathieuStateVec u p (2 * Real.pi) = mathieuMonodromy δ ε *ᵥ mathieuStateVec u p 0 :=
  mathieuStateVec_eq_mathieuFund_mulVec h (2 * Real.pi)

/-- **Period-shift invariance**: `t ↦ (u (t + 2π), p (t + 2π))` solves Mathieu's equation. -/
theorem IsMathieuSol.shift_two_pi {δ ε : ℝ} {u p : ℝ → ℝ} (h : IsMathieuSol δ ε u p) :
    IsMathieuSol δ ε (fun t ↦ u (t + 2 * Real.pi)) (fun t ↦ p (t + 2 * Real.pi)) := fun t ↦
  ⟨(h (t + 2 * Real.pi)).1.comp_add_const t (2 * Real.pi), by
    simpa only [Real.cos_add_two_pi] using (h (t + 2 * Real.pi)).2.comp_add_const t (2 * Real.pi)⟩

/-- Fundamental-matrix `n`-period shift identity `Φ(t + 2π n) = Φ(t) M^n`. -/
theorem mathieuFund_add_two_pi_mul_nat (δ ε t : ℝ) (n : ℕ) :
    mathieuFund δ ε (t + 2 * Real.pi * n) = mathieuFund δ ε t * mathieuMonodromy δ ε ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hs : t + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) = (t + 2 * Real.pi * k) + 2 * Real.pi := by
      push_cast; ring
    rw [hs, mathieuFund_def, TauCeti.dysonSeriesLeft_add_of_periodic
      (continuous_mathieuMatrix δ ε) (periodic_mathieuMatrix δ ε), ← mathieuFund_def,
      ← mathieuMonodromy_def, ih, pow_succ, Matrix.mul_assoc]

/-- Two-period iteration `φ(4π) = M^2 φ(0)`. -/
theorem mathieuStateVec_four_pi {δ ε : ℝ} {u p : ℝ → ℝ} (h : IsMathieuSol δ ε u p) :
    mathieuStateVec u p (4 * Real.pi) = (mathieuMonodromy δ ε ^ 2) *ᵥ mathieuStateVec u p 0 := by
  rw [mathieuStateVec_eq_mathieuFund_mulVec h (4 * Real.pi),
    show (4 : ℝ) * Real.pi = 0 + 2 * Real.pi * (2 : ℕ) by push_cast; ring,
    mathieuFund_add_two_pi_mul_nat, mathieuFund_zero, Matrix.one_mul]

/-- Multi-period iteration `φ(2π n) = M^n φ(0)` for all `n : ℕ`. -/
theorem mathieuStateVec_two_pi_mul_nat {δ ε : ℝ} {u p : ℝ → ℝ} (h : IsMathieuSol δ ε u p)
    (n : ℕ) :
    mathieuStateVec u p (2 * Real.pi * n) =
      (mathieuMonodromy δ ε ^ n) *ᵥ mathieuStateVec u p 0 := by
  rw [mathieuStateVec_eq_mathieuFund_mulVec h (2 * Real.pi * n),
    show (2 * Real.pi * n : ℝ) = 0 + 2 * Real.pi * n by ring,
    mathieuFund_add_two_pi_mul_nat, mathieuFund_zero, Matrix.one_mul]

/-- **Complex-conjugate eigenvalue pairing** of `mathieuMonodromy δ ε`. -/
theorem mem_spectrum_mathieuMonodromy_conj_iff (δ ε : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((mathieuMonodromy δ ε).map Complex.ofReal) ↔
      starRingEnd ℂ μ ∈ spectrum ℂ ((mathieuMonodromy δ ε).map Complex.ofReal) := by
  set M := mathieuMonodromy δ ε
  have hchar : (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map M Complex.ofRealHom
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly, hchar,
    Polynomial.IsRoot.def, Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval_map]
  have hstar : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext x; simp [Complex.conj_ofReal]
  have hconj : Polynomial.eval₂ Complex.ofRealHom (starRingEnd ℂ μ) M.charpoly =
      starRingEnd ℂ (Polynomial.eval₂ Complex.ofRealHom μ M.charpoly) := by
    rw [Polynomial.hom_eval₂, hstar]
  rw [hconj, map_eq_zero]

/-- Wronskian `W(t) = det Φ(t)` of Mathieu's equation. -/
noncomputable def mathieuWronskian (δ ε t : ℝ) : ℝ := (mathieuFund δ ε t).det

/-- Unapplied definition of `mathieuWronskian`. -/
theorem mathieuWronskian_def (δ ε : ℝ) :
    mathieuWronskian δ ε = fun t ↦ (mathieuFund δ ε t).det := by rfl

/-- Pointwise evaluation of `mathieuWronskian`. -/
@[simp, grind =] theorem mathieuWronskian_apply (δ ε t : ℝ) :
    mathieuWronskian δ ε t = (mathieuFund δ ε t).det := by rfl

/-- Determinant expansion `W(t) = u¹(t) p²(t) - p¹(t) u²(t)` in terms of the basis solutions. -/
theorem mathieuWronskian_eq_basis (δ ε t : ℝ) :
    mathieuWronskian δ ε t =
      mathieuBasis1 δ ε t 0 * mathieuBasis2 δ ε t 1 -
        mathieuBasis1 δ ε t 1 * mathieuBasis2 δ ε t 0 := by
  rw [mathieuWronskian_apply, Matrix.det_fin_two, mathieuFund_col_zero, mathieuFund_col_one,
    mathieuFund_col_zero, mathieuFund_col_one]
  ring

/-- Identification of `mathieuWronskian` with `TauCeti.scalarWronskian`. -/
theorem mathieuWronskian_eq_scalarWronskian (δ ε t : ℝ) :
    mathieuWronskian δ ε t =
      TauCeti.scalarWronskian (fun s ↦ mathieuBasis1 δ ε s 0) (fun s ↦ mathieuBasis1 δ ε s 1)
        (fun s ↦ mathieuBasis2 δ ε s 0) (fun s ↦ mathieuBasis2 δ ε s 1) t := by
  rw [mathieuWronskian_eq_basis, TauCeti.scalarWronskian_apply]

/-- Zero time derivative `Ẇ(t) = 0` of the Mathieu Wronskian. -/
theorem hasDerivAt_mathieuWronskian (δ ε t : ℝ) : HasDerivAt (mathieuWronskian δ ε) 0 t := by
  have h := Matrix.hasDerivAt_det_of_mul_left (A := mathieuMatrix δ ε) (X := mathieuFund δ ε)
    (hasDerivAt_mathieuFund δ ε t)
  rwa [trace_mathieuMatrix, zero_mul] at h

/-- **Wronskian conservation**: `W(t) = 1` for all `t : ℝ`. -/
theorem mathieuWronskian_eq_one (δ ε t : ℝ) : mathieuWronskian δ ε t = 1 := by
  have hd := fun s ↦ hasDerivAt_mathieuWronskian δ ε s
  simpa only [mathieuWronskian_apply, mathieuFund_zero, Matrix.det_one] using
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Unimodularity `det Φ(t) = 1` of `mathieuFund`. -/
@[simp, grind =] theorem det_mathieuFund (δ ε t : ℝ) : (mathieuFund δ ε t).det = 1 :=
  mathieuWronskian_eq_one δ ε t

/-- Unimodularity `det M = 1` of `mathieuMonodromy`. -/
@[simp, grind =] theorem det_mathieuMonodromy (δ ε : ℝ) : (mathieuMonodromy δ ε).det = 1 :=
  det_mathieuFund δ ε (2 * Real.pi)

end MonodromyAndWronskian

/-! ### Stability Characterizations, Eigenvalue Regimes, and Jordan Linear Growth -/

section StabilityAndJordan

/-- Stability of Mathieu's equation: every global solution trajectory is bounded on `ℝ`. -/
def IsMathieuStable (δ ε : ℝ) : Prop :=
  ∀ u p : ℝ → ℝ, IsMathieuSol δ ε u p → ∃ B : ℝ, ∀ t : ℝ, ‖mathieuStateVec u p t‖ ≤ B

/-- Unapplied definition of `IsMathieuStable`. -/
theorem isMathieuStable_def (δ ε : ℝ) :
    IsMathieuStable δ ε =
      ∀ u p : ℝ → ℝ, IsMathieuSol δ ε u p → ∃ B : ℝ, ∀ t : ℝ, ‖mathieuStateVec u p t‖ ≤ B := by
  rfl

/-- Trajectory-boundedness characterization of `IsMathieuStable`. -/
@[simp, grind =] theorem isMathieuStable_iff (δ ε : ℝ) :
    IsMathieuStable δ ε ↔
      ∀ u p : ℝ → ℝ, IsMathieuSol δ ε u p → ∃ B : ℝ, ∀ t : ℝ, ‖mathieuStateVec u p t‖ ≤ B := by
  rfl

private theorem entry_norm_le_opNorm {R : Type*} [NormedRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast (Finset.single_le_sum (fun k _ ↦ zero_le (a := ‖A i k‖₊))
    (Finset.mem_univ j)).trans (Finset.le_sup (f := fun r ↦ ∑ k, ‖A r k‖₊) (Finset.mem_univ i))

private theorem opNorm_le_of_entry_le {R : Type*} [NormedRing R] (A : Matrix (Fin 2) (Fin 2) R)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i j : Fin 2, ‖A i j‖ ≤ b) : ‖A‖ ≤ 2 * b := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : Finset.univ.sup (fun i : Fin 2 ↦ ∑ j : Fin 2, ‖A i j‖₊) ≤
      2 * Real.toNNReal b := Finset.sup_le fun i _ ↦ by
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add ((Real.le_toNNReal_iff_coe_le hb).2 (h i 0))
      ((Real.le_toNNReal_iff_coe_le hb).2 (h i 1))
  exact (NNReal.coe_mono hsup).trans (by simp [Real.coe_toNNReal b hb])

private theorem opNorm_adjugate_le (N : Matrix (Fin 2) (Fin 2) ℝ) : ‖N.adjugate‖ ≤ 2 * ‖N‖ := by
  refine opNorm_le_of_entry_le N.adjugate (norm_nonneg N) ?_
  rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    norm_neg]
  exact ⟨⟨entry_norm_le_opNorm N 1 1, entry_norm_le_opNorm N 0 1⟩,
    ⟨entry_norm_le_opNorm N 1 0, entry_norm_le_opNorm N 0 0⟩⟩

private theorem mathieuFund_add_two_pi_mul_int (δ ε r : ℝ) (k : ℤ) :
    mathieuFund δ ε (r + 2 * Real.pi * k) = mathieuFund δ ε r *
      (((TauCeti.isUnit_dysonSeriesLeft (continuous_mathieuMatrix δ ε) (2 * Real.pi)).unit ^ k :
        (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) := by
  let u := (TauCeti.isUnit_dysonSeriesLeft (continuous_mathieuMatrix δ ε) (2 * Real.pi)).unit
  have hu : (u : Matrix (Fin 2) (Fin 2) ℝ) = mathieuMonodromy δ ε := IsUnit.unit_spec _
  change mathieuFund δ ε (r + 2 * Real.pi * k) = mathieuFund δ ε r * ((u ^ k : _) : Matrix _ _ ℝ)
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show r + 2 * Real.pi * (((n : ℤ) + 1 : ℤ) : ℝ) =
        (r + 2 * Real.pi * (n : ℤ)) + 2 * Real.pi by push_cast; ring,
      mathieuFund_def, TauCeti.dysonSeriesLeft_add_of_periodic (continuous_mathieuMatrix δ ε)
        (periodic_mathieuMatrix δ ε), ← mathieuFund_def, ← mathieuMonodromy_def, ih, zpow_add_one,
      Units.val_mul, hu, Matrix.mul_assoc]
  | pred n ih =>
    have hmul := TauCeti.dysonSeriesLeft_add_of_periodic (continuous_mathieuMatrix δ ε)
      (periodic_mathieuMatrix δ ε) (r + 2 * Real.pi * ((-(n : ℤ) - 1 : ℤ) : ℝ))
    rw [← mathieuFund_def, ← mathieuMonodromy_def, show r + 2 * Real.pi *
      ((-(n : ℤ) - 1 : ℤ) : ℝ) + 2 * Real.pi = r + 2 * Real.pi * ((-(n : ℤ) : ℤ) : ℝ) by
        push_cast; ring, ih] at hmul
    rw [zpow_sub_one, Units.val_mul, ← Matrix.mul_assoc, hmul, Matrix.mul_assoc, ← hu,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

/-- Monodromy power-boundedness implies `IsMathieuStable δ ε`. -/
theorem isMathieuStable_of_monodromy_pow_bounded {δ ε : ℝ}
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, ‖mathieuMonodromy δ ε ^ n‖ ≤ C) : IsMathieuStable δ ε := by
  obtain ⟨C, hC⟩ := hbdd
  set C₀ := max C 1
  let u := (TauCeti.isUnit_dysonSeriesLeft (continuous_mathieuMatrix δ ε) (2 * Real.pi)).unit
  have hu : (u : Matrix (Fin 2) (Fin 2) ℝ) = mathieuMonodromy δ ε := IsUnit.unit_spec _
  have hzpow (k : ℤ) :
      ‖((u ^ k : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 2 * C₀ := by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · rw [zpow_natCast, Units.val_pow_eq_pow_val, hu]
      exact ((hC n).trans (le_max_left C 1)).trans (by linarith [le_max_right C 1])
    · rw [zpow_neg, zpow_natCast]
      have hmul_adj : (mathieuMonodromy δ ε ^ n) * (mathieuMonodromy δ ε ^ n).adjugate = 1 := by
        rw [Matrix.mul_adjugate, Matrix.det_pow, det_mathieuMonodromy, one_pow, one_smul]
      have hinv : (((u ^ n)⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) =
          (mathieuMonodromy δ ε ^ n).adjugate := by
        calc (((u ^ n)⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ)
            = (((u ^ n)⁻¹ * (u ^ n) : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) *
                (mathieuMonodromy δ ε ^ n).adjugate := by
                  rw [Units.val_mul, Matrix.mul_assoc, Units.val_pow_eq_pow_val, hu, hmul_adj,
                    Matrix.mul_one]
          _ = (mathieuMonodromy δ ε ^ n).adjugate := by rw [inv_mul_cancel, Units.val_one, one_mul]
      rw [hinv]
      exact (opNorm_adjugate_le _).trans
        (mul_le_mul_of_nonneg_left ((hC n).trans (le_max_left C 1)) zero_le_two)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_mathieuFund δ ε).continuousOn (s := Icc 0 (2 * Real.pi)))
  set K₀ := max K 1
  intro uSol pSol hsol
  refine ⟨K₀ * (2 * C₀) * ‖mathieuStateVec uSol pSol 0‖, fun t ↦ ?_⟩
  have hT : 0 < 2 * Real.pi := Real.two_pi_pos
  set k : ℤ := ⌊t / (2 * Real.pi)⌋
  set r : ℝ := t - 2 * Real.pi * k
  have hr0 : 0 ≤ r := by
    have hle := mul_le_mul_of_nonneg_left (Int.floor_le (t / (2 * Real.pi))) hT.le
    rw [mul_div_cancel₀ t hT.ne'] at hle; linarith
  have hrT : r ≤ 2 * Real.pi := by
    have hlt := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (t / (2 * Real.pi))) hT
    rw [mul_div_cancel₀ t hT.ne'] at hlt; linarith
  rw [mathieuStateVec_eq_mathieuFund_mulVec hsol t, show t = r + 2 * Real.pi * k by simp [r],
    mathieuFund_add_two_pi_mul_int]
  exact ((Matrix.linfty_opNorm_mulVec _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul ((hK r ⟨hr0, hrT⟩).trans (le_max_left K 1)) (hzpow k)
      (norm_nonneg _) (zero_le_one.trans (le_max_right K 1))) (norm_nonneg _))

/-- Discrete-period boundedness of all Mathieu solutions implies monodromy power-boundedness. -/
theorem monodromy_pow_bounded_of_period_bounded {δ ε : ℝ}
    (hper : ∀ u p : ℝ → ℝ, IsMathieuSol δ ε u p →
      ∃ B : ℝ, ∀ n : ℕ, ‖mathieuStateVec u p (2 * Real.pi * n)‖ ≤ B) :
    ∃ C : ℝ, ∀ n : ℕ, ‖mathieuMonodromy δ ε ^ n‖ ≤ C := by
  obtain ⟨B₁, hB₁⟩ := hper _ _ (isMathieuSol_mathieuBasis1 δ ε)
  obtain ⟨B₂, hB₂⟩ := hper _ _ (isMathieuSol_mathieuBasis2 δ ε)
  set C := max (max B₁ B₂) 0
  refine ⟨2 * C, fun n ↦ opNorm_le_of_entry_le (mathieuMonodromy δ ε ^ n) (le_max_right _ 0) ?_⟩
  have hpow : mathieuMonodromy δ ε ^ n = mathieuFund δ ε (2 * Real.pi * n) := by
    simpa using (mathieuFund_add_two_pi_mul_nat δ ε 0 n).symm
  have hc0 (k : Fin 2) : (mathieuMonodromy δ ε ^ n) k 0 =
      mathieuStateVec (fun t ↦ mathieuBasis1 δ ε t 0) (fun t ↦ mathieuBasis1 δ ε t 1)
        (2 * Real.pi * n) k := by
    rw [hpow, mathieuFund_col_zero]; revert k; rw [Fin.forall_fin_two]; exact ⟨rfl, rfl⟩
  have hc1 (k : Fin 2) : (mathieuMonodromy δ ε ^ n) k 1 =
      mathieuStateVec (fun t ↦ mathieuBasis2 δ ε t 0) (fun t ↦ mathieuBasis2 δ ε t 1)
        (2 * Real.pi * n) k := by
    rw [hpow, mathieuFund_col_one]; revert k; rw [Fin.forall_fin_two]; exact ⟨rfl, rfl⟩
  intro i; rw [Fin.forall_fin_two]
  exact ⟨hc0 i ▸ (norm_le_pi_norm _ i).trans
      ((hB₁ n).trans ((le_max_left B₁ B₂).trans (le_max_left _ 0))),
    hc1 i ▸ (norm_le_pi_norm _ i).trans
      ((hB₂ n).trans ((le_max_right B₁ B₂).trans (le_max_left _ 0)))⟩

/-- **Equivalence of all-time and forward-time boundedness** for Mathieu's equation. -/
theorem isMathieuStable_iff_forward_bounded (δ ε : ℝ) :
    IsMathieuStable δ ε ↔
      ∀ u p : ℝ → ℝ, IsMathieuSol δ ε u p → ∃ B : ℝ, ∀ t ≥ 0, ‖mathieuStateVec u p t‖ ≤ B := by
  refine ⟨fun h u p hsol ↦ let ⟨B, hB⟩ := h u p hsol; ⟨B, fun t _ ↦ hB t⟩, fun h ↦
    isMathieuStable_of_monodromy_pow_bounded (monodromy_pow_bounded_of_period_bounded
      fun u p hsol ↦ let ⟨B, hB⟩ := h u p hsol; ⟨B, fun n ↦ hB _ (by positivity)⟩)⟩

/-- **Equivalence of all-time and discrete-period boundedness** (`φ(2π n)` bounded). -/
theorem isMathieuStable_iff_period_bounded (δ ε : ℝ) :
    IsMathieuStable δ ε ↔
      ∀ u p : ℝ → ℝ, IsMathieuSol δ ε u p →
        ∃ B : ℝ, ∀ n : ℕ, ‖mathieuStateVec u p (2 * Real.pi * n)‖ ≤ B :=
  ⟨fun h u p hsol ↦ let ⟨B, hB⟩ := h u p hsol; ⟨B, fun n ↦ hB (2 * Real.pi * n)⟩,
    fun h ↦ isMathieuStable_of_monodromy_pow_bounded (monodromy_pow_bounded_of_period_bounded h)⟩

/-- **Equivalence of Mathieu stability and monodromy power-boundedness** (`‖M^n‖ ≤ C`). -/
theorem isMathieuStable_iff_monodromy_pow_bounded (δ ε : ℝ) :
    IsMathieuStable δ ε ↔ ∃ C : ℝ, ∀ n : ℕ, ‖mathieuMonodromy δ ε ^ n‖ ≤ C := by
  rw [isMathieuStable_iff_period_bounded]
  exact ⟨monodromy_pow_bounded_of_period_bounded,
    fun h ↦ (isMathieuStable_iff_period_bounded δ ε).1 (isMathieuStable_of_monodromy_pow_bounded h)⟩

private theorem opNorm_map_ofReal (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A.map Complex.ofReal‖ = ‖A‖ := by
  simp only [Matrix.linfty_opNorm_def, Matrix.map_apply, Complex.nnNorm_real]

private theorem map_ofReal_pow (M : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) :
    M.map Complex.ofReal ^ n = (M ^ n).map Complex.ofReal :=
  (Matrix.map_pow M Complex.ofRealHom n).symm

/-- **Diagonalizable power identity**: `M_ℂ^n = V * diagonal ![μ₁^n, μ₂^n] * V⁻¹`. -/
theorem map_ofReal_pow_eq_of_diagonalizable {M : Matrix (Fin 2) (Fin 2) ℝ}
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : IsUnit V) {μ₁ μ₂ : ℂ}
    (hdiag : M.map Complex.ofReal = V * Matrix.diagonal ![μ₁, μ₂] * V⁻¹) (n : ℕ) :
    M.map Complex.ofReal ^ n = V * Matrix.diagonal ![μ₁ ^ n, μ₂ ^ n] * V⁻¹ := by
  have hdetV : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).1 hV
  induction n with
  | zero =>
    have hdiag1 : Matrix.diagonal ![(1 : ℂ), 1] = 1 := by
      ext i j; revert i j; simp_rw [Fin.forall_fin_two]; simp [Matrix.diagonal]
    rw [pow_zero, pow_zero, pow_zero, hdiag1, Matrix.mul_one, Matrix.mul_nonsing_inv V hdetV]
  | succ k ih =>
    rw [pow_succ, ih, hdiag]
    calc (V * Matrix.diagonal ![μ₁ ^ k, μ₂ ^ k] * V⁻¹) * (V * Matrix.diagonal ![μ₁, μ₂] * V⁻¹)
        = V * (Matrix.diagonal ![μ₁ ^ k, μ₂ ^ k] * (V⁻¹ * V) * Matrix.diagonal ![μ₁, μ₂]) *
            V⁻¹ := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal ![μ₁ ^ (k + 1), μ₂ ^ (k + 1)] * V⁻¹ := by
            rw [Matrix.nonsing_inv_mul V hdetV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            have hvec : (fun i ↦ ![μ₁ ^ k, μ₂ ^ k] i * ![μ₁, μ₂] i) =
                ![μ₁ ^ (k + 1), μ₂ ^ (k + 1)] := by
              ext i; revert i; rw [Fin.forall_fin_two]; simp [pow_succ]
            rw [hvec]

/-- **Diagonalizable unimodular stability criterion**: power-boundedness holds iff `‖μ₁‖, ‖μ₂‖ ≤ 1`,
and equivalently `‖μ₁‖ = ‖μ₂‖ = 1`. -/
theorem pow_bounded_iff_norm_eq_one_of_diagonalizable {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det = 1) {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : IsUnit V) {μ₁ μ₂ : ℂ}
    (hdiag : M.map Complex.ofReal = V * Matrix.diagonal ![μ₁, μ₂] * V⁻¹) :
    ((∃ C : ℝ, ∀ n : ℕ, ‖M ^ n‖ ≤ C) ↔ ‖μ₁‖ ≤ 1 ∧ ‖μ₂‖ ≤ 1) ∧
      ((∃ C : ℝ, ∀ n : ℕ, ‖M ^ n‖ ≤ C) ↔ ‖μ₁‖ = 1 ∧ ‖μ₂‖ = 1) := by
  have hdetV : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).1 hV
  have hprod : μ₁ * μ₂ = 1 := by
    have hd := congrArg Matrix.det hdiag
    rw [show (M.map Complex.ofReal).det = (M.det : ℂ) from
        (RingHom.map_det Complex.ofRealHom M).symm, hdet, Complex.ofReal_one, Matrix.det_mul,
      Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Matrix.mul_nonsing_inv V hdetV,
      Matrix.det_one, one_mul, Matrix.det_diagonal, Fin.prod_univ_two] at hd
    exact hd.symm
  have hnorm_prod : ‖μ₁‖ * ‖μ₂‖ = 1 := by rw [← norm_mul, hprod, norm_one]
  have hle_iff_eq : (‖μ₁‖ ≤ 1 ∧ ‖μ₂‖ ≤ 1) ↔ (‖μ₁‖ = 1 ∧ ‖μ₂‖ = 1) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith [norm_nonneg μ₁, norm_nonneg μ₂],
      by nlinarith [norm_nonneg μ₁, norm_nonneg μ₂]⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩⟩
  have hpow_le {z : ℂ} {B : ℝ} (hz : ∀ n : ℕ, ‖z‖ ^ n ≤ B) : ‖z‖ ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hgt
    exact (hn.trans_le (hz n)).false
  have hmain : (∃ C : ℝ, ∀ n : ℕ, ‖M ^ n‖ ≤ C) ↔ ‖μ₁‖ ≤ 1 ∧ ‖μ₂‖ ≤ 1 := by
    constructor
    · rintro ⟨C, hC⟩
      set B := ‖V⁻¹‖ * max C 0 * ‖V‖
      have hdiag_norm (n : ℕ) : ‖Matrix.diagonal ![μ₁ ^ n, μ₂ ^ n]‖ ≤ B := by
        have hiso : Matrix.diagonal ![μ₁ ^ n, μ₂ ^ n] = V⁻¹ * (M.map Complex.ofReal ^ n) * V := by
          rw [map_ofReal_pow_eq_of_diagonalizable hV hdiag n]
          simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul V hdetV, Matrix.one_mul]
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul V hdetV, Matrix.mul_one]
        have hMn : ‖M.map Complex.ofReal ^ n‖ ≤ max C 0 := by
          rw [map_ofReal_pow, opNorm_map_ofReal]; exact (hC n).trans (le_max_left C 0)
        rw [hiso]
        exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
          (norm_nonneg V))).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hMn (norm_nonneg V⁻¹)) (norm_nonneg V))
      exact ⟨hpow_le fun n ↦ by
          simpa using (entry_norm_le_opNorm (Matrix.diagonal ![μ₁ ^ n, μ₂ ^ n]) 0 0).trans
            (hdiag_norm n),
        hpow_le fun n ↦ by
          simpa using (entry_norm_le_opNorm (Matrix.diagonal ![μ₁ ^ n, μ₂ ^ n]) 1 1).trans
            (hdiag_norm n)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨‖V‖ * 2 * ‖V⁻¹‖, fun n ↦ ?_⟩
      rw [← opNorm_map_ofReal, ← map_ofReal_pow, map_ofReal_pow_eq_of_diagonalizable hV hdiag n]
      have hd_le : ‖Matrix.diagonal ![μ₁ ^ n, μ₂ ^ n]‖ ≤ 2 := by
        simpa only [mul_one] using opNorm_le_of_entry_le
          (Matrix.diagonal ![μ₁ ^ n, μ₂ ^ n]) zero_le_one (by
            simp_rw [Fin.forall_fin_two]
            simp [Matrix.diagonal, norm_pow, pow_le_one₀ (norm_nonneg _) h1,
              pow_le_one₀ (norm_nonneg _) h2])
      exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (norm_nonneg V⁻¹))).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd_le (norm_nonneg V)) (norm_nonneg V⁻¹))
  exact ⟨hmain, hmain.trans hle_iff_eq⟩

/-- Complex characteristic polynomial `X^2 - (tr M) X + 1` of a real unimodular `2 × 2` matrix. -/
theorem charpoly_map_ofReal_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    (M.map Complex.ofReal).charpoly = X ^ 2 - C (M.trace : ℂ) * X + 1 := by
  rw [Matrix.charpoly_fin_two, show (M.map Complex.ofReal).det = (M.det : ℂ) from
    (RingHom.map_det Complex.ofRealHom M).symm, hdet, Complex.ofReal_one, map_one]
  simp [Matrix.trace_fin_two]

private theorem spectrum_eq_pair_of_charpoly {A : Matrix (Fin 2) (Fin 2) ℂ} {a b : ℂ}
    (hchar : A.charpoly = (X - C a) * (X - C b)) : spectrum ℂ A = {a, b} := by
  ext z; rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot.def]
  simp [mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- **Four eigenvalue configurations of a real unimodular `2 × 2` matrix** (`|tr M| < 2`,
`tr M = 2`, `tr M = -2`, and `2 < |tr M|`). -/
theorem unimodular_eigenvalue_configurations {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    (|M.trace| < 2 →
      ∃ μ : ℂ, μ.im ≠ 0 ∧ μ ≠ starRingEnd ℂ μ ∧ ‖μ‖ = 1 ∧ ‖starRingEnd ℂ μ‖ = 1 ∧
        spectrum ℂ (M.map Complex.ofReal) = {μ, starRingEnd ℂ μ}) ∧
    (M.trace = 2 →
      (M.map Complex.ofReal).charpoly = (X - 1) ^ 2 ∧
        spectrum ℂ (M.map Complex.ofReal) = {1}) ∧
    (M.trace = -2 →
      (M.map Complex.ofReal).charpoly = (X + 1) ^ 2 ∧
        spectrum ℂ (M.map Complex.ofReal) = {-1}) ∧
    (2 < |M.trace| →
      ∃ r : ℝ, 1 < |r| ∧ |r⁻¹| < 1 ∧ (r : ℂ) ≠ ((r⁻¹ : ℝ) : ℂ) ∧
        spectrum ℂ (M.map Complex.ofReal) = {(r : ℂ), ((r⁻¹ : ℝ) : ℂ)}) := by
  have hcp := charpoly_map_ofReal_of_det_eq_one hdet
  refine ⟨fun hlt ↦ ?_, fun h2 ↦ ?_, fun hm2 ↦ ?_, fun hgt ↦ ?_⟩
  · have ⟨h1, h2'⟩ := abs_lt.1 hlt
    have hpos : 0 < 1 - (M.trace / 2) ^ 2 := by nlinarith
    set y := Real.sqrt (1 - (M.trace / 2) ^ 2)
    have hy_pos : 0 < y := Real.sqrt_pos.2 hpos
    have hy_sq : y ^ 2 = 1 - (M.trace / 2) ^ 2 := Real.sq_sqrt hpos.le
    let μ : ℂ := ⟨M.trace / 2, y⟩
    have hnorm_sq : Complex.normSq μ = 1 := by simp only [Complex.normSq_mk, μ]; nlinarith [hy_sq]
    have hnorm : ‖μ‖ = 1 := by rw [Complex.norm_def, hnorm_sq, Real.sqrt_one]
    have hsum : μ + starRingEnd ℂ μ = (M.trace : ℂ) := by apply Complex.ext <;> simp [μ]
    have hmul : μ * starRingEnd ℂ μ = 1 := by rw [Complex.mul_conj, hnorm_sq, Complex.ofReal_one]
    have hfac : (M.map Complex.ofReal).charpoly = (X - C μ) * (X - C (starRingEnd ℂ μ)) := by
      rw [hcp, ← hsum, ← map_one C, ← hmul]; simp only [map_add, map_mul]; ring
    refine ⟨μ, hy_pos.ne', fun heq ↦ hy_pos.ne' ?_, hnorm, by simpa using hnorm,
      spectrum_eq_pair_of_charpoly hfac⟩
    have him := congrArg Complex.im heq; simp only [Complex.conj_im, μ] at him; linarith
  · have hfac : (M.map Complex.ofReal).charpoly = (X - 1) ^ 2 := by
      rw [hcp, h2]; push_cast; simp only [map_ofNat]; ring
    have hfac' : (M.map Complex.ofReal).charpoly = (X - C 1) * (X - C 1) := by
      rw [hfac, map_one, sq]
    exact ⟨hfac, by simpa using spectrum_eq_pair_of_charpoly hfac'⟩
  · have hfac : (M.map Complex.ofReal).charpoly = (X + 1) ^ 2 := by
      rw [hcp, hm2]; push_cast; simp only [map_neg, map_ofNat]; ring
    have hfac' : (M.map Complex.ofReal).charpoly = (X - C (-1)) * (X - C (-1)) := by
      rw [hfac, map_neg, map_one]; ring
    exact ⟨hfac, by simpa using spectrum_eq_pair_of_charpoly hfac'⟩
  · have hdisc : 0 < M.trace ^ 2 - 4 := by
      have hsq : (2 : ℝ) ^ 2 < |M.trace| ^ 2 := sq_lt_sq.2 (by simpa using hgt)
      rw [sq_abs] at hsq; linarith
    set s := Real.sqrt (M.trace ^ 2 - 4)
    have hs_pos : 0 < s := Real.sqrt_pos.2 hdisc
    have hs_sq : s ^ 2 = M.trace ^ 2 - 4 := Real.sq_sqrt hdisc.le
    set r : ℝ := if 0 ≤ M.trace then (M.trace + s) / 2 else (M.trace - s) / 2
    have hr_gt : 1 < |r| := by
      dsimp only [r]; split_ifs with h0
      · have h2 : 2 < M.trace := (lt_abs.1 hgt).resolve_right (by linarith)
        rw [abs_of_pos (by linarith)]; linarith
      · have hm2 : M.trace < -2 := by
          rcases lt_abs.1 hgt with hp | hn <;> linarith
        rw [abs_of_neg (by linarith)]; linarith
    have hr_ne : r ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hr_gt; linarith
    have hrinv_lt : |r⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hr_gt
    have hr_quad : r ^ 2 - M.trace * r + 1 = 0 := by
      dsimp only [r]; split_ifs <;> nlinarith [hs_sq]
    have hsum : r + r⁻¹ = M.trace := by field_simp [hr_ne]; linarith [hr_quad]
    have hprod_c : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hr_ne
    have hfac : (M.map Complex.ofReal).charpoly =
        (X - C (r : ℂ)) * (X - C ((r⁻¹ : ℝ) : ℂ)) := by
      rw [hcp, ← hsum, ← map_one C, ← hprod_c]; push_cast; simp only [map_add, map_mul]; ring
    refine ⟨r, hr_gt, hrinv_lt, fun heq ↦ ?_, spectrum_eq_pair_of_charpoly hfac⟩
    have habs_eq := congrArg abs (Complex.ofReal_injective heq); linarith

private theorem jordan_block_pow {μ α : ℂ} (n : ℕ) (hn : 1 ≤ n) :
    (Matrix.of ![![μ, α], ![0, μ]]) ^ n =
      Matrix.of ![![μ ^ n, (n : ℂ) * α * μ ^ (n - 1)], ![0, μ ^ n]] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => ext i j; revert i j; simp_rw [Fin.forall_fin_two]; simp
  | succ m ih =>
    rw [pow_succ _ (m + 1), ih (Nat.succ_le_succ (Nat.zero_le m))]
    ext i j; revert i j; simp_rw [Fin.forall_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, pow_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- **Non-diagonalizable double-eigenvalue Jordan linear growth**: `μ = ±1`,
`M_ℂ^n V₂ = (n α μ^{n-1}) V₁ + μ^n V₂`, and `‖M^n‖` grows linearly without bound. -/
theorem jordan_double_eigenvalue_linear_growth {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1)
    {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : IsUnit V) {μ α : ℂ} (hα : α ≠ 0)
    (hjordan : M.map Complex.ofReal = V * Matrix.of ![![μ, α], ![0, μ]] * V⁻¹) :
    (μ = 1 ∨ μ = -1) ∧
      (∀ n : ℕ, 1 ≤ n →
        (M.map Complex.ofReal ^ n) *ᵥ (fun i ↦ V i 1) =
          ((n : ℂ) * α * μ ^ (n - 1)) • (fun i ↦ V i 0) + (μ ^ n) • (fun i ↦ V i 1)) ∧
      (∃ c > 0, ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ≤ ‖M ^ n‖) ∧
      ¬ ∃ C : ℝ, ∀ n : ℕ, ‖M ^ n‖ ≤ C := by
  have hdetV : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).1 hV
  have hμ_sq : μ ^ 2 = 1 := by
    have hd := congrArg Matrix.det hjordan
    rw [show (M.map Complex.ofReal).det = (M.det : ℂ) from
        (RingHom.map_det Complex.ofRealHom M).symm, hdet, Complex.ofReal_one, Matrix.det_mul,
      Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Matrix.mul_nonsing_inv V hdetV,
      Matrix.det_one, one_mul, Matrix.det_fin_two] at hd
    simpa [sq] using hd.symm
  have hμ_pm : μ = 1 ∨ μ = -1 := sq_eq_one_iff.1 hμ_sq
  have hμ_norm : ‖μ‖ = 1 := by rcases hμ_pm with rfl | rfl <;> simp
  have hpow (n : ℕ) (hn : 1 ≤ n) : M.map Complex.ofReal ^ n =
      V * Matrix.of ![![μ ^ n, (n : ℂ) * α * μ ^ (n - 1)], ![0, μ ^ n]] * V⁻¹ := by
    have hconj (k : ℕ) : M.map Complex.ofReal ^ k =
        V * (Matrix.of ![![μ, α], ![0, μ]] ^ k) * V⁻¹ := by
      induction k with
      | zero => simp [Matrix.mul_nonsing_inv V hdetV]
      | succ m ih =>
        rw [pow_succ, ih, hjordan]
        calc (V * (Matrix.of ![![μ, α], ![0, μ]] ^ m) * V⁻¹) *
              (V * Matrix.of ![![μ, α], ![0, μ]] * V⁻¹)
            = V * ((Matrix.of ![![μ, α], ![0, μ]] ^ m) * (V⁻¹ * V) *
                Matrix.of ![![μ, α], ![0, μ]]) * V⁻¹ := by simp only [Matrix.mul_assoc]
          _ = V * (Matrix.of ![![μ, α], ![0, μ]] ^ (m + 1)) * V⁻¹ := by
                rw [Matrix.nonsing_inv_mul V hdetV, Matrix.mul_one, ← pow_succ]
    rw [hconj n, jordan_block_pow n hn]
  have hvec (n : ℕ) (hn : 1 ≤ n) :
      (M.map Complex.ofReal ^ n) *ᵥ (fun i ↦ V i 1) =
        ((n : ℂ) * α * μ ^ (n - 1)) • (fun i ↦ V i 0) + (μ ^ n) • (fun i ↦ V i 1) := by
    have hVcol : (fun i ↦ V i 1) = V *ᵥ ![0, 1] := by
      ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, mul_one, zero_add]
    rw [hpow n hn, hVcol]
    calc (V * Matrix.of ![![μ ^ n, (n : ℂ) * α * μ ^ (n - 1)], ![0, μ ^ n]] * V⁻¹) *ᵥ
            (V *ᵥ ![0, 1])
        = (V * Matrix.of ![![μ ^ n, (n : ℂ) * α * μ ^ (n - 1)], ![0, μ ^ n]] * (V⁻¹ * V)) *ᵥ
            ![0, 1] := by simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = ((n : ℂ) * α * μ ^ (n - 1)) • (fun i ↦ V i 0) + (μ ^ n) • (V *ᵥ ![0, 1]) := by
            rw [Matrix.nonsing_inv_mul V hdetV, Matrix.mul_one]
            ext i; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hV_mul_pos : 0 < ‖V⁻¹‖ * ‖V‖ := by
    have h1 : (1 : ℝ) ≤ ‖V⁻¹‖ * ‖V‖ := by
      simpa only [Matrix.nonsing_inv_mul V hdetV, norm_one] using norm_mul_le V⁻¹ V
    linarith
  have hlin : ∃ c > 0, ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ≤ ‖M ^ n‖ := by
    refine ⟨‖α‖ / (‖V⁻¹‖ * ‖V‖), div_pos (norm_pos_iff.2 hα) hV_mul_pos, fun n hn ↦ ?_⟩
    have hiso : Matrix.of ![![μ ^ n, (n : ℂ) * α * μ ^ (n - 1)], ![0, μ ^ n]] =
        V⁻¹ * (M.map Complex.ofReal ^ n) * V := by
      rw [hpow n hn]
      simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul V hdetV, Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul V hdetV, Matrix.mul_one]
    have hentry := entry_norm_le_opNorm
      (Matrix.of ![![μ ^ n, (n : ℂ) * α * μ ^ (n - 1)], ![0, μ ^ n]]) 0 1
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul,
      Complex.norm_natCast, norm_pow, hμ_norm, one_pow, mul_one] at hentry
    rw [hiso] at hentry
    have hsub : ‖V⁻¹ * (M.map Complex.ofReal ^ n) * V‖ ≤ ‖V⁻¹‖ * ‖M ^ n‖ * ‖V‖ :=
      calc ‖V⁻¹ * (M.map Complex.ofReal ^ n) * V‖
          ≤ ‖V⁻¹ * (M.map Complex.ofReal ^ n)‖ * ‖V‖ := norm_mul_le _ _
        _ ≤ ‖V⁻¹‖ * ‖M.map Complex.ofReal ^ n‖ * ‖V‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg V)
        _ = ‖V⁻¹‖ * ‖M ^ n‖ * ‖V‖ := by rw [map_ofReal_pow, opNorm_map_ofReal]
    rw [div_mul_eq_mul_div, div_le_iff₀ hV_mul_pos]
    nlinarith [hentry.trans hsub]
  obtain ⟨c, hc_pos, hc⟩ := hlin
  refine ⟨hμ_pm, hvec, ⟨c, hc_pos, hc⟩, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0 / c + 1)
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by
    have hp : 0 < max C 0 / c + 1 := by positivity
    simp [h0] at hn; linarith
  have hm : max C 0 < (n : ℝ) * c :=
    (div_lt_iff₀ hc_pos).1 (lt_of_le_of_lt (by linarith [le_max_left C 0]) hn)
  clear hn
  nlinarith [hc n hn1, hC n, le_max_left C 0]

end StabilityAndJordan

/-! ### Complete Mathieu Trace Stability Trichotomy -/

section TraceTrichotomy

/-- **Mathieu elliptic stability (`|tr M| < 2`)**. -/
theorem isMathieuStable_of_abs_trace_lt_two {δ ε : ℝ}
    (h : |(mathieuMonodromy δ ε).trace| < 2) : IsMathieuStable δ ε := by
  rw [trace_mathieuMonodromy_eq_hillDiscriminant] at h
  obtain ⟨C, _, hC⟩ := TauCeti.exists_pos_forall_norm_le_of_abs_hillDiscriminant_lt_two
    (continuous_mathieuMatrix δ ε) Real.two_pi_pos (periodic_mathieuMatrix δ ε)
    (by simp [trace_mathieuMatrix]) h
  exact fun u p hsol ↦ ⟨C * ‖mathieuStateVec u p 0‖,
    hC (mathieuStateVec u p) ((isMathieuSol_iff_hasDerivAt_mathieuStateVec δ ε u p).1 hsol)⟩

/-- **Mathieu hyperbolic exponential growth (`2 < |tr M|`)**. -/
theorem exists_exp_growth_of_two_lt_abs_trace {δ ε : ℝ}
    (h : 2 < |(mathieuMonodromy δ ε).trace|) :
    ∃ u p : ℝ → ℝ, IsMathieuSol δ ε u p ∧
      (∃ lam > 0, ∃ c > 0,
        ∀ k : ℕ, c * Real.exp (lam * (2 * Real.pi * k)) ≤
          ‖mathieuStateVec u p (2 * Real.pi * k)‖) ∧
      ∀ B : ℝ, ∃ t ≥ 0, B < ‖mathieuStateVec u p t‖ := by
  rw [trace_mathieuMonodromy_eq_hillDiscriminant] at h
  obtain ⟨x, hx, ⟨lam, hlam, c, hc, hexp⟩, hunb⟩ :=
    TauCeti.exists_exp_growth_of_two_lt_abs_hillDiscriminant
      (continuous_mathieuMatrix δ ε) Real.two_pi_pos (periodic_mathieuMatrix δ ε)
      (by simp [trace_mathieuMatrix]) h
  have hstate : mathieuStateVec (fun t ↦ x t 0) (fun t ↦ x t 1) = x := by
    ext t i; revert i; rw [Fin.forall_fin_two]; exact ⟨rfl, rfl⟩
  refine ⟨fun t ↦ x t 0, fun t ↦ x t 1,
    (isMathieuSol_iff_hasDerivAt_mathieuStateVec δ ε _ _).2 (by rwa [hstate]),
    ⟨lam, hlam, c, hc, fun k ↦ ?_⟩, fun B ↦ by rw [hstate]; exact hunb B⟩
  rw [hstate, show (2 * Real.pi * k : ℝ) = k * (2 * Real.pi) by ring]
  exact hexp k

/-- **Mathieu hyperbolic instability (`2 < |tr M|`)**. -/
theorem not_isMathieuStable_of_two_lt_abs_trace {δ ε : ℝ}
    (h : 2 < |(mathieuMonodromy δ ε).trace|) : ¬ IsMathieuStable δ ε := fun hstab ↦ by
  obtain ⟨u, p, hsol, _, hunb⟩ := exists_exp_growth_of_two_lt_abs_trace h
  obtain ⟨B, hB⟩ := hstab u p hsol
  obtain ⟨t, _, ht⟩ := hunb B
  exact (ht.trans_le (hB t)).false

/-- **Periodic boundary (`tr M = 2`)**: equivalent to existence of a nonzero `2π`-periodic
solution. -/
theorem trace_mathieuMonodromy_eq_two_iff_exists_periodic (δ ε : ℝ) :
    (mathieuMonodromy δ ε).trace = 2 ↔
      ∃ u p : ℝ → ℝ, mathieuStateVec u p ≠ 0 ∧ IsMathieuSol δ ε u p ∧
        Function.Periodic (mathieuStateVec u p) (2 * Real.pi) := by
  rw [trace_mathieuMonodromy_eq_hillDiscriminant, TauCeti.hillDiscriminant_eq_two_iff
    (continuous_mathieuMatrix δ ε) (periodic_mathieuMatrix δ ε) (by simp [trace_mathieuMatrix])]
  refine ⟨fun ⟨x, hx_ne, hx, hper⟩ ↦ ?_, fun ⟨u, p, hne, hsol, hper⟩ ↦
    ⟨mathieuStateVec u p, hne, (isMathieuSol_iff_hasDerivAt_mathieuStateVec δ ε u p).1 hsol, hper⟩⟩
  have hstate : mathieuStateVec (fun t ↦ x t 0) (fun t ↦ x t 1) = x := by
    ext t i; revert i; rw [Fin.forall_fin_two]; exact ⟨rfl, rfl⟩
  exact ⟨fun t ↦ x t 0, fun t ↦ x t 1, by rwa [hstate],
    (isMathieuSol_iff_hasDerivAt_mathieuStateVec δ ε _ _).2 (by rwa [hstate]), by rwa [hstate]⟩

/-- **Antiperiodic boundary (`tr M = -2`)**: equivalent to existence of a nonzero
`2π`-antiperiodic solution. -/
theorem trace_mathieuMonodromy_eq_neg_two_iff_exists_antiperiodic (δ ε : ℝ) :
    (mathieuMonodromy δ ε).trace = -2 ↔
      ∃ u p : ℝ → ℝ, mathieuStateVec u p ≠ 0 ∧ IsMathieuSol δ ε u p ∧
        ∀ t, mathieuStateVec u p (t + 2 * Real.pi) = -mathieuStateVec u p t := by
  rw [trace_mathieuMonodromy_eq_hillDiscriminant, TauCeti.hillDiscriminant_eq_neg_two_iff
    (continuous_mathieuMatrix δ ε) (periodic_mathieuMatrix δ ε) (by simp [trace_mathieuMatrix])]
  refine ⟨fun ⟨x, hx_ne, hx, hanti⟩ ↦ ?_, fun ⟨u, p, hne, hsol, hanti⟩ ↦
    ⟨mathieuStateVec u p, hne,
      (isMathieuSol_iff_hasDerivAt_mathieuStateVec δ ε u p).1 hsol, hanti⟩⟩
  have hstate : mathieuStateVec (fun t ↦ x t 0) (fun t ↦ x t 1) = x := by
    ext t i; revert i; rw [Fin.forall_fin_two]; exact ⟨rfl, rfl⟩
  exact ⟨fun t ↦ x t 0, fun t ↦ x t 1, by rwa [hstate],
    (isMathieuSol_iff_hasDerivAt_mathieuStateVec δ ε _ _).2 (by rwa [hstate]), by rwa [hstate]⟩

private theorem det_ne_zero_of_linearIndependent_fin_two {v₁ v₂ : Fin 2 → ℂ}
    (hli : LinearIndependent ℂ ![v₁, v₂]) :
    (Matrix.of fun i j : Fin 2 ↦ ![v₁, v₂] j i).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  intro hdet
  have hv₁_ne : v₁ ≠ 0 := hli.ne_zero 0
  by_cases hv₁0 : v₁ 0 = 0
  · have hv₁1 : v₁ 1 ≠ 0 := fun h1 ↦ hv₁_ne (funext fun i ↦ by
      revert i; rw [Fin.forall_fin_two]; exact ⟨hv₁0, h1⟩)
    have hv₂0 : v₂ 0 = 0 :=
      (mul_eq_zero.1 (by linear_combination -hdet + v₂ 1 * hv₁0 : v₁ 1 * v₂ 0 = 0)).resolve_left
        hv₁1
    have hrel : ∑ i : Fin 2, (![v₂ 1, -v₁ 1] i) • (![v₁, v₂] i) = 0 := by
      ext k; revert k; rw [Fin.forall_fin_two]; simp [Fin.sum_univ_two, hv₁0, hv₂0]; ring
    exact hv₁1 (neg_eq_zero.1 (Fintype.linearIndependent_iff.1 hli ![v₂ 1, -v₁ 1] hrel 1))
  · have hrel : ∑ i : Fin 2, (![v₂ 0, -v₁ 0] i) • (![v₁, v₂] i) = 0 := by
      ext k; revert k; rw [Fin.forall_fin_two]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact ⟨by ring, by linear_combination -hdet⟩
    exact hv₁0 (neg_eq_zero.1 (Fintype.linearIndependent_iff.1 hli ![v₂ 0, -v₁ 0] hrel 1))

private theorem parabolic_nilpotent {M : Matrix (Fin 2) (Fin 2) ℝ} {s : ℝ} (hs : s ^ 2 = 1)
    (hdet : M.det = 1) (htr : M.trace = 2 * s) : (M - s • 1) ^ 2 = 0 := by
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by rwa [Matrix.det_fin_two] at hdet
  have htr' : M 0 0 + M 1 1 = 2 * s := by rwa [Matrix.trace_fin_two] at htr
  ext i j; revert i j; simp_rw [Fin.forall_fin_two]
  simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, Fin.isValue, ↓reduceIte, mul_one, mul_zero, sub_zero,
    zero_ne_one, one_ne_zero, Matrix.zero_apply]
  exact ⟨⟨by linear_combination M 0 0 * htr' - hdet' + hs, by linear_combination M 0 1 * htr'⟩,
    ⟨by linear_combination M 1 0 * htr', by linear_combination M 1 1 * htr' - hdet' + hs⟩⟩

private theorem parabolic_pow_bounded_iff {M : Matrix (Fin 2) (Fin 2) ℝ} {s : ℝ} (hs : s ^ 2 = 1)
    (hdet : M.det = 1) (htr : M.trace = 2 * s) :
    (∃ C : ℝ, ∀ n : ℕ, ‖M ^ n‖ ≤ C) ↔ M = s • 1 := by
  have hnil := parabolic_nilpotent hs hdet htr
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (2 * s) • (M - s • 1)
  have hQ_sq : Q ^ 2 = 0 := by dsimp [Q]; rw [smul_pow, hnil, smul_zero]
  have hM_sq : M ^ 2 = 1 + Q := by
    have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by rwa [Matrix.det_fin_two] at hdet
    have htr' : M 0 0 + M 1 1 = 2 * s := by rwa [Matrix.trace_fin_two] at htr
    ext i j; revert i j; simp_rw [Fin.forall_fin_two]
    simp only [Q, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, Matrix.one_apply, Fin.isValue, ↓reduceIte, mul_one, mul_zero,
      sub_zero, zero_add, zero_ne_one, one_ne_zero]
    exact ⟨⟨by linear_combination M 0 0 * htr' - hdet' + 2 * hs,
      by linear_combination M 0 1 * htr'⟩,
      ⟨by linear_combination M 1 0 * htr',
      by linear_combination M 1 1 * htr' - hdet' + 2 * hs⟩⟩
  have heven (k : ℕ) : M ^ (2 * k) = 1 + (k : ℝ) • Q := by
    induction k with
    | zero => simp
    | succ m ih =>
      calc M ^ (2 * (m + 1)) = M ^ (2 * m) * M ^ 2 := by rw [Nat.mul_succ, pow_add]
        _ = (1 + (m : ℝ) • Q) * (1 + Q) := by rw [ih, hM_sq]
        _ = 1 + ((m + 1 : ℕ) : ℝ) • Q := by
            rw [add_mul, mul_add, mul_add, one_mul, mul_one, Matrix.smul_mul, ← sq, hQ_sq,
              smul_zero, add_zero, one_mul, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
            abel
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun hMs ↦ ⟨‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖, fun n ↦ ?_⟩⟩
  · by_contra hne
    have hs_ne : 2 * s ≠ 0 := fun h0 ↦ by nlinarith
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hne (sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left hs_ne))
    have hpos : 0 < ‖Q‖ := norm_pos_iff.2 hQ_ne
    obtain ⟨k, hk⟩ := exists_nat_gt ((max C 0 + ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖) / ‖Q‖)
    have hbound : (k : ℝ) * ‖Q‖ ≤ max C 0 + ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
      calc (k : ℝ) * ‖Q‖ = ‖(k : ℝ) • Q‖ := by
            rw [norm_smul (k : ℝ) Q, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
        _ = ‖M ^ (2 * k) - 1‖ := by rw [heven k, add_sub_cancel_left]
        _ ≤ ‖M ^ (2 * k)‖ + ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := norm_sub_le _ _
        _ ≤ max C 0 + ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ :=
            add_le_add ((hC (2 * k)).trans (le_max_left C 0)) le_rfl
    exact (((div_lt_iff₀ hpos).1 hk).trans_le hbound).false
  · rw [hMs, smul_pow, norm_smul, Real.norm_eq_abs, abs_pow]
    have habs : |s| = 1 := by rcases sq_eq_one_iff.1 hs with rfl | rfl <;> simp
    rw [habs, one_pow, one_pow, one_mul]

private theorem parabolic_eigenvectors_iff {M : Matrix (Fin 2) (Fin 2) ℝ} {s : ℝ} (hs : s ^ 2 = 1)
    (hdet : M.det = 1) (htr : M.trace = 2 * s) :
    (∃ v₁ v₂ : Fin 2 → ℂ, LinearIndependent ℂ ![v₁, v₂] ∧
      (∃ μ₁ : ℂ, M.map Complex.ofReal *ᵥ v₁ = μ₁ • v₁) ∧
      (∃ μ₂ : ℂ, M.map Complex.ofReal *ᵥ v₂ = μ₂ • v₂)) ↔ M = s • 1 := by
  constructor
  · rintro ⟨v₁, v₂, hli, ⟨μ₁, hμ₁⟩, ⟨μ₂, hμ₂⟩⟩
    have hnil := parabolic_nilpotent hs hdet htr
    let Nc : Matrix (Fin 2) (Fin 2) ℂ := M.map Complex.ofReal - (s : ℂ) • 1
    have hNc_sq : Nc ^ 2 = 0 := by
      ext i j
      have hij : ((M - s • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2) i j = 0 := by
        rw [hnil, Matrix.zero_apply]
      revert i j hij; simp_rw [Fin.forall_fin_two]
      refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩ <;>
      · simp only [Nc, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.map_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.zero_apply, Fin.isValue,
          ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero, sub_zero] at h ⊢
        exact_mod_cast h
    have heig {v : Fin 2 → ℂ} (hv : v ≠ 0) {μ : ℂ}
        (hμ : M.map Complex.ofReal *ᵥ v = μ • v) : Nc *ᵥ v = 0 := by
      have hstep : Nc *ᵥ v = (μ - (s : ℂ)) • v := by
        simp only [Nc, Matrix.sub_mulVec, hμ, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
      have hsq : ((μ - (s : ℂ)) ^ 2) • v = 0 := by
        calc ((μ - (s : ℂ)) ^ 2) • v = Nc *ᵥ (Nc *ᵥ v) := by
              rw [hstep, Matrix.mulVec_smul, hstep, smul_smul, sq]
          _ = (Nc ^ 2) *ᵥ v := by rw [sq, Matrix.mulVec_mulVec]
          _ = 0 := by rw [hNc_sq, Matrix.zero_mulVec]
      rw [hstep, sq_eq_zero_iff.1 ((smul_eq_zero.1 hsq).resolve_right hv), zero_smul]
    let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ ![v₁, v₂] j i
    have hdetV : IsUnit V.det := isUnit_iff_ne_zero.2 (det_ne_zero_of_linearIndependent_fin_two hli)
    have hmul0 : Nc * V = 0 := by
      ext i j; revert j; rw [Fin.forall_fin_two]
      exact ⟨congrFun (heig (hli.ne_zero 0) hμ₁) i, congrFun (heig (hli.ne_zero 1) hμ₂) i⟩
    have hNc0 : Nc = 0 := by
      calc Nc = Nc * (V * V⁻¹) := by rw [Matrix.mul_nonsing_inv V hdetV, Matrix.mul_one]
        _ = (Nc * V) * V⁻¹ := (Matrix.mul_assoc Nc V V⁻¹).symm
        _ = 0 := by rw [hmul0, Matrix.zero_mul]
    ext i j; apply Complex.ofReal_injective
    have hij := congrFun (congrFun (sub_eq_zero.1 hNc0) i) j
    by_cases heq : i = j
    · subst heq
      simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
        mul_one] using hij
    · simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne heq,
        mul_zero, Complex.ofReal_zero] using hij
  · intro hMs
    have hMc : M.map Complex.ofReal = (s : ℂ) • 1 := by
      ext i j; rw [hMs]; by_cases heq : i = j <;> simp [heq]
    refine ⟨![1, 0], ![0, 1], Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_,
      ⟨(s : ℂ), by rw [hMc, Matrix.smul_mulVec, Matrix.one_mulVec]⟩,
      ⟨(s : ℂ), by rw [hMc, Matrix.smul_mulVec, Matrix.one_mulVec]⟩⟩
    revert i; rw [Fin.forall_fin_two]
    exact ⟨by simpa [Fin.sum_univ_two] using congrFun hg 0,
      by simpa [Fin.sum_univ_two] using congrFun hg 1⟩

/-- **Parabolic `+2` stability equivalence (`M = 1`)**. -/
theorem isMathieuStable_iff_eq_one_of_trace_eq_two {δ ε : ℝ}
    (htr : (mathieuMonodromy δ ε).trace = 2) :
    IsMathieuStable δ ε ↔ mathieuMonodromy δ ε = 1 := by
  rw [isMathieuStable_iff_monodromy_pow_bounded,
    parabolic_pow_bounded_iff (s := 1) (by norm_num) (det_mathieuMonodromy δ ε) (by linarith),
    one_smul]

/-- **Parabolic `+2` eigenvector characterization**: when `tr M = 2`, stability holds iff `M_ℂ`
admits two linearly independent eigenvectors. -/
theorem isMathieuStable_iff_linearIndependent_eigenvectors_of_trace_eq_two {δ ε : ℝ}
    (htr : (mathieuMonodromy δ ε).trace = 2) :
    IsMathieuStable δ ε ↔
      ∃ v₁ v₂ : Fin 2 → ℂ, LinearIndependent ℂ ![v₁, v₂] ∧
        (∃ μ₁ : ℂ, (mathieuMonodromy δ ε).map Complex.ofReal *ᵥ v₁ = μ₁ • v₁) ∧
        (∃ μ₂ : ℂ, (mathieuMonodromy δ ε).map Complex.ofReal *ᵥ v₂ = μ₂ • v₂) := by
  rw [isMathieuStable_iff_eq_one_of_trace_eq_two htr,
    parabolic_eigenvectors_iff (s := 1) (by norm_num) (det_mathieuMonodromy δ ε) (by linarith),
    one_smul]

/-- **Parabolic `-2` stability equivalence (`M = -1`)**. -/
theorem isMathieuStable_iff_eq_neg_one_of_trace_eq_neg_two {δ ε : ℝ}
    (htr : (mathieuMonodromy δ ε).trace = -2) :
    IsMathieuStable δ ε ↔ mathieuMonodromy δ ε = -1 := by
  rw [isMathieuStable_iff_monodromy_pow_bounded,
    parabolic_pow_bounded_iff (s := -1) (by norm_num) (det_mathieuMonodromy δ ε) (by linarith),
    neg_one_smul]

/-- **Parabolic `-2` eigenvector characterization**: when `tr M = -2`, stability holds iff `M_ℂ`
admits two linearly independent eigenvectors. -/
theorem isMathieuStable_iff_eigenvectors_of_trace_eq_neg_two {δ ε : ℝ}
    (htr : (mathieuMonodromy δ ε).trace = -2) :
    IsMathieuStable δ ε ↔
      ∃ v₁ v₂ : Fin 2 → ℂ, LinearIndependent ℂ ![v₁, v₂] ∧
        (∃ μ₁ : ℂ, (mathieuMonodromy δ ε).map Complex.ofReal *ᵥ v₁ = μ₁ • v₁) ∧
        (∃ μ₂ : ℂ, (mathieuMonodromy δ ε).map Complex.ofReal *ᵥ v₂ = μ₂ • v₂) := by
  rw [isMathieuStable_iff_eq_neg_one_of_trace_eq_neg_two htr,
    parabolic_eigenvectors_iff (s := -1) (by norm_num) (det_mathieuMonodromy δ ε) (by linarith),
    neg_one_smul]

end TraceTrichotomy

/-! ### Unmodulated (`ε = 0`) Explicit Benchmarks -/

section UnmodulatedBenchmarks

/-- Closed-form fundamental matrix of the unmodulated oscillator (`δ > 0`, `ε = 0`). -/
theorem mathieuFund_unmodulated_pos {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    mathieuFund δ 0 t = Matrix.of
      ![![Real.cos (Real.sqrt δ * t), Real.sin (Real.sqrt δ * t) / Real.sqrt δ],
        ![-Real.sqrt δ * Real.sin (Real.sqrt δ * t), Real.cos (Real.sqrt δ * t)]] := by
  set ω := Real.sqrt δ
  have hω_ne : ω ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
  have hω_sq : ω ^ 2 = δ := Real.sq_sqrt hδ.le
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1 / ω], ![-ω, 0]]
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s ↦ Real.cos (ω * s) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin (ω * s) • G
  have hF0 : F 0 = 1 := by
    ext i j; revert i j; simp_rw [Fin.forall_fin_two]; simp [F, G]
  have hderiv (s : ℝ) : HasDerivAt F (mathieuMatrix δ 0 s * F s) s := by
    have hlin : HasDerivAt (fun r ↦ ω * r) ω s := by
      simpa [mul_one] using (hasDerivAt_id s).const_mul ω
    have hcos : HasDerivAt (fun r ↦ Real.cos (ω * r)) (-Real.sin (ω * s) * ω) s :=
      (Real.hasDerivAt_cos (ω * s)).comp s hlin
    have hsin : HasDerivAt (fun r ↦ Real.sin (ω * r)) (Real.cos (ω * s) * ω) s :=
      (Real.hasDerivAt_sin (ω * s)).comp s hlin
    refine ((hcos.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add
      (hsin.smul_const G)).congr_deriv ?_
    ext i j; revert i j; simp_rw [Fin.forall_fin_two]
    simp only [F, G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mathieuMatrix_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    exact ⟨⟨by ring, by field_simp [hω_ne]; ring⟩,
      ⟨by rw [← hω_sq]; ring, by rw [← hω_sq]; field_simp [hω_ne]; ring⟩⟩
  have heq := TauCeti.eq_dysonSeriesLeft_mul (continuous_mathieuMatrix δ 0) hderiv t
  rw [hF0, Matrix.mul_one, ← mathieuFund_def] at heq
  rw [← heq]
  ext i j; revert i j; simp_rw [Fin.forall_fin_two]
  simp [F, G, div_eq_mul_inv, mul_comm]

/-- Monodromy trace `tr M = 2 cos (2π √δ)` of the unmodulated oscillator (`δ > 0`, `ε = 0`). -/
theorem trace_mathieuMonodromy_unmodulated_pos {δ : ℝ} (hδ : 0 < δ) :
    (mathieuMonodromy δ 0).trace = 2 * Real.cos (2 * Real.pi * Real.sqrt δ) := by
  rw [mathieuMonodromy_def, mathieuFund_unmodulated_pos hδ, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf

/-- **Unconditional stability along `δ > 0, ε = 0`**, including on all transition points. -/
theorem isMathieuStable_unmodulated_pos {δ : ℝ} (hδ : 0 < δ) : IsMathieuStable δ 0 := by
  rw [isMathieuStable_iff_monodromy_pow_bounded]
  have hω_pos : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  set B := max 1 (max (1 / Real.sqrt δ) (Real.sqrt δ))
  refine ⟨2 * B, fun n ↦ ?_⟩
  rw [show mathieuMonodromy δ 0 ^ n = mathieuFund δ 0 (2 * Real.pi * n) by
    simpa using (mathieuFund_add_two_pi_mul_nat δ 0 0 n).symm, mathieuFund_unmodulated_pos hδ]
  refine opNorm_le_of_entry_le _ (zero_le_one.trans (le_max_left 1 _)) ?_
  simp_rw [Fin.forall_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
  refine ⟨⟨(Real.abs_cos_le_one _).trans (le_max_left 1 _), ?_⟩,
    ⟨?_, (Real.abs_cos_le_one _).trans (le_max_left 1 _)⟩⟩
  · rw [abs_div, abs_of_pos hω_pos]
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hω_pos.le).trans
      ((le_max_left _ _).trans (le_max_right 1 _))
  · rw [abs_mul, abs_neg, abs_of_pos hω_pos]
    exact (mul_le_of_le_one_right hω_pos.le (Real.abs_sin_le_one _)).trans
      ((le_max_right _ _).trans (le_max_right 1 _))

/-- **Unmodulated `ε = 0` transition points**: at `δ = (k / 2)^2` (`k ≥ 1`),
`mathieuMonodromy = (-1)^k • 1` has trace `±2` and remains stable. -/
theorem mathieuMonodromy_unmodulated_transition {k : ℕ} (hk : 1 ≤ k) :
    mathieuMonodromy (((k : ℝ) / 2) ^ 2) 0 = ((-1 : ℝ) ^ k) • 1 ∧
      (mathieuMonodromy (((k : ℝ) / 2) ^ 2) 0).trace = 2 * (-1 : ℝ) ^ k ∧
      IsMathieuStable (((k : ℝ) / 2) ^ 2) 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := by
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk); positivity
  have hδ : 0 < ((k : ℝ) / 2) ^ 2 := sq_pos_of_pos hk_pos
  have harg : Real.sqrt (((k : ℝ) / 2) ^ 2) * (2 * Real.pi) = (k : ℝ) * Real.pi := by
    rw [Real.sqrt_sq hk_pos.le]; ring
  have hsin : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi k
  have hcos : Real.cos ((k : ℝ) * Real.pi) = (-1 : ℝ) ^ k := Real.cos_nat_mul_pi k
  have hM : mathieuMonodromy (((k : ℝ) / 2) ^ 2) 0 = ((-1 : ℝ) ^ k) • 1 := by
    rw [mathieuMonodromy_def, mathieuFund_unmodulated_pos hδ, harg, hsin, hcos]
    ext i j; revert i j; simp_rw [Fin.forall_fin_two]; simp
  refine ⟨hM, ?_, isMathieuStable_unmodulated_pos hδ⟩
  rw [hM, Matrix.trace_smul, Matrix.trace_fin_two]; simp; ring

/-- Closed-form fundamental matrix `![![1, t], ![0, 1]]` at `(δ, ε) = (0, 0)`. -/
theorem mathieuFund_zero_zero (t : ℝ) : mathieuFund 0 0 t = Matrix.of ![![1, t], ![0, 1]] := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • E
  have hF0 : F 0 = 1 := by simp [F]
  have hderiv (s : ℝ) : HasDerivAt F (mathieuMatrix 0 0 s * F s) s := by
    refine ((hasDerivAt_const s (1 : Matrix (Fin 2) (Fin 2) ℝ)).add
      ((hasDerivAt_id s).smul_const E)).congr_deriv ?_
    ext i j; revert i j; simp_rw [Fin.forall_fin_two]
    simp [F, E, Matrix.mul_apply, Fin.sum_univ_two]
  have heq := TauCeti.eq_dysonSeriesLeft_mul (continuous_mathieuMatrix 0 0) hderiv t
  rw [hF0, Matrix.mul_one, ← mathieuFund_def] at heq
  rw [← heq]
  ext i j; revert i j; simp_rw [Fin.forall_fin_two]; simp [F, E]

/-- **Degenerate Jordan instability at `(δ, ε) = (0, 0)`** (`tr M = 2`, `¬ IsMathieuStable 0 0`).
-/
theorem not_isMathieuStable_zero_zero :
    (mathieuMonodromy 0 0).trace = 2 ∧ ¬ IsMathieuStable 0 0 := by
  have hM : mathieuMonodromy 0 0 = Matrix.of ![![1, 2 * Real.pi], ![0, 1]] :=
    mathieuFund_zero_zero (2 * Real.pi)
  have htr : (mathieuMonodromy 0 0).trace = 2 := by rw [hM, Matrix.trace_fin_two]; norm_num
  refine ⟨htr, fun hst ↦ ?_⟩
  have h01 := congrFun (congrFun ((isMathieuStable_iff_eq_one_of_trace_eq_two htr).1 hst) 0) 1
  rw [hM] at h01
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
  exact Real.two_pi_pos.ne' h01

/-- Closed-form hyperbolic fundamental matrix at `(δ, ε) = (-1, 0)`. -/
theorem mathieuFund_neg_one_zero (t : ℝ) :
    mathieuFund (-1) 0 t =
      Matrix.of ![![Real.cosh t, Real.sinh t], ![Real.sinh t, Real.cosh t]] := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s ↦ Real.cosh s • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sinh s • H
  have hF0 : F 0 = 1 := by simp [F]
  have hderiv (s : ℝ) : HasDerivAt F (mathieuMatrix (-1) 0 s * F s) s := by
    refine (((Real.hasDerivAt_cosh s).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add
      ((Real.hasDerivAt_sinh s).smul_const H)).congr_deriv ?_
    ext i j; revert i j; simp_rw [Fin.forall_fin_two]
    simp [F, H, Matrix.mul_apply, Fin.sum_univ_two]
  have heq := TauCeti.eq_dysonSeriesLeft_mul (continuous_mathieuMatrix (-1) 0) hderiv t
  rw [hF0, Matrix.mul_one, ← mathieuFund_def] at heq
  rw [← heq]
  ext i j; revert i j; simp_rw [Fin.forall_fin_two]; simp [F, H]

/-- **Hyperbolic instability at `(δ, ε) = (-1, 0)`** (`tr M = 2 cosh (2π) > 2`). -/
theorem not_isMathieuStable_neg_one_zero :
    (mathieuMonodromy (-1) 0).trace = 2 * Real.cosh (2 * Real.pi) ∧
      2 < (mathieuMonodromy (-1) 0).trace ∧ ¬ IsMathieuStable (-1) 0 := by
  have htr : (mathieuMonodromy (-1) 0).trace = 2 * Real.cosh (2 * Real.pi) := by
    rw [mathieuMonodromy_def, mathieuFund_neg_one_zero, Matrix.trace_fin_two]; simp [two_mul]
  have hgt : 2 < (mathieuMonodromy (-1) 0).trace := by
    rw [htr, Real.cosh_eq, Real.exp_neg]
    have hexp_pos : 0 < Real.exp (2 * Real.pi) := Real.exp_pos _
    have hexp_ne : Real.exp (2 * Real.pi) ≠ 1 := (Real.one_lt_exp_iff.2 Real.two_pi_pos).ne'
    have hpos : 0 < (Real.exp (2 * Real.pi) - 1) ^ 2 / Real.exp (2 * Real.pi) :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hexp_ne)) hexp_pos
    have hid : (Real.exp (2 * Real.pi) - 1) ^ 2 / Real.exp (2 * Real.pi) =
        Real.exp (2 * Real.pi) - 2 + (Real.exp (2 * Real.pi))⁻¹ := by
      field_simp [hexp_pos.ne']; ring
    linarith
  exact ⟨htr, hgt, not_isMathieuStable_of_two_lt_abs_trace (hgt.trans_le (le_abs_self _))⟩

end UnmodulatedBenchmarks

end Papers.arxiv_2211_06294
