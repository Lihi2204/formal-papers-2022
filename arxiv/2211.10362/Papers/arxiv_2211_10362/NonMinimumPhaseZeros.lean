module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Capaldo, Paul Mella, "Damping
   analysis of Floating Offshore Wind Turbine (FOWT): a new control strategy reducing the
   platform vibrations", arXiv:2211.10362 (v1), https://arxiv.org/abs/2211.10362. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10362.StateSpace

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Minimum Phase Zeros (NMPZ) Analysis for Floating Offshore Wind Turbines

This module formalizes Section 1.3 (`NMPZ`) of Capaldo and Mella (`arXiv:2211.10362v1`), covering
non-minimum phase zeros of the blade-pitch-to-platform-pitch ($\beta \to \phi$) and
blade-pitch-to-rotor-speed ($\beta \to \omega$) transfer channels, the Stockhouse generator-torque
compensation law, Erratum 1 scaling counterexamples and repairs, and the numerical operating-point
verifications (Tables 1--3), using only standard Lean axioms.

## Main declarations

- `HasPositiveRealPartRoot`, `isFiniteInvariantZero_of_sisoNumerPoly_eval_eq_zero`,
  `exists_pos_re_isFiniteInvariantZero_of_hasPositiveRealPartRoot`
- `phiBetaNumerPoly`, `paperN31Poly`, `phiBetaNumerPoly_eq`, `phiBetaNumerPoly_indep_controller`,
  `phiBetaNumerPoly_eq_scale_paperN31Poly`, `paperN31Poly_ne_exact_counterexample`,
  `phiBetaNumerPoly_hasPositiveRealPartRoot_iff_paperN31Poly`, `laplace_phi_beta_eq`
- `PhiNmpzCond`, `phiNmpzZero`, `phiBetaNumerPoly_hasPositiveRealPartRoot_iff`,
  `phiNmpzZero_isFiniteInvariantZero`
- `omegaBetaNumerPoly`, `paperN21Poly`, `omegaBetaNumerPoly_eq`,
  `omegaBetaNumerPoly_eq_scale_paperN21Poly`, `omegaBetaNumerPoly_indep_beta_gains`,
  `paperN21Poly_ne_exact_counterexample`, `laplace_omega_beta_eq`
- `OmegaNmpzCond`, `omegaBetaNumerPoly_hasPositiveRealPartRoot_iff`
- `stockhouseKTaug`, `stockhouseKTaug_ineq`, `not_omegaNmpzCond_of_stockhouseKTaug_one`,
  `omegaNmpzCond_stockhouseKTaug_iff`
- `table1PhiNmpzPoint`, `table2OmegaNmpzPoint`, `table3BothNmpzPoint` and their NMPZ
  classifications
-/

public section

namespace Papers.arxiv_2211_10362

open scoped Polynomial
open Matrix Polynomial Set MeasureTheory LaplaceTransform

/-! ### Non-minimum phase zero predicate and invariant zeros -/

/-- A real polynomial has a non-minimum phase zero when its complexification admits a root with
strictly positive real part. -/
def HasPositiveRealPartRoot (P : ℝ[X]) : Prop :=
  ∃ s : ℂ, 0 < s.re ∧ (P.map Complex.ofRealHom).eval s = 0

/-- Unfolding lemma for `HasPositiveRealPartRoot`. -/
@[simp]
lemma hasPositiveRealPartRoot_iff (P : ℝ[X]) :
    HasPositiveRealPartRoot P ↔ ∃ s : ℂ, 0 < s.re ∧ (P.map Complex.ofRealHom).eval s = 0 := by
  rfl

/-- A complex root of a real SISO numerator polynomial `Matrix.sisoNumerPoly A b c` that is not a
system pole (with `b ≠ 0`) is a complex finite invariant zero `Matrix.IsFiniteInvariantZero`. -/
theorem isFiniteInvariantZero_of_sisoNumerPoly_eval_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (b c : V → ℝ) {s : ℂ}
    (hnum : ((Matrix.sisoNumerPoly A b c).map Complex.ofRealHom).eval s = 0)
    (hden : ((Matrix.sisoDenomPoly A).map Complex.ofRealHom).eval s ≠ 0)
    (hb : b ≠ 0) :
    Matrix.IsFiniteInvariantZero (A.map Complex.ofRealHom) ((↑) ∘ b) ((↑) ∘ c) s := by
  have hden' : (Matrix.sisoDenomPoly (A.map Complex.ofRealHom)).eval s ≠ 0 := by
    rwa [Matrix.sisoDenomPoly_map]
  have hnum' :
      (Matrix.sisoNumerPoly (A.map Complex.ofRealHom) ((↑) ∘ b) ((↑) ∘ c)).eval s = 0 := by
    have hmap : (Matrix.sisoNumerPoly A b c).map Complex.ofRealHom =
        Matrix.sisoNumerPoly (A.map Complex.ofRealHom) ((↑) ∘ b) ((↑) ∘ c) :=
      (Matrix.sisoNumerPoly_map Complex.ofRealHom A b c).symm
    rwa [← hmap]
  have hb' : ((↑) ∘ b : V → ℂ) ≠ 0 := fun hzero ↦
    hb (funext fun i ↦ Complex.ofReal_injective (congr_fun hzero i))
  exact Matrix.isFiniteInvariantZero_of_eval_sisoNumerPoly_eq_zero hden' hnum' hb'

/-- Any right-half-plane root of `Matrix.sisoNumerPoly A b c` not cancelled by a system pole
yields a strictly right-half-plane finite invariant zero when `b ≠ 0`. -/
theorem exists_pos_re_isFiniteInvariantZero_of_hasPositiveRealPartRoot {V : Type*} [Fintype V]
    [DecidableEq V] (A : Matrix V V ℝ) (b c : V → ℝ)
    (h : HasPositiveRealPartRoot (Matrix.sisoNumerPoly A b c))
    (hden : ∀ s : ℂ, 0 < s.re →
      ((Matrix.sisoNumerPoly A b c).map Complex.ofRealHom).eval s = 0 →
      ((Matrix.sisoDenomPoly A).map Complex.ofRealHom).eval s ≠ 0)
    (hb : b ≠ 0) :
    ∃ s : ℂ, 0 < s.re ∧
      Matrix.IsFiniteInvariantZero (A.map Complex.ofRealHom) ((↑) ∘ b) ((↑) ∘ c) s := by
  rcases h with ⟨s, hs_re, hs_root⟩
  exact ⟨s, hs_re,
    isFiniteInvariantZero_of_sisoNumerPoly_eval_eq_zero A b c hs_root (hden s hs_re hs_root) hb⟩

/-! ### Private algebraic and Laplace projection helpers -/

private lemma table1BaselinePoint_eq :
    table1BaselinePoint =
      ⟨1, 310000, 30000000, 100000, 1450000, 150, 2980.9, 354.8,
        -58597.1, -5658.0, -152347.8, -16052.2, 1000⟩ :=
  table1BaselinePoint_def

private lemma hasPositiveRealPartRoot_C_mul_iff {a : ℝ} (ha : a ≠ 0) (P : ℝ[X]) :
    HasPositiveRealPartRoot (C a * P) ↔ HasPositiveRealPartRoot P := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  simp only [hasPositiveRealPartRoot_iff, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.eval_mul, Polynomial.eval_C, Complex.ofRealHom_eq_coe, mul_eq_zero, haC, false_or]

private lemma resolvent_eq (p : FowtLinearization) (K : PitchController) (s : ℝ) :
    s • (1 : Matrix (Fin 4) (Fin 4) ℝ) - closedLoopMatrix p K =
      ![![s, -1, 0, 0],
        ![-(K.kI * (p.Ng / p.Jr) * p.dTaBeta),
          s - (p.Ng / p.Jr) * (p.dTaOmg + K.kP * p.dTaBeta),
          0,
          -((p.Ng / p.Jr) * (-p.ht * p.dTaV + K.kBeta * p.dTaBeta - K.kTaug * p.Ng))],
        ![0, 0, s, -1],
        ![-(K.kI * (p.ht / p.Jt) * p.dFaBeta),
          -((p.ht / p.Jt) * (p.dFaOmg + K.kP * p.dFaBeta)),
          p.Kt / p.Jt,
          s - (1 / p.Jt) * (-p.Dt - p.ht ^ 2 * p.dFaV + K.kBeta * p.ht * p.dFaBeta)]] := by
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, closedLoopMatrix_eq_explicit]
  fin_cases i <;> fin_cases j <;> simp

private lemma adjugate_2_1_resolvent (p : FowtLinearization) (K : PitchController) (s : ℝ) :
    (s • (1 : Matrix (Fin 4) (Fin 4) ℝ) - closedLoopMatrix p K).adjugate 2 1 =
      s * ((p.ht / p.Jt) * (p.dFaOmg + K.kP * p.dFaBeta)) +
        K.kI * (p.ht / p.Jt) * p.dFaBeta := by
  rw [Matrix.adjugate_apply, resolvent_eq, Matrix.det_succ_row _ 1, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.updateRow, Fin.succAbove]
  ring

private lemma adjugate_2_3_resolvent (p : FowtLinearization) (K : PitchController) (s : ℝ) :
    (s • (1 : Matrix (Fin 4) (Fin 4) ℝ) - closedLoopMatrix p K).adjugate 2 3 =
      s ^ 2 - s * ((p.Ng / p.Jr) * (p.dTaOmg + K.kP * p.dTaBeta)) -
        K.kI * (p.Ng / p.Jr) * p.dTaBeta := by
  rw [Matrix.adjugate_apply, resolvent_eq, Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.updateRow, Fin.succAbove]
  ring

private lemma adjugate_1_1_resolvent (p : FowtLinearization) (K : PitchController) (s : ℝ) :
    (s • (1 : Matrix (Fin 4) (Fin 4) ℝ) - closedLoopMatrix p K).adjugate 1 1 =
      s ^ 3 - s ^ 2 * ((1 / p.Jt) * (-p.Dt - p.ht ^ 2 * p.dFaV + K.kBeta * p.ht * p.dFaBeta)) +
        s * (p.Kt / p.Jt) := by
  rw [Matrix.adjugate_apply, resolvent_eq, Matrix.det_succ_row _ 1, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.updateRow, Fin.succAbove]
  ring

private lemma adjugate_1_3_resolvent (p : FowtLinearization) (K : PitchController) (s : ℝ) :
    (s • (1 : Matrix (Fin 4) (Fin 4) ℝ) - closedLoopMatrix p K).adjugate 1 3 =
      s ^ 2 * ((p.Ng / p.Jr) * (-p.ht * p.dTaV + K.kBeta * p.dTaBeta - K.kTaug * p.Ng)) := by
  rw [Matrix.adjugate_apply, resolvent_eq, Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.updateRow, Fin.succAbove]
  ring

private lemma laplace_beta_channel_eq (p : FowtLinearization) (K : PitchController) (i : Fin 4)
    {x x' u : ℝ → Fin 4 → ℝ} {s : ℂ}
    (hcont : ∀ k, ContinuousOn (fun t ↦ (x t k : ℂ)) (Ici 0))
    (hderiv : ∀ k, ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun τ ↦ (x τ k : ℂ)) (x' t k : ℂ) t)
    (hzero : ∀ k, x 0 k = 0)
    (hx_int : ∀ k, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (x t k : ℂ)) (Ioi 0))
    (hx'_int : ∀ k, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (x' t k : ℂ)) (Ioi 0))
    (hu_int : ∀ j, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (u t j : ℂ)) (Ioi 0))
    (hu_beta : ∀ t ∈ Ioi (0 : ℝ), u t 1 = 0 ∧ u t 2 = 0 ∧ u t 3 = 0)
    (hode : ∀ t ∈ Ioi (0 : ℝ),
      x' t = (closedLoopMatrix p K).mulVec (x t) + (combinedInputMatrix p).mulVec (u t)) :
    ((fowtCharPoly p K).map Complex.ofRealHom).eval s *
        complexLaplace (fun t ↦ (x t i : ℂ)) s =
      ((Matrix.sisoNumerPoly (closedLoopMatrix p K) (fun k ↦ combinedInputMatrix p k 0)
          (Pi.single i 1)).map Complex.ofRealHom).eval s *
        complexLaplace (fun t ↦ (u t 0 : ℂ)) s := by
  have hchar := congr_fun
    (laplace_closedLoop_charPoly_eq p K hcont hderiv hzero hx_int hx'_int hu_int hode) i
  have hu1 : complexLaplace (fun t ↦ (u t 1 : ℂ)) s = 0 := by
    rw [complexLaplace_congr_Ioi (g := 0) fun t ht ↦ by simp [(hu_beta t ht).1],
      complexLaplace_zero]
  have hu2 : complexLaplace (fun t ↦ (u t 2 : ℂ)) s = 0 := by
    rw [complexLaplace_congr_Ioi (g := 0) fun t ht ↦ by simp [(hu_beta t ht).2.1],
      complexLaplace_zero]
  have hu3 : complexLaplace (fun t ↦ (u t 3 : ℂ)) s = 0 := by
    rw [complexLaplace_congr_Ioi (g := 0) fun t ht ↦ by simp [(hu_beta t ht).2.2],
      complexLaplace_zero]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    hu1, hu2, hu3, mul_zero, add_zero] at hchar
  rwa [fowtNumerMatrix_entry_eq_sisoNumerPoly] at hchar

private lemma exists_pos_re_quadratic_root_iff {b c : ℝ} (hc : 0 < c) :
    (∃ s : ℂ, 0 < s.re ∧ s ^ 2 + (b : ℂ) * s + (c : ℂ) = 0) ↔ b < 0 := by
  constructor
  · rintro ⟨s, hs_re, hs_eq⟩
    have hre : s.re ^ 2 - s.im ^ 2 + b * s.re + c = 0 := by
      have h := congr_arg Complex.re hs_eq; simp [sq] at h; linarith
    have him : s.im * (2 * s.re + b) = 0 := by
      have h := congr_arg Complex.im hs_eq; simp [sq] at h; linarith
    rcases mul_eq_zero.mp him with him0 | hlin
    · rw [him0] at hre; have : b * s.re < 0 := by nlinarith
      nlinarith
    · linarith
  · intro hb
    by_cases hdisc : 0 ≤ b ^ 2 - 4 * c
    · refine ⟨((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2 : ℝ), ?_, ?_⟩
      · simp only [Complex.ofReal_re]
        linarith [Real.sqrt_nonneg (b ^ 2 - 4 * c)]
      · exact_mod_cast (by
          have hsq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc
          nlinarith : (((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2 : ℝ) ^ 2 +
            b * ((-b + Real.sqrt (b ^ 2 - 4 * c)) / 2) + c = 0))
    · have hpos : 0 ≤ 4 * c - b ^ 2 := by linarith
      refine ⟨⟨-b / 2, Real.sqrt (4 * c - b ^ 2) / 2⟩, by change 0 < -b / 2; linarith, ?_⟩
      apply Complex.ext
      · have hsq : Real.sqrt (4 * c - b * b) * Real.sqrt (4 * c - b * b) = 4 * c - b * b := by
          have := Real.mul_self_sqrt hpos; rwa [sq] at this
        simp [sq]; linarith
      · simp [sq]; ring

/-! ### $\phi$-NMPZ: blade pitch $\beta$ to platform pitch $\phi$ channel -/

/-- Exact SISO numerator polynomial for the $\beta \to \phi$ transfer channel. -/
noncomputable def phiBetaNumerPoly (p : FowtLinearization) (K : PitchController) : ℝ[X] :=
  Matrix.sisoNumerPoly (closedLoopMatrix p K) (fun k ↦ combinedInputMatrix p k 0) (Pi.single 2 1)

/-- Definitional equation for `phiBetaNumerPoly`. -/
lemma phiBetaNumerPoly_def (p : FowtLinearization) (K : PitchController) :
    phiBetaNumerPoly p K =
      Matrix.sisoNumerPoly (closedLoopMatrix p K) (fun k ↦ combinedInputMatrix p k 0)
        (Pi.single 2 1) := by
  rfl

/-- Rescaled $\beta \to \phi$ numerator polynomial omitting the factor $N_g h_t / (J_r J_t)$. -/
noncomputable def paperN31Poly (p : FowtLinearization) : ℝ[X] :=
  C ((p.Jr / p.Ng) * p.dFaBeta) * X ^ 2 + C (p.dTaBeta * p.dFaOmg - p.dFaBeta * p.dTaOmg) * X

/-- Definitional equation for `paperN31Poly`. -/
lemma paperN31Poly_def (p : FowtLinearization) :
    paperN31Poly p =
      C ((p.Jr / p.Ng) * p.dFaBeta) * X ^ 2 +
        C (p.dTaBeta * p.dFaOmg - p.dFaBeta * p.dTaOmg) * X := by
  rfl

/-- Exact closed-form expression for `phiBetaNumerPoly`, showing exact cancellation of all
controller gains $k_P, k_I, k_\beta, k_{\tau_g}$. -/
theorem phiBetaNumerPoly_eq (p : FowtLinearization) (K : PitchController) :
    phiBetaNumerPoly p K =
      C ((p.ht / p.Jt) * p.dFaBeta) * X ^ 2 +
        C ((p.Ng * p.ht / (p.Jr * p.Jt)) * (p.dTaBeta * p.dFaOmg - p.dFaBeta * p.dTaOmg)) * X := by
  apply Polynomial.funext; intro s
  rw [phiBetaNumerPoly_def, Matrix.sisoNumerPoly_eval, single_dotProduct, one_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjugate_2_1_resolvent, adjugate_2_3_resolvent,
    combinedInputMatrix_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, mul_zero, add_zero, zero_add]
  ring

/-- The $\beta \to \phi$ numerator polynomial is completely independent of the controller `K`. -/
theorem phiBetaNumerPoly_indep_controller (p : FowtLinearization) (K₁ K₂ : PitchController) :
    phiBetaNumerPoly p K₁ = phiBetaNumerPoly p K₂ := by
  rw [phiBetaNumerPoly_eq, phiBetaNumerPoly_eq]

/-- Exact scaling relation between `phiBetaNumerPoly` and `paperN31Poly`. -/
theorem phiBetaNumerPoly_eq_scale_paperN31Poly (p : FowtLinearization) (K : PitchController)
    (hNg : p.Ng ≠ 0) (hJr : p.Jr ≠ 0) (hJt : p.Jt ≠ 0) :
    phiBetaNumerPoly p K = C (p.Ng * p.ht / (p.Jr * p.Jt)) * paperN31Poly p := by
  rw [phiBetaNumerPoly_eq, paperN31Poly_def, mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  congr 2; congr 1; field_simp [hNg, hJr, hJt]

/-- Counterexample showing that `paperN31Poly` disagrees with the actual $(3, 1)$ entry of the
numerator matrix $N(s)$ at $s = 1$ on `table1BaselinePoint`. -/
theorem paperN31Poly_ne_exact_counterexample :
    fowtNumerMatrix table1BaselinePoint (PitchController.reference 0 0) 1 2 0 ≠
      ((paperN31Poly table1BaselinePoint).map Complex.ofRealHom).eval 1 := by
  rw [fowtNumerMatrix_entry_eq_sisoNumerPoly]
  change ((phiBetaNumerPoly table1BaselinePoint (PitchController.reference 0 0)).map
      Complex.ofRealHom).eval 1 ≠ _
  have hphys := (FowtLinearization.isPhysical_iff _).mp
    table1BaselinePoint_isPhysical_and_aboveRated.1
  rw [phiBetaNumerPoly_eq_scale_paperN31Poly table1BaselinePoint _
    hphys.1.ne' hphys.2.1.ne' hphys.2.2.1.ne', paperN31Poly_def, table1BaselinePoint_eq]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Complex.ofRealHom_eq_coe, one_pow, mul_one]
  intro h; have hre := congr_arg Complex.re h; norm_num at hre

/-- Under physical structural positivity, `phiBetaNumerPoly` and `paperN31Poly` share the exact
same right-half-plane root existence property. -/
theorem phiBetaNumerPoly_hasPositiveRealPartRoot_iff_paperN31Poly (p : FowtLinearization)
    (K : PitchController) (hp : p.IsPhysical) :
    HasPositiveRealPartRoot (phiBetaNumerPoly p K) ↔ HasPositiveRealPartRoot (paperN31Poly p) := by
  rw [FowtLinearization.isPhysical_iff] at hp
  rcases hp with ⟨hNg, hJr, hJt, _, _, hht⟩
  rw [phiBetaNumerPoly_eq_scale_paperN31Poly p K hNg.ne' hJr.ne' hJt.ne']
  exact hasPositiveRealPartRoot_C_mul_iff (by positivity) (paperN31Poly p)

/-- Laplace-domain projection onto the platform pitch coordinate $\phi$ for an open-loop blade
pitch perturbation $u = (\beta_{ol}, 0, 0, 0)$. -/
theorem laplace_phi_beta_eq (p : FowtLinearization) (K : PitchController)
    {x x' u : ℝ → Fin 4 → ℝ} {s : ℂ}
    (hcont : ∀ k, ContinuousOn (fun t ↦ (x t k : ℂ)) (Ici 0))
    (hderiv : ∀ k, ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun τ ↦ (x τ k : ℂ)) (x' t k : ℂ) t)
    (hzero : ∀ k, x 0 k = 0)
    (hx_int : ∀ k, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (x t k : ℂ)) (Ioi 0))
    (hx'_int : ∀ k, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (x' t k : ℂ)) (Ioi 0))
    (hu_int : ∀ j, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (u t j : ℂ)) (Ioi 0))
    (hu_beta : ∀ t ∈ Ioi (0 : ℝ), u t 1 = 0 ∧ u t 2 = 0 ∧ u t 3 = 0)
    (hode : ∀ t ∈ Ioi (0 : ℝ),
      x' t = (closedLoopMatrix p K).mulVec (x t) + (combinedInputMatrix p).mulVec (u t)) :
    ((fowtCharPoly p K).map Complex.ofRealHom).eval s *
        complexLaplace (fun t ↦ (x t 2 : ℂ)) s =
      ((phiBetaNumerPoly p K).map Complex.ofRealHom).eval s *
        complexLaplace (fun t ↦ (u t 0 : ℂ)) s := by
  rw [phiBetaNumerPoly_def]
  exact laplace_beta_channel_eq p K 2 hcont hderiv hzero hx_int hx'_int hu_int hu_beta hode

/-- Aerodynamic criterion for a $\phi$-NMPZ:
$\partial_\omega \tau_a / \partial_\beta \tau_a < \partial_\omega F_a / \partial_\beta F_a$. -/
def PhiNmpzCond (p : FowtLinearization) : Prop :=
  p.dTaOmg / p.dTaBeta < p.dFaOmg / p.dFaBeta

/-- Unfolding lemma for `PhiNmpzCond`. -/
@[simp]
lemma phiNmpzCond_iff (p : FowtLinearization) :
    PhiNmpzCond p ↔ p.dTaOmg / p.dTaBeta < p.dFaOmg / p.dFaBeta := by
  rfl

/-- Explicit nonzero root of the $\beta \to \phi$ numerator polynomial. -/
noncomputable def phiNmpzZero (p : FowtLinearization) : ℝ :=
  (p.Ng / p.Jr) * (p.dTaOmg - p.dTaBeta * p.dFaOmg / p.dFaBeta)

/-- Definitional equation for `phiNmpzZero`. -/
lemma phiNmpzZero_def (p : FowtLinearization) :
    phiNmpzZero p = (p.Ng / p.Jr) * (p.dTaOmg - p.dTaBeta * p.dFaOmg / p.dFaBeta) := by
  rfl

private lemma phiBetaNumerPoly_map_eval_factor (p : FowtLinearization) (K : PitchController)
    (hp : p.IsPhysical) (har : p.IsAboveRated) (s : ℂ) :
    ((phiBetaNumerPoly p K).map Complex.ofRealHom).eval s =
      (((p.ht / p.Jt) * p.dFaBeta : ℝ) : ℂ) * s * (s - (phiNmpzZero p : ℂ)) := by
  rw [FowtLinearization.isPhysical_iff] at hp; rw [FowtLinearization.isAboveRated_iff] at har
  rcases hp with ⟨_, hJr, hJt, _, _, hht⟩; rcases har with ⟨_, _, _, _, _, hdFaBeta⟩
  have hcoeff :
      (p.Ng * p.ht / (p.Jr * p.Jt)) * (p.dTaBeta * p.dFaOmg - p.dFaBeta * p.dTaOmg) =
        -((p.ht / p.Jt) * p.dFaBeta) * phiNmpzZero p := by
    rw [phiNmpzZero_def]; field_simp [hJr.ne', hJt.ne', hdFaBeta.ne]; ring
  rw [phiBetaNumerPoly_eq, hcoeff]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Complex.ofRealHom_eq_coe, Complex.ofReal_mul,
    Complex.ofReal_neg]
  ring

private lemma zero_lt_phiNmpzZero_iff (p : FowtLinearization)
    (hp : p.IsPhysical) (har : p.IsAboveRated) :
    0 < phiNmpzZero p ↔ PhiNmpzCond p := by
  rw [FowtLinearization.isPhysical_iff] at hp; rw [FowtLinearization.isAboveRated_iff] at har
  rcases hp with ⟨hNg, hJr, _, _, _, _⟩; rcases har with ⟨_, _, _, _, hdTaBeta, _⟩
  rw [phiNmpzZero_def, phiNmpzCond_iff, mul_pos_iff_of_pos_left (div_pos hNg hJr), sub_pos]
  have hmul : p.dTaBeta * p.dFaOmg / p.dFaBeta = p.dTaBeta * (p.dFaOmg / p.dFaBeta) := by ring
  rw [hmul]
  constructor
  · intro h; exact (div_lt_iff_of_neg hdTaBeta).mpr (by linarith)
  · intro h; linarith [(div_lt_iff_of_neg hdTaBeta).mp h]

/-- Necessary and sufficient condition for a $\phi$-NMPZ at any physical above-rated point. -/
theorem phiBetaNumerPoly_hasPositiveRealPartRoot_iff (p : FowtLinearization) (K : PitchController)
    (hp : p.IsPhysical) (har : p.IsAboveRated) :
    HasPositiveRealPartRoot (phiBetaNumerPoly p K) ↔ PhiNmpzCond p := by
  have haC : ((((p.ht / p.Jt) * p.dFaBeta : ℝ) : ℂ)) ≠ 0 := by
    rw [FowtLinearization.isPhysical_iff] at hp; rw [FowtLinearization.isAboveRated_iff] at har
    rcases hp with ⟨_, _, hJt, _, _, hht⟩; rcases har with ⟨_, _, _, _, _, hdFaBeta⟩
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (div_ne_zero hht.ne' hJt.ne') hdFaBeta.ne)
  rw [hasPositiveRealPartRoot_iff, ← zero_lt_phiNmpzZero_iff p hp har]
  constructor
  · rintro ⟨s, hs_re, hs_eval⟩
    rw [phiBetaNumerPoly_map_eval_factor p K hp har s, mul_eq_zero, mul_eq_zero] at hs_eval
    have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hs_re; exact lt_irrefl 0 hs_re
    rcases hs_eval with (h1 | h2) | h3
    · exact absurd h1 haC
    · exact absurd h2 hs_ne
    · have hs_eq : s = (phiNmpzZero p : ℂ) := sub_eq_zero.mp h3
      rwa [hs_eq, Complex.ofReal_re] at hs_re
  · intro hpos
    exact ⟨(phiNmpzZero p : ℂ), by simpa using hpos,
      by rw [phiBetaNumerPoly_map_eval_factor p K hp har, sub_self, mul_zero]⟩

/-- Whenever `PhiNmpzCond p` holds and `phiNmpzZero p` is not cancelled by a closed-loop pole,
`phiNmpzZero p` is a strictly right-half-plane finite invariant zero of the $\beta \to \phi$
channel. -/
theorem phiNmpzZero_isFiniteInvariantZero (p : FowtLinearization) (K : PitchController)
    (hp : p.IsPhysical) (har : p.IsAboveRated) (hcond : PhiNmpzCond p)
    (hden : ((fowtCharPoly p K).map Complex.ofRealHom).eval (phiNmpzZero p : ℂ) ≠ 0) :
    0 < (phiNmpzZero p : ℂ).re ∧
      Matrix.IsFiniteInvariantZero ((closedLoopMatrix p K).map Complex.ofRealHom)
        (fun k ↦ (combinedInputMatrix p k 0 : ℂ)) (Pi.single 2 1) (phiNmpzZero p : ℂ) := by
  have hpos : 0 < phiNmpzZero p := (zero_lt_phiNmpzZero_iff p hp har).mpr hcond
  have hnum : ((phiBetaNumerPoly p K).map Complex.ofRealHom).eval (phiNmpzZero p : ℂ) = 0 := by
    rw [phiBetaNumerPoly_map_eval_factor p K hp har, sub_self, mul_zero]
  have hb : (fun k ↦ combinedInputMatrix p k 0) ≠ 0 := by
    intro h0
    have h3 : combinedInputMatrix p 3 0 = 0 := congr_fun h0 3
    rw [combinedInputMatrix_def] at h3
    change (p.ht / p.Jt) * p.dFaBeta = 0 at h3
    rw [FowtLinearization.isPhysical_iff] at hp; rw [FowtLinearization.isAboveRated_iff] at har
    rcases hp with ⟨_, _, hJt, _, _, hht⟩; rcases har with ⟨_, _, _, _, _, hdFaBeta⟩
    exact mul_ne_zero (div_ne_zero hht.ne' hJt.ne') hdFaBeta.ne h3
  have hsingle : ((↑) ∘ Pi.single (2 : Fin 4) (1 : ℝ) : Fin 4 → ℂ) = Pi.single 2 1 := by
    funext k; by_cases hk : k = 2
    · subst hk; simp
    · simp [hk]
  rw [fowtCharPoly_def] at hden; rw [phiBetaNumerPoly_def] at hnum
  refine ⟨by simpa using hpos, ?_⟩
  rw [← hsingle]
  exact isFiniteInvariantZero_of_sisoNumerPoly_eval_eq_zero (closedLoopMatrix p K)
    (fun k ↦ combinedInputMatrix p k 0) (Pi.single 2 1) hnum hden hb

/-! ### $\omega$-NMPZ: blade pitch $\beta$ to rotor speed $\omega$ channel -/

/-- Exact SISO numerator polynomial for the $\beta \to \omega$ transfer channel. -/
noncomputable def omegaBetaNumerPoly (p : FowtLinearization) (K : PitchController) : ℝ[X] :=
  Matrix.sisoNumerPoly (closedLoopMatrix p K) (fun k ↦ combinedInputMatrix p k 0) (Pi.single 1 1)

/-- Definitional equation for `omegaBetaNumerPoly`. -/
lemma omegaBetaNumerPoly_def (p : FowtLinearization) (K : PitchController) :
    omegaBetaNumerPoly p K =
      Matrix.sisoNumerPoly (closedLoopMatrix p K) (fun k ↦ combinedInputMatrix p k 0)
        (Pi.single 1 1) := by
  rfl

/-- Rescaled $\beta \to \omega$ numerator polynomial omitting the factor $N_g h_t / (J_r J_t)$. -/
noncomputable def paperN21Poly (p : FowtLinearization) (K : PitchController) : ℝ[X] :=
  C ((p.Jt / p.ht) * p.dTaBeta) * X ^ 3 +
    C ((p.Dt / p.ht) * p.dTaBeta + p.ht * (p.dTaBeta * p.dFaV - p.dFaBeta * p.dTaV) -
      K.kTaug * p.Ng * p.dFaBeta) * X ^ 2 +
    C ((p.Kt / p.ht) * p.dTaBeta) * X

/-- Definitional equation for `paperN21Poly`. -/
lemma paperN21Poly_def (p : FowtLinearization) (K : PitchController) :
    paperN21Poly p K =
      C ((p.Jt / p.ht) * p.dTaBeta) * X ^ 3 +
        C ((p.Dt / p.ht) * p.dTaBeta + p.ht * (p.dTaBeta * p.dFaV - p.dFaBeta * p.dTaV) -
          K.kTaug * p.Ng * p.dFaBeta) * X ^ 2 +
        C ((p.Kt / p.ht) * p.dTaBeta) * X := by
  rfl

/-- Exact closed-form expression for `omegaBetaNumerPoly`, showing exact cancellation of all
blade-pitch controller gains $k_P, k_I, k_\beta$. -/
theorem omegaBetaNumerPoly_eq (p : FowtLinearization) (K : PitchController) :
    omegaBetaNumerPoly p K =
      C ((p.Ng / p.Jr) * p.dTaBeta) * X ^ 3 +
        C ((p.Ng / (p.Jr * p.Jt)) *
          (p.Dt * p.dTaBeta + p.ht ^ 2 * (p.dTaBeta * p.dFaV - p.dFaBeta * p.dTaV) -
            K.kTaug * p.Ng * p.ht * p.dFaBeta)) * X ^ 2 +
        C ((p.Ng * p.Kt / (p.Jr * p.Jt)) * p.dTaBeta) * X := by
  apply Polynomial.funext; intro s
  rw [omegaBetaNumerPoly_def, Matrix.sisoNumerPoly_eval, single_dotProduct, one_mul,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjugate_1_1_resolvent, adjugate_1_3_resolvent,
    combinedInputMatrix_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, mul_zero, add_zero, zero_add]
  ring

/-- Exact scaling relation between `omegaBetaNumerPoly` and `paperN21Poly`. -/
theorem omegaBetaNumerPoly_eq_scale_paperN21Poly (p : FowtLinearization) (K : PitchController)
    (hJr : p.Jr ≠ 0) (hJt : p.Jt ≠ 0) (hht : p.ht ≠ 0) :
    omegaBetaNumerPoly p K = C (p.Ng * p.ht / (p.Jr * p.Jt)) * paperN21Poly p K := by
  rw [omegaBetaNumerPoly_eq, paperN21Poly_def, mul_add, mul_add, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← C_mul, ← C_mul, ← C_mul]
  have h1 : (p.Ng / p.Jr) * p.dTaBeta =
      p.Ng * p.ht / (p.Jr * p.Jt) * ((p.Jt / p.ht) * p.dTaBeta) := by field_simp [hJr, hJt, hht]
  have h2 : (p.Ng / (p.Jr * p.Jt)) *
        (p.Dt * p.dTaBeta + p.ht ^ 2 * (p.dTaBeta * p.dFaV - p.dFaBeta * p.dTaV) -
          K.kTaug * p.Ng * p.ht * p.dFaBeta) =
      p.Ng * p.ht / (p.Jr * p.Jt) *
        ((p.Dt / p.ht) * p.dTaBeta + p.ht * (p.dTaBeta * p.dFaV - p.dFaBeta * p.dTaV) -
          K.kTaug * p.Ng * p.dFaBeta) := by field_simp [hJr, hJt, hht]
  have h3 : (p.Ng * p.Kt / (p.Jr * p.Jt)) * p.dTaBeta =
      p.Ng * p.ht / (p.Jr * p.Jt) * ((p.Kt / p.ht) * p.dTaBeta) := by field_simp [hJr, hJt, hht]
  rw [h1, h2, h3]

/-- The $\beta \to \omega$ numerator polynomial depends on `K` only through $k_{\tau_g}$. -/
theorem omegaBetaNumerPoly_indep_beta_gains (p : FowtLinearization) (K₁ K₂ : PitchController)
    (hk : K₁.kTaug = K₂.kTaug) :
    omegaBetaNumerPoly p K₁ = omegaBetaNumerPoly p K₂ := by
  rw [omegaBetaNumerPoly_eq, omegaBetaNumerPoly_eq, hk]

/-- Counterexample showing that `paperN21Poly` disagrees with the actual $(2, 1)$ entry of the
numerator matrix $N(s)$ at $s = 1$ on `table1BaselinePoint`. -/
theorem paperN21Poly_ne_exact_counterexample :
    fowtNumerMatrix table1BaselinePoint (PitchController.reference 0 0) 1 1 0 ≠
      ((paperN21Poly table1BaselinePoint (PitchController.reference 0 0)).map
        Complex.ofRealHom).eval 1 := by
  rw [fowtNumerMatrix_entry_eq_sisoNumerPoly]
  change ((omegaBetaNumerPoly table1BaselinePoint (PitchController.reference 0 0)).map
      Complex.ofRealHom).eval 1 ≠ _
  have hphys := (FowtLinearization.isPhysical_iff _).mp
    table1BaselinePoint_isPhysical_and_aboveRated.1
  rw [omegaBetaNumerPoly_eq_scale_paperN21Poly table1BaselinePoint _
    hphys.2.1.ne' hphys.2.2.1.ne' hphys.2.2.2.2.2.ne', paperN21Poly_def, table1BaselinePoint_eq]
  simp only [PitchController.reference_kTaug, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Complex.ofRealHom_eq_coe, one_pow, mul_one]
  intro h; have hre := congr_arg Complex.re h; norm_num at hre

/-- Under physical structural positivity, `omegaBetaNumerPoly` and `paperN21Poly` share the exact
same right-half-plane root existence property. -/
theorem omegaBetaNumerPoly_hasPositiveRealPartRoot_iff_paperN21Poly (p : FowtLinearization)
    (K : PitchController) (hp : p.IsPhysical) :
    HasPositiveRealPartRoot (omegaBetaNumerPoly p K) ↔
      HasPositiveRealPartRoot (paperN21Poly p K) := by
  rw [FowtLinearization.isPhysical_iff] at hp
  rcases hp with ⟨hNg, hJr, hJt, _, _, hht⟩
  rw [omegaBetaNumerPoly_eq_scale_paperN21Poly p K hJr.ne' hJt.ne' hht.ne']
  exact hasPositiveRealPartRoot_C_mul_iff (by positivity) (paperN21Poly p K)

/-- Laplace-domain projection onto the rotor speed coordinate $\omega = \dot{\theta}$ for an
open-loop blade pitch perturbation $u = (\beta_{ol}, 0, 0, 0)$. -/
theorem laplace_omega_beta_eq (p : FowtLinearization) (K : PitchController)
    {x x' u : ℝ → Fin 4 → ℝ} {s : ℂ}
    (hcont : ∀ k, ContinuousOn (fun t ↦ (x t k : ℂ)) (Ici 0))
    (hderiv : ∀ k, ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun τ ↦ (x τ k : ℂ)) (x' t k : ℂ) t)
    (hzero : ∀ k, x 0 k = 0)
    (hx_int : ∀ k, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (x t k : ℂ)) (Ioi 0))
    (hx'_int : ∀ k, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (x' t k : ℂ)) (Ioi 0))
    (hu_int : ∀ j, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (u t j : ℂ)) (Ioi 0))
    (hu_beta : ∀ t ∈ Ioi (0 : ℝ), u t 1 = 0 ∧ u t 2 = 0 ∧ u t 3 = 0)
    (hode : ∀ t ∈ Ioi (0 : ℝ),
      x' t = (closedLoopMatrix p K).mulVec (x t) + (combinedInputMatrix p).mulVec (u t)) :
    ((fowtCharPoly p K).map Complex.ofRealHom).eval s *
        complexLaplace (fun t ↦ (x t 1 : ℂ)) s =
      ((omegaBetaNumerPoly p K).map Complex.ofRealHom).eval s *
        complexLaplace (fun t ↦ (u t 0 : ℂ)) s := by
  rw [omegaBetaNumerPoly_def]
  exact laplace_beta_channel_eq p K 1 hcont hderiv hzero hx_int hx'_int hu_int hu_beta hode

/-- Criterion for an $\omega$-NMPZ on the $\beta \to \omega$ channel as a function of
$k_{\tau_g}$. -/
def OmegaNmpzCond (p : FowtLinearization) (kTaug : ℝ) : Prop :=
  p.ht ^ 2 * (p.dFaV - (p.dTaV + kTaug * (p.Ng / p.ht)) * (p.dFaBeta / p.dTaBeta)) < -p.Dt

/-- Unfolding lemma for `OmegaNmpzCond`. -/
@[simp]
lemma omegaNmpzCond_iff (p : FowtLinearization) (kTaug : ℝ) :
    OmegaNmpzCond p kTaug ↔
      p.ht ^ 2 * (p.dFaV - (p.dTaV + kTaug * (p.Ng / p.ht)) * (p.dFaBeta / p.dTaBeta)) <
        -p.Dt := by
  rfl

/-- Necessary and sufficient condition for an $\omega$-NMPZ at any physical above-rated point. -/
theorem omegaBetaNumerPoly_hasPositiveRealPartRoot_iff (p : FowtLinearization)
    (K : PitchController) (hp : p.IsPhysical) (har : p.IsAboveRated) :
    HasPositiveRealPartRoot (omegaBetaNumerPoly p K) ↔ OmegaNmpzCond p K.kTaug := by
  rw [FowtLinearization.isPhysical_iff] at hp; rw [FowtLinearization.isAboveRated_iff] at har
  rcases hp with ⟨hNg, hJr, hJt, _, hKt, hht⟩; rcases har with ⟨_, _, _, _, hdTaBeta, _⟩
  set a : ℝ := (p.Ng / p.Jr) * p.dTaBeta
  set b : ℝ :=
    (p.Dt + p.ht ^ 2 * (p.dFaV - (p.dTaV + K.kTaug * (p.Ng / p.ht)) * (p.dFaBeta / p.dTaBeta))) /
      p.Jt
  set c : ℝ := p.Kt / p.Jt
  have haC : (a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (div_ne_zero hNg.ne' hJr.ne') hdTaBeta.ne)
  have hfactor : ∀ s : ℂ,
      ((omegaBetaNumerPoly p K).map Complex.ofRealHom).eval s =
        (a : ℂ) * s * (s ^ 2 + (b : ℂ) * s + (c : ℂ)) := by
    intro s
    have hcoeff2 :
        (p.Ng / (p.Jr * p.Jt)) *
            (p.Dt * p.dTaBeta + p.ht ^ 2 * (p.dTaBeta * p.dFaV - p.dFaBeta * p.dTaV) -
              K.kTaug * p.Ng * p.ht * p.dFaBeta) = a * b := by
      simp only [a, b]; field_simp [hJr.ne', hJt.ne', hht.ne', hdTaBeta.ne]; ring
    have hcoeff1 : (p.Ng * p.Kt / (p.Jr * p.Jt)) * p.dTaBeta = a * c := by
      simp only [a, c]; field_simp [hJr.ne', hJt.ne']
    rw [omegaBetaNumerPoly_eq, hcoeff2, hcoeff1]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Complex.ofRealHom_eq_coe]
    change (a : ℂ) * s ^ 3 + ((a * b : ℝ) : ℂ) * s ^ 2 + ((a * c : ℝ) : ℂ) * s = _
    push_cast; ring
  rw [hasPositiveRealPartRoot_iff]
  have hequiv :
      (∃ s : ℂ, 0 < s.re ∧ ((omegaBetaNumerPoly p K).map Complex.ofRealHom).eval s = 0) ↔
        (∃ s : ℂ, 0 < s.re ∧ s ^ 2 + (b : ℂ) * s + (c : ℂ) = 0) := by
    constructor
    · rintro ⟨s, hs_re, hs_eval⟩
      rw [hfactor s, mul_eq_zero, mul_eq_zero] at hs_eval
      have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hs_re; exact lt_irrefl 0 hs_re
      rcases hs_eval with (h1 | h2) | h3
      · exact absurd h1 haC
      · exact absurd h2 hs_ne
      · exact ⟨s, hs_re, h3⟩
    · rintro ⟨s, hs_re, hs_quad⟩
      exact ⟨s, hs_re, by rw [hfactor s, hs_quad, mul_zero]⟩
  rw [hequiv, exists_pos_re_quadratic_root_iff (div_pos hKt hJt), omegaNmpzCond_iff]
  simp only [b, div_lt_iff₀ hJt, zero_mul]
  constructor <;> intro h <;> linarith

/-! ### Stockhouse generator-torque compensation -/

/-- Stockhouse generator-torque compensation gain
$k_{\tau_g} = -m_{\tau_g} (h_t / N_g) \partial_v \tau_a$. -/
noncomputable def stockhouseKTaug (p : FowtLinearization) (mTaug : ℝ) : ℝ :=
  -mTaug * (p.ht / p.Ng) * p.dTaV

/-- Definitional equation for `stockhouseKTaug`. -/
lemma stockhouseKTaug_def (p : FowtLinearization) (mTaug : ℝ) :
    stockhouseKTaug p mTaug = -mTaug * (p.ht / p.Ng) * p.dTaV := by
  rfl

/-- For any $m_{\tau_g} \le 1$, the effective wind-torque coupling
$h_t \partial_v \tau_a + k_{\tau_g} N_g$ remains nonnegative. -/
theorem stockhouseKTaug_ineq (p : FowtLinearization) {mTaug : ℝ}
    (hp : p.IsPhysical) (har : p.IsAboveRated) (hm : mTaug ≤ 1) :
    0 ≤ p.ht * p.dTaV + stockhouseKTaug p mTaug * p.Ng := by
  rw [FowtLinearization.isPhysical_iff] at hp; rw [FowtLinearization.isAboveRated_iff] at har
  rcases hp with ⟨hNg, _, _, _, _, hht⟩; rcases har with ⟨hdTaV, _, _, _, _, _⟩
  have hrewrite :
      p.ht * p.dTaV + stockhouseKTaug p mTaug * p.Ng = (1 - mTaug) * (p.ht * p.dTaV) := by
    rw [stockhouseKTaug_def]; field_simp [hNg.ne']; ring
  rw [hrewrite]
  exact mul_nonneg (sub_nonneg.mpr hm) (mul_pos hht hdTaV).le

/-- Simplified $\omega$-NMPZ criterion under Stockhouse generator-torque compensation. -/
theorem omegaNmpzCond_stockhouseKTaug_iff (p : FowtLinearization) (mTaug : ℝ)
    (hp : p.IsPhysical) :
    OmegaNmpzCond p (stockhouseKTaug p mTaug) ↔
      p.ht ^ 2 * (p.dFaV - (1 - mTaug) * p.dTaV * (p.dFaBeta / p.dTaBeta)) < -p.Dt := by
  rw [FowtLinearization.isPhysical_iff] at hp
  rcases hp with ⟨hNg, _, _, _, _, hht⟩
  have hsimp : p.dTaV + stockhouseKTaug p mTaug * (p.Ng / p.ht) = (1 - mTaug) * p.dTaV := by
    rw [stockhouseKTaug_def]; field_simp [hNg.ne', hht.ne']; ring
  rw [omegaNmpzCond_iff, hsimp]

/-- Full Stockhouse generator-torque compensation ($m_{\tau_g} = 1$) always eliminates the
$\omega$-NMPZ at every physical above-rated operating point. -/
theorem not_omegaNmpzCond_of_stockhouseKTaug_one (p : FowtLinearization)
    (hp : p.IsPhysical) (har : p.IsAboveRated) :
    ¬ OmegaNmpzCond p (stockhouseKTaug p 1) := by
  rw [omegaNmpzCond_stockhouseKTaug_iff p 1 hp]
  rw [FowtLinearization.isPhysical_iff] at hp; rw [FowtLinearization.isAboveRated_iff] at har
  rcases hp with ⟨_, _, _, hDt, _, hht⟩; rcases har with ⟨_, hdFaV, _, _, _, _⟩
  have hpos : 0 < p.ht ^ 2 * p.dFaV := mul_pos (sq_pos_of_pos hht) hdFaV
  have hsimp : p.ht ^ 2 * (p.dFaV - (1 - 1) * p.dTaV * (p.dFaBeta / p.dTaBeta)) =
      p.ht ^ 2 * p.dFaV := by ring
  rw [hsimp]; linarith

/-! ### Tables 1, 2, 3 operating-point parameter verifications -/

/-- Operating point exhibiting a $\phi$-NMPZ without an $\omega$-NMPZ (using the same positive
structural parameters as `table1BaselinePoint`). -/
def table1PhiNmpzPoint : FowtLinearization :=
  ⟨1, 310000, 30000000, 100000, 1450000, 150, 3079, 355.6,
    -55499.5, -5820.4, -160140.5, -15260, 1000⟩

/-- Definitional equation for `table1PhiNmpzPoint`. -/
lemma table1PhiNmpzPoint_def :
    table1PhiNmpzPoint =
      ⟨1, 310000, 30000000, 100000, 1450000, 150, 3079, 355.6,
        -55499.5, -5820.4, -160140.5, -15260, 1000⟩ := by rfl

/-- Operating point exhibiting an $\omega$-NMPZ without a $\phi$-NMPZ (using the same positive
structural parameters as `table1BaselinePoint`). -/
def table2OmegaNmpzPoint : FowtLinearization :=
  ⟨1, 310000, 30000000, 100000, 1450000, 150, 2838, 303.0,
    -59428.7, -6282.9, -133058.7, -18247.0, 1000⟩

/-- Definitional equation for `table2OmegaNmpzPoint`. -/
lemma table2OmegaNmpzPoint_def :
    table2OmegaNmpzPoint =
      ⟨1, 310000, 30000000, 100000, 1450000, 150, 2838, 303.0,
        -59428.7, -6282.9, -133058.7, -18247.0, 1000⟩ := by rfl

/-- Operating point exhibiting both a $\phi$-NMPZ and an $\omega$-NMPZ simultaneously (using the
same positive structural parameters as `table1BaselinePoint`). -/
def table3BothNmpzPoint : FowtLinearization :=
  ⟨1, 310000, 30000000, 100000, 1450000, 150, 3105.0, 293.0,
    -51356.5, -7150.0, -148063.0, -16543.6, 1000⟩

/-- Definitional equation for `table3BothNmpzPoint`. -/
lemma table3BothNmpzPoint_def :
    table3BothNmpzPoint =
      ⟨1, 310000, 30000000, 100000, 1450000, 150, 3105.0, 293.0,
        -51356.5, -7150.0, -148063.0, -16543.6, 1000⟩ := by rfl

/-- Non-vacuity witness: `table1PhiNmpzPoint` is physical and above-rated. -/
theorem table1PhiNmpzPoint_isPhysical_and_aboveRated :
    table1PhiNmpzPoint.IsPhysical ∧ table1PhiNmpzPoint.IsAboveRated := by
  simp only [FowtLinearization.isPhysical_iff, FowtLinearization.isAboveRated_iff,
    table1PhiNmpzPoint]
  norm_num

/-- Non-vacuity witness: `table2OmegaNmpzPoint` is physical and above-rated. -/
theorem table2OmegaNmpzPoint_isPhysical_and_aboveRated :
    table2OmegaNmpzPoint.IsPhysical ∧ table2OmegaNmpzPoint.IsAboveRated := by
  simp only [FowtLinearization.isPhysical_iff, FowtLinearization.isAboveRated_iff,
    table2OmegaNmpzPoint]
  norm_num

/-- Non-vacuity witness: `table3BothNmpzPoint` is physical and above-rated. -/
theorem table3BothNmpzPoint_isPhysical_and_aboveRated :
    table3BothNmpzPoint.IsPhysical ∧ table3BothNmpzPoint.IsAboveRated := by
  simp only [FowtLinearization.isPhysical_iff, FowtLinearization.isAboveRated_iff,
    table3BothNmpzPoint]
  norm_num

/-- The baseline operating point does not satisfy `PhiNmpzCond`. -/
theorem table1BaselinePoint_not_phiNmpz : ¬ PhiNmpzCond table1BaselinePoint := by
  rw [phiNmpzCond_iff, table1BaselinePoint_eq]; norm_num

/-- For arbitrary $D_t \ge 0$ and $h_t > 0$, the baseline aerodynamic operating point has no
$\omega$-NMPZ at $k_{\tau_g} = 0$. -/
theorem table1BaselinePoint_not_omegaNmpz_of_nonneg_Dt (Dt ht : ℝ) (hDt : 0 ≤ Dt) (hht : 0 < ht) :
    ¬ OmegaNmpzCond { table1BaselinePoint with Dt := Dt, ht := ht } 0 := by
  rw [omegaNmpzCond_iff, table1BaselinePoint_eq]
  simp only [zero_mul, add_zero]
  have haero : (0 : ℝ) < 354.8 - 2980.9 * (-16052.2 / -152347.8) := by norm_num
  have hpos : 0 < ht ^ 2 * (354.8 - 2980.9 * (-16052.2 / -152347.8)) :=
    mul_pos (sq_pos_of_pos hht) haero
  linarith

/-- The baseline operating point does not satisfy `OmegaNmpzCond` at $k_{\tau_g} = 0$. -/
theorem table1BaselinePoint_not_omegaNmpz : ¬ OmegaNmpzCond table1BaselinePoint 0 := by
  have h := table1BaselinePoint_not_omegaNmpz_of_nonneg_Dt 100000 150 (by norm_num) (by norm_num)
  rw [table1BaselinePoint_eq] at h ⊢
  exact h

/-- The $\phi$-NMPZ operating point satisfies `PhiNmpzCond`. -/
theorem table1PhiNmpzPoint_phiNmpz : PhiNmpzCond table1PhiNmpzPoint := by
  simp only [phiNmpzCond_iff, table1PhiNmpzPoint]; norm_num

/-- The $\phi$-NMPZ operating point does not satisfy `OmegaNmpzCond` at $k_{\tau_g} = 0$. -/
theorem table1PhiNmpzPoint_not_omegaNmpz : ¬ OmegaNmpzCond table1PhiNmpzPoint 0 := by
  simp only [omegaNmpzCond_iff, table1PhiNmpzPoint]; norm_num

/-- The $\omega$-NMPZ operating point satisfies `OmegaNmpzCond` at $k_{\tau_g} = 0$. -/
theorem table2OmegaNmpzPoint_omegaNmpz : OmegaNmpzCond table2OmegaNmpzPoint 0 := by
  simp only [omegaNmpzCond_iff, table2OmegaNmpzPoint]; norm_num

/-- The $\omega$-NMPZ operating point does not satisfy `PhiNmpzCond`. -/
theorem table2OmegaNmpzPoint_not_phiNmpz : ¬ PhiNmpzCond table2OmegaNmpzPoint := by
  simp only [phiNmpzCond_iff, table2OmegaNmpzPoint]; norm_num

/-- The combined NMPZ operating point simultaneously satisfies both `PhiNmpzCond` and
`OmegaNmpzCond` at $k_{\tau_g} = 0$. -/
theorem table3BothNmpzPoint_both_nmpz :
    PhiNmpzCond table3BothNmpzPoint ∧ OmegaNmpzCond table3BothNmpzPoint 0 := by
  simp only [phiNmpzCond_iff, omegaNmpzCond_iff, table3BothNmpzPoint]; norm_num

end Papers.arxiv_2211_10362
