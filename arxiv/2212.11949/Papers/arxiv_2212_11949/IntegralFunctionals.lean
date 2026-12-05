module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalfa Douak, Pascal Maroni, "On a new
   class of 2-orthogonal polynomials, II_The integral representations", arXiv:2212.11949,
   https://arxiv.org/abs/2212.11949. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2212_11949.FunctionalEquation

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Adjoint Polynomial Operators, Integral Functionals, and System Uniqueness

This module formalizes the polynomial adjoint differential operators `(4.3a)–(4.5)`, uniqueness of
functional solutions to systems `(S₁)–(S₃)`, real/complex moment-integrability wrappers for
integral, Dirac, and starlike contour functionals, and improper integration-by-parts boundary
lemmas for Douak–Maroni (`arXiv:2212.11949`, Section 4) in Lean with standard axioms.

## Main declarations

* Adjoint differential polynomial operators: `Papers.«arxiv-2212.11949».FPoly`,
  `Papers.«arxiv-2212.11949».GPoly`, `Papers.«arxiv-2212.11949».FPoly₂`,
  `Papers.«arxiv-2212.11949».FPoly₃`, and dual-action evaluation identities.
* Uniqueness of solutions to `(S₁)–(S₃)`: `Papers.«arxiv-2212.11949».eq_dualSeq_of_system1`,
  `Papers.«arxiv-2212.11949».eq_dualSeq_of_system2`,
  `Papers.«arxiv-2212.11949».eq_dualSeq_of_system3`, and
  `Papers.«arxiv-2212.11949».isDOrthogonal_of_eq_dualSeq`.
* Integral, Dirac, and starlike contour functionals:
  `Papers.«arxiv-2212.11949».weightFunctional`,
  `Papers.«arxiv-2212.11949».diracIntegralFunctional`, and
  `Papers.«arxiv-2212.11949».starlikeFunctional`.
* Improper integral boundary helpers:
  `Papers.«arxiv-2212.11949».integral_Ioi_of_hasDerivAt_nhdsGT_zero`,
  `Papers.«arxiv-2212.11949».integral_Iic_of_hasDerivAt_nhdsLT_zero`, and
  `Papers.«arxiv-2212.11949».integral_univ_split_zero_of_hasDerivAt`.

## Source correspondence

* `main.tex`, Section 4 (lines 512–647):
  * Equations (4.1)–(4.7), (4.21)–(4.22): `weightFunctional`, `diracIntegralFunctional`.
  * Equations (4.3a)–(4.5): `FPoly`, `GPoly`, `system1_diff_eq_eval`, `system1_relation_eval`.
  * Dual forms of `(S₂)` and `(S₃)`: `FPoly₂`, `FPoly₃`, `system2_diff_eq_eval`,
    `system2_relation_eval`, `system3_diff_eq_eval`, `system3_relation_eval`.
  * Starlike 3-ray contour functional (`[17]`): `starlikeFunctional`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11949

open Filter MeasureTheory Polynomial Set
open scoped Topology

/-! ### 1. Differential Polynomial Operators and Dual Action -/

section DifferentialOperators

variable {K : Type*} [CommRing K]

/-- Second-order adjoint polynomial operator `F(f) = φ f'' - ϑ f' + χ f` from (4.3a). -/
@[expose] def FPoly (φ ϑ χ f : K[X]) : K[X] :=
  φ * derivative (derivative f) - ϑ * derivative f + χ * f

/-- Definitional unfolding of `FPoly`. -/
theorem FPoly_def (φ ϑ χ f : K[X]) :
    FPoly φ ϑ χ f = φ * derivative (derivative f) - ϑ * derivative f + χ * f := rfl

/-- Evaluation of `FPoly φ ϑ χ f` at a point `x : K`. -/
@[simp, grind =]
theorem FPoly_eval (φ ϑ χ f : K[X]) (x : K) :
    (FPoly φ ϑ χ f).eval x =
      φ.eval x * (derivative (derivative f)).eval x -
        ϑ.eval x * (derivative f).eval x + χ.eval x * f.eval x := by
  simp [FPoly_def]

/-- First-order adjoint polynomial operator `G(f) = -φ f' + ϱ f` from (4.3b). -/
@[expose] def GPoly (φ ϱ f : K[X]) : K[X] :=
  -φ * derivative f + ϱ * f

/-- Definitional unfolding of `GPoly`. -/
theorem GPoly_def (φ ϱ f : K[X]) : GPoly φ ϱ f = -φ * derivative f + ϱ * f := rfl

/-- Evaluation of `GPoly φ ϱ f` at a point `x : K`. -/
@[simp, grind =]
theorem GPoly_eval (φ ϱ f : K[X]) (x : K) :
    (GPoly φ ϱ f).eval x = -φ.eval x * (derivative f).eval x + ϱ.eval x * f.eval x := by
  simp [GPoly_def]

/-- Second-order adjoint polynomial operator for System 2: `F₂(f) = η f'' + ϑ f' - χ f`. -/
@[expose] def FPoly₂ (η : K) (ϑ χ f : K[X]) : K[X] :=
  C η * derivative (derivative f) + ϑ * derivative f - χ * f

/-- Definitional unfolding of `FPoly₂`. -/
theorem FPoly₂_def (η : K) (ϑ χ f : K[X]) :
    FPoly₂ η ϑ χ f = C η * derivative (derivative f) + ϑ * derivative f - χ * f := rfl

/-- Evaluation of `FPoly₂ η ϑ χ f` at a point `x : K`. -/
@[simp, grind =]
theorem FPoly₂_eval (η : K) (ϑ χ f : K[X]) (x : K) :
    (FPoly₂ η ϑ χ f).eval x =
      η * (derivative (derivative f)).eval x +
        ϑ.eval x * (derivative f).eval x - χ.eval x * f.eval x := by
  simp [FPoly₂_def]

/-- First-order adjoint polynomial operator for System 3: `F₃(f) = τ f - (σ f)'`. -/
@[expose] def FPoly₃ (σ τ f : K[X]) : K[X] :=
  τ * f - derivative (σ * f)

/-- Definitional unfolding of `FPoly₃`. -/
theorem FPoly₃_def (σ τ f : K[X]) : FPoly₃ σ τ f = τ * f - derivative (σ * f) := rfl

/-- Evaluation of `FPoly₃ σ τ f` at a point `x : K`. -/
@[simp, grind =]
theorem FPoly₃_eval (σ τ f : K[X]) (x : K) :
    (FPoly₃ σ τ f).eval x =
      τ.eval x * f.eval x -
        (σ.derivative.eval x * f.eval x + σ.eval x * f.derivative.eval x) := by
  simp [FPoly₃_def, derivative_mul]

/-- Dual action of the System 1 differential expression `(φ u₀)'' + (ϑ u₀)' + χ u₀` on `f`
equals `u₀ (FPoly φ ϑ χ f)` (equation (4.4)). -/
theorem system1_diff_eq_eval (φ ϑ χ : K[X]) (u₀ : K[X] →ₗ[K] K) (f : K[X]) :
    (distributionalDeriv (distributionalDeriv (leftMulFunctional φ u₀)) +
        distributionalDeriv (leftMulFunctional ϑ u₀) + leftMulFunctional χ u₀) f =
      u₀ (FPoly φ ϑ χ f) := by
  simp only [LinearMap.add_apply, distributionalDeriv_apply, leftMulFunctional_apply, FPoly_def,
    neg_neg, map_add, map_sub]
  ring

/-- Dual action of the System 1 relation expression `(φ u₀)' + ϱ u₀` on `f` equals
`u₀ (GPoly φ ϱ f)` (equation (4.5)). -/
theorem system1_relation_eval (φ ϱ : K[X]) (u₀ : K[X] →ₗ[K] K) (f : K[X]) :
    (distributionalDeriv (leftMulFunctional φ u₀) + leftMulFunctional ϱ u₀) f =
      u₀ (GPoly φ ϱ f) := by
  simp only [LinearMap.add_apply, distributionalDeriv_apply, leftMulFunctional_apply, GPoly_def,
    neg_mul, map_add, map_neg]

/-- Dual action of the System 2 differential expression `η • u₀'' - (ϑ u₀)' - χ u₀` on `f` equals
`u₀ (FPoly₂ η ϑ χ f)`. -/
theorem system2_diff_eq_eval (η : K) (ϑ χ : K[X]) (u₀ : K[X] →ₗ[K] K) (f : K[X]) :
    (η • distributionalDeriv (distributionalDeriv u₀) -
        distributionalDeriv (leftMulFunctional ϑ u₀) - leftMulFunctional χ u₀) f =
      u₀ (FPoly₂ η ϑ χ f) := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, distributionalDeriv_apply,
    leftMulFunctional_apply, FPoly₂_def, neg_neg, sub_neg_eq_add, map_sub, map_add,
    ← smul_eq_C_mul, map_smul]

/-- Dual action of `-distributionalDeriv u₀` on `f` equals `u₀ (derivative f)`. -/
theorem system2_relation_eval (u₀ : K[X] →ₗ[K] K) (f : K[X]) :
    (-distributionalDeriv u₀) f = u₀ (derivative f) := by
  simp

/-- Dual action of the System 3 differential expression `σ u₀' + τ u₀` on `f` equals
`u₀ (FPoly₃ σ τ f)`. -/
theorem system3_diff_eq_eval (σ τ : K[X]) (u₀ : K[X] →ₗ[K] K) (f : K[X]) :
    (leftMulFunctional σ (distributionalDeriv u₀) + leftMulFunctional τ u₀) f =
      u₀ (FPoly₃ σ τ f) := by
  simp only [LinearMap.add_apply, leftMulFunctional_apply, distributionalDeriv_apply, FPoly₃_def,
    map_sub]
  ring

/-- Dual action of the System 3 relation expression `δ₀ • u₁' - u₁` on `f` equals
`-u₁ (C δ₀ * derivative f + f)`. -/
theorem system3_relation_eval (δ₀ : K) (u₁ : K[X] →ₗ[K] K) (f : K[X]) :
    (δ₀ • distributionalDeriv u₁ - u₁) f = -u₁ (C δ₀ * derivative f + f) := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, distributionalDeriv_apply,
    map_add, ← smul_eq_C_mul, map_smul]
  ring

end DifferentialOperators

/-! ### 2. Uniqueness of Solutions to Systems `(S₁)–(S₃)` -/

section DegreeHelpers

private theorem linearMap_eq_zero_of_natDegree_le {K : Type*} [Field K] {L : K[X] →ₗ[K] K} {m : ℕ}
    (h : ∀ k ≤ m, L (X ^ k) = 0) {p : K[X]} (hp : p.natDegree ≤ m) : L p = 0 := by
  rw [as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
  simp only [← smul_eq_C_mul, map_sum, map_smul]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), smul_zero]

private theorem natDegree_derivative_pow_le {K : Type*} [Field K] (m : ℕ) :
    (derivative (X ^ m : K[X])).natDegree ≤ m - 1 := by
  cases m with
  | zero => simp
  | succ k =>
    refine (natDegree_derivative_le _).trans ?_
    rw [natDegree_X_pow]

private theorem natDegree_derivative_derivative_pow_le {K : Type*} [Field K] (m : ℕ) :
    (derivative (derivative (X ^ m : K[X]))).natDegree ≤ m - 2 := by
  refine (natDegree_derivative_le _).trans ?_
  exact (Nat.sub_le_sub_right (natDegree_derivative_pow_le (K := K) m) 1).trans (by omega)

private theorem natDegree_mul_le_of_le_one {K : Type*} [Field K] {a q : K[X]} (ha : a.natDegree ≤ 1)
    {d : ℕ} (hq : q.natDegree ≤ d) : (a * q).natDegree ≤ 1 + d :=
  natDegree_mul_le.trans (Nat.add_le_add ha hq)

end DegreeHelpers

section Uniqueness

variable {K : Type*} [Field K]

private theorem linearMap_eq_zero_of_FPoly_eq_zero {r s β₀ α₁ γ : K} {L : K[X] →ₗ[K] K}
    (hL0 : L 1 = 0)
    (hF : ∀ f : K[X], L (FPoly (phiPoly r s β₀ α₁ γ) (varthetaPoly s β₀ α₁) (chiPoly β₀) f) = 0) :
    L = 0 := by
  have hpow : ∀ n : ℕ, L (X ^ n) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => simpa using hL0
      | succ m =>
        let rem : K[X] :=
          phiPoly r s β₀ α₁ γ * derivative (derivative (X ^ m)) -
            varthetaPoly s β₀ α₁ * derivative (X ^ m) + C β₀ * X ^ m
        have hrem_deg : rem.natDegree ≤ m := by
          have h1 : (phiPoly r s β₀ α₁ γ * derivative (derivative (X ^ m))).natDegree ≤ m := by
            rcases Nat.lt_or_ge m 2 with hm2 | hm2
            · have hz : derivative (derivative (X ^ m : K[X])) = 0 := by
                interval_cases m <;> simp
              simp [hz]
            · exact (natDegree_mul_le_of_le_one (natDegree_phiPoly_le_one r s β₀ α₁ γ)
                (natDegree_derivative_derivative_pow_le m)).trans (by omega)
          have h2 : (varthetaPoly s β₀ α₁ * derivative (X ^ m)).natDegree ≤ m := by
            cases m with
            | zero => simp
            | succ k =>
              exact (natDegree_mul_le_of_le_one (natDegree_varthetaPoly_le_one s β₀ α₁)
                (natDegree_derivative_pow_le (k + 1))).trans (by omega)
          have h3 : (C β₀ * X ^ m).natDegree ≤ m :=
            (natDegree_C_mul_le β₀ _).trans (natDegree_X_pow m).le
          dsimp only [rem]
          simpa using natDegree_add_le_of_le (natDegree_sub_le_of_le h1 h2) h3
        have hsplit : X ^ (m + 1) =
            rem - FPoly (phiPoly r s β₀ α₁ γ) (varthetaPoly s β₀ α₁) (chiPoly β₀) (X ^ m) := by
          simp only [rem, FPoly_def, chiPoly_def, pow_succ']
          ring
        rw [hsplit, map_sub, hF, sub_zero]
        exact linearMap_eq_zero_of_natDegree_le (fun k hk ↦ ih k (Nat.lt_succ_of_le hk)) hrem_deg
  exact linearMap_ext_of_isMonicDegSeq isMonicDegSeq_X_pow hpow

private theorem linearMap_eq_zero_of_FPoly₂_eq_zero {s β₀ α₁ η : K} {L : K[X] →ₗ[K] K}
    (hL0 : L 1 = 0)
    (hF : ∀ f : K[X], L (FPoly₂ η (varthetaPoly s β₀ α₁) (chiPoly β₀) f) = 0) : L = 0 := by
  have hpow : ∀ n : ℕ, L (X ^ n) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => simpa using hL0
      | succ m =>
        let rem : K[X] :=
          C η * derivative (derivative (X ^ m)) +
            varthetaPoly s β₀ α₁ * derivative (X ^ m) - C β₀ * X ^ m
        have hrem_deg : rem.natDegree ≤ m := by
          have h1 : (C η * derivative (derivative (X ^ m))).natDegree ≤ m :=
            (natDegree_C_mul_le η _).trans ((natDegree_derivative_derivative_pow_le m).trans
              (by omega))
          have h2 : (varthetaPoly s β₀ α₁ * derivative (X ^ m)).natDegree ≤ m := by
            cases m with
            | zero => simp
            | succ k =>
              exact (natDegree_mul_le_of_le_one (natDegree_varthetaPoly_le_one s β₀ α₁)
                (natDegree_derivative_pow_le (k + 1))).trans (by omega)
          have h3 : (C β₀ * X ^ m).natDegree ≤ m :=
            (natDegree_C_mul_le β₀ _).trans (natDegree_X_pow m).le
          dsimp only [rem]
          simpa using natDegree_sub_le_of_le (natDegree_add_le_of_le h1 h2) h3
        have hsplit : X ^ (m + 1) =
            FPoly₂ η (varthetaPoly s β₀ α₁) (chiPoly β₀) (X ^ m) - rem := by
          simp only [rem, FPoly₂_def, chiPoly_def, pow_succ']
          ring
        rw [hsplit, map_sub, hF, zero_sub, neg_eq_zero]
        exact linearMap_eq_zero_of_natDegree_le (fun k hk ↦ ih k (Nat.lt_succ_of_le hk)) hrem_deg
  exact linearMap_ext_of_isMonicDegSeq isMonicDegSeq_X_pow hpow

private theorem linearMap_eq_zero_of_FPoly₃_eq_zero {r s β₀ α₁ : K} {L : K[X] →ₗ[K] K}
    (hL0 : L 1 = 0)
    (hF : ∀ f : K[X], L (FPoly₃ (sigmaPoly r s β₀ α₁) (tauPoly r s β₀) f) = 0) : L = 0 := by
  have hpow : ∀ n : ℕ, L (X ^ n) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => simpa using hL0
      | succ m =>
        let rem : K[X] := C β₀ * X ^ m - sigmaPoly r s β₀ α₁ * derivative (X ^ m)
        have hrem_deg : rem.natDegree ≤ m := by
          have h1 : (C β₀ * X ^ m).natDegree ≤ m :=
            (natDegree_C_mul_le β₀ _).trans (natDegree_X_pow m).le
          have h2 : (sigmaPoly r s β₀ α₁ * derivative (X ^ m)).natDegree ≤ m := by
            cases m with
            | zero => simp
            | succ k =>
              exact (natDegree_mul_le_of_le_one (natDegree_sigmaPoly_le_one r s β₀ α₁)
                (natDegree_derivative_pow_le (k + 1))).trans (by omega)
          dsimp only [rem]
          simpa using natDegree_sub_le_of_le h1 h2
        have hder_σ : derivative (sigmaPoly r s β₀ α₁) = C (deltaSeq r s 1) := by
          simp [sigmaPoly_def, derivative_sub, derivative_mul, derivative_C, derivative_X]
        have hsplit : X ^ (m + 1) =
            rem - FPoly₃ (sigmaPoly r s β₀ α₁) (tauPoly r s β₀) (X ^ m) := by
          rw [FPoly₃_def, derivative_mul, hder_σ]
          simp only [rem, tauPoly_def, pow_succ', map_add]
          ring
        rw [hsplit, map_sub, hF, sub_zero]
        exact linearMap_eq_zero_of_natDegree_le (fun k hk ↦ ih k (Nat.lt_succ_of_le hk)) hrem_deg
  exact linearMap_ext_of_isMonicDegSeq isMonicDegSeq_X_pow hpow

private theorem sub_dualSeq_zero_one {r s β₀ α₁ γ : K} {u₀ : K[X] →ₗ[K] K}
    (hu₀_one : u₀ 1 = 1) : (u₀ - dualSeq r s β₀ α₁ γ 0) 1 = 0 := by
  have hd1 : dualSeq r s β₀ α₁ γ 0 1 = 1 := by
    simpa [polySeq_zero] using (isDualSeq_dualSeq r s β₀ α₁ γ).apply_self 0
  simp [hu₀_one, hd1]

private theorem sub_dualSeq_F_eq_zero {r s β₀ α₁ γ : K} {u₀ : K[X] →ₗ[K] K}
    (F : K[X] → K[X]) (E : (K[X] →ₗ[K] K) → K[X] →ₗ[K] K)
    (hE : ∀ u f, E u f = u (F f))
    (h1 : E u₀ = 0) (h2 : E (dualSeq r s β₀ α₁ γ 0) = 0) (f : K[X]) :
    (u₀ - dualSeq r s β₀ α₁ γ 0) (F f) = 0 := by
  have hu := congrArg (fun L : K[X] →ₗ[K] K ↦ L f) h1
  have hd := congrArg (fun L : K[X] →ₗ[K] K ↦ L f) h2
  rw [hE, LinearMap.zero_apply] at hu hd
  simp [hu, hd]

variable [CharZero K]

/-- **Uniqueness for System `(S₁)`**: when `γ ≠ 0`, `δ₀ ≠ 0`, and `η ≠ 0`, any pair of linear
functionals `(u₀, u₁)` solving System 1 with `u₀ 1 = 1` must equal `(dualSeq 0, dualSeq 1)`. -/
theorem eq_dualSeq_of_system1 {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) (hδ₀ : deltaSeq r s 0 ≠ 0)
    (hη : etaParam r α₁ γ ≠ 0) {u₀ u₁ : K[X] →ₗ[K] K} (hu₀_one : u₀ 1 = 1)
    (h1 : distributionalDeriv (distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) u₀)) +
      distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) u₀) +
      leftMulFunctional (chiPoly β₀) u₀ = 0)
    (h2 : etaParam r α₁ γ • u₁ =
      distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) u₀) +
        leftMulFunctional (varrhoPoly r s β₀) u₀) :
    u₀ = dualSeq r s β₀ α₁ γ 0 ∧ u₁ = dualSeq r s β₀ α₁ γ 1 := by
  have hsys := system1_dualSeq r s β₀ α₁ γ hγ hδ₀
  have hu₀_eq : u₀ = dualSeq r s β₀ α₁ γ 0 :=
    sub_eq_zero.mp (linearMap_eq_zero_of_FPoly_eq_zero (sub_dualSeq_zero_one hu₀_one)
      (sub_dualSeq_F_eq_zero _
        (fun u ↦ distributionalDeriv (distributionalDeriv (leftMulFunctional
            (phiPoly r s β₀ α₁ γ) u)) +
          distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) u) +
          leftMulFunctional (chiPoly β₀) u)
        (fun _ _ ↦ system1_diff_eq_eval _ _ _ _ _) h1 hsys.1))
  refine ⟨hu₀_eq, ?_⟩
  have hηu : etaParam r α₁ γ • u₁ = etaParam r α₁ γ • dualSeq r s β₀ α₁ γ 1 := by
    rw [h2, hsys.2, hu₀_eq]
  exact smul_right_injective (K[X] →ₗ[K] K) hη hηu

/-- **Uniqueness for System `(S₂)`**: when `γ ≠ 0` and `δ₀ = 0`, any pair `(u₀, u₁)` solving
System 2 with `u₀ 1 = 1` must equal `(dualSeq 0, dualSeq 1)`. -/
theorem eq_dualSeq_of_system2 {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) (hδ₀ : deltaSeq r s 0 = 0)
    {u₀ u₁ : K[X] →ₗ[K] K} (hu₀_one : u₀ 1 = 1)
    (h1 : etaParam r α₁ γ • distributionalDeriv (distributionalDeriv u₀) -
      distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) u₀) -
      leftMulFunctional (chiPoly β₀) u₀ = 0)
    (h2 : u₁ = -distributionalDeriv u₀) :
    u₀ = dualSeq r s β₀ α₁ γ 0 ∧ u₁ = dualSeq r s β₀ α₁ γ 1 := by
  have hsys := system2_dualSeq r s β₀ α₁ γ hγ hδ₀
  have hu₀_eq : u₀ = dualSeq r s β₀ α₁ γ 0 :=
    sub_eq_zero.mp (linearMap_eq_zero_of_FPoly₂_eq_zero (sub_dualSeq_zero_one hu₀_one)
      (sub_dualSeq_F_eq_zero _
        (fun u ↦ etaParam r α₁ γ • distributionalDeriv (distributionalDeriv u) -
          distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) u) -
          leftMulFunctional (chiPoly β₀) u)
        (fun _ _ ↦ system2_diff_eq_eval _ _ _ _ _) h1 hsys.1))
  exact ⟨hu₀_eq, by rw [h2, hsys.2, hu₀_eq]⟩

/-- **Uniqueness for System `(S₃)`**: when `γ ≠ 0` and `η = 0`, any pair `(u₀, u₁)` solving
System 3 with `u₀ 1 = 1` must equal `(dualSeq 0, dualSeq 1)`. -/
theorem eq_dualSeq_of_system3 {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) (hη : etaParam r α₁ γ = 0)
    {u₀ u₁ : K[X] →ₗ[K] K} (hu₀_one : u₀ 1 = 1)
    (h1 : leftMulFunctional (sigmaPoly r s β₀ α₁) (distributionalDeriv u₀) +
      leftMulFunctional (tauPoly r s β₀) u₀ = 0)
    (h2 : deltaSeq r s 0 • distributionalDeriv u₁ - u₁ = distributionalDeriv u₀) :
    u₀ = dualSeq r s β₀ α₁ γ 0 ∧ u₁ = dualSeq r s β₀ α₁ γ 1 := by
  have hsys := system3_dualSeq r s β₀ α₁ γ hγ hη
  have hu₀_eq : u₀ = dualSeq r s β₀ α₁ γ 0 :=
    sub_eq_zero.mp (linearMap_eq_zero_of_FPoly₃_eq_zero (sub_dualSeq_zero_one hu₀_one)
      (sub_dualSeq_F_eq_zero _
        (fun u ↦ leftMulFunctional (sigmaPoly r s β₀ α₁) (distributionalDeriv u) +
          leftMulFunctional (tauPoly r s β₀) u)
        (fun _ _ ↦ system3_diff_eq_eval _ _ _ _) h1 hsys.1))
  refine ⟨hu₀_eq, ?_⟩
  let L₁ : K[X] →ₗ[K] K := u₁ - dualSeq r s β₀ α₁ γ 1
  have hL₁_rel : deltaSeq r s 0 • distributionalDeriv L₁ - L₁ = 0 := by
    refine LinearMap.ext fun f ↦ ?_
    have h2f := congrArg (fun L : K[X] →ₗ[K] K ↦ L f) h2
    have hsf := congrArg (fun L : K[X] →ₗ[K] K ↦ L f) hsys.2
    simp only [L₁, LinearMap.sub_apply, LinearMap.smul_apply, distributionalDeriv_apply,
      smul_eq_mul, ← hu₀_eq] at h2f hsf ⊢
    rw [LinearMap.zero_apply]
    linear_combination h2f - hsf
  have hL₁_pow : ∀ n : ℕ, L₁ (X ^ n) = 0 := by
    intro n
    induction n with
    | zero =>
      have h0 := congrArg (fun L : K[X] →ₗ[K] K ↦ L 1) hL₁_rel
      simpa [distributionalDeriv_apply] using h0
    | succ m ih =>
      have hm := congrArg (fun L : K[X] →ₗ[K] K ↦ L (X ^ (m + 1))) hL₁_rel
      rw [LinearMap.zero_apply, system3_relation_eval, neg_eq_zero, map_add, derivative_X_pow] at hm
      simp only [Nat.add_sub_cancel, ← smul_eq_C_mul, map_smul, smul_eq_mul, ih, mul_zero,
        zero_add] at hm
      exact hm
  exact sub_eq_zero.mp (linearMap_ext_of_isMonicDegSeq isMonicDegSeq_X_pow hL₁_pow)

end Uniqueness

/-- Convenience bridge: if `u₀ = dualSeq ... 0`, `u₁ = dualSeq ... 1`, and `γ_k ≠ 0` for all
`k ≥ 1`, then `polySeq` is 2-orthogonal with respect to `![u₀, u₁]`. -/
theorem isDOrthogonal_of_eq_dualSeq {K : Type*} [Field K] {r s β₀ α₁ γ : K}
    {u₀ u₁ : K[X] →ₗ[K] K} (hu₀ : u₀ = dualSeq r s β₀ α₁ γ 0)
    (hu₁ : u₁ = dualSeq r s β₀ α₁ γ 1) (hγ : ∀ k : ℕ, 1 ≤ k → gammaCoeff r s α₁ γ k ≠ 0) :
    IsDOrthogonal 2 (polySeq r s β₀ α₁ γ) ![u₀, u₁] := by
  subst hu₀; subst hu₁
  exact isDOrthogonal_polySeq hγ

/-! ### 3. Integral, Dirac, and Starlike Contour Functionals -/

section Functionals

/-- Moment integrability implies polynomial-weighted integrability for any `p : ℝ[X]`. -/
theorem integrableOn_eval_mul {s : Set ℝ} {w : ℝ → ℝ}
    (hw : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ n * w x) s) (p : ℝ[X]) :
    IntegrableOn (fun x : ℝ ↦ p.eval x * w x) s := by
  have heq : (fun x : ℝ ↦ p.eval x * w x) =
      fun x : ℝ ↦ ∑ i ∈ p.support, p.coeff i * (x ^ i * w x) := by
    ext x
    rw [eval_eq_sum, sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq]
  exact integrable_finsetSum _ fun i _ ↦ (hw i).const_mul (p.coeff i)

/-- Moment integrability on `ℝ` implies polynomial-weighted integrability on `ℝ`. -/
theorem integrable_eval_mul {w : ℝ → ℝ} (hw : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * w x))
    (p : ℝ[X]) : Integrable (fun x : ℝ ↦ p.eval x * w x) :=
  integrableOn_univ.mp (integrableOn_eval_mul (fun n ↦ (hw n).integrableOn) p)

private theorem tendsto_finset_sum_zero {α : Type*} {E : Type*} [NormedAddCommGroup E]
    {F : Filter α} {s : Finset ℕ} {f : ℕ → α → E}
    (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) F (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    have ha0 : Tendsto (f a) F (𝓝 0) := hf a (Finset.mem_insert_self a s)
    have hs0 : Tendsto (fun x ↦ ∑ i ∈ s, f i x) F (𝓝 0) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using ha0.add hs0

/-- Monomial vanishing along a filter `F` propagates to all polynomial products `p.eval x * w x`. -/
theorem tendsto_eval_mul_zero_of_pow {F : Filter ℝ} {w : ℝ → ℝ}
    (hw : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w x) F (𝓝 0)) (p : ℝ[X]) :
    Tendsto (fun x : ℝ ↦ p.eval x * w x) F (𝓝 0) := by
  have heq : (fun x : ℝ ↦ p.eval x * w x) =
      fun x : ℝ ↦ ∑ i ∈ p.support, p.coeff i * (x ^ i * w x) := by
    ext x
    rw [eval_eq_sum, sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq]
  exact tendsto_finset_sum_zero fun i _ ↦ by simpa using (hw i).const_mul (p.coeff i)

/-- Complex moment vanishing along a filter `F` propagates to rotated polynomial products
`p.eval (z * t) * w t`. -/
theorem tendsto_complex_eval_comp_mul_zero_of_pow {F : Filter ℝ} {w : ℝ → ℂ}
    (hw : ∀ n : ℕ, Tendsto (fun t : ℝ ↦ (t : ℂ) ^ n * w t) F (𝓝 0)) (z : ℂ) (p : ℂ[X]) :
    Tendsto (fun t : ℝ ↦ p.eval (z * (t : ℂ)) * w t) F (𝓝 0) := by
  have heq : (fun t : ℝ ↦ p.eval (z * (t : ℂ)) * w t) =
      fun t : ℝ ↦ ∑ i ∈ p.support, (p.coeff i * z ^ i) * ((t : ℂ) ^ i * w t) := by
    ext t
    rw [eval_eq_sum, sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow]
    ring
  rw [heq]
  exact tendsto_finset_sum_zero fun i _ ↦ by
    simpa using (hw i).const_mul (p.coeff i * z ^ i)

/-- Complex moment integrability on `Ioi 0` implies polynomial-weighted integrability along a
rotated ray `t ↦ z * t`. -/
theorem integrableOn_complex_eval_comp_mul {w : ℝ → ℂ}
    (hw : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * w t) (Ioi 0))
    (z : ℂ) (p : ℂ[X]) :
    IntegrableOn (fun t : ℝ ↦ p.eval (z * (t : ℂ)) * w t) (Ioi 0) := by
  have heq : (fun t : ℝ ↦ p.eval (z * (t : ℂ)) * w t) =
      fun t : ℝ ↦ ∑ i ∈ p.support, (p.coeff i * z ^ i) * ((t : ℂ) ^ i * w t) := by
    ext t
    rw [eval_eq_sum, sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow]
    ring
  rw [heq]
  exact integrable_finsetSum _ fun i _ ↦ (hw i).const_mul (p.coeff i * z ^ i)

/-- Real integral linear functional `f ↦ ∫ x in s, f.eval x * w x` on `ℝ[X]`, defined for any
(possibly signed) weight `w` whose monomial moments are integrable on `s`. -/
@[expose] def weightFunctional (s : Set ℝ) (w : ℝ → ℝ)
    (hw : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ n * w x) s) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun f := ∫ x in s, f.eval x * w x
  map_add' f g := by
    simp only [eval_add, add_mul]
    exact integral_add (integrableOn_eval_mul hw f) (integrableOn_eval_mul hw g)
  map_smul' c f := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact integral_const_mul c _

/-- Definitional evaluation of `weightFunctional`. -/
@[simp, grind =]
theorem weightFunctional_apply (s : Set ℝ) (w : ℝ → ℝ)
    (hw : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ n * w x) s) (f : ℝ[X]) :
    weightFunctional s w hw f = ∫ x in s, f.eval x * w x := rfl

/-- Real integral-plus-Dirac functional `f ↦ (∫ x in s, f.eval x * w x) + lam * f.eval 0` on
`ℝ[X]` (equations (4.21)–(4.22)). -/
@[expose] def diracIntegralFunctional (s : Set ℝ) (w : ℝ → ℝ)
    (hw : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ n * w x) s) (lam : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun f := (∫ x in s, f.eval x * w x) + lam * f.eval 0
  map_add' f g := by
    have hadd := (weightFunctional s w hw).map_add f g
    simp only [weightFunctional_apply] at hadd
    rw [hadd, eval_add]
    ring
  map_smul' c f := by
    have hsmul := (weightFunctional s w hw).map_smul c f
    simp only [weightFunctional_apply] at hsmul
    rw [hsmul, eval_smul, smul_eq_mul, RingHom.id_apply]
    ring

/-- Definitional evaluation of `diracIntegralFunctional`. -/
@[simp, grind =]
theorem diracIntegralFunctional_apply (s : Set ℝ) (w : ℝ → ℝ)
    (hw : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ n * w x) s) (lam : ℝ) (f : ℝ[X]) :
    diracIntegralFunctional s w hw lam f = (∫ x in s, f.eval x * w x) + lam * f.eval 0 := rfl

/-- When the Dirac weight vanishes (`lam = 0`), `diracIntegralFunctional` reduces to
`weightFunctional`. -/
@[simp]
theorem diracIntegralFunctional_zero_right (s : Set ℝ) (w : ℝ → ℝ)
    (hw : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ n * w x) s) :
    diracIntegralFunctional s w hw 0 = weightFunctional s w hw := by
  refine LinearMap.ext fun f ↦ ?_; simp

/-- Complex 3-ray starlike contour functional
`f ↦ ∑ k : Fin 3, c k * ∫ t in Ioi 0, f.eval (ω ^ k.1 * t) * w t` on `ℂ[X]`. -/
@[expose] def starlikeFunctional (ω : ℂ) (c : Fin 3 → ℂ) (w : ℝ → ℂ)
    (hw : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * w t) (Ioi 0)) :
    ℂ[X] →ₗ[ℂ] ℂ where
  toFun f := ∑ k : Fin 3, c k * ∫ t in Ioi (0 : ℝ), f.eval (ω ^ k.1 * (t : ℂ)) * w t
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eval_add, add_mul]
    rw [integral_add (integrableOn_complex_eval_comp_mul hw _ f)
      (integrableOn_complex_eval_comp_mul hw _ g), mul_add]
  map_smul' a f := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heq : (fun t : ℝ ↦ (a • f).eval (ω ^ k.1 * (t : ℂ)) * w t) =
        fun t : ℝ ↦ a * (f.eval (ω ^ k.1 * (t : ℂ)) * w t) := by
      ext t; simp [eval_smul, smul_eq_mul, mul_assoc]
    rw [heq, integral_const_mul]
    ring

/-- Definitional evaluation of `starlikeFunctional`. -/
@[simp, grind =]
theorem starlikeFunctional_apply (ω : ℂ) (c : Fin 3 → ℂ) (w : ℝ → ℂ)
    (hw : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * w t) (Ioi 0)) (f : ℂ[X]) :
    starlikeFunctional ω c w hw f =
      ∑ k : Fin 3, c k * ∫ t in Ioi (0 : ℝ), f.eval (ω ^ k.1 * (t : ℂ)) * w t := rfl

end Functionals

/-! ### 4. Improper Integration-by-Parts Boundary Lemmas -/

section ImproperIBPHelpers

/-- Polynomial evaluation is continuous at every point of `ℝ`. -/
theorem continuousAt_poly_eval (p : ℝ[X]) (x : ℝ) :
    ContinuousAt (fun t : ℝ ↦ p.eval t) x :=
  (p.hasDerivAt x).continuousAt

/-- Improper fundamental theorem on `(0, ∞)` with right limit `L` at `0⁺` and `0` at `+∞`. -/
theorem integral_Ioi_of_hasDerivAt_nhdsGT_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g g' : ℝ → E} {L : E}
    (hg : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (g' x) x)
    (hint : IntegrableOn g' (Ioi 0))
    (h0 : Tendsto g (𝓝[>] 0) (𝓝 L))
    (htop : Tendsto g atTop (𝓝 0)) :
    ∫ x in Ioi (0 : ℝ), g' x = -L := by
  rw [← Ici_sdiff_left] at h0
  let F : ℝ → E := Function.update g 0 L
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (g' x) x := fun x (hx : 0 < x) ↦ by
    refine (hg x hx).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hx.ne'] with y hy
    exact Function.update_of_ne hy L g
  have htend : Tendsto F atTop (𝓝 0) := by
    refine htop.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with x hx
    exact (Function.update_of_ne hx L g).symm
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto (continuousWithinAt_update_same.mpr h0)
    hderiv hint htend
  simpa [F] using hI

/-- Improper fundamental theorem on `(-∞, 0]` with left limit `L` at `0⁻` and `0` at `-∞`. -/
theorem integral_Iic_of_hasDerivAt_nhdsLT_zero
    {g g' : ℝ → ℝ} {L : ℝ}
    (hg : ∀ x ∈ Iio (0 : ℝ), HasDerivAt g (g' x) x)
    (hint : IntegrableOn g' (Iic 0))
    (h0 : Tendsto g (𝓝[<] 0) (𝓝 L))
    (hbot : Tendsto g atBot (𝓝 0)) :
    ∫ x in Iic (0 : ℝ), g' x = L := by
  rw [← Iic_sdiff_right] at h0
  let F : ℝ → ℝ := Function.update g 0 L
  have hderiv : ∀ x ∈ Iio (0 : ℝ), HasDerivAt F (g' x) x := fun x (hx : x < 0) ↦ by
    refine (hg x hx).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y (hy : y < 0)
    exact Function.update_of_ne hy.ne L g
  have htend : Tendsto F atBot (𝓝 0) := by
    refine hbot.congr' ?_
    filter_upwards [Iio_mem_atBot 0] with x (hx : x < 0)
    exact (Function.update_of_ne hx.ne L g).symm
  have hI := integral_Iic_of_hasDerivAt_of_tendsto (continuousWithinAt_update_same.mpr h0)
    hderiv hint htend
  simpa [F] using hI

/-- Split-at-zero improper integral on `ℝ` for piecewise `C¹` antiderivatives vanishing at `±∞`. -/
theorem integral_univ_split_zero_of_hasDerivAt
    {g g' : ℝ → ℝ} {L_left L_right : ℝ}
    (hleft : ∀ x ∈ Iio (0 : ℝ), HasDerivAt g (g' x) x)
    (hright : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (g' x) x)
    (hint : Integrable g')
    (h0_left : Tendsto g (𝓝[<] 0) (𝓝 L_left))
    (h0_right : Tendsto g (𝓝[>] 0) (𝓝 L_right))
    (hbot : Tendsto g atBot (𝓝 0))
    (htop : Tendsto g atTop (𝓝 0)) :
    ∫ x : ℝ, g' x = L_left - L_right := by
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn,
    integral_Iic_of_hasDerivAt_nhdsLT_zero hleft hint.integrableOn h0_left hbot,
    integral_Ioi_of_hasDerivAt_nhdsGT_zero hright hint.integrableOn h0_right htop]
  ring

end ImproperIBPHelpers

end Papers.arxiv_2212_11949

end
