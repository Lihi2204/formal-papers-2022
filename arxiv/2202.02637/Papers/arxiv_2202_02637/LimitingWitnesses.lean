module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, D. Mbouna, "Proof of two
   conjectures on Askey-Wilson polynomials", arXiv:2202.02637v3, https://arxiv.org/abs/2202.02637,
   DOI: https://doi.org/10.1090/proc/16250. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import PaperLib.Analysis.OrthogonalPolynomials.MonicClassical
public import Papers.arxiv_2202_02637.BochnerClassification
public import Papers.arxiv_2202_02637.HahnLimit
public import Papers.arxiv_2202_02637.WilsonLimit

import Papers.arxiv_2202_02637.Main
import Papers.arxiv_2202_02637.Witnesses
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Limiting-Operator Witnesses and Sharpness (`arXiv:2202.02637v3`)

Provides concrete positive-definite `ℚ` witnesses and drop-one sharpness counterexamples for the
limiting-operator extensions of Conjectures 1.1–1.2 and Theorem 1.2:

1. **Classical derivative (`Polynomial.derivative`) & Bochner classification**: positive-definite
   monic Hermite polynomials `monicHermite ℚ`, jointly instantiating
   `conjecture_C1_castillo_mbouna_deriv`, `conjecture_C2_castillo_mbouna_deriv`,
   `theorem_L_castillo_mbouna_deriv`, `theorem_L_all_shifts_deriv`,
   `conjecture_C1_castillo_mbouna_deriv_bochner`, `conjecture_C2_castillo_mbouna_deriv_bochner`,
   and the `(1, 0)` Hahn / `0` Wilson specializations.
2. **Hahn difference operator (`hahnDeriv 1 1`)**: positive-definite Charlier polynomials
   `charlierPoly`, jointly instantiating `conjecture_C1_castillo_mbouna_hahn`,
   `conjecture_C2_castillo_mbouna_hahn`, `theorem_L_castillo_mbouna_hahn`, and
   `theorem_L_all_shifts_hahn`.
3. **Wilson quadratic-lattice operator (`wilsonDeriv (-1)`)**: positive-definite continuous dual
   Hahn polynomials `cdhPoly`, jointly instantiating `conjecture_C1_castillo_mbouna_wilson`,
   `conjecture_C2_castillo_mbouna_wilson`, `theorem_L_castillo_mbouna_wilson`, and
   `theorem_L_all_shifts_wilson`.
4. **Drop-one sharpness (`nonAW_limiting_counterexamples`)**: proves that the positive-definite
   non-Askey–Wilson OPS `nonAWLimitPoly` fails `IsWilsonClassicalFamily c` for every `c : ℚ`,
   as well as `IsClassicalDerivFamily` and `IsHahnClassicalFamily 1 0`.
-/

public section

namespace Papers.arxiv_2202_02637

open Polynomial PaperLib.Polynomial
open scoped Polynomial

section ClassicalHermiteWitness

private lemma monicHermite_eq_monicThreeTerm :
    ∀ n : ℕ, monicHermite ℚ n = monicThreeTerm (fun _ ↦ (0 : ℚ)) (fun m ↦ (m : ℚ) / 2) n
  | 0 => by simp [monicHermite_zero, monicThreeTerm_zero]
  | 1 => by simp [monicHermite_one, monicThreeTerm_one]
  | n + 2 => by
      rw [monicHermite_add_two, monicThreeTerm_add_two,
        monicHermite_eq_monicThreeTerm (n + 1), monicHermite_eq_monicThreeTerm n]
      simp

private lemma derivative_iterate_monicHermite :
    ∀ k n : ℕ, ∃ c : ℚ, c ≠ 0 ∧ derivative^[k] (monicHermite ℚ (n + k)) = C c * monicHermite ℚ n
  | 0, n => ⟨1, one_ne_zero, by simp⟩
  | k + 1, n => by
      obtain ⟨c, hc, ih⟩ := derivative_iterate_monicHermite k n
      refine ⟨c * ((n + k + 1 : ℕ) : ℚ), mul_ne_zero hc (by positivity), ?_⟩
      rw [Function.iterate_succ_apply, show n + (k + 1) = (n + k) + 1 by omega,
        derivative_monicHermite, show (n + k + 1 : ℕ) - 1 = n + k by omega]
      have hd : ∀ (m : ℕ) (a : ℚ) (p : ℚ[X]),
          derivative^[m] (C a * p) = C a * derivative^[m] p := by
        intro m a p
        induction m with
        | zero => rfl
        | succ m hm =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hm,
              derivative_C_mul]
      rw [hd k ((n + k + 1 : ℕ) : ℚ) (monicHermite ℚ (n + k)), ih, ← mul_assoc, ← map_mul]
      push_cast; ring_nf

/-- Positive-definite Favard orthogonality of `monicHermite ℚ` and all shifted derivatives
`derivative^[k] (monicHermite ℚ (n + k))`. -/
theorem monicHermite_isOrthogonalFamily :
    ∃ L : ℚ[X] →ₗ[ℚ] ℚ, IsOrthogonalFamily L (monicHermite ℚ) ∧
      ∀ n : ℕ, 0 < L (monicHermite ℚ n ^ 2) := by
  let β : ℕ → ℚ := fun m ↦ (m : ℚ) / 2
  have hβ_pos : ∀ m : ℕ, 1 ≤ m → 0 < β m := fun m hm ↦ by
    have hm0 : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
    dsimp [β]; positivity
  have hβ_ne : ∀ m : ℕ, 1 ≤ m → β m ≠ 0 := fun m hm ↦ ne_of_gt (hβ_pos m hm)
  have heq : monicHermite ℚ = monicThreeTerm (fun _ ↦ (0 : ℚ)) β :=
    funext monicHermite_eq_monicThreeTerm
  refine ⟨favardFunctional (fun _ ↦ (0 : ℚ)) β, ?_, ?_⟩
  · rw [heq]; exact isOrthogonalFamily_favardFunctional hβ_ne
  · intro n; rw [heq]; exact favardFunctional_sq_pos hβ_pos n

/-- Joint intended-domain positive-definite witness on `monicHermite ℚ` instantiating
Conjecture 1.2, Theorem 1.2, all-shifts Theorem 1.2, the Bochner algebraic-closure
classification, and the Hahn `(1, 0)` / Wilson `0` specializations. -/
theorem witness_classicalHermite_all_main_theorems (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    ∃ L₁ L₂ : ℚ[X] →ₗ[ℚ] ℚ,
      IsOrthogonalFamily L₁ (monicHermite ℚ) ∧
      (∀ n : ℕ, 0 < L₁ (monicHermite ℚ n ^ 2)) ∧
      IsOrthogonalFamily L₂ (fun n ↦ derivative^[k] (monicHermite ℚ (n + k))) ∧
      IsClassicalDerivFamily (monicHermite ℚ) ∧
      IsClassicalDerivFamily (fun n ↦ derivative^[k - 1] (monicHermite ℚ (n + (k - 1)))) ∧
      IsClassicalDerivFamily (fun n ↦ derivative^[j] (monicHermite ℚ (n + j))) ∧
      IsHahnClassicalFamily 1 0 (monicHermite ℚ) ∧
      IsWilsonClassicalFamily 0 (monicHermite ℚ) ∧
      (let L := AlgebraicClosure ℚ
       let φ : ℚ →+* L := algebraMap ℚ L
       (∃ u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
         (monicHermite ℚ n).map φ = C c_n * (monicHermite L n).comp (C u * X + C c)) ∨
       (∃ α u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
         (monicHermite ℚ n).map φ = C c_n * (monicLaguerre L α n).comp (C u * X + C c)) ∨
       (∃ α u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
         (monicHermite ℚ n).map φ = C c_n * (genBesselPoly L α n).comp (C u * X + C c)) ∨
       (∃ α β u c : L, u ≠ 0 ∧ ∀ n : ℕ, ∃ c_n : L, c_n ≠ 0 ∧
         (monicHermite ℚ n).map φ = C c_n * (monicJacobi L α β n).comp (C u * X + C c))) := by
  obtain ⟨L₁, hL₁, hpos⟩ := monicHermite_isOrthogonalFamily
  have hsc : ∀ n : ℕ, ∃ c : ℚ, c ≠ 0 ∧
      derivative^[k] (monicHermite ℚ (n + k)) = C c * monicHermite ℚ n :=
    fun n ↦ derivative_iterate_monicHermite k n
  let c : ℕ → ℚ := fun n ↦ (hsc n).choose
  have hc_ne : ∀ n : ℕ, c n ≠ 0 := fun n ↦ (hsc n).choose_spec.1
  have hc_eq : (fun n ↦ derivative^[k] (monicHermite ℚ (n + k))) =
      (fun n ↦ C (c n) * monicHermite ℚ n) :=
    funext fun n ↦ (hsc n).choose_spec.2
  have hL₂ : IsOrthogonalFamily L₁ (fun n ↦ derivative^[k] (monicHermite ℚ (n + k))) := by
    rw [hc_eq]; exact isOrthogonalFamily_scale hL₁ hc_ne
  refine ⟨L₁, L₁, hL₁, hpos, hL₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact conjecture_C2_castillo_mbouna_deriv hk hL₁ hL₂
  · exact theorem_L_castillo_mbouna_deriv hk hL₁ hL₂
  · exact theorem_L_all_shifts_deriv hk hL₁ hL₂ j
  · exact (isHahnClassicalFamily_one_zero_iff _).mpr
      (conjecture_C2_castillo_mbouna_deriv hk hL₁ hL₂)
  · exact (isWilsonClassicalFamily_zero_iff _).mpr
      (conjecture_C2_castillo_mbouna_deriv hk hL₁ hL₂)
  · exact conjecture_C2_castillo_mbouna_deriv_bochner hk hL₁ hL₂

/-- Joint intended-domain witness for `conjecture_C1_castillo_mbouna_deriv` and
`conjecture_C1_castillo_mbouna_deriv_bochner` on `monicHermite ℚ`. -/
theorem witness_classicalHermite_conjecture_C1 :
    ∃ L₁ L₂ : ℚ[X] →ₗ[ℚ] ℚ,
      IsOrthogonalFamily L₁ (monicHermite ℚ) ∧
      IsOrthogonalFamily L₂ (fun n ↦ derivative (monicHermite ℚ (n + 1))) ∧
      IsClassicalDerivFamily (monicHermite ℚ) := by
  obtain ⟨L₁, L₂, hL₁, _, hL₂, hcls, _⟩ := witness_classicalHermite_all_main_theorems 1 le_rfl 0
  have hL₂' : IsOrthogonalFamily L₂ (fun n ↦ derivative (monicHermite ℚ (n + 1))) := by
    simpa only [Function.iterate_one] using hL₂
  exact ⟨L₁, L₂, hL₁, hL₂', conjecture_C1_castillo_mbouna_deriv hL₁ hL₂'⟩

end ClassicalHermiteWitness

section HahnCharlierWitness

/-- Subdiagonal-shift recurrence coefficient `α_n = n + 1` for monic Charlier polynomials. -/
def charlierB (n : ℕ) : ℚ := (n : ℚ) + 1

theorem charlierB_def (n : ℕ) : charlierB n = (n : ℚ) + 1 := by rfl

/-- Subdiagonal recurrence coefficient `β_n = n` for monic Charlier polynomials. -/
def charlierC (n : ℕ) : ℚ := (n : ℚ)

theorem charlierC_def (n : ℕ) : charlierC n = (n : ℚ) := by rfl

/-- Monic Charlier polynomials over `ℚ` (`(q, ω) = (1, 1)` Hahn difference eigenpolynomials). -/
noncomputable def charlierPoly (n : ℕ) : ℚ[X] := monicThreeTerm charlierB charlierC n

theorem charlierPoly_def (n : ℕ) : charlierPoly n = monicThreeTerm charlierB charlierC n := by rfl

private lemma charlierPoly_threeTerm (n : ℕ) :
    charlierPoly (n + 1) =
      (X - C (charlierB n)) * charlierPoly n - C (charlierC n) * charlierPoly (n - 1) := by
  cases n with
  | zero =>
      simp [charlierPoly, charlierB, charlierC, monicThreeTerm_zero, monicThreeTerm_one]
  | succ m =>
      simp [charlierPoly, monicThreeTerm_add_two]

private lemma hahnDeriv_charlierPoly :
    ∀ n : ℕ, hahnDeriv (1 : ℚ) 1 (charlierPoly n) = C (n : ℚ) * charlierPoly (n - 1)
  | 0 => by simp [charlierPoly, monicThreeTerm_zero]
  | 1 => by simp [charlierPoly, monicThreeTerm_one]
  | n + 2 => by
      have ih1 := hahnDeriv_charlierPoly (n + 1)
      have ih0 := hahnDeriv_charlierPoly n
      have hrec := charlierPoly_threeTerm (n + 1)
      have hrec0 := charlierPoly_threeTerm n
      rw [Nat.add_sub_cancel] at hrec ih1
      rw [hrec, map_sub, sub_mul, map_sub, hahnDeriv_X_mul, hahnDeriv_C_mul, hahnDeriv_C_mul,
        ih1, ih0, show n + 2 - 1 = n + 1 by omega]
      have hB1 : charlierB (n + 1) = (n : ℚ) + 2 := by dsimp [charlierB]; push_cast; ring
      have hC1 : charlierC (n + 1) = (n : ℚ) + 1 := by dsimp [charlierC]; push_cast; ring
      have hC0 : charlierC n = (n : ℚ) := rfl
      have hB0 : charlierB n = (n : ℚ) + 1 := rfl
      rw [hB1, hC1]
      apply Polynomial.funext; intro x
      have hx0 := congrArg (·.eval x) hrec0
      simp only [eval_sub, eval_mul, eval_X, eval_C, hB0, hC0] at hx0
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, Nat.cast_add,
        Nat.cast_ofNat, Nat.cast_one]
      linear_combination -(n + 1 : ℚ) * hx0

private lemma hahnDeriv_iterate_charlierPoly :
    ∀ k n : ℕ, ∃ c : ℚ, c ≠ 0 ∧
      (hahnDeriv (1 : ℚ) 1)^[k] (charlierPoly (n + k)) = C c * charlierPoly n
  | 0, n => ⟨1, one_ne_zero, by simp⟩
  | k + 1, n => by
      obtain ⟨c, hc, ih⟩ := hahnDeriv_iterate_charlierPoly k n
      refine ⟨c * ((n + k + 1 : ℕ) : ℚ), mul_ne_zero hc (by positivity), ?_⟩
      rw [Function.iterate_succ_apply, show n + (k + 1) = (n + k) + 1 by omega,
        hahnDeriv_charlierPoly, Nat.add_sub_cancel,
        hahnDeriv_C_mul_iterate, ih, ← mul_assoc, ← map_mul]
      push_cast; ring_nf

/-- Joint intended-domain positive-definite witness on `charlierPoly` (`(q, ω) = (1, 1)`)
instantiating Conjectures 1.1–1.2, Theorem 1.2, and all-shifts Theorem 1.2 for the Hahn
difference operator `hahnDeriv`. -/
theorem witness_hahnCharlier_all_main_theorems (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    ∃ L₁ L₂ : ℚ[X] →ₗ[ℚ] ℚ,
      IsOrthogonalFamily L₁ charlierPoly ∧
      (∀ n : ℕ, 0 < L₁ (charlierPoly n ^ 2)) ∧
      IsOrthogonalFamily L₂ (fun n ↦ (hahnDeriv (1 : ℚ) 1)^[k] (charlierPoly (n + k))) ∧
      IsHahnClassicalFamily 1 1 charlierPoly ∧
      IsHahnClassicalFamily 1 1
        (fun n ↦ (hahnDeriv (1 : ℚ) 1)^[k - 1] (charlierPoly (n + (k - 1)))) ∧
      IsHahnClassicalFamily 1 1
        (fun n ↦ (hahnDeriv (1 : ℚ) 1)^[j] (charlierPoly (n + j))) := by
  have hC_pos : ∀ n : ℕ, 1 ≤ n → 0 < charlierC n := fun n hn ↦ by
    dsimp [charlierC]; positivity
  have hC_ne : ∀ n : ℕ, 1 ≤ n → charlierC n ≠ 0 := fun n hn ↦ ne_of_gt (hC_pos n hn)
  have hq0 : (1 : ℚ) ≠ 0 := one_ne_zero
  have hq : ∀ m : ℕ, 1 ≤ m → qInt (1 : ℚ) m ≠ 0 := fun m hm ↦ by
    rw [qInt_one_left]; positivity
  let L₁ := favardFunctional charlierB charlierC
  have hL₁ : IsOrthogonalFamily L₁ charlierPoly :=
    isOrthogonalFamily_favardFunctional hC_ne
  have hpos : ∀ n : ℕ, 0 < L₁ (charlierPoly n ^ 2) := fun n ↦
    favardFunctional_sq_pos hC_pos n
  have hsc : ∀ n : ℕ, ∃ c : ℚ, c ≠ 0 ∧
      (hahnDeriv (1 : ℚ) 1)^[k] (charlierPoly (n + k)) = C c * charlierPoly n :=
    fun n ↦ hahnDeriv_iterate_charlierPoly k n
  let c : ℕ → ℚ := fun n ↦ (hsc n).choose
  have hc_ne : ∀ n : ℕ, c n ≠ 0 := fun n ↦ (hsc n).choose_spec.1
  have hc_eq : (fun n ↦ (hahnDeriv (1 : ℚ) 1)^[k] (charlierPoly (n + k))) =
      (fun n ↦ C (c n) * charlierPoly n) :=
    funext fun n ↦ (hsc n).choose_spec.2
  have hL₂ : IsOrthogonalFamily L₁
      (fun n ↦ (hahnDeriv (1 : ℚ) 1)^[k] (charlierPoly (n + k))) := by
    rw [hc_eq]; exact isOrthogonalFamily_scale hL₁ hc_ne
  refine ⟨L₁, L₁, hL₁, hpos, hL₂, ?_, ?_, ?_⟩
  · exact conjecture_C2_castillo_mbouna_hahn hq0 hq 1 hk hL₁ hL₂
  · exact theorem_L_castillo_mbouna_hahn hq0 hq 1 hk hL₁ hL₂
  · exact theorem_L_all_shifts_hahn hq0 hq 1 hk hL₁ hL₂ j

/-- Joint intended-domain witness for `conjecture_C1_castillo_mbouna_hahn` on `charlierPoly`. -/
theorem witness_hahnCharlier_conjecture_C1 :
    ∃ L₁ L₂ : ℚ[X] →ₗ[ℚ] ℚ,
      IsOrthogonalFamily L₁ charlierPoly ∧
      IsOrthogonalFamily L₂ (fun n ↦ hahnDeriv (1 : ℚ) 1 (charlierPoly (n + 1))) ∧
      IsHahnClassicalFamily 1 1 charlierPoly := by
  obtain ⟨L₁, L₂, hL₁, _, hL₂, hcls, _⟩ := witness_hahnCharlier_all_main_theorems 1 le_rfl 0
  have hL₂' : IsOrthogonalFamily L₂ (fun n ↦ hahnDeriv (1 : ℚ) 1 (charlierPoly (n + 1))) := by
    simpa only [Function.iterate_one] using hL₂
  have hq0 : (1 : ℚ) ≠ 0 := one_ne_zero
  have hq : ∀ m : ℕ, 1 ≤ m → qInt (1 : ℚ) m ≠ 0 := fun m hm ↦ by
    rw [qInt_one_left]; positivity
  exact ⟨L₁, L₂, hL₁, hL₂', conjecture_C1_castillo_mbouna_hahn hq0 hq 1 hL₁ hL₂'⟩

end HahnCharlierWitness

section WilsonContinuousDualHahnWitness

/-- Three-term diagonal coefficient `B_n` for monic continuous dual Hahn polynomials
on the quadratic lattice `x(s) = -s^2` (`c = -1`). -/
def cdhB (a b cp : ℚ) (n : ℕ) : ℚ :=
  ((n : ℚ) + a + b) * ((n : ℚ) + a + cp) + (n : ℚ) * ((n : ℚ) + b + cp - 1) - a ^ 2

theorem cdhB_def (a b cp : ℚ) (n : ℕ) :
    cdhB a b cp n =
      ((n : ℚ) + a + b) * ((n : ℚ) + a + cp) + (n : ℚ) * ((n : ℚ) + b + cp - 1) - a ^ 2 := by
  rfl

/-- Three-term subdiagonal coefficient `C_n` for monic continuous dual Hahn polynomials
(`c = -1`). -/
def cdhC (a b cp : ℚ) (n : ℕ) : ℚ :=
  ((n : ℚ) - 1 + a + b) * ((n : ℚ) - 1 + a + cp) * (n : ℚ) * ((n : ℚ) + b + cp - 1)

theorem cdhC_def (a b cp : ℚ) (n : ℕ) :
    cdhC a b cp n =
      ((n : ℚ) - 1 + a + b) * ((n : ℚ) - 1 + a + cp) * (n : ℚ) * ((n : ℚ) + b + cp - 1) := by
  rfl

/-- Monic continuous dual Hahn polynomials with parameters `(a, b, c') = (1, 1, 1)` over `ℚ`. -/
noncomputable def cdhPoly (n : ℕ) : ℚ[X] :=
  monicThreeTerm (cdhB 1 1 1) (cdhC 1 1 1) n

theorem cdhPoly_def (n : ℕ) : cdhPoly n = monicThreeTerm (cdhB 1 1 1) (cdhC 1 1 1) n := by rfl

/-- Shifted monic continuous dual Hahn polynomials with parameters `(3/2, 3/2, 3/2)` over `ℚ`. -/
noncomputable def cdhShiftPoly (n : ℕ) : ℚ[X] :=
  monicThreeTerm (cdhB (3 / 2) (3 / 2) (3 / 2)) (cdhC (3 / 2) (3 / 2) (3 / 2)) n

theorem cdhShiftPoly_def (n : ℕ) :
    cdhShiftPoly n =
      monicThreeTerm (cdhB (3 / 2) (3 / 2) (3 / 2)) (cdhC (3 / 2) (3 / 2) (3 / 2)) n := by
  rfl

private lemma cdhPoly_threeTerm (n : ℕ) :
    cdhPoly (n + 1) =
      (X - C (cdhB 1 1 1 n)) * cdhPoly n - C (cdhC 1 1 1 n) * cdhPoly (n - 1) := by
  cases n with
  | zero =>
      simp [cdhPoly, cdhB, cdhC, monicThreeTerm_zero, monicThreeTerm_one]
  | succ m =>
      simp [cdhPoly, monicThreeTerm_add_two]

private lemma cdhShiftPoly_X_mul (n : ℕ) :
    X * cdhShiftPoly n =
      cdhShiftPoly (n + 1) +
        C (cdhB (3 / 2) (3 / 2) (3 / 2) n) * cdhShiftPoly n +
        C (cdhC (3 / 2) (3 / 2) (3 / 2) n) * cdhShiftPoly (n - 1) := by
  cases n with
  | zero =>
      simp [cdhShiftPoly, cdhB, cdhC, monicThreeTerm_zero, monicThreeTerm_one]
  | succ m =>
      have h := monicThreeTerm_add_two (cdhB (3 / 2) (3 / 2) (3 / 2))
        (cdhC (3 / 2) (3 / 2) (3 / 2)) m
      change cdhShiftPoly (m + 2) =
        (X - C (cdhB (3 / 2) (3 / 2) (3 / 2) (m + 1))) * cdhShiftPoly (m + 1) -
          C (cdhC (3 / 2) (3 / 2) (3 / 2) (m + 1)) * cdhShiftPoly m at h
      rw [Nat.add_sub_cancel]
      linear_combination -h

private lemma wilson_cdh_coupled (n : ℕ) :
    wilsonDeriv (-1 : ℚ) (cdhPoly n) = C (n : ℚ) * cdhShiftPoly (n - 1) ∧
    wilsonAvg (-1 : ℚ) (cdhPoly n) =
      cdhShiftPoly n + C ((n : ℚ) * (2 * (n : ℚ) + 5) / 2) * cdhShiftPoly (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
        simp [cdhPoly, cdhShiftPoly, monicThreeTerm_zero]
    | 1 =>
        have hP1 : cdhPoly 1 = X - C 3 := by
          have hB0 : cdhB 1 1 1 0 = 3 := by norm_num [cdhB]
          rw [cdhPoly, monicThreeTerm_one, hB0]
        have hQ1 : cdhShiftPoly 1 = X - C (27 / 4) := by
          have hB0 : cdhB (3 / 2) (3 / 2) (3 / 2) 0 = 27 / 4 := by norm_num [cdhB]
          rw [cdhShiftPoly, monicThreeTerm_one, hB0]
        rw [hP1, hQ1]
        constructor
        · simp [cdhShiftPoly, monicThreeTerm_zero]
        · rw [map_sub, wilsonAvg_X, wilsonAvg_C, cdhShiftPoly, monicThreeTerm_zero, mul_one]
          apply Polynomial.funext; intro x
          simp only [eval_add, eval_sub, eval_C, eval_X, Nat.cast_one]
          ring
    | m + 2 =>
        obtain ⟨ih1_d, ih1_a⟩ := ih (m + 1) (by omega)
        obtain ⟨ih0_d, ih0_a⟩ := ih m (by omega)
        have hm_sub : m + 1 - 1 = m := by omega
        rw [hm_sub] at ih1_d ih1_a
        have hrecP := cdhPoly_threeTerm (m + 1)
        have hXQ1 := cdhShiftPoly_X_mul (m + 1)
        rw [hm_sub] at hXQ1
        have hXQ0 := cdhShiftPoly_X_mul m
        have hDlin : wilsonDeriv (-1 : ℚ) (X - C (cdhB 1 1 1 (m + 1))) = 1 := by
          rw [map_sub, wilsonDeriv_X, wilsonDeriv_C, sub_zero]
        have hAlin : wilsonAvg (-1 : ℚ) (X - C (cdhB 1 1 1 (m + 1))) =
            X - C (cdhB 1 1 1 (m + 1) + 1 / 4) := by
          rw [map_sub, wilsonAvg_X, wilsonAvg_C]
          apply Polynomial.funext; intro x
          simp only [eval_add, eval_sub, eval_C, eval_X]; ring
        have hDstep : wilsonDeriv (-1 : ℚ) (cdhPoly (m + 2)) =
            wilsonAvg (-1 : ℚ) (cdhPoly (m + 1)) +
              (X - C (cdhB 1 1 1 (m + 1) + 1 / 4)) * wilsonDeriv (-1 : ℚ) (cdhPoly (m + 1)) -
              C (cdhC 1 1 1 (m + 1)) * wilsonDeriv (-1 : ℚ) (cdhPoly m) := by
          rw [hrecP, hm_sub, map_sub, wilsonDeriv_mul, wilsonDeriv_C_mul, hDlin, hAlin, one_mul]
        have hAstep : wilsonAvg (-1 : ℚ) (cdhPoly (m + 2)) =
            (X - C (cdhB 1 1 1 (m + 1) + 1 / 4)) * wilsonAvg (-1 : ℚ) (cdhPoly (m + 1)) +
              C (-1 : ℚ) * X * wilsonDeriv (-1 : ℚ) (cdhPoly (m + 1)) -
              C (cdhC 1 1 1 (m + 1)) * wilsonAvg (-1 : ℚ) (cdhPoly m) := by
          rw [hrecP, hm_sub, map_sub, wilsonAvg_mul, wilsonAvg_C_mul, hDlin, hAlin, mul_one]
        rw [ih1_d, ih1_a, ih0_d] at hDstep
        rw [ih1_d, ih1_a, ih0_a] at hAstep
        set B1 := cdhB 1 1 1 (m + 1)
        set C1 := cdhC 1 1 1 (m + 1)
        set B'0 := cdhB (3 / 2) (3 / 2) (3 / 2) m
        set C'0 := cdhC (3 / 2) (3 / 2) (3 / 2) m
        set B'1 := cdhB (3 / 2) (3 / 2) (3 / 2) (m + 1)
        set C'1 := cdhC (3 / 2) (3 / 2) (3 / 2) (m + 1)
        have hB1 : B1 = 2 * (m : ℚ) ^ 2 + 9 * (m : ℚ) + 10 := by
          dsimp [B1, cdhB]; push_cast; ring
        have hC1 : C1 = ((m : ℚ) + 2) ^ 2 * ((m : ℚ) + 1) * ((m : ℚ) + 2) := by
          dsimp [C1, cdhC]; push_cast; ring
        have hB'0 : B'0 = 2 * (m : ℚ) ^ 2 + 8 * (m : ℚ) + 27 / 4 := by
          dsimp [B'0, cdhB]; ring
        have hC'0 : C'0 = ((m : ℚ) + 2) ^ 2 * (m : ℚ) * ((m : ℚ) + 2) := by
          dsimp [C'0, cdhC]; ring
        have hB'1 : B'1 = 2 * (m : ℚ) ^ 2 + 12 * (m : ℚ) + 67 / 4 := by
          dsimp [B'1, cdhB]; push_cast; ring
        have hC'1 : C'1 = ((m : ℚ) + 3) ^ 2 * ((m : ℚ) + 1) * ((m : ℚ) + 3) := by
          dsimp [C'1, cdhC]; push_cast; ring
        constructor
        · have hD_comb :
              wilsonDeriv (-1 : ℚ) (cdhPoly (m + 2)) - C ((m + 2 : ℕ) : ℚ) * cdhShiftPoly (m + 1) =
              C ((m + 1 : ℕ) : ℚ) * (X * cdhShiftPoly m -
                (cdhShiftPoly (m + 1) + C B'0 * cdhShiftPoly m + C C'0 * cdhShiftPoly (m - 1))) +
              C (((m + 1 : ℕ) : ℚ) * (2 * ((m + 1 : ℕ) : ℚ) + 5) / 2 -
                  (B1 + 1 / 4) * ((m + 1 : ℕ) : ℚ) + ((m + 1 : ℕ) : ℚ) * B'0) *
                cdhShiftPoly m +
              C (((m + 1 : ℕ) : ℚ) * C'0 - C1 * (m : ℚ)) * cdhShiftPoly (m - 1) := by
            rw [hDstep]
            push_cast
            simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
            ring
          rw [hXQ0, sub_self, mul_zero, zero_add] at hD_comb
          have hcoef1 : ((m + 1 : ℕ) : ℚ) * (2 * ((m + 1 : ℕ) : ℚ) + 5) / 2 -
              (B1 + 1 / 4) * ((m + 1 : ℕ) : ℚ) + ((m + 1 : ℕ) : ℚ) * B'0 = 0 := by
            rw [hB1, hB'0]; push_cast; ring
          have hcoef2 : ((m + 1 : ℕ) : ℚ) * C'0 - C1 * (m : ℚ) = 0 := by
            rw [hC'0, hC1]; push_cast; ring
          simp only [hcoef1, hcoef2, map_zero, zero_mul, add_zero, sub_eq_zero]
            at hD_comb
          simpa using hD_comb
        · have hA_comb :
              wilsonAvg (-1 : ℚ) (cdhPoly (m + 2)) -
                (cdhShiftPoly (m + 2) +
                  C (((m + 2 : ℕ) : ℚ) * (2 * ((m + 2 : ℕ) : ℚ) + 5) / 2) *
                    cdhShiftPoly (m + 1)) =
              (X * cdhShiftPoly (m + 1) -
                (cdhShiftPoly (m + 2) + C B'1 * cdhShiftPoly (m + 1) + C C'1 * cdhShiftPoly m)) +
              C (((m + 1 : ℕ) : ℚ) * (2 * ((m + 1 : ℕ) : ℚ) + 5) / 2 -
                  ((m + 1 : ℕ) : ℚ)) *
                (X * cdhShiftPoly m -
                  (cdhShiftPoly (m + 1) + C B'0 * cdhShiftPoly m +
                    C C'0 * cdhShiftPoly (m - 1))) +
              C (B'1 - (B1 + 1 / 4) +
                  (((m + 1 : ℕ) : ℚ) * (2 * ((m + 1 : ℕ) : ℚ) + 5) / 2 - ((m + 1 : ℕ) : ℚ)) -
                  ((m + 2 : ℕ) : ℚ) * (2 * ((m + 2 : ℕ) : ℚ) + 5) / 2) *
                cdhShiftPoly (m + 1) +
              C (C'1 - (B1 + 1 / 4) * (((m + 1 : ℕ) : ℚ) * (2 * ((m + 1 : ℕ) : ℚ) + 5) / 2) +
                  (((m + 1 : ℕ) : ℚ) * (2 * ((m + 1 : ℕ) : ℚ) + 5) / 2 - ((m + 1 : ℕ) : ℚ)) * B'0 -
                  C1) *
                cdhShiftPoly m +
              C ((((m + 1 : ℕ) : ℚ) * (2 * ((m + 1 : ℕ) : ℚ) + 5) / 2 - ((m + 1 : ℕ) : ℚ)) * C'0 -
                  C1 * ((m : ℚ) * (2 * (m : ℚ) + 5) / 2)) *
                cdhShiftPoly (m - 1) := by
            rw [hAstep]
            push_cast
            simp only [map_add, map_sub, map_mul, map_neg, map_one]
            ring
          rw [hXQ1, hXQ0, sub_self, sub_self, mul_zero, add_zero, zero_add] at hA_comb
          have hc1 : B'1 - (B1 + 1 / 4) +
              (((m + 1 : ℕ) : ℚ) * (2 * ((m + 1 : ℕ) : ℚ) + 5) / 2 - ((m + 1 : ℕ) : ℚ)) -
              ((m + 2 : ℕ) : ℚ) * (2 * ((m + 2 : ℕ) : ℚ) + 5) / 2 = 0 := by
            rw [hB'1, hB1]; push_cast; ring
          have hc2 : C'1 -
              (B1 + 1 / 4) * (((m + 1 : ℕ) : ℚ) * (2 * ((m + 1 : ℕ) : ℚ) + 5) / 2) +
              (((m + 1 : ℕ) : ℚ) * (2 * ((m + 1 : ℕ) : ℚ) + 5) / 2 - ((m + 1 : ℕ) : ℚ)) * B'0 -
              C1 = 0 := by
            rw [hC'1, hB1, hB'0, hC1]; push_cast; ring
          have hc3 : (((m + 1 : ℕ) : ℚ) * (2 * ((m + 1 : ℕ) : ℚ) + 5) / 2 - ((m + 1 : ℕ) : ℚ)) *
              C'0 - C1 * ((m : ℚ) * (2 * (m : ℚ) + 5) / 2) = 0 := by
            rw [hC'0, hC1]; push_cast; ring
          simp only [hc1, hc2, hc3, map_zero, zero_mul, add_zero, sub_eq_zero]
            at hA_comb
          exact hA_comb

/-- Joint intended-domain positive-definite witness on continuous dual Hahn polynomials
`cdhPoly` (`c = -1`) instantiating `conjecture_C1_castillo_mbouna_wilson`,
`conjecture_C2_castillo_mbouna_wilson` (`k = 1`), `theorem_L_castillo_mbouna_wilson` (`k = 1`),
and `theorem_L_all_shifts_wilson` (`∀ j : ℕ`). -/
theorem witness_wilson_cdh_all_main_theorems (j : ℕ) :
    ∃ L₁ L₂ : ℚ[X] →ₗ[ℚ] ℚ,
      IsOrthogonalFamily L₁ cdhPoly ∧
      (∀ n : ℕ, 0 < L₁ (cdhPoly n ^ 2)) ∧
      IsOrthogonalFamily L₂ (fun n ↦ wilsonDeriv (-1 : ℚ) (cdhPoly (n + 1))) ∧
      (∀ n : ℕ, 0 < L₂ (wilsonDeriv (-1 : ℚ) (cdhPoly (n + 1)) ^ 2)) ∧
      IsWilsonClassicalFamily (-1 : ℚ) cdhPoly ∧
      IsWilsonClassicalFamily (-1 : ℚ)
        (fun n ↦ (wilsonDeriv (-1 : ℚ))^[1 - 1] (cdhPoly (n + (1 - 1)))) ∧
      IsWilsonClassicalFamily (-1 : ℚ)
        (fun n ↦ (wilsonDeriv (-1 : ℚ))^[j] (cdhPoly (n + j))) := by
  have hC1_pos : ∀ n : ℕ, 1 ≤ n → 0 < cdhC 1 1 1 n := fun n hn ↦ by
    dsimp [cdhC]; have : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have : 0 < (n : ℚ) - 1 + 1 + 1 := by linarith
    have : 0 < (n : ℚ) + 1 + 1 - 1 := by linarith
    positivity
  have hC1_ne : ∀ n : ℕ, 1 ≤ n → cdhC 1 1 1 n ≠ 0 := fun n hn ↦ ne_of_gt (hC1_pos n hn)
  have hC2_pos : ∀ n : ℕ, 1 ≤ n → 0 < cdhC (3 / 2) (3 / 2) (3 / 2) n := fun n hn ↦ by
    dsimp [cdhC]; have : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have : 0 < (n : ℚ) - 1 + 3 / 2 + 3 / 2 := by linarith
    have : 0 < (n : ℚ) + 3 / 2 + 3 / 2 - 1 := by linarith
    positivity
  have hC2_ne : ∀ n : ℕ, 1 ≤ n → cdhC (3 / 2) (3 / 2) (3 / 2) n ≠ 0 :=
    fun n hn ↦ ne_of_gt (hC2_pos n hn)
  let L₁ := favardFunctional (cdhB 1 1 1) (cdhC 1 1 1)
  let L₂ := favardFunctional (cdhB (3 / 2) (3 / 2) (3 / 2)) (cdhC (3 / 2) (3 / 2) (3 / 2))
  have hL₁ : IsOrthogonalFamily L₁ cdhPoly := isOrthogonalFamily_favardFunctional hC1_ne
  have hpos₁ : ∀ n : ℕ, 0 < L₁ (cdhPoly n ^ 2) := fun n ↦ favardFunctional_sq_pos hC1_pos n
  have hL₂_shift : IsOrthogonalFamily L₂ cdhShiftPoly := isOrthogonalFamily_favardFunctional hC2_ne
  have hpos₂_shift : ∀ n : ℕ, 0 < L₂ (cdhShiftPoly n ^ 2) :=
    fun n ↦ favardFunctional_sq_pos hC2_pos n
  have hderiv_eq : (fun n ↦ wilsonDeriv (-1 : ℚ) (cdhPoly (n + 1))) =
      (fun n ↦ C ((n + 1 : ℕ) : ℚ) * cdhShiftPoly n) :=
    funext fun n ↦ by simpa using (wilson_cdh_coupled (n + 1)).1
  have hc_ne : ∀ n : ℕ, ((n + 1 : ℕ) : ℚ) ≠ 0 := fun n ↦ by positivity
  have hL₂ : IsOrthogonalFamily L₂ (fun n ↦ wilsonDeriv (-1 : ℚ) (cdhPoly (n + 1))) := by
    rw [hderiv_eq]; exact isOrthogonalFamily_scale hL₂_shift hc_ne
  have hpos₂ : ∀ n : ℕ, 0 < L₂ (wilsonDeriv (-1 : ℚ) (cdhPoly (n + 1)) ^ 2) := fun n ↦ by
    rw [(wilson_cdh_coupled (n + 1)).1, Nat.add_sub_cancel]
    have hsq : (C ((n + 1 : ℕ) : ℚ) * cdhShiftPoly n) ^ 2 =
        (((n + 1 : ℕ) : ℚ) ^ 2) • cdhShiftPoly n ^ 2 := by
      rw [smul_eq_C_mul, map_pow]; ring
    rw [hsq, map_smul, smul_eq_mul]
    exact mul_pos (by positivity) (hpos₂_shift n)
  have hL₂_iter : IsOrthogonalFamily L₂ (fun n ↦ (wilsonDeriv (-1 : ℚ))^[1] (cdhPoly (n + 1))) := by
    simpa only [Function.iterate_one] using hL₂
  refine ⟨L₁, L₂, hL₁, hpos₁, hL₂, hpos₂, ?_, ?_, ?_⟩
  · exact conjecture_C1_castillo_mbouna_wilson (-1 : ℚ) hL₁ hL₂
  · exact theorem_L_castillo_mbouna_wilson (-1 : ℚ) (k := 1) le_rfl hL₁ hL₂_iter
  · exact theorem_L_all_shifts_wilson (-1 : ℚ) (k := 1) le_rfl hL₁ hL₂_iter j

end WilsonContinuousDualHahnWitness

section LimitingSharpness

/-- Diagonal three-term recurrence coefficient for the drop-one limiting sharpness OPS (`B_1 = 1`,
`B_n = 0` otherwise). -/
def nonAWLimitB (n : ℕ) : ℚ := if n = 1 then 1 else 0

theorem nonAWLimitB_def (n : ℕ) : nonAWLimitB n = if n = 1 then 1 else 0 := by rfl

/-- Constant subdiagonal three-term recurrence coefficient `C_n = 1` for the drop-one limiting
sharpness OPS. -/
def nonAWLimitC (_ : ℕ) : ℚ := 1

theorem nonAWLimitC_def (n : ℕ) : nonAWLimitC n = 1 := by rfl

/-- Positive-definite monic orthogonal polynomial sequence over `ℚ` failing every classical
differential/difference classification. -/
noncomputable def nonAWLimitPoly (n : ℕ) : ℚ[X] := monicThreeTerm nonAWLimitB nonAWLimitC n

theorem nonAWLimitPoly_def (n : ℕ) :
    nonAWLimitPoly n = monicThreeTerm nonAWLimitB nonAWLimitC n := by rfl

private lemma nonAWLimitPoly_values :
    nonAWLimitPoly 0 = 1 ∧
    nonAWLimitPoly 1 = X ∧
    nonAWLimitPoly 2 = X ^ 2 - X - 1 ∧
    nonAWLimitPoly 3 = X ^ 3 - X ^ 2 - C 2 * X ∧
    nonAWLimitPoly 4 = X ^ 4 - X ^ 3 - C 3 * X ^ 2 + X + 1 := by
  have h0 : nonAWLimitPoly 0 = 1 := by simp [nonAWLimitPoly, monicThreeTerm_zero]
  have h1 : nonAWLimitPoly 1 = X := by simp [nonAWLimitPoly, nonAWLimitB, monicThreeTerm_one]
  have h2 : nonAWLimitPoly 2 = X ^ 2 - X - 1 := by
    have ht := monicThreeTerm_add_two nonAWLimitB nonAWLimitC 0
    change nonAWLimitPoly 2 = (X - C (nonAWLimitB 1)) * nonAWLimitPoly 1 -
      C (nonAWLimitC 1) * nonAWLimitPoly 0 at ht
    rw [ht, h1, h0]; simp [nonAWLimitB, nonAWLimitC]; ring
  have h3 : nonAWLimitPoly 3 = X ^ 3 - X ^ 2 - C 2 * X := by
    have ht := monicThreeTerm_add_two nonAWLimitB nonAWLimitC 1
    change nonAWLimitPoly 3 = (X - C (nonAWLimitB 2)) * nonAWLimitPoly 2 -
      C (nonAWLimitC 2) * nonAWLimitPoly 1 at ht
    have hB2 : nonAWLimitB 2 = 0 := by simp [nonAWLimitB]
    have hC2 : nonAWLimitC 2 = 1 := rfl
    rw [ht, h2, h1, hB2, hC2]
    apply Polynomial.funext; intro x
    simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, sub_zero, one_mul]
    ring
  have h4 : nonAWLimitPoly 4 = X ^ 4 - X ^ 3 - C 3 * X ^ 2 + X + 1 := by
    have ht := monicThreeTerm_add_two nonAWLimitB nonAWLimitC 2
    change nonAWLimitPoly 4 = (X - C (nonAWLimitB 3)) * nonAWLimitPoly 3 -
      C (nonAWLimitC 3) * nonAWLimitPoly 2 at ht
    have hB3 : nonAWLimitB 3 = 0 := by simp [nonAWLimitB]
    have hC3 : nonAWLimitC 3 = 1 := rfl
    rw [ht, h3, h2, hB3, hC3]
    apply Polynomial.funext; intro x
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, sub_zero,
      one_mul]
    ring
  exact ⟨h0, h1, h2, h3, h4⟩

/-- **Drop-one sharpness of limiting Conjectures 1.1–1.2 and Theorem 1.2**:
Dropping orthogonality of the shifted derivative sequence `(D_c^k p_{n+k})` allows the
positive-definite monic OPS `nonAWLimitPoly`, which is not a `Wilson`, `Hahn (1, 0)`, or
`ClassicalDeriv` polynomial family for any parameter `c : ℚ`. -/
theorem nonAW_limiting_counterexamples :
    (∃ L₁ : ℚ[X] →ₗ[ℚ] ℚ,
      IsOrthogonalFamily L₁ nonAWLimitPoly ∧ ∀ n : ℕ, 0 < L₁ (nonAWLimitPoly n ^ 2)) ∧
    (∀ c : ℚ, ¬ IsWilsonClassicalFamily c nonAWLimitPoly) ∧
    (¬ IsClassicalDerivFamily nonAWLimitPoly) ∧
    (¬ IsHahnClassicalFamily 1 0 nonAWLimitPoly) := by
  have hposC : ∀ n : ℕ, 1 ≤ n → 0 < nonAWLimitC n := fun _ _ ↦ by dsimp [nonAWLimitC]; norm_num
  have hneC : ∀ n : ℕ, 1 ≤ n → nonAWLimitC n ≠ 0 := fun n hn ↦ ne_of_gt (hposC n hn)
  have hL : ∃ L₁ : ℚ[X] →ₗ[ℚ] ℚ,
      IsOrthogonalFamily L₁ nonAWLimitPoly ∧ ∀ n : ℕ, 0 < L₁ (nonAWLimitPoly n ^ 2) :=
    ⟨favardFunctional nonAWLimitB nonAWLimitC, isOrthogonalFamily_favardFunctional hneC,
      fun n ↦ favardFunctional_sq_pos hposC n⟩
  have hnotW : ∀ c : ℚ, ¬ IsWilsonClassicalFamily c nonAWLimitPoly := by
    intro c hc
    rw [isWilsonClassicalFamily_iff] at hc
    obtain ⟨f, g, hf, hg, _, hnonres, heq⟩ := hc
    set a2 := f.coeff 2; set a1 := f.coeff 1; set a0 := f.coeff 0
    set b1 := g.coeff 1; set b0 := g.coeff 0
    have hf_eq : f = C a2 * X ^ 2 + C a1 * X + C a0 := by
      have hs := as_sum_range_C_mul_X_pow' f (n := 3) (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hs
      simp only [pow_zero, pow_one, mul_one] at hs
      exact hs.trans (by dsimp [a2, a1, a0]; ring)
    have hg_eq : g = C b1 * X + C b0 := by
      have hs := as_sum_range_C_mul_X_pow' g (n := 2) (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hs
      simp only [pow_zero, pow_one, mul_one] at hs
      exact hs.trans (by dsimp [b1, b0]; ring)
    have hc1_mul : ∀ p q : ℚ[X],
        (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
      intro p q
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton]
    obtain ⟨_, hP1, hP2, hP3, hP4⟩ := nonAWLimitPoly_values
    have hDx1 : wilsonDeriv c X = 1 := wilsonDeriv_X c
    have hDx2 : wilsonDeriv c (X ^ 2) = C 2 * X + C (c / 2) := by
      rw [wilsonDeriv_X_pow, Finset.sum_range_one]
      simp only [mul_zero, Nat.sub_zero, pow_zero, mul_one]
      rw [show Nat.choose 2 1 = 2 by decide]
      apply Polynomial.funext; intro x
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; push_cast; ring
    have hDx3 : wilsonDeriv c (X ^ 3) =
        C 3 * X ^ 2 + C (5 / 2 * c) * X + C (3 / 16 * c ^ 2) := by
      rw [wilsonDeriv_X_pow, Finset.sum_range_succ, Finset.sum_range_one]
      rw [show Nat.choose 3 1 = 3 by decide, show Nat.choose 3 3 = 1 by decide]
      apply Polynomial.funext; intro x
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; push_cast; ring
    have hDx4 : wilsonDeriv c (X ^ 4) =
        C 4 * X ^ 3 + C (7 * c) * X ^ 2 + C (7 / 4 * c ^ 2) * X + C (c ^ 3 / 16) := by
      rw [wilsonDeriv_X_pow, Finset.sum_range_succ, Finset.sum_range_one]
      rw [show Nat.choose 4 1 = 4 by decide, show Nat.choose 4 3 = 4 by decide]
      apply Polynomial.funext; intro x
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; push_cast; ring
    have hSx1 : wilsonAvg c X = X + C (c / 4) := wilsonAvg_X c
    have hSx2 : wilsonAvg c (X ^ 2) = X ^ 2 + C (3 / 2 * c) * X + C (c ^ 2 / 16) := by
      rw [wilsonAvg_X_pow, Finset.sum_range_succ, Finset.sum_range_one]
      rw [show Nat.choose 2 0 = 1 by decide, show Nat.choose 2 2 = 1 by decide]
      apply Polynomial.funext; intro x
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; push_cast; ring
    have hSx3 : wilsonAvg c (X ^ 3) =
        X ^ 3 + C (15 / 4 * c) * X ^ 2 + C (15 / 16 * c ^ 2) * X + C (c ^ 3 / 64) := by
      rw [wilsonAvg_X_pow, Finset.sum_range_succ, Finset.sum_range_one]
      rw [show Nat.choose 3 0 = 1 by decide, show Nat.choose 3 2 = 3 by decide]
      apply Polynomial.funext; intro x
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; push_cast; ring
    have h1 := (heq 1).2.2
    have h2 := (heq 2).2.2
    have h3 := (heq 3).2.2
    have h4 := (heq 4).2.2
    have hDP1 : wilsonDeriv c (nonAWLimitPoly 1) = 1 := by rw [hP1, hDx1]
    have hD2P1 : (wilsonDeriv c)^[2] (nonAWLimitPoly 1) = 0 := by
      rw [Function.iterate_succ_apply', Function.iterate_one, hDP1, wilsonDeriv_one]
    have hb0 : b0 = 0 := by
      rw [wilsonDiffOp_apply, hD2P1, hDP1, wilsonAvg_one, mul_zero, zero_add, mul_one, hP1,
        hg_eq, wilsonEigenval_one] at h1
      have hc0 := congrArg (·.coeff 0) h1
      simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C, ↓reduceIte, mul_zero,
        zero_add, one_ne_zero] at hc0
      exact hc0
    have hg_eq' : g = C b1 * X := by rw [hg_eq, hb0, map_zero, add_zero]
    have hDP2 : wilsonDeriv c (nonAWLimitPoly 2) = C 2 * X + C (c / 2 - 1) := by
      rw [hP2, map_sub, map_sub, hDx2, hDx1, wilsonDeriv_one, sub_zero]
      apply Polynomial.funext; intro x
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one]; ring
    have hD2P2 : (wilsonDeriv c)^[2] (nonAWLimitPoly 2) = C 2 := by
      rw [Function.iterate_succ_apply', Function.iterate_one, hDP2, map_add, wilsonDeriv_C_mul,
        hDx1, wilsonDeriv_C, mul_one, add_zero]
    have hSD2 : wilsonAvg c (wilsonDeriv c (nonAWLimitPoly 2)) = C 2 * X + C (c - 1) := by
      rw [hDP2, map_add, wilsonAvg_C_mul, hSx1, wilsonAvg_C]
      apply Polynomial.funext; intro x
      simp only [eval_add, eval_mul, eval_C, eval_X]; ring
    have ha0 : a0 = -(a2 + b1) := by
      rw [wilsonDiffOp_apply, hD2P2, hSD2, hP2, hf_eq, hg_eq', wilsonEigenval_def] at h2
      have hc0 := congrArg (·.coeff 0) h2
      rw [coeff_add, mul_coeff_zero, mul_coeff_zero, coeff_C_mul] at hc0
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one,
        OfNat.zero_ne_ofNat, ↓reduceIte, mul_zero, zero_add, sub_zero, one_ne_zero] at hc0
      push_cast at hc0; linear_combination hc0 / 2
    have ha1 : 2 * a1 = -2 * a2 - (c + 1) * b1 := by
      rw [wilsonDiffOp_apply, hD2P2, hSD2, hP2, hf_eq, hg_eq', wilsonEigenval_def] at h2
      have hc1 := congrArg (·.coeff 1) h2
      rw [coeff_add, hc1_mul, hc1_mul, coeff_C_mul] at hc1
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one,
        OfNat.one_ne_ofNat, ↓reduceIte, mul_zero, zero_add, one_ne_zero, mul_one] at hc1
      push_cast at hc1; linear_combination hc1
    have hDP3 : wilsonDeriv c (nonAWLimitPoly 3) =
        C 3 * X ^ 2 + C (5 / 2 * c - 2) * X + C (3 / 16 * c ^ 2 - c / 2 - 2) := by
      rw [hP3, map_sub, map_sub, wilsonDeriv_C_mul, hDx3, hDx2, hDx1]
      apply Polynomial.funext; intro x
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]; ring
    have hD2P3 : (wilsonDeriv c)^[2] (nonAWLimitPoly 3) = C 6 * X + C (4 * c - 2) := by
      rw [Function.iterate_succ_apply', Function.iterate_one, hDP3, map_add, map_add,
        wilsonDeriv_C_mul, wilsonDeriv_C_mul, hDx2, hDx1, wilsonDeriv_C, mul_one, add_zero]
      apply Polynomial.funext; intro x
      simp only [eval_add, eval_mul, eval_C, eval_X]; ring
    have hSD3 : wilsonAvg c (wilsonDeriv c (nonAWLimitPoly 3)) =
        C 3 * X ^ 2 + C (7 * c - 2) * X + C (c ^ 2 - c - 2) := by
      rw [hDP3, map_add, map_add, wilsonAvg_C_mul, wilsonAvg_C_mul, hSx2, hSx1, wilsonAvg_C]
      apply Polynomial.funext; intro x
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
    have h3_c0 : (2 - 4 * c) * (a2 + b1) = 0 := by
      rw [wilsonDiffOp_apply, hD2P3, hSD3, hP3, hf_eq, hg_eq', wilsonEigenval_def] at h3
      have hc0 := congrArg (·.eval 0) h3
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] at hc0
      rw [ha0] at hc0
      linear_combination hc0
    have h3_c1 : 4 * (2 - c) * a2 - (c + 1) ^ 2 * b1 = 0 := by
      rw [wilsonDiffOp_apply, hD2P3, hSD3, hP3, hf_eq, hg_eq', wilsonEigenval_def] at h3
      have hc1 := congrArg (·.coeff 1) h3
      rw [coeff_add, hc1_mul, hc1_mul, coeff_C_mul] at hc1
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
        OfNat.one_ne_ofNat, ↓reduceIte, mul_zero, zero_add, sub_zero, mul_one] at hc1
      push_cast at hc1
      linear_combination hc1 - 6 * ha0 - (2 * c - 1) * ha1
    by_cases hc_half : c = 1 / 2
    · subst hc_half
      have hDP4 : wilsonDeriv (1 / 2 : ℚ) (nonAWLimitPoly 4) =
          C 4 * X ^ 3 + C (1 / 2) * X ^ 2 + C (-109 / 16) * X + C (27 / 128) := by
        rw [hP4, map_add, map_add, map_sub, map_sub, wilsonDeriv_C_mul, hDx4, hDx3, hDx2, hDx1,
          wilsonDeriv_one]
        apply Polynomial.funext; intro x
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
        norm_num; ring
      have hD2P4 : (wilsonDeriv (1 / 2 : ℚ))^[2] (nonAWLimitPoly 4) =
          C 12 * X ^ 2 + C 6 * X - C (13 / 2) := by
        rw [Function.iterate_succ_apply', Function.iterate_one, hDP4, map_add, map_add, map_add,
          wilsonDeriv_C_mul, wilsonDeriv_C_mul, wilsonDeriv_C_mul, hDx3, hDx2, hDx1, wilsonDeriv_C]
        apply Polynomial.funext; intro x
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
        norm_num; ring
      have hSD4 : wilsonAvg (1 / 2 : ℚ) (wilsonDeriv (1 / 2 : ℚ) (nonAWLimitPoly 4)) =
          C 4 * X ^ 3 + C 8 * X ^ 2 - C (11 / 2) * X - C (5 / 8) := by
        rw [hDP4, map_add, map_add, map_add, wilsonAvg_C_mul, wilsonAvg_C_mul, wilsonAvg_C_mul,
          hSx3, hSx2, hSx1, wilsonAvg_C]
        apply Polynomial.funext; intro x
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
        norm_num; ring
      have h4_c0 : -11 / 2 * a2 + 5 / 2 * b1 = 0 := by
        rw [wilsonDiffOp_apply, hD2P4, hSD4, hP4, hf_eq, hg_eq', wilsonEigenval_def] at h4
        have hc0 := congrArg (·.eval 0) h4
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one] at hc0
        push_cast at hc0
        linear_combination hc0 + 13 / 2 * ha0
      have ha20 : a2 = 0 := by linarith [h3_c1, h4_c0]
      have hb10 : b1 = 0 := by linarith [h3_c1, ha20]
      have ha20' : a2 = 0 := ha20
      have hb10' : b1 = 0 := hb10
      exact hnonres 0 (by rw [ha20', hb10']; ring)
    · have hc2 : (2 - 4 * c) ≠ 0 := fun h0 ↦ hc_half (by linarith)
      have hb_eq : b1 = -a2 := by
        rcases mul_eq_zero.mp h3_c0 with h0 | h0
        · exact absurd h0 hc2
        · linear_combination h0
      rw [hb_eq] at h3_c1
      have ha2_eq : ((c - 1) ^ 2 + 8) * a2 = 0 := by linear_combination h3_c1
      have hpos : 0 < (c - 1) ^ 2 + 8 := by positivity
      have ha20 : a2 = 0 := (mul_eq_zero.mp ha2_eq).resolve_left (ne_of_gt hpos)
      have hb10 : b1 = 0 := by rw [hb_eq, ha20, neg_zero]
      exact hnonres 0 (by rw [ha20, hb10]; ring)
  refine ⟨hL, hnotW, ?_, ?_⟩
  · intro hcls
    exact hnotW 0 ((isWilsonClassicalFamily_zero_iff nonAWLimitPoly).mpr hcls)
  · intro hh
    exact hnotW 0 ((isWilsonClassicalFamily_zero_iff nonAWLimitPoly).mpr
      ((isHahnClassicalFamily_one_zero_iff nonAWLimitPoly).mp hh))

end LimitingSharpness

end Papers.arxiv_2202_02637
