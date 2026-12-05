module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maher Me'meh, Ali Saraeb, "A New Proof For
   The Transformation Laws of Theta Functions", arXiv:2207.12806,
   https://arxiv.org/abs/2207.12806. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import PaperLib.NumberTheory.GaussSum.DedekindSum
public import PaperLib.NumberTheory.Modular.LevelTwoDomain
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import PaperLib.NumberTheory.ModularForms.EtaMultiplier

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Data.ZMod.Count

/-!
# Multiplier Systems for Jacobi Theta Functions

This module defines the Dedekind eta multiplier `etaEpsilon`, the $\theta_1$-multiplier
`theta1Multiplier`, and the $\theta_3$-multiplier `theta3Multiplier` on $\mathrm{SL}_2(\mathbb{Z})$,
establishes the equivalence between `GaussSum.dedekindSum` and the paper's sum over
`Finset.Ico 1 k`, connects `theta1Multiplier` to `ModularForm.etaMult` and the piecewise
Jacobi-symbol formulas of Theorem 1, and proves Lemmas 1–4 of `arXiv:2207.12806` together with
sharp counterexamples to the literal statements of Lemmas 3 and 4.

## Main declarations

- `dedekindSum_eq_sum_Ico`: equivalence of `GaussSum.dedekindSum` with the paper's sum formula.
- `etaEpsilon`, `theta1Multiplier`, `theta3Multiplier`: exponential/Dedekind-sum multiplier
  systems $\varepsilon(A)$, $\epsilon_1(A)$, and the $\theta_3$ multiplier on
  $\mathrm{SL}_2(\mathbb{Z})$.
- `theta1Multiplier_eq_etaMult`, `theta1Multiplier_eq_odd_c`, `theta1Multiplier_eq_odd_d`:
  connection to `ModularForm.etaMult` and piecewise Jacobi-symbol forms (Theorem 1).
- `theta1Multiplier_mul_T_zpow` (Lemma 1), `theta1Multiplier_mul_S_of_d_pos`,
  `theta1Multiplier_mul_neg_S_of_d_neg` (Lemma 2).
- `theta3Multiplier_mul_T_two_mul`, `lemma3_literal_counterexample` (Lemma 3, repaired).
- `theta3Multiplier_mul_lowerShearTwo_of_pos`, `theta3Multiplier_mul_neg_lowerShearTwo_of_neg`,
  `lemma4CounterexampleMatrix`, `lemma4_counterexample` (Lemma 4, repaired).
-/

public section

namespace Papers.arxiv_2207_12806

open Finset Matrix
open scoped MatrixGroups

section PrivateHelpers

private lemma sl_det_eq_one (A : SL(2, ℤ)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using A.det_coe

private lemma mul_T_zpow_entries (A : SL(2, ℤ)) (m : ℤ) :
    (A * ModularGroup.T ^ m) 0 0 = A 0 0 ∧
      (A * ModularGroup.T ^ m) 0 1 = A 0 0 * m + A 0 1 ∧
      (A * ModularGroup.T ^ m) 1 0 = A 1 0 ∧
      (A * ModularGroup.T ^ m) 1 1 = A 1 0 * m + A 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two]
  · simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two]
  · simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two]
  · simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two]

private lemma mul_S_entries (A : SL(2, ℤ)) :
    (A * ModularGroup.S) 0 0 = A 0 1 ∧ (A * ModularGroup.S) 0 1 = -A 0 0 ∧
      (A * ModularGroup.S) 1 0 = A 1 1 ∧ (A * ModularGroup.S) 1 1 = -A 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, Matrix.mul_apply,
      Fin.sum_univ_two]

private lemma neg_mul_S_entries (A : SL(2, ℤ)) :
    (-(A * ModularGroup.S)) 0 0 = -A 0 1 ∧ (-(A * ModularGroup.S)) 0 1 = A 0 0 ∧
      (-(A * ModularGroup.S)) 1 0 = -A 1 1 ∧ (-(A * ModularGroup.S)) 1 1 = A 1 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := mul_S_entries A
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Matrix.SpecialLinearGroup.coe_neg] using congrArg Neg.neg h00
  · simpa [Matrix.SpecialLinearGroup.coe_neg] using congrArg Neg.neg h01
  · simpa [Matrix.SpecialLinearGroup.coe_neg] using congrArg Neg.neg h10
  · simpa [Matrix.SpecialLinearGroup.coe_neg] using congrArg Neg.neg h11

private lemma neg_I_eq_exp :
    -Complex.I = Complex.exp (-(Real.pi * Complex.I / 2)) := by
  rw [show -(Real.pi * Complex.I / 2) = -(Real.pi / 2 * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

private lemma I_eq_exp :
    Complex.I = Complex.exp (Real.pi * Complex.I / 2) := by
  rw [show Real.pi * Complex.I / 2 = Real.pi / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

private lemma I_zpow_eq_exp (n : ℤ) :
    Complex.I ^ n = Complex.exp ((n : ℂ) * (Real.pi * Complex.I / 2)) := by
  conv_lhs => rw [I_eq_exp]
  rw [← Complex.exp_int_mul]

private lemma exp_neg_pi_mul_I :
    Complex.exp (-(Real.pi * Complex.I)) = -1 := by
  rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma exp_pi_div_four_eq_of_eight_dvd {m n : ℤ} (h : (8 : ℤ) ∣ m - n) :
    Complex.exp (Real.pi * Complex.I / 4 * (m : ℂ)) =
      Complex.exp (Real.pi * Complex.I / 4 * (n : ℂ)) := by
  obtain ⟨k, hk⟩ := h
  have hm : m = n + 8 * k := by omega
  rw [hm]
  push_cast
  rw [mul_add, Complex.exp_add,
    show Real.pi * Complex.I / 4 * (8 * (k : ℂ)) =
      (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma eight_dvd_sq_sub_one_of_odd {x : ℤ} (hx : Odd x) : (8 : ℤ) ∣ x ^ 2 - 1 := by
  obtain ⟨m, rfl⟩ := hx
  rcases Int.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨2 * t ^ 2 + t, by ring⟩
  · exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩

private lemma jacobiSym_pow_three (x : ℤ) (n : ℕ) :
    (jacobiSym x n : ℂ) ^ 3 = (jacobiSym x n : ℂ) := by
  rcases jacobiSym.trichotomy x n with h | h | h <;> simp [h]
  norm_num

private lemma sum_range_periodicBernoulli_one_mul {h : ℤ} {k : ℕ} (hk : 0 < k)
    (hcop : Nat.Coprime h.natAbs k) :
    ∑ r ∈ Finset.range k, Rat.periodicBernoulli 1 ((h : ℚ) * (r : ℚ) / (k : ℚ)) = 0 := by
  have : NeZero k := ⟨hk.ne'⟩
  have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hcop' : IsCoprime h (k : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using hcop)
  obtain ⟨u, v, huv⟩ := hcop'
  have hu1 : (h : ZMod k) * (u : ZMod k) = 1 := by
    have hz : ((u * h + v * (k : ℤ) : ℤ) : ZMod k) = (1 : ZMod k) := by rw [huv]; simp
    push_cast at hz
    simp only [ZMod.natCast_self, mul_zero, add_zero] at hz
    simpa [mul_comm] using hz
  let unitH : (ZMod k)ˣ := ⟨(h : ZMod k), (u : ZMod k), hu1, by rw [mul_comm, hu1]⟩
  let e : ZMod k ≃ ZMod k := unitH.mulLeft
  have hcongr : ∑ x : ZMod k, Rat.periodicBernoulli 1 (((e x).val : ℚ) / (k : ℚ)) =
      ∑ x : ZMod k, Rat.periodicBernoulli 1 ((h : ℚ) * (x.val : ℚ) / (k : ℚ)) := by
    refine Fintype.sum_congr _ _ fun x ↦ ?_
    have he_val : ((e x).val : ℤ) ≡ h * (x.val : ℤ) [ZMOD (k : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val,
        Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      rfl
    obtain ⟨q, hq⟩ := he_val.symm.dvd
    have hZ : ((e x).val : ℤ) = h * (x.val : ℤ) + (k : ℤ) * q := by linarith
    have hQ : ((e x).val : ℚ) = (h : ℚ) * (x.val : ℚ) + (k : ℚ) * (q : ℚ) := by
      exact_mod_cast hZ
    have hdiv : ((e x).val : ℚ) / (k : ℚ) = (h : ℚ) * (x.val : ℚ) / (k : ℚ) + (q : ℚ) := by
      rw [hQ]; field_simp
    rw [hdiv, Rat.periodicBernoulli_add_intCast]
  rw [← ZMod.sum_val_eq_sum_range
      (fun r ↦ Rat.periodicBernoulli 1 ((h : ℚ) * (r : ℚ) / (k : ℚ))),
    ← hcongr,
    Equiv.sum_comp e (fun x : ZMod k ↦ Rat.periodicBernoulli 1 ((x.val : ℚ) / (k : ℚ))),
    ZMod.sum_val_eq_sum_range (fun r ↦ Rat.periodicBernoulli 1 ((r : ℚ) / (k : ℚ))),
    Rat.periodicBernoulli_raabe_zero 1 k hk, Rat.periodicBernoulli_eval_zero 1]
  simp

end PrivateHelpers

/-! ### 1. Dedekind sum formula equivalence -/

/-- Equivalence between `GaussSum.dedekindSum h k` and the paper's sum over `Finset.Ico 1 k`
for `0 < k` and `Nat.Coprime h.natAbs k`. -/
theorem dedekindSum_eq_sum_Ico {h : ℤ} {k : ℕ} (hk : 0 < k) (hcop : Nat.Coprime h.natAbs k) :
    GaussSum.dedekindSum h (k : ℤ) =
      ∑ r ∈ Finset.Ico 1 k,
        ((r : ℚ) / (k : ℚ)) *
          ((h : ℚ) * (r : ℚ) / (k : ℚ) - (⌊(h : ℚ) * (r : ℚ) / (k : ℚ)⌋ : ℚ) - 1 / 2) := by
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hkQ0 : (k : ℚ) ≠ 0 := hkQ.ne'
  rw [GaussSum.dedekindSum_def, Int.natAbs_natCast]
  have hsplit : ∀ f : ℕ → ℚ, f 0 = 0 →
      ∑ r ∈ Finset.range k, f r = ∑ r ∈ Finset.Ico 1 k, f r := by
    intro f hf0
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk, hf0, zero_add]
  rw [hsplit _ (by simp [Rat.periodicBernoulli_eval_zero])]
  have hsum0 : ∑ r ∈ Finset.Ico 1 k,
      (1 / 2 : ℚ) * Rat.periodicBernoulli 1 ((h : ℚ) * (r : ℚ) / (k : ℚ)) = 0 := by
    rw [← Finset.mul_sum, ← hsplit _ (by simp [Rat.periodicBernoulli_eval_zero]),
      sum_range_periodicBernoulli_one_mul hk hcop, mul_zero]
  rw [← add_zero (∑ r ∈ Finset.Ico 1 k, _), ← hsum0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Ico] at hr
  have hr_pos : 0 < r := hr.1
  have hr_lt : r < k := hr.2
  have hfr_rk : Int.fract ((r : ℚ) / (k : ℚ)) = (r : ℚ) / (k : ℚ) :=
    Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hkQ).mpr (Nat.cast_lt.mpr hr_lt)⟩
  have hfr_rk_ne : Int.fract ((r : ℚ) / (k : ℚ)) ≠ 0 := by
    rw [hfr_rk]
    exact div_ne_zero (Nat.cast_ne_zero.mpr hr_pos.ne') hkQ0
  have hpb1 : Rat.periodicBernoulli 1 ((r : ℚ) / (k : ℚ)) = (r : ℚ) / (k : ℚ) - 1 / 2 := by
    rw [Rat.periodicBernoulli_one, ite_eq_right hfr_rk_ne, hfr_rk]
  have hfr_hrk_ne : Int.fract ((h : ℚ) * (r : ℚ) / (k : ℚ)) ≠ 0 := by
    intro h0
    have hmul : (h : ℚ) * (r : ℚ) / (k : ℚ) = (⌊(h : ℚ) * (r : ℚ) / (k : ℚ)⌋ : ℚ) := by
      have hss := Int.self_sub_floor ((h : ℚ) * (r : ℚ) / (k : ℚ))
      linarith
    have hZ : h * (r : ℤ) = (k : ℤ) * ⌊(h : ℚ) * (r : ℚ) / (k : ℚ)⌋ := by
      have : ((h : ℚ) * (r : ℚ)) = (k : ℚ) * (⌊(h : ℚ) * (r : ℚ) / (k : ℚ)⌋ : ℚ) := by
        rw [← hmul]; field_simp
      exact_mod_cast this
    have hdvd : k ∣ h.natAbs * r := by
      have hnat := congrArg Int.natAbs hZ
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hnat
      exact ⟨_, hnat⟩
    have hkr : k ∣ r := hcop.symm.dvd_of_dvd_mul_left hdvd
    exact absurd (Nat.eq_zero_of_dvd_of_lt hkr hr_lt) hr_pos.ne'
  have hpb2 : Rat.periodicBernoulli 1 ((h : ℚ) * (r : ℚ) / (k : ℚ)) =
      (h : ℚ) * (r : ℚ) / (k : ℚ) - (⌊(h : ℚ) * (r : ℚ) / (k : ℚ)⌋ : ℚ) - 1 / 2 := by
    rw [Rat.periodicBernoulli_one, ite_eq_right hfr_hrk_ne,
      ← Int.self_sub_floor ((h : ℚ) * (r : ℚ) / (k : ℚ))]
  rw [hpb1, hpb2]
  ring

/-! ### 2. Multiplier definitions and special values -/

/-- The Dedekind eta multiplier $\varepsilon(A)$ on $\mathrm{SL}_2(\mathbb{Z})$
(intended for matrices with $0 < A_{1,0}$). -/
noncomputable def etaEpsilon (A : SL(2, ℤ)) : ℂ :=
  Complex.exp (Real.pi * Complex.I *
    (((A 0 0 + A 1 1 : ℤ) : ℂ) / (12 * (A 1 0 : ℂ)) -
      (GaussSum.dedekindSum (A 1 1) (A 1 0) : ℂ)))

/-- Definitional unfolding of `etaEpsilon`. -/
theorem etaEpsilon_def (A : SL(2, ℤ)) :
    etaEpsilon A =
      Complex.exp (Real.pi * Complex.I *
        (((A 0 0 + A 1 1 : ℤ) : ℂ) / (12 * (A 1 0 : ℂ)) -
          (GaussSum.dedekindSum (A 1 1) (A 1 0) : ℂ))) := by
  rw [etaEpsilon]

/-- The $\theta_1$ multiplier $\epsilon_1(A) = -i\,\varepsilon(A)^3$ on
$\mathrm{SL}_2(\mathbb{Z})$ (intended for matrices with $0 < A_{1,0}$). -/
noncomputable def theta1Multiplier (A : SL(2, ℤ)) : ℂ :=
  -Complex.I * etaEpsilon A ^ 3

/-- Definitional unfolding of `theta1Multiplier`. -/
theorem theta1Multiplier_def (A : SL(2, ℤ)) :
    theta1Multiplier A = -Complex.I * etaEpsilon A ^ 3 := by
  rw [theta1Multiplier]

/-- The $\theta_3$ multiplier on $\mathrm{SL}_2(\mathbb{Z})$ and $\Gamma(2)$:
$e^{-3\pi i / 4} \exp(3\pi i ((a + d)/(12 c) - s(d, c)))$ (intended for $0 < A_{1,0}$). -/
noncomputable def theta3Multiplier (A : SL(2, ℤ)) : ℂ :=
  Complex.exp (-(3 * Real.pi * Complex.I / 4)) *
    Complex.exp (3 * Real.pi * Complex.I *
      (((A 0 0 + A 1 1 : ℤ) : ℂ) / (12 * (A 1 0 : ℂ)) -
        (GaussSum.dedekindSum (A 1 1) (A 1 0) : ℂ)))

/-- Definitional unfolding of `theta3Multiplier`. -/
theorem theta3Multiplier_def (A : SL(2, ℤ)) :
    theta3Multiplier A =
      Complex.exp (-(3 * Real.pi * Complex.I / 4)) *
        Complex.exp (3 * Real.pi * Complex.I *
          (((A 0 0 + A 1 1 : ℤ) : ℂ) / (12 * (A 1 0 : ℂ)) -
            (GaussSum.dedekindSum (A 1 1) (A 1 0) : ℂ))) := by
  rw [theta3Multiplier]

/-- Single-exponential expression for `theta1Multiplier`. -/
theorem theta1Multiplier_eq_neg_I_cexp (A : SL(2, ℤ)) :
    theta1Multiplier A =
      -Complex.I * Complex.exp (3 * Real.pi * Complex.I *
        (((A 0 0 + A 1 1 : ℤ) : ℂ) / (12 * (A 1 0 : ℂ)) -
          (GaussSum.dedekindSum (A 1 1) (A 1 0) : ℂ))) := by
  rw [theta1Multiplier_def, etaEpsilon_def, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- Relation between `theta3Multiplier` and `theta1Multiplier`:
`theta3Multiplier A = exp (-π i / 4) * theta1Multiplier A`. -/
theorem theta3Multiplier_eq_cexp_mul_theta1Multiplier (A : SL(2, ℤ)) :
    theta3Multiplier A =
      Complex.exp (-(Real.pi * Complex.I / 4)) * theta1Multiplier A := by
  rw [theta3Multiplier_def, theta1Multiplier_eq_neg_I_cexp, neg_I_eq_exp, ← Complex.exp_add]
  conv_rhs => rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- Evaluation of `theta1Multiplier` at $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
@[simp]
theorem theta1Multiplier_S : theta1Multiplier ModularGroup.S = -Complex.I := by
  rw [theta1Multiplier_eq_neg_I_cexp]
  simp [ModularGroup.coe_S]

/-- Evaluation of `theta3Multiplier` at `ModularGroup.lowerShearTwo`. -/
@[simp]
theorem theta3Multiplier_lowerShearTwo :
    theta3Multiplier ModularGroup.lowerShearTwo = -Complex.I := by
  rw [theta3Multiplier_def]
  simp only [ModularGroup.coe_lowerShearTwo, Int.cast_ofNat,
    GaussSum.dedekindSum_one_two, Rat.cast_zero, sub_zero]
  rw [← Complex.exp_add, neg_I_eq_exp]
  congr 1
  push_cast
  ring

/-- Evaluation of `theta3Multiplier` at `-ModularGroup.lowerShearTwo⁻¹`. -/
@[simp]
theorem theta3Multiplier_neg_lowerShearTwo_inv :
    theta3Multiplier (-ModularGroup.lowerShearTwo⁻¹) = -1 := by
  have h00 : (-ModularGroup.lowerShearTwo⁻¹) 0 0 = -1 := by
    simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, ModularGroup.coe_lowerShearTwo]
  have h10 : (-ModularGroup.lowerShearTwo⁻¹) 1 0 = 2 := by
    simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, ModularGroup.coe_lowerShearTwo]
  have h11 : (-ModularGroup.lowerShearTwo⁻¹) 1 1 = -1 := by
    simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, ModularGroup.coe_lowerShearTwo]
  rw [theta3Multiplier_def, h00, h10, h11, GaussSum.dedekindSum_neg_left,
    GaussSum.dedekindSum_one_two]
  push_cast
  rw [neg_zero, sub_zero, ← Complex.exp_add, ← exp_neg_pi_mul_I]
  congr 1
  ring

/-! ### 3. Connection to `ModularForm.etaMult` and Theorem 1 Jacobi-symbol formulas -/

private lemma etaEpsilon_eq_cexp_mul_etaMult {A : SL(2, ℤ)} (hc : 0 < A 1 0) :
    etaEpsilon A =
      Complex.exp (Real.pi * Complex.I / 4) *
        ModularForm.etaMult (A 0 0) (A 0 1) (A 1 0) (A 1 1) := by
  induction hn : (A 1 0).natAbs using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    set q : ℤ := A 0 0 / A 1 0
    set A' : SL(2, ℤ) := ModularGroup.T ^ (-q) * A
    have hA'_entries :
        A' 0 0 = A 0 0 - q * A 1 0 ∧ A' 0 1 = A 0 1 - q * A 1 1 ∧
        A' 1 0 = A 1 0 ∧ A' 1 1 = A 1 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [A', Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          ModularGroup.coe_T_zpow] <;> ring
    have hdet' : A' 0 0 * A' 1 1 - A' 0 1 * A' 1 0 = 1 := sl_det_eq_one A'
    have hmult_shift :
        ModularForm.etaMult (A 0 0) (A 0 1) (A 1 0) (A 1 1) =
          Complex.exp (Real.pi * Complex.I * q / 12) *
            ModularForm.etaMult (A' 0 0) (A' 0 1) (A' 1 0) (A' 1 1) := by
      have hs := ModularForm.etaMult_left_shift hdet' q
      rw [show A' 0 0 + q * A' 1 0 = A 0 0 by rw [hA'_entries.1, hA'_entries.2.2.1]; ring,
        show A' 0 1 + q * A' 1 1 = A 0 1 by rw [hA'_entries.2.1, hA'_entries.2.2.2]; ring]
        at hs
      nth_rw 1 [hA'_entries.2.2.1, hA'_entries.2.2.2] at hs
      exact hs
    have hc' : 0 < A' 1 0 := hA'_entries.2.2.1 ▸ hc
    have hcA0 : (A 1 0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
    have heps_shift :
        etaEpsilon A = Complex.exp (Real.pi * Complex.I * q / 12) * etaEpsilon A' := by
      rw [etaEpsilon_def, etaEpsilon_def, ← Complex.exp_add]
      congr 1
      rw [show A 0 0 = A' 0 0 + q * A' 1 0 by rw [hA'_entries.1, hA'_entries.2.2.1]; ring,
        hA'_entries.2.2.1, hA'_entries.2.2.2]
      push_cast
      field_simp
      ring
    rw [heps_shift, hmult_shift,
      show Complex.exp (Real.pi * Complex.I / 4) *
          (Complex.exp (Real.pi * Complex.I * q / 12) *
            ModularForm.etaMult (A' 0 0) (A' 0 1) (A' 1 0) (A' 1 1)) =
          Complex.exp (Real.pi * Complex.I * q / 12) *
            (Complex.exp (Real.pi * Complex.I / 4) *
              ModularForm.etaMult (A' 0 0) (A' 0 1) (A' 1 0) (A' 1 1)) by ring]
    congr 1
    have ha'_nn : 0 ≤ A' 0 0 := by
      rw [hA'_entries.1]
      have := Int.mul_ediv_add_emod (A 0 0) (A 1 0)
      have hmod := Int.emod_nonneg (A 0 0) hc.ne'
      linarith
    have ha'_lt : A' 0 0 < A' 1 0 := by
      rw [hA'_entries.1, hA'_entries.2.2.1]
      have := Int.mul_ediv_add_emod (A 0 0) (A 1 0)
      have hmod := Int.emod_lt_of_pos (A 0 0) hc
      linarith
    rcases ha'_nn.eq_or_lt with ha'0 | ha'_pos
    · have ha'0' : A' 0 0 = 0 := ha'0.symm
      have hbc : -(A' 0 1 * A' 1 0) = 1 := by linear_combination hdet' - A' 1 1 * ha'0'
      have hc'1 : A' 1 0 = 1 := by
        have hu : IsUnit (A' 1 0) := isUnit_of_dvd_one ⟨-A' 0 1, by linear_combination -hbc⟩
        rcases Int.isUnit_iff.mp hu with h | h <;> omega
      have hb'1 : A' 0 1 = -1 := by rw [hc'1] at hbc; omega
      rw [etaEpsilon_def, ha'0', hb'1, hc'1, GaussSum.dedekindSum_one_right,
        ModularForm.etaMult_one_c, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · set A'' : SL(2, ℤ) := ModularGroup.S * A'
      have hA''_entries :
          A'' 0 0 = -A' 1 0 ∧ A'' 0 1 = -A' 1 1 ∧
          A'' 1 0 = A' 0 0 ∧ A'' 1 1 = A' 0 1 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [A'', Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
            ModularGroup.coe_S]
      have hlt_nat : (A'' 1 0).natAbs < n := by
        rw [← hn, ← hA'_entries.2.2.1, hA''_entries.2.2.1]; omega
      have hih := ih (A'' 1 0).natAbs hlt_nat (hA''_entries.2.2.1 ▸ ha'_pos) rfl
      rw [hA''_entries.1, hA''_entries.2.1, hA''_entries.2.2.1, hA''_entries.2.2.2] at hih
      rw [ModularForm.etaMult_S_mul ha'_pos hc' hdet', ← hih]
      have hcop : Nat.Coprime (A' 0 0).natAbs (A' 1 0).natAbs := by
        rw [← Int.isCoprime_iff_nat_coprime]
        exact ⟨A' 1 1, -A' 0 1, by linear_combination hdet'⟩
      have hrec := GaussSum.dedekindSum_reciprocity_nat _ _
        (Int.natAbs_pos.mpr ha'_pos.ne') (Int.natAbs_pos.mpr hc'.ne') hcop
      have ha_nat : ((A' 0 0).natAbs : ℤ) = A' 0 0 := Int.natAbs_of_nonneg ha'_pos.le
      have hc_nat : ((A' 1 0).natAbs : ℤ) = A' 1 0 := Int.natAbs_of_nonneg hc'.le
      have ha_natQ : ((A' 0 0).natAbs : ℚ) = (A' 0 0 : ℚ) := by rw [← Int.cast_natCast, ha_nat]
      have hc_natQ : ((A' 1 0).natAbs : ℚ) = (A' 1 0 : ℚ) := by rw [← Int.cast_natCast, hc_nat]
      rw [ha_nat, hc_nat, ha_natQ, hc_natQ] at hrec
      have hd_mod : A' 1 1 * A' 0 0 ≡ 1 [ZMOD ((A' 1 0).natAbs : ℤ)] := by
        rw [hc_nat]
        exact Int.modEq_iff_dvd.mpr ⟨-A' 0 1, by linear_combination -hdet'⟩
      have hb_mod : A' 0 1 * (-A' 1 0) ≡ 1 [ZMOD ((A' 0 0).natAbs : ℤ)] := by
        rw [ha_nat]
        exact Int.modEq_iff_dvd.mpr ⟨A' 1 1, by linear_combination -hdet'⟩
      have hs1 : GaussSum.dedekindSum (A' 1 1) (A' 1 0) =
          GaussSum.dedekindSum (A' 0 0) (A' 1 0) := by
        simpa only [hc_nat] using GaussSum.dedekindSum_eq_of_mul_modEq_one hd_mod
      have hs2 : GaussSum.dedekindSum (A' 0 1) (A' 0 0) =
          -GaussSum.dedekindSum (A' 1 0) (A' 0 0) := by
        have htmp := GaussSum.dedekindSum_eq_of_mul_modEq_one hb_mod
        rw [ha_nat, GaussSum.dedekindSum_neg_left] at htmp
        exact htmp
      have ha0Q : (A' 0 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha'_pos.ne'
      have hc0Q : (A' 1 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc'.ne'
      have hdetQ : (A' 0 0 : ℚ) * (A' 1 1 : ℚ) - (A' 0 1 : ℚ) * (A' 1 0 : ℚ) = 1 := by
        exact_mod_cast hdet'
      have hexpQ :
          ((A' 0 0 + A' 1 1 : ℤ) : ℚ) / (12 * (A' 1 0 : ℚ)) -
              GaussSum.dedekindSum (A' 1 1) (A' 1 0) =
            1 / 4 + (((-A' 1 0 + A' 0 1 : ℤ) : ℚ) / (12 * (A' 0 0 : ℚ)) -
              GaussSum.dedekindSum (A' 0 1) (A' 0 0)) := by
        rw [hs1, hs2]
        have hden : 12 * (A' 0 0 : ℚ) * (A' 1 0 : ℚ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) ha0Q) hc0Q
        rw [← sub_eq_zero]
        apply mul_left_cancel₀ hden
        rw [mul_zero]
        have hL : 12 * (A' 0 0 : ℚ) * (A' 1 0 : ℚ) *
            (((A' 0 0 + A' 1 1 : ℤ) : ℚ) / (12 * (A' 1 0 : ℚ))) =
            (A' 0 0 : ℚ) * ((A' 0 0 : ℚ) + (A' 1 1 : ℚ)) := by push_cast; field_simp
        have hR : 12 * (A' 0 0 : ℚ) * (A' 1 0 : ℚ) *
            (((-A' 1 0 + A' 0 1 : ℤ) : ℚ) / (12 * (A' 0 0 : ℚ))) =
            (A' 1 0 : ℚ) * (-(A' 1 0 : ℚ) + (A' 0 1 : ℚ)) := by push_cast; field_simp
        linear_combination hL - hR - hrec + hdetQ
      have hexpC :
          ((A' 0 0 + A' 1 1 : ℤ) : ℂ) / (12 * (A' 1 0 : ℂ)) -
              (GaussSum.dedekindSum (A' 1 1) (A' 1 0) : ℂ) =
            1 / 4 + (((-A' 1 0 + A' 0 1 : ℤ) : ℂ) / (12 * (A' 0 0 : ℂ)) -
              (GaussSum.dedekindSum (A' 0 1) (A' 0 0) : ℂ)) := by
        simpa using congrArg ((↑) : ℚ → ℂ) hexpQ
      rw [etaEpsilon_def, etaEpsilon_def, hA''_entries.1, hA''_entries.2.2.1, hA''_entries.2.2.2,
        ← Complex.exp_add, hexpC]
      congr 1
      ring

/-- Relation between `theta1Multiplier` and `ModularForm.etaMult ^ 3` when `0 < A 1 0`. -/
theorem theta1Multiplier_eq_etaMult {A : SL(2, ℤ)} (hc : 0 < A 1 0) :
    theta1Multiplier A =
      Complex.exp (Real.pi * Complex.I / 4) *
        ModularForm.etaMult (A 0 0) (A 0 1) (A 1 0) (A 1 1) ^ 3 := by
  rw [theta1Multiplier_def, etaEpsilon_eq_cexp_mul_etaMult hc, mul_pow, ← Complex.exp_nat_mul,
    ← mul_assoc, neg_I_eq_exp, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Odd-$c$ Jacobi-symbol formula for `theta1Multiplier` (Theorem 1). -/
theorem theta1Multiplier_eq_odd_c {A : SL(2, ℤ)} (hc : 0 < A 1 0) (hodd : Odd (A 1 0)) :
    theta1Multiplier A =
      (jacobiSym (A 1 1) (A 1 0).natAbs : ℂ) * Complex.I ^ (((A 1 0) - 3) / 2) *
        Complex.exp (Real.pi * Complex.I / 4 * ((A 1 0 * (A 0 0 + A 1 1) : ℤ) : ℂ)) := by
  rw [theta1Multiplier_eq_etaMult hc, ModularForm.etaMult_of_odd_c hodd,
    ModularForm.etaMultOddC_def, mul_pow, jacobiSym_pow_three, ← Complex.exp_nat_mul]
  rw [show Complex.exp (Real.pi * Complex.I / 4) *
        ((jacobiSym (A 1 1) (A 1 0).natAbs : ℂ) *
          Complex.exp ((3 : ℕ) * (Real.pi * Complex.I / 12 *
            (((A 0 0 + A 1 1) * A 1 0 - A 0 1 * A 1 1 * (A 1 0 ^ 2 - 1) - 3 * A 1 0 : ℤ) :
              ℂ)))) =
        (jacobiSym (A 1 1) (A 1 0).natAbs : ℂ) *
          Complex.exp (Real.pi * Complex.I / 4 *
            ((1 + ((A 0 0 + A 1 1) * A 1 0 - A 0 1 * A 1 1 * (A 1 0 ^ 2 - 1) -
              3 * A 1 0) : ℤ) : ℂ)) by
    rw [← mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring]
  rw [I_zpow_eq_exp, mul_assoc (jacobiSym (A 1 1) (A 1 0).natAbs : ℂ), ← Complex.exp_add,
    show (((A 1 0 - 3) / 2 : ℤ) : ℂ) * (Real.pi * Complex.I / 2) +
        Real.pi * Complex.I / 4 * ((A 1 0 * (A 0 0 + A 1 1) : ℤ) : ℂ) =
      Real.pi * Complex.I / 4 *
        ((2 * ((A 1 0 - 3) / 2) + A 1 0 * (A 0 0 + A 1 1) : ℤ) : ℂ) by push_cast; ring]
  congr 1
  apply exp_pi_div_four_eq_of_eight_dvd
  have ⟨t, ht⟩ := hodd
  have hdiv2 : 2 * ((A 1 0 - 3) / 2) = A 1 0 - 3 := by omega
  have hdiff :
      (1 + ((A 0 0 + A 1 1) * A 1 0 - A 0 1 * A 1 1 * (A 1 0 ^ 2 - 1) - 3 * A 1 0)) -
        (2 * ((A 1 0 - 3) / 2) + A 1 0 * (A 0 0 + A 1 1)) =
      -(A 0 1 * A 1 1) * (A 1 0 ^ 2 - 1) - 4 * (A 1 0 - 1) := by
    linear_combination -hdiv2
  rw [hdiff]
  exact dvd_sub (dvd_mul_of_dvd_right (eight_dvd_sq_sub_one_of_odd hodd) _)
    ⟨t, by omega⟩

/-- Odd-$d$ Jacobi-symbol formula for `theta1Multiplier` (Theorem 1). -/
theorem theta1Multiplier_eq_odd_d {A : SL(2, ℤ)} (hc : 0 < A 1 0) (hodd : Odd (A 1 1)) :
    theta1Multiplier A =
      (jacobiSym (A 1 0) (A 1 1).natAbs : ℂ) * Complex.exp (Real.pi * Complex.I / 4) *
        Complex.I ^ ((1 - (A 1 1)) / 2) *
        Complex.exp (Real.pi * Complex.I / 4 * ((A 1 1 * (A 0 1 - A 1 0) : ℤ) : ℂ)) := by
  rw [theta1Multiplier_eq_etaMult hc, ModularForm.etaMult_of_odd_d hc hodd,
    ModularForm.etaMultOddD_def, mul_pow, jacobiSym_pow_three, ← Complex.exp_nat_mul]
  rw [show Complex.exp (Real.pi * Complex.I / 4) *
        ((jacobiSym (A 1 0) (A 1 1).natAbs : ℂ) *
          Complex.exp ((3 : ℕ) * (Real.pi * Complex.I / 12 *
            (((A 0 0 + A 1 1) * A 1 0 + A 0 1 * A 1 1 * (1 - A 1 0 ^ 2) + 3 * A 1 1 - 3 -
              3 * A 1 0 * A 1 1 : ℤ) : ℂ)))) =
        (jacobiSym (A 1 0) (A 1 1).natAbs : ℂ) * Complex.exp (Real.pi * Complex.I / 4) *
          Complex.exp (Real.pi * Complex.I / 4 *
            (((A 0 0 + A 1 1) * A 1 0 + A 0 1 * A 1 1 * (1 - A 1 0 ^ 2) + 3 * A 1 1 - 3 -
              3 * A 1 0 * A 1 1 : ℤ) : ℂ)) by
    rw [mul_left_comm (Complex.exp (Real.pi * Complex.I / 4)), ← mul_assoc]
    congr 2; push_cast; ring]
  rw [I_zpow_eq_exp,
    mul_assoc ((jacobiSym (A 1 0) (A 1 1).natAbs : ℂ) * Complex.exp (Real.pi * Complex.I / 4)),
    ← Complex.exp_add,
    show (((1 - A 1 1) / 2 : ℤ) : ℂ) * (Real.pi * Complex.I / 2) +
        Real.pi * Complex.I / 4 * ((A 1 1 * (A 0 1 - A 1 0) : ℤ) : ℂ) =
      Real.pi * Complex.I / 4 *
        ((2 * ((1 - A 1 1) / 2) + A 1 1 * (A 0 1 - A 1 0) : ℤ) : ℂ) by push_cast; ring]
  congr 1
  apply exp_pi_div_four_eq_of_eight_dvd
  have ⟨t, ht⟩ := hodd
  have hdiv2 : 2 * ((1 - A 1 1) / 2) = 1 - A 1 1 := by omega
  have hdet := sl_det_eq_one A
  have h8sq : (8 : ℤ) ∣ 1 - A 1 1 ^ 2 := by
    have h := (eight_dvd_sq_sub_one_of_odd hodd).neg_right
    rwa [show -(A 1 1 ^ 2 - 1) = 1 - A 1 1 ^ 2 by ring] at h
  have hdvd_mul : (8 : ℤ) ∣ A 1 1 *
      (((A 0 0 + A 1 1) * A 1 0 + A 0 1 * A 1 1 * (1 - A 1 0 ^ 2) + 3 * A 1 1 - 3 -
          3 * A 1 0 * A 1 1) -
        (2 * ((1 - A 1 1) / 2) + A 1 1 * (A 0 1 - A 1 0))) := by
    have hid : A 1 1 *
        (((A 0 0 + A 1 1) * A 1 0 + A 0 1 * A 1 1 * (1 - A 1 0 ^ 2) + 3 * A 1 1 - 3 -
            3 * A 1 0 * A 1 1) -
          (2 * ((1 - A 1 1) / 2) + A 1 1 * (A 0 1 - A 1 0))) =
        (A 1 0 + A 0 1 * A 1 0 ^ 2) * (1 - A 1 1 ^ 2) + 4 * A 1 1 * (A 1 1 - 1) := by
      linear_combination A 1 0 * hdet - A 1 1 * hdiv2
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right h8sq _)
      ⟨A 1 1 * t, by linear_combination 4 * A 1 1 * ht⟩
  have hcop2 : IsCoprime (2 : ℤ) (A 1 1) := ⟨-t, 1, by omega⟩
  have hcop8 : IsCoprime (8 : ℤ) (A 1 1) := by
    simpa only [show (2 : ℤ) ^ 3 = 8 by norm_num] using hcop2.pow_left (m := 3)
  exact hcop8.dvd_of_dvd_mul_left hdvd_mul

/-! ### 4. Lemma 1: right-shift by `T ^ m` -/

/-- **Lemma 1** (`arXiv:2207.12806`): $\epsilon_1(A T^m) = \epsilon_1(A) e^{\pi i m / 4}$
for every $A \in \mathrm{SL}_2(\mathbb{Z})$ with $0 < A_{1,0}$ and $m \in \mathbb{Z}$. -/
theorem theta1Multiplier_mul_T_zpow {A : SL(2, ℤ)} (hc : 0 < A 1 0) (m : ℤ) :
    theta1Multiplier (A * ModularGroup.T ^ m) =
      theta1Multiplier A * Complex.exp (Real.pi * Complex.I * m / 4) := by
  obtain ⟨h00, _, h10, h11⟩ := mul_T_zpow_entries A m
  rw [theta1Multiplier_eq_neg_I_cexp, theta1Multiplier_eq_neg_I_cexp, h00, h10, h11,
    show A 1 0 * m + A 1 1 = A 1 1 + m * A 1 0 by ring, GaussSum.dedekindSum_add_mul]
  have hc0 : (A 1 0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  rw [mul_assoc (-Complex.I), ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-! ### 5. Lemma 2: right multiplication by `±S` -/

/-- **Lemma 2** (`arXiv:2207.12806`), $d > 0$ case:
$\epsilon_1(A S) = e^{-3\pi i / 4} \epsilon_1(A)$ when $0 < c$ and $0 < d$. -/
theorem theta1Multiplier_mul_S_of_d_pos {A : SL(2, ℤ)} (hc : 0 < A 1 0) (hd : 0 < A 1 1) :
    theta1Multiplier (A * ModularGroup.S) =
      Complex.exp (-(3 * Real.pi * Complex.I / 4)) * theta1Multiplier A := by
  obtain ⟨h00, _, h10, h11⟩ := mul_S_entries A
  have hdet := sl_det_eq_one A
  have hcop : Nat.Coprime (A 1 1).natAbs (A 1 0).natAbs := by
    rw [← Int.isCoprime_iff_nat_coprime]
    exact ⟨A 0 0, -A 0 1, by linear_combination hdet⟩
  have hrec := GaussSum.dedekindSum_reciprocity_nat _ _
    (Int.natAbs_pos.mpr hd.ne') (Int.natAbs_pos.mpr hc.ne') hcop
  have hc_nat : ((A 1 0).natAbs : ℤ) = A 1 0 := Int.natAbs_of_nonneg hc.le
  have hd_nat : ((A 1 1).natAbs : ℤ) = A 1 1 := Int.natAbs_of_nonneg hd.le
  have hc_natQ : ((A 1 0).natAbs : ℚ) = (A 1 0 : ℚ) := by rw [← Int.cast_natCast, hc_nat]
  have hd_natQ : ((A 1 1).natAbs : ℚ) = (A 1 1 : ℚ) := by rw [← Int.cast_natCast, hd_nat]
  rw [hc_nat, hd_nat, hc_natQ, hd_natQ] at hrec
  have hc0Q : (A 1 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  have hd0Q : (A 1 1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne'
  have hdetQ : (A 0 0 : ℚ) * (A 1 1 : ℚ) - (A 0 1 : ℚ) * (A 1 0 : ℚ) = 1 := by
    exact_mod_cast hdet
  have hexpQ :
      ((A 0 1 + (-A 1 0) : ℤ) : ℚ) / (12 * (A 1 1 : ℚ)) -
          GaussSum.dedekindSum (-A 1 0) (A 1 1) =
        -(1 / 4 : ℚ) + (((A 0 0 + A 1 1 : ℤ) : ℚ) / (12 * (A 1 0 : ℚ)) -
          GaussSum.dedekindSum (A 1 1) (A 1 0)) := by
    rw [GaussSum.dedekindSum_neg_left]
    have hden : 12 * (A 1 1 : ℚ) * (A 1 0 : ℚ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hd0Q) hc0Q
    rw [← sub_eq_zero]
    apply mul_left_cancel₀ hden
    rw [mul_zero]
    have hL : 12 * (A 1 1 : ℚ) * (A 1 0 : ℚ) *
        (((A 0 1 + (-A 1 0) : ℤ) : ℚ) / (12 * (A 1 1 : ℚ))) =
        (A 1 0 : ℚ) * ((A 0 1 : ℚ) - (A 1 0 : ℚ)) := by push_cast; field_simp; ring
    have hR : 12 * (A 1 1 : ℚ) * (A 1 0 : ℚ) *
        (((A 0 0 + A 1 1 : ℤ) : ℚ) / (12 * (A 1 0 : ℚ))) =
        (A 1 1 : ℚ) * ((A 0 0 : ℚ) + (A 1 1 : ℚ)) := by push_cast; field_simp
    linear_combination hL - hR + hrec - hdetQ
  have hexpC :
      ((A 0 1 + (-A 1 0) : ℤ) : ℂ) / (12 * (A 1 1 : ℂ)) -
          (GaussSum.dedekindSum (-A 1 0) (A 1 1) : ℂ) =
        -(1 / 4 : ℂ) + (((A 0 0 + A 1 1 : ℤ) : ℂ) / (12 * (A 1 0 : ℂ)) -
          (GaussSum.dedekindSum (A 1 1) (A 1 0) : ℂ)) := by
    simpa using congrArg ((↑) : ℚ → ℂ) hexpQ
  rw [theta1Multiplier_eq_neg_I_cexp, theta1Multiplier_eq_neg_I_cexp, h00, h10, h11, hexpC,
    mul_add, Complex.exp_add, mul_left_comm (-Complex.I)]
  congr 2
  ring

/-- **Lemma 2** (`arXiv:2207.12806`), $d < 0$ case:
$\epsilon_1(-(A S)) = e^{3\pi i / 4} \epsilon_1(A)$ when $0 < c$ and $d < 0$. -/
theorem theta1Multiplier_mul_neg_S_of_d_neg {A : SL(2, ℤ)} (hc : 0 < A 1 0) (hd : A 1 1 < 0) :
    theta1Multiplier (-(A * ModularGroup.S)) =
      Complex.exp (3 * Real.pi * Complex.I / 4) * theta1Multiplier A := by
  obtain ⟨h00, _, h10, h11⟩ := neg_mul_S_entries A
  have hdet := sl_det_eq_one A
  have hnd : 0 < -A 1 1 := neg_pos.mpr hd
  have hcop : Nat.Coprime (A 1 0).natAbs (-A 1 1).natAbs := by
    rw [← Int.isCoprime_iff_nat_coprime]
    exact ⟨-A 0 1, -A 0 0, by linear_combination hdet⟩
  have hrec := GaussSum.dedekindSum_reciprocity_nat _ _
    (Int.natAbs_pos.mpr hc.ne') (Int.natAbs_pos.mpr hnd.ne') hcop
  have hc_nat : ((A 1 0).natAbs : ℤ) = A 1 0 := Int.natAbs_of_nonneg hc.le
  have hnd_nat : ((-A 1 1).natAbs : ℤ) = -A 1 1 := Int.natAbs_of_nonneg hnd.le
  have hc_natQ : ((A 1 0).natAbs : ℚ) = (A 1 0 : ℚ) := by rw [← Int.cast_natCast, hc_nat]
  have hnd_natQ : ((-A 1 1).natAbs : ℚ) = -(A 1 1 : ℚ) := by
    rw [← Int.cast_natCast, hnd_nat, Int.cast_neg]
  rw [hc_nat, hnd_nat, hc_natQ, hnd_natQ, GaussSum.dedekindSum_neg_left] at hrec
  have hc0Q : (A 1 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  have hd0Q : (A 1 1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne
  have hdetQ : (A 0 0 : ℚ) * (A 1 1 : ℚ) - (A 0 1 : ℚ) * (A 1 0 : ℚ) = 1 := by
    exact_mod_cast hdet
  have hexpQ :
      ((-A 0 1 + A 1 0 : ℤ) : ℚ) / (12 * (-A 1 1 : ℚ)) -
          GaussSum.dedekindSum (A 1 0) (-A 1 1) =
        1 / 4 + (((A 0 0 + A 1 1 : ℤ) : ℚ) / (12 * (A 1 0 : ℚ)) -
          GaussSum.dedekindSum (A 1 1) (A 1 0)) := by
    have hden : 12 * (A 1 0 : ℚ) * -(A 1 1 : ℚ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hc0Q) (neg_ne_zero.mpr hd0Q)
    rw [← sub_eq_zero]
    apply mul_left_cancel₀ hden
    rw [mul_zero]
    have hL : 12 * (A 1 0 : ℚ) * -(A 1 1 : ℚ) *
        (((-A 0 1 + A 1 0 : ℤ) : ℚ) / (12 * (-A 1 1 : ℚ))) =
        (A 1 0 : ℚ) * (-(A 0 1 : ℚ) + (A 1 0 : ℚ)) := by push_cast; field_simp
    have hR : 12 * (A 1 0 : ℚ) * -(A 1 1 : ℚ) *
        (((A 0 0 + A 1 1 : ℤ) : ℚ) / (12 * (A 1 0 : ℚ))) =
        -(A 1 1 : ℚ) * ((A 0 0 : ℚ) + (A 1 1 : ℚ)) := by push_cast; field_simp
    linear_combination hL - hR - hrec + hdetQ
  have hexpC :
      ((-A 0 1 + A 1 0 : ℤ) : ℂ) / (12 * ((-A 1 1 : ℤ) : ℂ)) -
          (GaussSum.dedekindSum (A 1 0) (-A 1 1) : ℂ) =
        1 / 4 + (((A 0 0 + A 1 1 : ℤ) : ℂ) / (12 * (A 1 0 : ℂ)) -
          (GaussSum.dedekindSum (A 1 1) (A 1 0) : ℂ)) := by
    simpa using congrArg ((↑) : ℚ → ℂ) hexpQ
  rw [theta1Multiplier_eq_neg_I_cexp, theta1Multiplier_eq_neg_I_cexp, h00, h10, h11, hexpC,
    mul_add, Complex.exp_add, mul_left_comm (-Complex.I)]
  congr 2
  ring

/-! ### 6. Lemma 3: right-shift by `T ^ (2 * m)` and counterexamples -/

/-- **Lemma 3** (`arXiv:2207.12806`, repaired):
`theta3Multiplier (A * T ^ (2 * m)) = theta3Multiplier A * exp (π i m / 2)` for `0 < A 1 0`. -/
theorem theta3Multiplier_mul_T_two_mul {A : SL(2, ℤ)} (hc : 0 < A 1 0) (m : ℤ) :
    theta3Multiplier (A * ModularGroup.T ^ (2 * m)) =
      theta3Multiplier A * Complex.exp (Real.pi * Complex.I * m / 2) := by
  rw [theta3Multiplier_eq_cexp_mul_theta1Multiplier, theta3Multiplier_eq_cexp_mul_theta1Multiplier,
    theta1Multiplier_mul_T_zpow hc (2 * m)]
  push_cast
  ring_nf

/-- Counterexamples to the literal statement of Lemma 3 in `arXiv:2207.12806`, which writes
$A T^m$ and $\epsilon(A)$ instead of $A T^{2m}$ and the $\theta_3$ multiplier. -/
theorem lemma3_literal_counterexample :
    let A := ModularGroup.lowerShearTwo
    A ∈ CongruenceSubgroup.Gamma 2 ∧ 0 < A 1 0 ∧
      theta3Multiplier (A * ModularGroup.T ^ (1 : ℤ)) ≠
        etaEpsilon A * Complex.exp (Real.pi * Complex.I * (1 : ℂ) / 2) ∧
      theta3Multiplier (A * ModularGroup.T ^ (1 : ℤ)) ≠
        theta3Multiplier A * Complex.exp (Real.pi * Complex.I * (1 : ℂ) / 2) ∧
      theta3Multiplier (A * ModularGroup.T ^ (2 * (0 : ℤ))) ≠
        etaEpsilon A * Complex.exp (Real.pi * Complex.I * (0 : ℂ) / 2) := by
  dsimp only
  have hc : 0 < ModularGroup.lowerShearTwo 1 0 := by
    simp [ModularGroup.coe_lowerShearTwo]
  have heta : etaEpsilon ModularGroup.lowerShearTwo =
      Complex.exp (Real.pi * Complex.I / 12) := by
    rw [etaEpsilon_def]
    simp only [ModularGroup.coe_lowerShearTwo, Int.cast_ofNat,
      GaussSum.dedekindSum_one_two, Rat.cast_zero, sub_zero]
    congr 1
    push_cast
    ring
  have hT1 : theta3Multiplier (ModularGroup.lowerShearTwo * ModularGroup.T ^ (1 : ℤ)) =
      theta3Multiplier ModularGroup.lowerShearTwo *
        Complex.exp (Real.pi * Complex.I / 4) := by
    rw [theta3Multiplier_eq_cexp_mul_theta1Multiplier, theta1Multiplier_mul_T_zpow hc 1,
      ← mul_assoc, ← theta3Multiplier_eq_cexp_mul_theta1Multiplier]
    congr 2
    ring
  refine ⟨ModularGroup.lowerShearTwo_mem_Gamma_two, hc, ?_, ?_, ?_⟩
  · intro heq
    have h6 := congrArg (· ^ 6) heq
    rw [hT1, theta3Multiplier_lowerShearTwo, heta, mul_pow, mul_pow, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul] at h6
    have hI6 : (-Complex.I) ^ 6 = -1 := by
      calc (-Complex.I) ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
        _ = (-1) ^ 3 := by rw [Complex.I_sq]
        _ = -1 := by norm_num
    have hE46 : Complex.exp ((6 : ℕ) * (Real.pi * Complex.I / 4)) = -Complex.I := by
      rw [show (6 : ℕ) * (Real.pi * Complex.I / 4) =
          Real.pi * Complex.I + Real.pi / 2 * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
      ring
    have hE12 : Complex.exp ((6 : ℕ) * (Real.pi * Complex.I / 12)) = Complex.I := by
      rw [show (6 : ℕ) * (Real.pi * Complex.I / 12) = Real.pi / 2 * Complex.I by
          push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
    have hE26 : Complex.exp (Real.pi * Complex.I * (1 : ℂ) / 2) ^ 6 = -1 := by
      rw [← Complex.exp_nat_mul,
        show (6 : ℕ) * (Real.pi * Complex.I * (1 : ℂ) / 2) =
          Real.pi * Complex.I + (1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hI6, hE46, hE12, hE26] at h6
    exact Complex.I_ne_zero (by linear_combination h6 / 2)
  · intro heq
    rw [hT1, theta3Multiplier_lowerShearTwo] at heq
    have h4 := congrArg (· ^ 4) (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) heq)
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at h4
    rw [show (4 : ℕ) * (Real.pi * Complex.I / 4) = Real.pi * Complex.I by push_cast; ring,
      show (4 : ℕ) * (Real.pi * Complex.I * (1 : ℂ) / 2) =
        (1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I] at h4
    norm_num at h4
  · intro heq
    simp only [mul_zero, zpow_zero, mul_one, zero_div, Complex.exp_zero,
      theta3Multiplier_lowerShearTwo, heta] at heq
    have h12 := congrArg (· ^ 12) heq
    rw [← Complex.exp_nat_mul,
      show (12 : ℕ) * (Real.pi * Complex.I / 12) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I,
      show (-Complex.I) ^ 12 = (Complex.I ^ 2) ^ 6 by ring, Complex.I_sq] at h12
    norm_num at h12

/-! ### 7. Lemma 4: right multiplication by `±lowerShearTwo` and counterexample -/

/-- **Lemma 4** (`arXiv:2207.12806`, $c + 2d > 0$ branch, repaired to use `theta3Multiplier`):
`theta3Multiplier (A * lowerShearTwo) = theta3Multiplier A * exp (-π i / 2)`
when `0 < A 1 0` and `0 < A 1 0 + 2 * A 1 1`. -/
theorem theta3Multiplier_mul_lowerShearTwo_of_pos {A : SL(2, ℤ)} (hc : 0 < A 1 0)
    (hcd : 0 < A 1 0 + 2 * A 1 1) :
    theta3Multiplier (A * ModularGroup.lowerShearTwo) =
      theta3Multiplier A * Complex.exp (-(Real.pi * Complex.I / 2)) := by
  rw [theta3Multiplier_eq_cexp_mul_theta1Multiplier, theta3Multiplier_eq_cexp_mul_theta1Multiplier,
    mul_assoc (Complex.exp (-(Real.pi * Complex.I / 4)))]
  congr 1
  rcases lt_trichotomy (A 1 1) 0 with hd | hd0 | hd
  · set B : SL(2, ℤ) := -(A * ModularGroup.S)
    obtain ⟨_, _, hB10, hB11⟩ := neg_mul_S_entries A
    have hB10_pos : 0 < B 1 0 := by rw [hB10]; omega
    obtain ⟨_, _, hBT10, hBT11⟩ := mul_T_zpow_entries B (-2 : ℤ)
    have hBT10_pos : 0 < (B * ModularGroup.T ^ (-2 : ℤ)) 1 0 := by rw [hBT10]; exact hB10_pos
    have hBT11_pos : 0 < (B * ModularGroup.T ^ (-2 : ℤ)) 1 1 := by
      rw [hBT11, hB10, hB11]; linarith
    have hmul : B * ModularGroup.T ^ (-2 : ℤ) * ModularGroup.S =
        A * ModularGroup.lowerShearTwo := by
      rw [ModularGroup.lowerShearTwo_eq_S_mul_T_zpow_mul_S_inv, ModularGroup.S_inv]
      simp [B, mul_assoc]
    rw [← hmul, theta1Multiplier_mul_S_of_d_pos hBT10_pos hBT11_pos,
      theta1Multiplier_mul_T_zpow hB10_pos (-2 : ℤ), theta1Multiplier_mul_neg_S_of_d_neg hc hd]
    calc
      Complex.exp (-(3 * Real.pi * Complex.I / 4)) *
          (Complex.exp (3 * Real.pi * Complex.I / 4) * theta1Multiplier A *
            Complex.exp (Real.pi * Complex.I * ((-2 : ℤ) : ℂ) / 4)) =
          theta1Multiplier A *
            (Complex.exp (-(3 * Real.pi * Complex.I / 4)) *
              Complex.exp (3 * Real.pi * Complex.I / 4) *
              Complex.exp (Real.pi * Complex.I * ((-2 : ℤ) : ℂ) / 4)) := by ring
      _ = theta1Multiplier A * Complex.exp (-(Real.pi * Complex.I / 2)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 2
          push_cast
          ring
  · have hdet : -(A 0 1 * A 1 0) = 1 := by
      have h := sl_det_eq_one A; rw [hd0, mul_zero, zero_sub] at h; exact h
    have hc1 : A 1 0 = 1 := by
      have hu : IsUnit (A 1 0) := isUnit_of_dvd_one ⟨-A 0 1, by linear_combination -hdet⟩
      rcases Int.isUnit_iff.mp hu with h | h <;> omega
    have hb1 : A 0 1 = -1 := by rw [hc1] at hdet; omega
    have hE00 : (A * ModularGroup.lowerShearTwo) 0 0 = A 0 0 - 2 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_lowerShearTwo, Matrix.mul_apply,
        Fin.sum_univ_two, hb1]
      ring
    have hE10 : (A * ModularGroup.lowerShearTwo) 1 0 = 1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_lowerShearTwo, Matrix.mul_apply,
        Fin.sum_univ_two, hc1, hd0]
    have hE11 : (A * ModularGroup.lowerShearTwo) 1 1 = 0 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_lowerShearTwo, Matrix.mul_apply,
        Fin.sum_univ_two, hd0]
    rw [theta1Multiplier_eq_neg_I_cexp, theta1Multiplier_eq_neg_I_cexp, hE00, hE10, hE11,
      hc1, hd0, GaussSum.dedekindSum_zero_left, mul_assoc (-Complex.I), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · set B : SL(2, ℤ) := A * ModularGroup.S
    obtain ⟨_, _, hB10, hB11⟩ := mul_S_entries A
    have hB10_pos : 0 < B 1 0 := by rw [hB10]; exact hd
    obtain ⟨_, _, hBT10, hBT11⟩ := mul_T_zpow_entries B (-2 : ℤ)
    have hBT10_pos : 0 < (B * ModularGroup.T ^ (-2 : ℤ)) 1 0 := by rw [hBT10]; exact hB10_pos
    have hBT11_neg : (B * ModularGroup.T ^ (-2 : ℤ)) 1 1 < 0 := by
      rw [hBT11, hB10, hB11]; linarith
    have hmul : -(B * ModularGroup.T ^ (-2 : ℤ) * ModularGroup.S) =
        A * ModularGroup.lowerShearTwo := by
      rw [ModularGroup.lowerShearTwo_eq_S_mul_T_zpow_mul_S_inv, ModularGroup.S_inv]
      simp [B, mul_assoc]
    rw [← hmul, theta1Multiplier_mul_neg_S_of_d_neg hBT10_pos hBT11_neg,
      theta1Multiplier_mul_T_zpow hB10_pos (-2 : ℤ), theta1Multiplier_mul_S_of_d_pos hc hd]
    calc
      Complex.exp (3 * Real.pi * Complex.I / 4) *
          (Complex.exp (-(3 * Real.pi * Complex.I / 4)) * theta1Multiplier A *
            Complex.exp (Real.pi * Complex.I * ((-2 : ℤ) : ℂ) / 4)) =
          theta1Multiplier A *
            (Complex.exp (3 * Real.pi * Complex.I / 4) *
              Complex.exp (-(3 * Real.pi * Complex.I / 4)) *
              Complex.exp (Real.pi * Complex.I * ((-2 : ℤ) : ℂ) / 4)) := by ring
      _ = theta1Multiplier A * Complex.exp (-(Real.pi * Complex.I / 2)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 2
          push_cast
          ring

/-- **Lemma 4** (`arXiv:2207.12806`, $c + 2d < 0$ branch, repaired sign $-1$):
`theta3Multiplier (-(A * lowerShearTwo)) = -theta3Multiplier A`
when `0 < A 1 0` and `A 1 0 + 2 * A 1 1 < 0`. -/
theorem theta3Multiplier_mul_neg_lowerShearTwo_of_neg {A : SL(2, ℤ)} (hc : 0 < A 1 0)
    (hcd : A 1 0 + 2 * A 1 1 < 0) :
    theta3Multiplier (-(A * ModularGroup.lowerShearTwo)) = -theta3Multiplier A := by
  have hd : A 1 1 < 0 := by omega
  set B : SL(2, ℤ) := -(A * ModularGroup.S)
  obtain ⟨_, _, hB10, hB11⟩ := neg_mul_S_entries A
  have hB10_pos : 0 < B 1 0 := by rw [hB10]; omega
  obtain ⟨_, _, hBT10, hBT11⟩ := mul_T_zpow_entries B (-2 : ℤ)
  have hBT10_pos : 0 < (B * ModularGroup.T ^ (-2 : ℤ)) 1 0 := by rw [hBT10]; exact hB10_pos
  have hBT11_neg : (B * ModularGroup.T ^ (-2 : ℤ)) 1 1 < 0 := by
    rw [hBT11, hB10, hB11]; linarith
  have hmul : -(B * ModularGroup.T ^ (-2 : ℤ) * ModularGroup.S) =
      -(A * ModularGroup.lowerShearTwo) := by
    congr 1
    rw [ModularGroup.lowerShearTwo_eq_S_mul_T_zpow_mul_S_inv, ModularGroup.S_inv]
    simp [B, mul_assoc]
  rw [theta3Multiplier_eq_cexp_mul_theta1Multiplier, theta3Multiplier_eq_cexp_mul_theta1Multiplier,
    ← mul_neg (Complex.exp (-(Real.pi * Complex.I / 4)))]
  congr 1
  rw [← hmul, theta1Multiplier_mul_neg_S_of_d_neg hBT10_pos hBT11_neg,
    theta1Multiplier_mul_T_zpow hB10_pos (-2 : ℤ), theta1Multiplier_mul_neg_S_of_d_neg hc hd]
  calc
    Complex.exp (3 * Real.pi * Complex.I / 4) *
        (Complex.exp (3 * Real.pi * Complex.I / 4) * theta1Multiplier A *
          Complex.exp (Real.pi * Complex.I * ((-2 : ℤ) : ℂ) / 4)) =
        (Complex.exp (3 * Real.pi * Complex.I / 4) *
          Complex.exp (Real.pi * Complex.I * ((-2 : ℤ) : ℂ) / 4) *
          Complex.exp (3 * Real.pi * Complex.I / 4)) * theta1Multiplier A := by ring
    _ = -theta1Multiplier A := by
        rw [← Complex.exp_add, ← Complex.exp_add,
          show 3 * Real.pi * Complex.I / 4 + Real.pi * Complex.I * ((-2 : ℤ) : ℂ) / 4 +
              3 * Real.pi * Complex.I / 4 = Real.pi * Complex.I by push_cast; ring,
          Complex.exp_pi_mul_I, neg_one_mul]

/-- Explicit matrix in $\Gamma(2)$ witnessing the sign error in the $c + 2d < 0$ branch of
Lemma 4 in `arXiv:2207.12806`. -/
def lemma4CounterexampleMatrix : SL(2, ℤ) :=
  ⟨!![1, -2; 2, -3], by decide⟩

/-- Definitional unfolding of `lemma4CounterexampleMatrix`. -/
theorem lemma4CounterexampleMatrix_def :
    lemma4CounterexampleMatrix = ⟨!![1, -2; 2, -3], by decide⟩ := by
  rw [lemma4CounterexampleMatrix]

/-- Counterexample to the literal $c + 2d < 0$ branch of Lemma 4 in `arXiv:2207.12806`. -/
theorem lemma4_counterexample :
    lemma4CounterexampleMatrix ∈ CongruenceSubgroup.Gamma 2 ∧
      0 < lemma4CounterexampleMatrix 1 0 ∧
      lemma4CounterexampleMatrix 1 0 + 2 * lemma4CounterexampleMatrix 1 1 < 0 ∧
      theta3Multiplier lemma4CounterexampleMatrix = -1 ∧
      theta3Multiplier (-(lemma4CounterexampleMatrix * ModularGroup.lowerShearTwo)) = 1 ∧
      theta3Multiplier (-(lemma4CounterexampleMatrix * ModularGroup.lowerShearTwo)) ≠
        theta3Multiplier lemma4CounterexampleMatrix ∧
      theta3Multiplier (-(lemma4CounterexampleMatrix * ModularGroup.lowerShearTwo)) ≠
        etaEpsilon lemma4CounterexampleMatrix := by
  have hmem : lemma4CounterexampleMatrix ∈ CongruenceSubgroup.Gamma 2 := by
    rw [CongruenceSubgroup.Gamma_mem, lemma4CounterexampleMatrix_def]
    decide
  have h00 : lemma4CounterexampleMatrix 0 0 = 1 := by
    rw [lemma4CounterexampleMatrix_def]; rfl
  have h10 : lemma4CounterexampleMatrix 1 0 = 2 := by
    rw [lemma4CounterexampleMatrix_def]; rfl
  have h11 : lemma4CounterexampleMatrix 1 1 = -3 := by
    rw [lemma4CounterexampleMatrix_def]; rfl
  have hc : 0 < lemma4CounterexampleMatrix 1 0 := by rw [h10]; norm_num
  have hcd : lemma4CounterexampleMatrix 1 0 + 2 * lemma4CounterexampleMatrix 1 1 < 0 := by
    rw [h10, h11]; norm_num
  have hs : GaussSum.dedekindSum (-3) 2 = 0 := by
    rw [show (-3 : ℤ) = -1 + (-1) * 2 by norm_num, GaussSum.dedekindSum_add_mul,
      GaussSum.dedekindSum_neg_left, GaussSum.dedekindSum_one_two, neg_zero]
  have hth3 : theta3Multiplier lemma4CounterexampleMatrix = -1 := by
    rw [theta3Multiplier_def, h00, h10, h11, hs]
    push_cast
    rw [sub_zero, ← Complex.exp_add, ← exp_neg_pi_mul_I]
    congr 1
    ring
  have hneg :
      theta3Multiplier (-(lemma4CounterexampleMatrix * ModularGroup.lowerShearTwo)) = 1 := by
    rw [theta3Multiplier_mul_neg_lowerShearTwo_of_neg hc hcd, hth3, neg_neg]
  refine ⟨hmem, hc, hcd, hth3, hneg, ?_, ?_⟩
  · rw [hneg, hth3]; norm_num
  · rw [hneg, etaEpsilon_def, h00, h10, h11, hs]
    push_cast
    rw [sub_zero]
    intro heq
    have h12 := congrArg (· ^ 12) heq
    rw [one_pow, ← Complex.exp_nat_mul] at h12
    have hexp :
        Complex.exp ((12 : ℂ) * (Real.pi * Complex.I * ((-2 : ℂ) / (12 * 2)))) = -1 := by
      rw [← exp_neg_pi_mul_I]
      congr 1
      ring
    push_cast at h12
    rw [hexp] at h12
    norm_num at h12

end Papers.arxiv_2207_12806
