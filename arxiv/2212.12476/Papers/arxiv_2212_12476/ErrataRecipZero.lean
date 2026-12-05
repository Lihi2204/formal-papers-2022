module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Landysh N. Bakirova, Marina A. Shurygina,
   Vadim V. Shurygin,, "Symmetries of the Black-Scholes-Merton equation for European options",
   arXiv:2212.12476, https://arxiv.org/abs/2212.12476. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12476.Defs
public import Papers.arxiv_2212_12476.RecipZeroSubalgebra2
public import Papers.arxiv_2212_12476.RecipZeroSubalgebras34
public import PaperLib.Analysis.SpecialFunctions.Whittaker
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2212_12476.ReductionCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Disproofs: Subsection 2.3 (`g = 0`)

Explicit standard-Lean-axioms counterexamples (`0` sorrys, `0` extra axioms) refuting the
printed discrepancies in Subsection 2.3 (`f = k / (y - m)`, `g = 0`) of L.N. Bakirova,
M.A. Shurygina, and V.V. Shurygin, jr., *Symmetries of the Black-Scholes-Merton equation for
European options* (`arXiv:2212.12476v1`), under all standing parameter and domain hypotheses
(`|ρ| < 1`, `k ≠ 0`, `β ≠ 0`, `g = 0`, `0 < x`, `m < y`, `0 < t`, nonneg discriminants).

## Main declarations

- Erratum 13 (`main.tex:609` and duplicate `C₁` at `main.tex:604`):
  `recipZeroPaperKummerSol`, `recipZeroPaperLiteralKummerSol`,
  `erratum13_recipZero_kummer_gamma`, `erratum13b_recipZero_duplicate_C1`.
- Erratum 14 (`main.tex:623`): `recipZeroPaperAnsatz3`, `erratum14_recipZero_ansatz3_phi`.
- Erratum 15 (`main.tex:633`): `recipZeroPaperOde3`, `erratum15_recipZero_ode3_sign`.
- Erratum 16 (`main.tex:639`): `recipZeroPaperPowerExpSol`, `erratum16_recipZero_sol3_exp_denom`.
- Erratum 17 (`main.tex:664`): `recipZeroPaperOde4`, `erratum17_recipZero_ode4_sign`.
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2212_12476

open Manifold

/-! ### Private Kummer positivity and ODE calculus helpers for Erratum 13 -/

private lemma half_add_nat_ne_zero (b : ℝ) (hb : 0 < b) (n : ℕ) : (b : ℂ) + n ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma ascPochhammer_real_pos (x : ℝ) (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma ascPochhammer_eval_ofReal (a : ℝ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (a : ℂ) = (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, ih]
    push_cast; rfl

private lemma kummerM_real_ge_one (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) :
    1 ≤ (Complex.kummerM (a : ℂ) (b : ℂ) (x : ℂ)).re := by
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := half_add_nat_ne_zero b hb
  have hsum := Complex.hasSum_kummerM (a : ℂ) hbC (x : ℂ)
  have hre_sum := hsum.map Complex.reCLM Complex.reCLM.continuous
  let term : ℕ → ℝ := fun n ↦
    ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval b) * x ^ n / (Nat.factorial n : ℝ)
  have hterm_eq : (Complex.reCLM ∘ fun n : ℕ ↦
      ((ascPochhammer ℂ n).eval (a : ℂ) /
        ((ascPochhammer ℂ n).eval (b : ℂ) * (Nat.factorial n : ℂ))) *
        (x : ℂ) ^ n) = term := by
    ext n
    simp only [Function.comp_apply, Complex.reCLM_apply, ascPochhammer_eval_ofReal]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
    dsimp [term]
    ring
  rw [hterm_eq] at hre_sum
  have hle := sum_le_hasSum ({0} : Finset ℕ) (fun n _ ↦ by
    dsimp [term]
    exact div_nonneg (mul_nonneg (div_nonneg (ascPochhammer_real_pos a ha n).le
      (ascPochhammer_real_pos b hb n).le) (pow_nonneg hx n))
      (Nat.cast_nonneg _)) hre_sum
  simpa [term] using hle

private lemma hasDerivAt_re_kummer {f : ℂ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' (x : ℂ)) :
    HasDerivAt (fun t : ℝ ↦ (f (t : ℂ)).re) f'.re x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ f (t : ℂ)) f' x := by
    simpa [Function.comp_def] using hf.scomp x Complex.ofRealCLM.hasDerivAt
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1

private lemma tricomiU_half_three_halves_eq (t : ℝ) (ht : 0 < t) :
    (Complex.tricomiU ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ) (t : ℂ)).re = Real.sqrt t⁻¹ := by
  have hre : 0 < (t : ℂ).re := by simpa using ht
  have hU := Complex.tricomiU_add_one_middle ((1 / 2 : ℝ) : ℂ) hre
  have hmid : ((1 / 2 : ℝ) : ℂ) + 1 = ((3 / 2 : ℝ) : ℂ) := by norm_num
  have hneg : (-((1 / 2 : ℝ) : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hmid, hneg] at hU
  rw [hU, ← Complex.ofReal_cpow ht.le, Complex.ofReal_re, Real.rpow_neg ht.le,
    ← Real.sqrt_eq_rpow, Real.sqrt_inv]

/-! ### Erratum 13 (`main.tex:609`, `604`): 2.3.2 Kummer `γ` and duplicate `C₁` -/

/-- Literal Kummer solution in Subsection 2.3.2 (`main.tex:603-609`), with `4 k (k - 4 ρ β) b`
in `γ` (taking independent constants `C₁, C₂`). -/
@[expose] noncomputable def recipZeroPaperKummerSol (r ρ m beta k b C₁ C₂ h : ℝ) : ℝ :=
  let γ : ℝ := (beta + Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 +
    4 * k * (k - 4 * ρ * beta) * b + beta ^ 2)) / (4 * beta)
  let ξ : ℝ := 1 / (2 * beta ^ 2 * h)
  Real.exp (-m ^ 2 * h * r * (b - 1)) * h ^ (-γ) *
    (C₁ * (Complex.kummerM (γ : ℂ) ((2 * γ + 1 / 2 : ℝ) : ℂ) (ξ : ℂ)).re +
      C₂ * (Complex.tricomiU (γ : ℂ) ((2 * γ + 1 / 2 : ℝ) : ℂ) (ξ : ℂ)).re)

lemma recipZeroPaperKummerSol_def (r ρ m beta k b C₁ C₂ h : ℝ) :
    recipZeroPaperKummerSol r ρ m beta k b C₁ C₂ h =
      Real.exp (-m ^ 2 * h * r * (b - 1)) *
        h ^ (-((beta + Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 +
          4 * k * (k - 4 * ρ * beta) * b + beta ^ 2)) / (4 * beta))) *
        (C₁ * (Complex.kummerM
            (((beta + Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 +
              4 * k * (k - 4 * ρ * beta) * b + beta ^ 2)) / (4 * beta) : ℝ) : ℂ)
            ((2 * ((beta + Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 +
              4 * k * (k - 4 * ρ * beta) * b + beta ^ 2)) / (4 * beta)) + 1 / 2 : ℝ) : ℂ)
            ((1 / (2 * beta ^ 2 * h) : ℝ) : ℂ)).re +
          C₂ * (Complex.tricomiU
            (((beta + Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 +
              4 * k * (k - 4 * ρ * beta) * b + beta ^ 2)) / (4 * beta) : ℝ) : ℂ)
            ((2 * ((beta + Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 +
              4 * k * (k - 4 * ρ * beta) * b + beta ^ 2)) / (4 * beta)) + 1 / 2 : ℝ) : ℂ)
            ((1 / (2 * beta ^ 2 * h) : ℝ) : ℂ)).re) := rfl

/-- Literal printed expression of `main.tex:603-604` with duplicate `C₁` on `U`. -/
@[expose] noncomputable def recipZeroPaperLiteralKummerSol (r ρ m beta k b C₁ h : ℝ) : ℝ :=
  recipZeroPaperKummerSol r ρ m beta k b C₁ C₁ h

lemma recipZeroPaperLiteralKummerSol_def (r ρ m beta k b C₁ h : ℝ) :
    recipZeroPaperLiteralKummerSol r ρ m beta k b C₁ h =
      recipZeroPaperKummerSol r ρ m beta k b C₁ C₁ h := rfl

/-- **Erratum 13** (`main.tex:609`): `recipZeroPaperKummerSol` with `4 k (k - 4 ρ β) b` fails
`recipZeroOde2` and `bsmReciprocalPde` both for `(C₁, C₂) = (0, 1)` (`w = √2`, giving `-4 √2`)
and for the literal `C₁ = 1` expression `recipZeroPaperLiteralKummerSol` (`< 0`). -/
theorem erratum13_recipZero_kummer_gamma :
    let r : ℝ := 1; let ρ : ℝ := 1 / 2; let m : ℝ := 0; let mu : ℝ := 0
    let alpha : ℝ := 1 / 8; let beta : ℝ := 1; let k : ℝ := 4; let b : ℝ := 2 / 3
    let g := bsmReciprocalSlope r ρ mu alpha beta k
    let wpU := recipZeroPaperKummerSol r ρ m beta k b 0 1
    let wpLit := recipZeroPaperLiteralKummerSol r ρ m beta k b 1
    let z : Fin 3 → ℝ := ![1, 1, 1]
    |ρ| < 1 ∧ k ≠ 0 ∧ 0 < beta ∧ g = 0 ∧
      0 ≤ 4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 + 4 * k * (k - ρ * beta) * b + beta ^ 2 ∧
      (z, (0 : ℝ)) ∈ bsmPositiveTimeDomain m ∧
      (∀ h : ℝ, 0 < h → wpU h = Real.sqrt 2) ∧
      recipZeroOde2 r ρ m beta k b wpU 1 = -4 * Real.sqrt 2 ∧
      bsmReciprocalPde r ρ m beta k 0 (jet3Ext (recipZeroAnsatz2 r ρ m beta k b wpU) z) ≠ 0 ∧
      recipZeroOde2 r ρ m beta k b wpLit 1 < 0 := by
  intro r ρ m mu alpha beta k b g wpU wpLit z
  have hg : g = 0 := by
    dsimp [g]; rw [bsmReciprocalSlope_def]; norm_num [r, ρ, mu, alpha, beta, k]
  have hgam_p : (beta + Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 +
      4 * k * (k - 4 * ρ * beta) * b + beta ^ 2)) / (4 * beta) = 1 / 2 := by
    norm_num [beta, ρ, k, b]
  have hU_eq : ∀ h : ℝ, 0 < h → wpU h = Real.sqrt 2 := fun h hh ↦ by
    rw [show wpU h = recipZeroPaperKummerSol r ρ m beta k b 0 1 h from rfl,
      recipZeroPaperKummerSol_def, hgam_p]
    have hm0 : -m ^ 2 * h * r * (b - 1) = 0 := by norm_num [m]
    have h21 : (2 * (1 / 2 : ℝ) + 1 / 2 : ℝ) = 3 / 2 := by norm_num
    have harg : (1 / (2 * beta ^ 2 * h) : ℝ) = (2 * h)⁻¹ := by norm_num [beta]
    rw [hm0, Real.exp_zero, one_mul, zero_mul, zero_add, one_mul, h21, harg,
      tricomiU_half_three_halves_eq (2 * h)⁻¹ (by positivity), inv_inv]
    have hsq : Real.sqrt (2 * h) = Real.sqrt 2 * Real.sqrt h := Real.sqrt_mul (by norm_num) h
    have hpow : h ^ (-(1 / 2 : ℝ)) = (Real.sqrt h)⁻¹ := by
      rw [Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow]
    have hsr : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
    rw [hsq, hpow]; field_simp [hsr]
  have hevU : wpU =ᶠ[𝓝 1] fun _ ↦ Real.sqrt 2 :=
    (eventually_gt_nhds one_pos).mono fun s hs ↦ hU_eq s hs
  have hdU1 : deriv wpU 1 = 0 := by rw [hevU.deriv_eq, deriv_const]
  have hdU2_ev : deriv wpU =ᶠ[𝓝 1] fun _ ↦ (0 : ℝ) := by
    refine ((eventually_gt_nhds one_pos).and (eventually_eventually_nhds.mpr hevU)).mono
      fun s hs ↦ ?_
    have hevs : wpU =ᶠ[𝓝 s] fun _ ↦ Real.sqrt 2 :=
      (eventually_gt_nhds hs.1).mono fun t ht ↦ hU_eq t ht
    rw [hevs.deriv_eq, deriv_const]
  have hdU2 : deriv (deriv wpU) 1 = 0 := by rw [hdU2_ev.deriv_eq, deriv_const]
  have hodeU : recipZeroOde2 r ρ m beta k b wpU 1 = -4 * Real.sqrt 2 := by
    rw [recipZeroOde2_def, hdU2, hdU1, hU_eq 1 one_pos]; norm_num [m, beta, k, b, ρ]
  have hpdeU : bsmReciprocalPde r ρ m beta k 0
      (jet3Ext (recipZeroAnsatz2 r ρ m beta k b wpU) z) ≠ 0 := by
    have hOpen : IsOpen {q : Fin 3 → ℝ | 0 < q 1 ∧ 0 < q 2} :=
      (isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt continuous_const (continuous_apply 2))
    have hevA : recipZeroAnsatz2 r ρ m beta k b wpU =ᶠ[𝓝 z]
        recipZeroAnsatz2 r ρ m beta k b (fun _ ↦ Real.sqrt 2) := by
      refine Filter.Eventually.mono (hOpen.mem_nhds (by simp [z])) fun q hq ↦ ?_
      simp only [recipZeroAnsatz2_def, m]
      rw [sub_zero, hU_eq (q 2 / q 1 ^ 2) (div_pos hq.2 (sq_pos_of_pos hq.1))]
    rw [jet3Ext_congr_nhds hevA, bsmReciprocalPde_recipZeroAnsatz2 r ρ m beta k b (by norm_num)
      (fun _ _ ↦ differentiableAt_const _) (by simp [z]) (by simp [z, m]) (by simp [z])
      (by rw [show deriv (fun _ : ℝ ↦ Real.sqrt 2) = fun _ ↦ 0 from funext fun x ↦
            deriv_const x _]; exact differentiableAt_const 0)]
    have hodeC : recipZeroOde2 r ρ m beta k b (fun _ ↦ Real.sqrt 2) (z 2 / (z 1 - m) ^ 2) =
        -4 * Real.sqrt 2 := by
      rw [recipZeroOde2_def]; simp only [deriv_const]; norm_num [z, m, beta, k, b, ρ]
    rw [hodeC]
    refine mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero
      (Real.rpow_pos_of_pos (by simp [z]) _).ne'
      (Real.rpow_pos_of_pos (by simp [z, m]) _).ne') (Real.exp_ne_zero _))
      (by simp [z, m]))
      (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr two_pos).ne')
  set K : ℝ → ℝ := fun x ↦
    (Complex.kummerM ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ) (x : ℂ)).re +
      (Complex.tricomiU ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ) (x : ℂ)).re
  have hb32 : ∀ n : ℕ, ((3 / 2 : ℝ) : ℂ) + n ≠ 0 := half_add_nat_ne_zero (3 / 2) (by norm_num)
  have hb52 : ∀ n : ℕ, ((5 / 2 : ℝ) : ℂ) + n ≠ 0 := half_add_nat_ne_zero (5 / 2) (by norm_num)
  have hM_d1 : ∀ t : ℝ, 0 < t → HasDerivAt
      (fun s : ℝ ↦ (Complex.kummerM ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ) (s : ℂ)).re)
      (((1 / 3 : ℝ) : ℂ) * Complex.kummerM ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ) (t : ℂ)).re t :=
    fun t _ ↦ by
      have h := hasDerivAt_re_kummer (Complex.hasDerivAt_kummerM ((1 / 2 : ℝ) : ℂ) hb32 (t : ℂ))
      convert h using 2; norm_num
  have hU_d1 : ∀ t : ℝ, 0 < t → HasDerivAt
      (fun s : ℝ ↦ (Complex.tricomiU ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ) (s : ℂ)).re)
      ((-((1 / 2 : ℝ) : ℂ)) * Complex.tricomiU ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ) (t : ℂ)).re
      t := fun t ht ↦ by
    have h := hasDerivAt_re_kummer (Complex.hasDerivAt_tricomiU ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ)
      (by simpa using ht))
    convert h using 2; norm_num
  have hK_d1 : ∀ t : ℝ, 0 < t → HasDerivAt K
      (((1 / 3 : ℝ) : ℂ) * Complex.kummerM ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ) (t : ℂ) +
        (-((1 / 2 : ℝ) : ℂ)) * Complex.tricomiU ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ) (t : ℂ)).re
      t := fun t ht ↦ by
    convert (hM_d1 t ht).add (hU_d1 t ht) using 1
  have hM2_d : HasDerivAt
      (fun s : ℝ ↦ (((1 / 3 : ℝ) : ℂ) *
        Complex.kummerM ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ) (s : ℂ)).re)
      (((1 / 3 : ℝ) : ℂ) * deriv (Complex.kummerM ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ))
        ((1 / 2 : ℝ) : ℂ)).re (1 / 2) :=
    hasDerivAt_re_kummer
      ((Complex.analyticOnNhd_kummerM ((3 / 2 : ℝ) : ℂ) hb52 ((1 / 2 : ℝ) : ℂ)
        (Set.mem_univ _)).differentiableAt.hasDerivAt.const_mul _)
  have hU2_d : HasDerivAt
      (fun s : ℝ ↦ ((-((1 / 2 : ℝ) : ℂ)) *
        Complex.tricomiU ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ) (s : ℂ)).re)
      ((-((1 / 2 : ℝ) : ℂ)) * deriv (Complex.tricomiU ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ))
        ((1 / 2 : ℝ) : ℂ)).re (1 / 2) :=
    hasDerivAt_re_kummer
      ((Complex.hasDerivAt_tricomiU ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ)
        (by norm_num)).differentiableAt.hasDerivAt.const_mul _)
  have hK_d2 : HasDerivAt (deriv K)
      ((((1 / 3 : ℝ) : ℂ) * deriv (Complex.kummerM ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ))
          ((1 / 2 : ℝ) : ℂ)).re +
        ((-((1 / 2 : ℝ) : ℂ)) * deriv (Complex.tricomiU ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ))
          ((1 / 2 : ℝ) : ℂ)).re) (1 / 2) := by
    have hev : deriv K =ᶠ[𝓝 (1 / 2 : ℝ)] fun s : ℝ ↦
        (((1 / 3 : ℝ) : ℂ) *
          Complex.kummerM ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ) (s : ℂ)).re +
        ((-((1 / 2 : ℝ) : ℂ)) *
          Complex.tricomiU ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ) (s : ℂ)).re :=
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).mono fun s hs ↦ by
        rw [(hK_d1 s hs).deriv, Complex.add_re]
    exact (hM2_d.add hU2_d).congr_of_eventuallyEq hev
  have hK_ode : (1 / 2 : ℝ) * deriv (deriv K) (1 / 2) +
      deriv K (1 / 2) - (1 / 2 : ℝ) * K (1 / 2) = 0 := by
    have hMode := Complex.kummerM_ode ((1 / 2 : ℝ) : ℂ) hb32 ((1 / 2 : ℝ) : ℂ)
    have hUode := Complex.tricomiU_ode ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ) (z := ((1 / 2 : ℝ) : ℂ))
      (by norm_num)
    have hMd1 : deriv (Complex.kummerM ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) =
        ((1 / 3 : ℝ) : ℂ) * Complex.kummerM ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ)
          ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.deriv_kummerM ((1 / 2 : ℝ) : ℂ) hb32]; norm_num
    have hMd2 : deriv (deriv (Complex.kummerM ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ)))
        ((1 / 2 : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) *
        deriv (Complex.kummerM ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) := by
      rw [funext (Complex.deriv_kummerM ((1 / 2 : ℝ) : ℂ) hb32)]
      have heq : (fun z : ℂ ↦ ((1 / 2 : ℝ) : ℂ) / ((3 / 2 : ℝ) : ℂ) *
          Complex.kummerM (((1 / 2 : ℝ) : ℂ) + 1) (((3 / 2 : ℝ) : ℂ) + 1) z) =
          fun z ↦ ((1 / 3 : ℝ) : ℂ) *
            Complex.kummerM ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ) z := by
        ext z; norm_num
      rw [heq, deriv_const_mul]
      exact (Complex.analyticOnNhd_kummerM ((3 / 2 : ℝ) : ℂ) hb52 ((1 / 2 : ℝ) : ℂ)
        (Set.mem_univ _)).differentiableAt
    have hUd1 : deriv (Complex.tricomiU ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) =
        (-((1 / 2 : ℝ) : ℂ)) * Complex.tricomiU ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ)
          ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.deriv_tricomiU ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ) (by norm_num)]; norm_num
    have hUd2 : deriv (deriv (Complex.tricomiU ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ)))
        ((1 / 2 : ℝ) : ℂ) = (-((1 / 2 : ℝ) : ℂ)) *
        deriv (Complex.tricomiU ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) := by
      have hUopen : IsOpen {w : ℂ | (0 : ℝ) < w.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hev :
          deriv (Complex.tricomiU ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ)) =ᶠ[𝓝 ((1 / 2 : ℝ) : ℂ)]
          fun w : ℂ ↦ (-((1 / 2 : ℝ) : ℂ)) *
            Complex.tricomiU ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ) w := by
        filter_upwards [hUopen.mem_nhds (by norm_num)] with w hw
        rw [Complex.deriv_tricomiU ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ) hw]; norm_num
      rw [hev.deriv_eq, deriv_const_mul]
      exact (Complex.hasDerivAt_tricomiU ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ)
        (by norm_num)).differentiableAt
    rw [hMd1, hMd2] at hMode
    rw [hUd1, hUd2] at hUode
    have hMr := congrArg Complex.re hMode
    have hUr := congrArg Complex.re hUode
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, neg_zero, zero_mul, sub_zero, add_zero] at hMr hUr
    rw [hK_d2.deriv, (hK_d1 (1 / 2) (by norm_num)).deriv]
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    dsimp [K]
    linarith
  have hwpLit_eq : ∀ h : ℝ, 0 < h → wpLit h = h ^ (-(1 / 2 : ℝ)) * K (1 / (2 * h)) := fun h _ ↦ by
    rw [show wpLit h = recipZeroPaperLiteralKummerSol r ρ m beta k b 1 h from rfl,
      recipZeroPaperLiteralKummerSol_def, recipZeroPaperKummerSol_def, hgam_p]
    have hm0 : -m ^ 2 * h * r * (b - 1) = 0 := by norm_num [m]
    have h21 : (2 * (1 / 2 : ℝ) + 1 / 2 : ℝ) = 3 / 2 := by norm_num
    have harg : (1 / (2 * beta ^ 2 * h) : ℝ) = 1 / (2 * h) := by norm_num [beta]
    rw [hm0, Real.exp_zero, one_mul, h21, harg, one_mul, one_mul]
  have hwpLit_d1 : ∀ h : ℝ, 0 < h → HasDerivAt wpLit
      (-(1 / 2 : ℝ) * h ^ (-(3 / 2 : ℝ)) * K (1 / (2 * h)) -
        (1 / 2 : ℝ) * h ^ (-(5 / 2 : ℝ)) * deriv K (1 / (2 * h))) h := fun h hh ↦ by
    have hpow := (hasDerivAt_id' h).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hh.ne')
    have hxi : HasDerivAt (fun s : ℝ ↦ 1 / (2 * s)) (-(1 / (2 * h ^ 2))) h := by
      refine ((hasDerivAt_const h (1 : ℝ)).div ((hasDerivAt_id' h).const_mul 2)
        (by positivity)).congr_deriv ?_
      field_simp [hh.ne']; ring
    have hK1 := hK_d1 (1 / (2 * h)) (by positivity)
    have hK_diff : HasDerivAt (fun s ↦ K (1 / (2 * s)))
        (deriv K (1 / (2 * h)) * -(1 / (2 * h ^ 2))) h := by
      rw [hK1.deriv]
      exact hK1.comp h hxi
    have hev : wpLit =ᶠ[𝓝 h] fun s ↦ s ^ (-(1 / 2 : ℝ)) * K (1 / (2 * s)) :=
      (eventually_gt_nhds hh).mono fun s hs ↦ hwpLit_eq s hs
    refine ((hpow.mul hK_diff).congr_of_eventuallyEq hev).congr_deriv ?_
    have h32 : h ^ (-(1 / 2 : ℝ) - 1) = h ^ (-(3 / 2 : ℝ)) := by congr 1; norm_num
    have h52 : h ^ (-(5 / 2 : ℝ)) = h ^ (-(1 / 2 : ℝ)) / h ^ 2 := by
      have heq : -(5 / 2 : ℝ) = -(1 / 2 : ℝ) + (-2 : ℝ) := by norm_num
      rw [heq, Real.rpow_add hh, Real.rpow_neg hh.le 2,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
      ring
    rw [h32, h52]; field_simp [hh.ne']; ring
  have hwpLit_d2 : HasDerivAt (deriv wpLit)
      (((3 / 4 : ℝ) * K (1 / 2) + (3 / 2 : ℝ) * deriv K (1 / 2) +
        (1 / 4 : ℝ) * deriv (deriv K) (1 / 2))) 1 := by
    have hev : deriv wpLit =ᶠ[𝓝 (1 : ℝ)] fun h : ℝ ↦
        -(1 / 2 : ℝ) * h ^ (-(3 / 2 : ℝ)) * K (1 / (2 * h)) -
          (1 / 2 : ℝ) * h ^ (-(5 / 2 : ℝ)) * deriv K (1 / (2 * h)) :=
      (eventually_gt_nhds one_pos).mono fun s hs ↦ (hwpLit_d1 s hs).deriv
    have hp32 := ((hasDerivAt_id' (1 : ℝ)).rpow_const (p := -(3 / 2 : ℝ))
      (Or.inl one_ne_zero)).const_mul (-(1 / 2 : ℝ))
    have hp52 := ((hasDerivAt_id' (1 : ℝ)).rpow_const (p := -(5 / 2 : ℝ))
      (Or.inl one_ne_zero)).const_mul (1 / 2 : ℝ)
    have hxi : HasDerivAt (fun s : ℝ ↦ 1 / (2 * s)) (-(1 / 2 : ℝ)) 1 := by
      refine ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).div ((hasDerivAt_id' (1 : ℝ)).const_mul 2)
        (by norm_num)).congr_deriv ?_
      norm_num
    have hK_12 := hK_d1 (1 / 2) (by norm_num)
    have hK_at : HasDerivAt K (deriv K (1 / (2 * (1 : ℝ)))) (1 / (2 * (1 : ℝ))) := by
      rw [show (1 / (2 * (1 : ℝ)) : ℝ) = 1 / 2 by norm_num, hK_12.deriv]; exact hK_12
    have hK_c := hK_at.comp 1 hxi
    have hKd_at : HasDerivAt (deriv K) (deriv (deriv K) (1 / (2 * (1 : ℝ))))
        (1 / (2 * (1 : ℝ))) := by
      rw [show (1 / (2 * (1 : ℝ)) : ℝ) = 1 / 2 by norm_num, hK_d2.deriv]; exact hK_d2
    have hKd_c := hKd_at.comp 1 hxi
    refine (((hp32.mul hK_c).sub (hp52.mul hKd_c)).congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [Real.one_rpow, mul_one]; norm_num; ring
  have hodeLit_val : recipZeroOde2 r ρ m beta k b wpLit 1 = -4 * K (1 / 2) := by
    rw [recipZeroOde2_def, hwpLit_d2.deriv, (hwpLit_d1 1 one_pos).deriv, hwpLit_eq 1 one_pos]
    simp only [Real.one_rpow, one_mul]; norm_num [m, beta, k, b, ρ]
    linarith [hK_ode]
  have hK_pos : 0 < K (1 / 2) := by
    have hM1 :=
      kummerM_real_ge_one (1 / 2) (3 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hU1 : (Complex.tricomiU ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)).re =
        Real.sqrt 2 := by
      rw [tricomiU_half_three_halves_eq (1 / 2) (by norm_num)]; norm_num
    have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    dsimp [K]; linarith
  have hodeLit_neg : recipZeroOde2 r ρ m beta k b wpLit 1 < 0 := by
    rw [hodeLit_val]; linarith
  exact ⟨by norm_num, by norm_num, by norm_num, hg, by norm_num [ρ, k, b, beta], by simp [z, m],
    hU_eq, hodeU, hpdeU, hodeLit_neg⟩

/-- **Erratum 13b** (`main.tex:604`): writing `C₁ M + C₁ U` instead of `C₁ M + C₂ U` omits valid
Kummer-basis solutions such as the `U` branch `(C₁, C₂) = (0, 1)` at `b = 0`. -/
theorem erratum13b_recipZero_duplicate_C1 :
    let r : ℝ := 1; let ρ : ℝ := 1 / 2; let m : ℝ := 0; let mu : ℝ := 0
    let alpha : ℝ := 1 / 8; let beta : ℝ := 1; let k : ℝ := 4; let b : ℝ := 0
    let g := bsmReciprocalSlope r ρ mu alpha beta k
    let wU := recipZeroKummerSol r ρ m beta k b 0 1
    |ρ| < 1 ∧ k ≠ 0 ∧ beta ≠ 0 ∧ g = 0 ∧
      (∀ h : ℝ, 0 < h → recipZeroOde2 r ρ m beta k b wU h = 0) ∧
      ¬ ∃ C₁ : ℝ, ∀ h : ℝ, 0 < h → recipZeroKummerSol r ρ m beta k b C₁ C₁ h = wU h := by
  intro r ρ m mu alpha beta k b g wU
  have hg : g = 0 := by
    dsimp [g]; rw [bsmReciprocalSlope_def]; norm_num [r, ρ, mu, alpha, beta, k]
  have hodeU : ∀ h : ℝ, 0 < h → recipZeroOde2 r ρ m beta k b wU h = 0 := fun h hh ↦
    recipZeroOde2_kummerSol r ρ m beta k b 0 1 one_pos (by norm_num [ρ, k, b, beta]) hh
  refine ⟨by norm_num, by norm_num, by norm_num, hg, hodeU, ?_⟩
  rintro ⟨C₁, hC₁⟩
  have hD0 : (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 + 4 * k * (k - ρ * beta) * b + beta ^ 2 : ℝ) = 1 :=
    by norm_num [ρ, k, b, beta]
  have hgam : (beta + Real.sqrt (4 * (ρ ^ 2 - 1) * k ^ 2 * b ^ 2 +
      4 * k * (k - ρ * beta) * b + beta ^ 2)) / (4 * beta) = 1 / 2 := by
    rw [hD0]; norm_num [beta]
  have hwU_eq : ∀ h : ℝ, 0 < h → wU h = Real.sqrt 2 := fun h hh ↦ by
    rw [show wU h = recipZeroKummerSol r ρ m beta k b 0 1 h from rfl,
      recipZeroKummerSol_def, hgam]
    have hm0 : -m ^ 2 * h * r * (b - 1) = 0 := by norm_num [m]
    have h21 : (2 * (1 / 2 : ℝ) + 1 / 2 : ℝ) = 3 / 2 := by norm_num
    have harg : (1 / (2 * beta ^ 2 * h) : ℝ) = (2 * h)⁻¹ := by norm_num [beta]
    rw [hm0, Real.exp_zero, one_mul, zero_mul, zero_add, one_mul, h21, harg,
      tricomiU_half_three_halves_eq (2 * h)⁻¹ (by positivity), inv_inv]
    have hsq : Real.sqrt (2 * h) = Real.sqrt 2 * Real.sqrt h := Real.sqrt_mul (by norm_num) h
    have hpow : h ^ (-(1 / 2 : ℝ)) = (Real.sqrt h)⁻¹ := by
      rw [Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow]
    have hsr : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
    rw [hsq, hpow]; field_simp [hsr]
  by_cases hC0 : C₁ = 0
  · have h1 := hC₁ 1 one_pos
    rw [hC0, show recipZeroKummerSol r ρ m beta k b 0 0 1 = 0 by
      simp [recipZeroKummerSol_def], hwU_eq 1 one_pos] at h1
    exact (Real.sqrt_pos.mpr two_pos).ne' h1.symm
  · have hb32 : ∀ n : ℕ, ((3 / 2 : ℝ) : ℂ) + n ≠ 0 := half_add_nat_ne_zero (3 / 2) (by norm_num)
    let Mf : ℝ → ℝ := fun t ↦
      (Complex.kummerM ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ) (t : ℂ)).re
    have hM_d : HasDerivAt Mf
        ((((1 / 3 : ℝ) : ℂ) *
          Complex.kummerM ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)).re) (1 / 2) := by
      have h := hasDerivAt_re_kummer
        (Complex.hasDerivAt_kummerM ((1 / 2 : ℝ) : ℂ) hb32 ((1 / 2 : ℝ) : ℂ))
      convert h using 2; norm_num
    have hCC_eq : ∀ h : ℝ, 0 < h → recipZeroKummerSol r ρ m beta k b C₁ C₁ h =
        C₁ * (h ^ (-(1 / 2 : ℝ)) * Mf (1 / (2 * h)) + Real.sqrt 2) := fun h hh ↦ by
      have heq_sum : recipZeroKummerSol r ρ m beta k b C₁ C₁ h =
          C₁ * recipZeroKummerSol r ρ m beta k b 1 0 h +
          C₁ * recipZeroKummerSol r ρ m beta k b 0 1 h := by
        simp only [recipZeroKummerSol_def]; ring
      rw [heq_sum, show recipZeroKummerSol r ρ m beta k b 0 1 h = wU h from rfl,
        hwU_eq h hh, recipZeroKummerSol_def, hgam]
      have hm0 : -m ^ 2 * h * r * (b - 1) = 0 := by norm_num [m]
      have h21 : (2 * (1 / 2 : ℝ) + 1 / 2 : ℝ) = 3 / 2 := by norm_num
      have harg : (1 / (2 * beta ^ 2 * h) : ℝ) = 1 / (2 * h) := by norm_num [beta]
      rw [hm0, Real.exp_zero, one_mul, h21, harg, one_mul, zero_mul, add_zero]
      dsimp [Mf]; ring
    have hCC_d : HasDerivAt (recipZeroKummerSol r ρ m beta k b C₁ C₁)
        (C₁ * (-(1 / 2 : ℝ) * Mf (1 / 2) - (1 / 2 : ℝ) * deriv Mf (1 / 2))) 1 := by
      have hpow := (hasDerivAt_id' (1 : ℝ)).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl one_ne_zero)
      have hxi : HasDerivAt (fun s : ℝ ↦ 1 / (2 * s)) (-(1 / 2 : ℝ)) 1 := by
        refine ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).div ((hasDerivAt_id' (1 : ℝ)).const_mul 2)
          (by norm_num)).congr_deriv ?_
        norm_num
      have hM_at : HasDerivAt Mf (deriv Mf (1 / 2)) (1 / (2 * (1 : ℝ))) := by
        rw [show (1 / (2 * (1 : ℝ)) : ℝ) = 1 / 2 by norm_num, hM_d.deriv]
        exact hM_d
      have hMc := hM_at.comp 1 hxi
      have hev : recipZeroKummerSol r ρ m beta k b C₁ C₁ =ᶠ[𝓝 (1 : ℝ)]
          fun h ↦ C₁ * (h ^ (-(1 / 2 : ℝ)) * Mf (1 / (2 * h)) + Real.sqrt 2) :=
        (eventually_gt_nhds one_pos).mono fun s hs ↦ hCC_eq s hs
      refine (((((hpow.mul hMc).add_const (Real.sqrt 2)).const_mul C₁).congr_of_eventuallyEq
        hev)).congr_deriv ?_
      simp only [Real.one_rpow, Function.comp_apply]
      rw [show (1 / (2 * (1 : ℝ)) : ℝ) = 1 / 2 by norm_num]; ring
    have hwU_d : deriv wU 1 = 0 := by
      have hev : wU =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ Real.sqrt 2 :=
        (eventually_gt_nhds one_pos).mono fun s hs ↦ hwU_eq s hs
      rw [hev.deriv_eq, deriv_const]
    have hderiv_eq : deriv (recipZeroKummerSol r ρ m beta k b C₁ C₁) 1 = deriv wU 1 := by
      have hev : recipZeroKummerSol r ρ m beta k b C₁ C₁ =ᶠ[𝓝 (1 : ℝ)] wU :=
        (eventually_gt_nhds one_pos).mono fun s hs ↦ hC₁ s hs
      exact hev.deriv_eq
    rw [hCC_d.deriv, hwU_d] at hderiv_eq
    have hM1 : 1 ≤ Mf (1 / 2) :=
      kummerM_real_ge_one (1 / 2) (3 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hM2 : 1 / 3 ≤ deriv Mf (1 / 2) := by
      rw [hM_d.deriv]
      have hre : (((1 / 3 : ℝ) : ℂ) * Complex.kummerM ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ)
          ((1 / 2 : ℝ) : ℂ)).re = (1 / 3 : ℝ) *
          (Complex.kummerM ((3 / 2 : ℝ) : ℂ) ((5 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)).re := by
        simp
      rw [hre]
      have hge :=
        kummerM_real_ge_one (3 / 2) (5 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      linarith
    have hneg : -(1 / 2 : ℝ) * Mf (1 / 2) - (1 / 2 : ℝ) * deriv Mf (1 / 2) ≠ 0 := by linarith
    exact hC0 ((mul_eq_zero.mp hderiv_eq).resolve_right hneg)

/-! ### Erratum 14 (`main.tex:623`): 2.3.3 `φ` has `2 β t` instead of `2 β² t` -/

/-- Literal ansatz `u` printed in Subsection 2.3.3 (`main.tex:616-625`), with `2 β t` instead of
`2 β² t` in the first denominator of `φ`. -/
@[expose] noncomputable def recipZeroPaperAnsatz3 (r ρ m beta k b : ℝ) (w : ℝ → ℝ)
    (z : Fin 3 → ℝ) : ℝ :=
  z 0 ^ b * (z 1 - m) ^ (-(1 / 2 : ℝ) - b * ρ * k / beta) *
    Real.exp (z 1 * (z 1 - m) / (2 * beta * z 2) - r * (b - 1) * z 2 * z 1 / (z 1 - m)) *
    w (z 2 / (z 1 - m))

lemma recipZeroPaperAnsatz3_def (r ρ m beta k b : ℝ) (w : ℝ → ℝ) (z : Fin 3 → ℝ) :
    recipZeroPaperAnsatz3 r ρ m beta k b w z =
      z 0 ^ b * (z 1 - m) ^ (-(1 / 2 : ℝ) - b * ρ * k / beta) *
        Real.exp (z 1 * (z 1 - m) / (2 * beta * z 2) - r * (b - 1) * z 2 * z 1 / (z 1 - m)) *
        w (z 2 / (z 1 - m)) := rfl

/-- **Erratum 14** (`main.tex:623`): `recipZeroPaperAnsatz3` instantiated with the exact solution
`w(h) = h^{-1/2}` fails both `bsmRecipZeroX5` invariance and `bsmReciprocalPde` at
`z = ![1, 1, 1]`. -/
theorem erratum14_recipZero_ansatz3_phi :
    let r : ℝ := 1; let ρ : ℝ := 1 / 2; let m : ℝ := 0; let mu : ℝ := 0
    let alpha : ℝ := 1; let beta : ℝ := 2; let k : ℝ := 1; let b : ℝ := 0
    let g := bsmReciprocalSlope r ρ mu alpha beta k
    let w := recipZeroPowerExpSol r m beta b 1 0 (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ))
    let up := recipZeroPaperAnsatz3 r ρ m beta k b w
    let z : Fin 3 → ℝ := ![1, 1, 1]
    |ρ| < 1 ∧ k ≠ 0 ∧ beta ≠ 0 ∧ g = 0 ∧ (z, (0 : ℝ)) ∈ bsmPositiveTimeDomain m ∧
      (bsmRecipZeroX5 r ρ m beta k).actionBase
        (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - up q.1) z (up z) ≠ 0 ∧
      bsmReciprocalPde r ρ m beta k 0 (jet3Ext up z) ≠ 0 := by
  intro r ρ m mu alpha beta k b g w up z
  have hg : g = 0 := by
    dsimp [g]; rw [bsmReciprocalSlope_def]; norm_num [r, ρ, mu, alpha, beta, k]
  let P : (Fin 3 → ℝ) → ℝ := fun q ↦ q 1 ^ 2 / (4 * q 2) + q 2 - (1 / 2 : ℝ) * Real.log (q 2)
  have hev : up =ᶠ[𝓝 z] fun q ↦ Real.exp (P q) := by
    have hOpen : IsOpen {q : Fin 3 → ℝ | 0 < q 1 ∧ 0 < q 2} :=
      (isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt continuous_const (continuous_apply 2))
    refine Filter.Eventually.mono (hOpen.mem_nhds (by simp [z])) fun q ⟨hq1, hq2⟩ ↦ ?_
    simp only [up, recipZeroPaperAnsatz3_def, w, recipZeroPowerExpSol_def, P]
    norm_num [r, ρ, m, beta, k, b]
    rw [Real.rpow_def_of_pos hq1, Real.rpow_def_of_pos (div_pos hq2 hq1),
      ← Real.exp_add, ← Real.exp_add, Real.log_div hq2.ne' hq1.ne']
    congr 1
    field_simp [hq1.ne', hq2.ne']
    ring
  have hz1 : z 1 = 1 := rfl
  have hz2 : z 2 = 1 := rfl
  have hP_cd : ContDiffAt ℝ 2 P z := by
    have hy1 := (contDiffAt_coord 1 z).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
    have hy2 := (contDiffAt_coord 2 z).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
    exact (((hy1.pow 2).div (contDiffAt_const.mul hy2) (by norm_num [hz2])).add hy2).sub
      (contDiffAt_const.mul (hy2.log (by norm_num [hz2])))
  have hU : IsOpen {q : Fin 3 → ℝ | 0 < q 2} := isOpen_lt continuous_const (continuous_apply 2)
  have hzU : z ∈ {q : Fin 3 → ℝ | 0 < q 2} := by simp [z]
  have hdP0 : ∀ q : Fin 3 → ℝ, HasSpatialDerivAt 0 P 0 q := fun q ↦
    hasSpatialDerivAt_const_of_indep fun τ ↦ by simp [P]
  have hdP1 : ∀ q ∈ {q : Fin 3 → ℝ | 0 < q 2}, HasSpatialDerivAt 1 P (q 1 / (2 * q 2)) q :=
    fun q hq ↦ by
      have hq2 : 0 < q 2 := hq
      have h1 := ((hasSpatialDerivAt_coord_self 1 q).pow 2).div_const (4 * q 2)
      have h2 : HasSpatialDerivAt 1 (fun v : Fin 3 → ℝ ↦ v 2 - (1 / 2 : ℝ) * Real.log (v 2))
          0 q := hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
      have hd : HasSpatialDerivAt 1 (fun v : Fin 3 → ℝ ↦
          v 1 ^ 2 / (4 * q 2) + (v 2 - (1 / 2 : ℝ) * Real.log (v 2))) (q 1 / (2 * q 2)) q := by
        refine (h1.add h2).congr_deriv ?_; field_simp [hq2.ne']; ring
      exact hasSpatialDerivAt_of_eq (fun τ ↦ by simp [P]; ring) hd
  have hP0 : spatialPartial 0 P z = 0 := (hdP0 z).spatialPartial_eq
  have hP00 : spatialPartial 0 (spatialPartial 0 P) z = 0 :=
    spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hdP0 q)
      (hasSpatialDerivAt_const 0 0 z)
  have hP1 : spatialPartial 1 P z = 1 / 2 := by
    have h := (hdP1 z hzU).spatialPartial_eq; norm_num [hz1, hz2] at h; exact h
  have hP01 : spatialPartial 0 (spatialPartial 1 P) z = 0 :=
    spatialPartial_eq_of_forall_mem hU hzU hdP1 (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
  have hP11 : spatialPartial 1 (spatialPartial 1 P) z = 1 / 2 := by
    refine spatialPartial_eq_of_forall_mem hU hzU hdP1 ?_
    refine ((hasSpatialDerivAt_coord_self 1 z).div
      (hasSpatialDerivAt_const_of_indep (i := 1) (u := fun v ↦ 2 * v 2) fun τ ↦ by simp)
      (by norm_num [hz2])).congr_deriv ?_
    norm_num [hz2]
  have hP2 : spatialPartial 2 P z = 1 / 4 := by
    have h1 := (hasSpatialDerivAt_const 2 (z 1 ^ 2) z).div
      ((hasSpatialDerivAt_const 2 4 z).mul (hasSpatialDerivAt_coord_self 2 z))
      (by norm_num [hz2])
    have h2 := (hasSpatialDerivAt_coord_self 2 z).sub
      (((hasSpatialDerivAt_coord_self 2 z).log (by norm_num [hz2])).const_mul (1 / 2 : ℝ))
    have hd : HasSpatialDerivAt 2 P (1 / 4 : ℝ) z := by
      refine (hasSpatialDerivAt_of_eq (fun τ ↦ by simp [P]; ring) (h1.add h2)).congr_deriv ?_
      norm_num [hz1, hz2]
    exact hd.spatialPartial_eq
  have hdiff : DifferentiableAt ℝ (fun q : Fin 3 → ℝ ↦ Real.exp (P q)) z :=
    (hP_cd.differentiableAt (by norm_num)).exp
  have up_val : up z = Real.exp (P z) := hev.eq_of_nhds
  have up_pos : 0 < up z := by rw [up_val]; exact Real.exp_pos _
  have hJet := spatialPartial_exp_mul_time (w := fun _ ↦ 1) hP_cd (differentiableAt_const 1)
  have hu0 : spatialPartial 0 (fun q ↦ Real.exp (P q)) z = 0 := by
    simpa [hP0] using hJet.1
  have hu1 : spatialPartial 1 (fun q ↦ Real.exp (P q)) z = (1 / 2 : ℝ) * Real.exp (P z) := by
    simpa [hP1, mul_comm] using hJet.2.2.1
  have hu2 : spatialPartial 2 (fun q ↦ Real.exp (P q)) z = (1 / 4 : ℝ) * Real.exp (P z) := by
    simpa [hP2, mul_comm] using hJet.2.2.2.2.2
  have hX5 : (bsmRecipZeroX5 r ρ m beta k).actionBase
      (fun q : (Fin 3 → ℝ) × ℝ ↦ q.2 - up q.1) z (up z) ≠ 0 := by
    rw [actionBase_sub_graph_congr_nhds hev hdiff, actionBase_sub_graph hdiff]
    simp only [bsmRecipZeroX5_eta, bsmRecipZeroX5_xi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hu0, hu1, hu2]
    have hval : (Real.exp (P z) / (2 * beta ^ 2)) *
        ((z 1 - m) ^ 2 + beta ^ 2 * (2 * r * z 2 ^ 2 - z 2)) -
        ((z 0 * z 2 / beta) * (ρ * k + beta * r * z 2) * 0 +
          z 2 * (z 1 - m) * ((1 / 2 : ℝ) * Real.exp (P z)) +
          z 2 ^ 2 * ((1 / 4 : ℝ) * Real.exp (P z))) = -(1 / 8 : ℝ) * Real.exp (P z) := by
      norm_num [z, r, ρ, m, beta, k]; ring
    rw [hval, ← up_val]
    exact mul_ne_zero (by norm_num) up_pos.ne'
  have hpde : bsmReciprocalPde r ρ m beta k 0 (jet3Ext up z) ≠ 0 := by
    have hexp0 :
        spatialPartial 0 (spatialPartial 0 (fun q : Fin 3 → ℝ ↦ Real.exp (P q))) z = 0 := by
      simpa [hP0, hP00] using hJet.2.1
    have hexp01 :
        spatialPartial 0 (spatialPartial 1 (fun q : Fin 3 → ℝ ↦ Real.exp (P q))) z = 0 := by
      simpa [hP0, hP1, hP01] using hJet.2.2.2.1
    have hexp11 : spatialPartial 1 (spatialPartial 1 (fun q : Fin 3 → ℝ ↦ Real.exp (P q))) z =
        (3 / 4 : ℝ) * Real.exp (P z) := by
      have h' := hJet.2.2.2.2.1
      simp only [hP1, hP11, mul_one] at h'
      linarith
    rw [jet3Ext_congr_nhds hev, bsmReciprocalPde_def, jet3Ext_def]
    simp only [hu0, hu1, hu2, hexp0, hexp01, hexp11]
    have hval : (1 / 2 : ℝ) * (k / (z 1 - m)) ^ 2 * z 0 ^ 2 * 0 +
        ρ * beta * z 0 * (k / (z 1 - m)) * 0 +
        (1 / 2 : ℝ) * beta ^ 2 * ((3 / 4 : ℝ) * Real.exp (P z)) + r * z 0 * 0 +
        (1 / 2 : ℝ) * 0 * (m - z 1) * ((1 / 2 : ℝ) * Real.exp (P z)) - r * Real.exp (P z) +
        (1 / 4 : ℝ) * Real.exp (P z) = (3 / 4 : ℝ) * Real.exp (P z) := by
      norm_num [z, r, beta, k, m]; ring
    rw [hval, ← up_val]
    exact mul_ne_zero (by norm_num) up_pos.ne'
  exact ⟨by norm_num, by norm_num, by norm_num, hg, by simp [z, m], hX5, hpde⟩

/-! ### Erratum 15 (`main.tex:633`): 2.3.3 ODE `- ρ β` instead of `+ ρ β` -/

/-- Literal ODE printed in Subsection 2.3.3 (`main.tex:628-635`), with `- ρ β` in the `h² w`
bracket. -/
@[expose] noncomputable def recipZeroPaperOde3 (r ρ m beta k b : ℝ) (w : ℝ → ℝ) (h : ℝ) : ℝ :=
  4 * beta ^ 4 * h ^ 4 * deriv (deriv w) h -
    4 * beta ^ 2 * h ^ 2 * (2 * beta ^ 2 * r * m * (b - 1) * h ^ 2 - 3 * beta ^ 2 * h + m) *
      deriv w h +
    (4 * beta ^ 4 * r ^ 2 * m ^ 2 * (b - 1) ^ 2 * h ^ 4 -
      12 * beta ^ 4 * r * m * (b - 1) * h ^ 3 +
      beta ^ 2 * (4 * k * b * (k * (b - 1) - k * b * ρ ^ 2 - ρ * beta) +
        4 * m ^ 2 * r * (b - 1) + 3 * beta ^ 2) * h ^ 2 -
      2 * beta ^ 2 * m * h + m ^ 2) * w h

lemma recipZeroPaperOde3_def (r ρ m beta k b : ℝ) (w : ℝ → ℝ) (h : ℝ) :
    recipZeroPaperOde3 r ρ m beta k b w h =
      4 * beta ^ 4 * h ^ 4 * deriv (deriv w) h -
        4 * beta ^ 2 * h ^ 2 * (2 * beta ^ 2 * r * m * (b - 1) * h ^ 2 - 3 * beta ^ 2 * h + m) *
          deriv w h +
        (4 * beta ^ 4 * r ^ 2 * m ^ 2 * (b - 1) ^ 2 * h ^ 4 -
          12 * beta ^ 4 * r * m * (b - 1) * h ^ 3 +
          beta ^ 2 * (4 * k * b * (k * (b - 1) - k * b * ρ ^ 2 - ρ * beta) +
            4 * m ^ 2 * r * (b - 1) + 3 * beta ^ 2) * h ^ 2 -
          2 * beta ^ 2 * m * h + m ^ 2) * w h := rfl

/-- **Erratum 15** (`main.tex:633`): `w(h) = h⁻¹` (`lam1 = -1`) solves `recipZeroOde3` on `0 < h`
and `bsmReciprocalPde` at `z = ![1, 1, 1]`, whereas `recipZeroPaperOde3 ... w 1 = -4 ≠ 0`. -/
theorem erratum15_recipZero_ode3_sign :
    let r : ℝ := 1; let ρ : ℝ := 1 / 2; let m : ℝ := 0; let mu : ℝ := 0
    let alpha : ℝ := 1 / 2; let beta : ℝ := 1; let k : ℝ := 1; let b : ℝ := 1
    let g := bsmReciprocalSlope r ρ mu alpha beta k
    let w := recipZeroPowerExpSol r m beta b 1 0 (-1 : ℝ) (-1 : ℝ)
    let z : Fin 3 → ℝ := ![1, 1, 1]
    |ρ| < 1 ∧ k ≠ 0 ∧ beta ≠ 0 ∧ g = 0 ∧ (z, (0 : ℝ)) ∈ bsmPositiveTimeDomain m ∧
      (∀ h : ℝ, 0 < h → recipZeroOde3 r ρ m beta k b w h = 0) ∧
      bsmReciprocalPde r ρ m beta k 0 (jet3Ext (recipZeroAnsatz3 r ρ m beta k b w) z) = 0 ∧
      recipZeroPaperOde3 r ρ m beta k b w 1 = -4 := by
  intro r ρ m mu alpha beta k b g w z
  have hg : g = 0 := by
    dsimp [g]; rw [bsmReciprocalSlope_def]; norm_num [r, ρ, mu, alpha, beta, k]
  have hlam : ((-1 : ℝ) ^ 2 + 2 * (-1 : ℝ) + (1 / (4 * beta ^ 2)) *
      (4 * (1 - ρ ^ 2) * b ^ 2 * k ^ 2 + 3 * beta ^ 2 - 4 * k ^ 2 * b + 4 * b * k * beta * ρ) =
      0) := by norm_num [ρ, beta, b, k]
  have hode := fun (h : ℝ) (hh : 0 < h) ↦ recipZeroOde3_powerExpSol r ρ m beta k b 1 0 (-1) (-1)
    (by norm_num) hlam hlam hh
  have hpde : bsmReciprocalPde r ρ m beta k 0
      (jet3Ext (recipZeroAnsatz3 r ρ m beta k b w) z) = 0 :=
    bsmReciprocalPde_recipZeroPowerExpSol r ρ m beta k b 1 0 (-1) (-1) (by norm_num)
      hlam hlam (by simp [z]) (by simp [z, m]) (by simp [z])
  have hw1 : w 1 = 1 := by simp [w, recipZeroPowerExpSol_def, m]
  have hpap : recipZeroPaperOde3 r ρ m beta k b w 1 = -4 := by
    have hdiff : recipZeroPaperOde3 r ρ m beta k b w 1 - recipZeroOde3 r ρ m beta k b w 1 = -4 := by
      rw [recipZeroPaperOde3_def, recipZeroOde3_def, hw1]; norm_num [r, ρ, m, beta, k, b]
    linarith [hdiff, hode 1 one_pos]
  exact ⟨by norm_num, by norm_num, by norm_num, hg, by simp [z, m], hode, hpde, hpap⟩

/-! ### Erratum 16 (`main.tex:639`): 2.3.3 `w(h)` exp denom `β² h` instead of `2 β² h` -/

/-- Literal power-exponential formula printed in Subsection 2.3.3 (`main.tex:639`), with `β² h`
instead of `2 β² h` in the exponential denominator. -/
@[expose] noncomputable def recipZeroPaperPowerExpSol (r m beta b C₁ C₂ lam1 lam2 h : ℝ) : ℝ :=
  (C₁ * h ^ lam1 + C₂ * h ^ lam2) *
    Real.exp (m * (2 * r * beta ^ 2 * (b - 1) * h ^ 2 - 1) / (beta ^ 2 * h))

lemma recipZeroPaperPowerExpSol_def (r m beta b C₁ C₂ lam1 lam2 h : ℝ) :
    recipZeroPaperPowerExpSol r m beta b C₁ C₂ lam1 lam2 h =
      (C₁ * h ^ lam1 + C₂ * h ^ lam2) *
        Real.exp (m * (2 * r * beta ^ 2 * (b - 1) * h ^ 2 - 1) / (beta ^ 2 * h)) := rfl

/-- **Erratum 16** (`main.tex:639`): `recipZeroPaperPowerExpSol` with denominator `β² h` fails
`recipZeroOde3` (`-7 e^{-3} ≠ 0`) and `bsmReciprocalPde` (`-7 / 8 ≠ 0`) at `z = ![1, 2, 1]`. -/
theorem erratum16_recipZero_sol3_exp_denom :
    let r : ℝ := 1; let ρ : ℝ := 1 / 2; let m : ℝ := 1; let mu : ℝ := 0
    let alpha : ℝ := 1 / 2; let beta : ℝ := 1; let k : ℝ := 1; let b : ℝ := 0
    let g := bsmReciprocalSlope r ρ mu alpha beta k
    let wp := recipZeroPaperPowerExpSol r m beta b 1 0 (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ))
    let z : Fin 3 → ℝ := ![1, 2, 1]
    |ρ| < 1 ∧ k ≠ 0 ∧ beta ≠ 0 ∧ g = 0 ∧ (z, (0 : ℝ)) ∈ bsmPositiveTimeDomain m ∧
      recipZeroOde3 r ρ m beta k b wp 1 = -7 * Real.exp (-3) ∧
      recipZeroOde3 r ρ m beta k b wp 1 ≠ 0 ∧
      bsmReciprocalPde r ρ m beta k 0 (jet3Ext (recipZeroAnsatz3 r ρ m beta k b wp) z) = -7 / 8 ∧
      bsmReciprocalPde r ρ m beta k 0 (jet3Ext (recipZeroAnsatz3 r ρ m beta k b wp) z) ≠ 0 := by
  intro r ρ m mu alpha beta k b g wp z
  have hg : g = 0 := by
    dsimp [g]; rw [bsmReciprocalSlope_def]; norm_num [r, ρ, mu, alpha, beta, k]
  have hwp_eq : ∀ h : ℝ, 0 < h → wp h = h ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * h - 1 / h) :=
    fun h hh ↦ by
      rw [show wp h = recipZeroPaperPowerExpSol r m beta b 1 0 (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) h
        from rfl, recipZeroPaperPowerExpSol_def]
      rw [show (1 : ℝ) * h ^ (-(1 / 2 : ℝ)) + 0 * h ^ (-(1 / 2 : ℝ)) = h ^ (-(1 / 2 : ℝ)) by ring]
      congr 1; norm_num [r, m, beta, b]; field_simp [hh.ne']
  have hwp_d1 : ∀ h : ℝ, 0 < h → HasDerivAt wp
      ((-(1 / 2 : ℝ) * h ^ (-(3 / 2 : ℝ)) + h ^ (-(1 / 2 : ℝ)) * (-2 + 1 / h ^ 2)) *
        Real.exp (-2 * h - 1 / h)) h := fun h hh ↦ by
    have hpow := (hasDerivAt_id' h).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hh.ne')
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s - 1 / s))
        (Real.exp (-2 * h - 1 / h) * (-2 + 1 / h ^ 2)) h := by
      refine ((((hasDerivAt_id' h).const_mul (-2 : ℝ)).sub
        ((hasDerivAt_const h (1 : ℝ)).div (hasDerivAt_id' h) hh.ne')).exp).congr_deriv ?_
      simp only [Pi.sub_apply, Pi.div_apply]
      field_simp [hh.ne']; ring
    have hev : wp =ᶠ[𝓝 h] fun s ↦ s ^ (-(1 / 2 : ℝ)) * Real.exp (-2 * s - 1 / s) :=
      (eventually_gt_nhds hh).mono fun s hs ↦ hwp_eq s hs
    refine ((hpow.mul hexp).congr_of_eventuallyEq hev).congr_deriv ?_
    have h32 : h ^ (-(1 / 2 : ℝ) - 1) = h ^ (-(3 / 2 : ℝ)) := by congr 1; norm_num
    rw [h32]; field_simp [hh.ne']
  have hwp_d2 : HasDerivAt (deriv wp) ((3 / 4 : ℝ) * Real.exp (-3)) 1 := by
    have hev : deriv wp =ᶠ[𝓝 (1 : ℝ)] fun h : ℝ ↦
        (-(1 / 2 : ℝ) * h ^ (-(3 / 2 : ℝ)) + h ^ (-(1 / 2 : ℝ)) * (-2 + 1 / h ^ 2)) *
          Real.exp (-2 * h - 1 / h) :=
      (eventually_gt_nhds one_pos).mono fun s hs ↦ (hwp_d1 s hs).deriv
    have h1 := ((hasDerivAt_id' (1 : ℝ)).rpow_const (p := -(3 / 2 : ℝ))
      (Or.inl one_ne_zero)).const_mul (-(1 / 2 : ℝ))
    have h2 := ((hasDerivAt_id' (1 : ℝ)).rpow_const (p := -(1 / 2 : ℝ))
      (Or.inl one_ne_zero)).mul ((hasDerivAt_const (1 : ℝ) (-2 : ℝ)).add
        ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).div ((hasDerivAt_id' (1 : ℝ)).pow 2)
          (by norm_num)))
    have hexp := (((hasDerivAt_id' (1 : ℝ)).const_mul (-2 : ℝ)).sub
      ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).div (hasDerivAt_id' (1 : ℝ)) one_ne_zero)).exp
    refine (((h1.add h2).mul hexp).congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [Real.one_rpow]; norm_num; ring
  have hode_val : recipZeroOde3 r ρ m beta k b wp 1 = -7 * Real.exp (-3) := by
    rw [recipZeroOde3_def, hwp_d2.deriv, (hwp_d1 1 one_pos).deriv, hwp_eq 1 one_pos]
    norm_num [r, ρ, m, beta, k, b]; ring
  let P : (Fin 3 → ℝ) → ℝ := fun q ↦
    (q 1 - 1) * (q 1 - 2) / (2 * q 2) + q 2 * (q 1 - 2) / (q 1 - 1) - (1 / 2 : ℝ) * Real.log (q 2)
  have hevA : recipZeroAnsatz3 r ρ m beta k b wp =ᶠ[𝓝 z] fun q ↦ Real.exp (P q) := by
    have hOpen : IsOpen {q : Fin 3 → ℝ | 1 < q 1 ∧ 0 < q 2} :=
      (isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt continuous_const (continuous_apply 2))
    refine Filter.Eventually.mono (hOpen.mem_nhds (by simp [z])) fun q ⟨hq1, hq2⟩ ↦ ?_
    have hqm : 0 < q 1 - 1 := sub_pos.mpr hq1
    simp only [recipZeroAnsatz3_def, r, ρ, m, beta, k, b, P]
    rw [hwp_eq (q 2 / (q 1 - 1)) (div_pos hq2 hqm)]
    norm_num
    rw [Real.rpow_def_of_pos hqm, Real.rpow_def_of_pos (div_pos hq2 hqm),
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.log_div hq2.ne' hqm.ne']
    congr 1
    field_simp [hqm.ne', hq2.ne']
    ring
  have hz1 : z 1 = 2 := rfl
  have hz2 : z 2 = 1 := rfl
  have hP_cd : ContDiffAt ℝ 2 P z := by
    have hy1 := (contDiffAt_coord 1 z).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
    have hy2 := (contDiffAt_coord 2 z).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
    exact ((((hy1.sub contDiffAt_const).mul (hy1.sub contDiffAt_const)).div
      (contDiffAt_const.mul hy2) (by norm_num [hz2])).add
      ((hy2.mul (hy1.sub contDiffAt_const)).div (hy1.sub contDiffAt_const)
        (by norm_num [hz1]))).sub
      (contDiffAt_const.mul (hy2.log (by norm_num [hz2])))
  have hU : IsOpen {q : Fin 3 → ℝ | 1 < q 1 ∧ 0 < q 2} :=
    (isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt continuous_const (continuous_apply 2))
  have hzU : z ∈ {q : Fin 3 → ℝ | 1 < q 1 ∧ 0 < q 2} := by simp [z]
  have hdP0 : ∀ q : Fin 3 → ℝ, HasSpatialDerivAt 0 P 0 q := fun q ↦
    hasSpatialDerivAt_const_of_indep fun τ ↦ by simp [P]
  have hdP1 : ∀ q ∈ {q : Fin 3 → ℝ | 1 < q 1 ∧ 0 < q 2},
      HasSpatialDerivAt 1 P ((2 * q 1 - 3) / (2 * q 2) + q 2 / (q 1 - 1) ^ 2) q :=
    fun q ⟨hq1, hq2⟩ ↦ by
      have hqm : q 1 - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
      have h1 := (((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 1 q)).mul
        ((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 2 q))).div_const
        (2 * q 2)
      have h2 := ((hasSpatialDerivAt_const 1 (q 2) q).mul
        ((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 2 q))).div
        ((hasSpatialDerivAt_coord_self 1 q).sub (hasSpatialDerivAt_const 1 1 q)) hqm
      have h3 : HasSpatialDerivAt 1 (fun v : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * Real.log (v 2)) 0 q :=
        hasSpatialDerivAt_const_of_indep fun τ ↦ by simp
      have hd : HasSpatialDerivAt 1 (fun v : Fin 3 → ℝ ↦
          (v 1 - 1) * (v 1 - 2) / (2 * q 2) + q 2 * (v 1 - 2) / (v 1 - 1) -
            (1 / 2 : ℝ) * Real.log (v 2))
          ((2 * q 1 - 3) / (2 * q 2) + q 2 / (q 1 - 1) ^ 2) q := by
        refine ((h1.add h2).sub h3).congr_deriv ?_; field_simp [hqm, hq2.ne']; ring
      exact hasSpatialDerivAt_of_eq (fun τ ↦ by simp [P]) hd
  have hP0 : spatialPartial 0 P z = 0 := (hdP0 z).spatialPartial_eq
  have hP00 : spatialPartial 0 (spatialPartial 0 P) z = 0 :=
    spatialPartial_eq_of_forall_mem isOpen_univ trivial (fun q _ ↦ hdP0 q)
      (hasSpatialDerivAt_const 0 0 z)
  have hP1 : spatialPartial 1 P z = 3 / 2 := by
    have h := (hdP1 z hzU).spatialPartial_eq; norm_num [hz1, hz2] at h; exact h
  have hP01 : spatialPartial 0 (spatialPartial 1 P) z = 0 :=
    spatialPartial_eq_of_forall_mem hU hzU hdP1 (hasSpatialDerivAt_const_of_indep fun τ ↦ by simp)
  have hP11 : spatialPartial 1 (spatialPartial 1 P) z = -1 := by
    refine spatialPartial_eq_of_forall_mem hU hzU hdP1 ?_
    have h1 := ((((hasSpatialDerivAt_coord_self 1 z).const_mul 2).sub
      (hasSpatialDerivAt_const 1 3 z)).div_const (2 * z 2))
    have h2 := (hasSpatialDerivAt_const 1 (z 2) z).div
      (((hasSpatialDerivAt_coord_self 1 z).sub (hasSpatialDerivAt_const 1 1 z)).pow 2)
      (by norm_num [hz1])
    have hd : HasSpatialDerivAt 1 (fun v : Fin 3 → ℝ ↦
        (2 * v 1 - 3) / (2 * z 2) + z 2 / (v 1 - 1) ^ 2) (-1 : ℝ) z := by
      refine (h1.add h2).congr_deriv ?_; norm_num [hz1, hz2]
    exact hasSpatialDerivAt_of_eq (fun τ ↦ by simp) hd
  have hP2 : spatialPartial 2 P z = -(1 / 2 : ℝ) := by
    have h1 := (hasSpatialDerivAt_const 2 ((z 1 - 1) * (z 1 - 2)) z).div
      ((hasSpatialDerivAt_const 2 2 z).mul (hasSpatialDerivAt_coord_self 2 z)) (by norm_num [hz2])
    have h2 := ((hasSpatialDerivAt_coord_self 2 z).mul
      (hasSpatialDerivAt_const 2 (z 1 - 2) z)).div_const (z 1 - 1)
    have h3 := ((hasSpatialDerivAt_coord_self 2 z).log (by norm_num [hz2])).const_mul (1 / 2 : ℝ)
    have hd : HasSpatialDerivAt 2 P (-(1 / 2 : ℝ)) z := by
      refine (hasSpatialDerivAt_of_eq (fun τ ↦ by simp [P]) ((h1.add h2).sub h3)).congr_deriv ?_
      norm_num [hz1, hz2]
    exact hd.spatialPartial_eq
  have hpde_val : bsmReciprocalPde r ρ m beta k 0
      (jet3Ext (recipZeroAnsatz3 r ρ m beta k b wp) z) = -7 / 8 := by
    have hJet := spatialPartial_exp_mul_time (w := fun _ ↦ 1) hP_cd (differentiableAt_const 1)
    have hu0 : spatialPartial 0 (fun q ↦ Real.exp (P q)) z = 0 := by simpa [hP0] using hJet.1
    have hu1 : spatialPartial 1 (fun q ↦ Real.exp (P q)) z = (3 / 2 : ℝ) * Real.exp (P z) := by
      simpa [hP1, mul_comm] using hJet.2.2.1
    have hu2 : spatialPartial 2 (fun q ↦ Real.exp (P q)) z = -(1 / 2 : ℝ) * Real.exp (P z) := by
      simpa [hP2, mul_comm] using hJet.2.2.2.2.2
    have hexp0 :
        spatialPartial 0 (spatialPartial 0 (fun q : Fin 3 → ℝ ↦ Real.exp (P q))) z = 0 := by
      simpa [hP0, hP00] using hJet.2.1
    have hexp01 :
        spatialPartial 0 (spatialPartial 1 (fun q : Fin 3 → ℝ ↦ Real.exp (P q))) z = 0 := by
      simpa [hP0, hP1, hP01] using hJet.2.2.2.1
    have hexp11 : spatialPartial 1 (spatialPartial 1 (fun q : Fin 3 → ℝ ↦ Real.exp (P q))) z =
        (5 / 4 : ℝ) * Real.exp (P z) := by
      have h' := hJet.2.2.2.2.1
      simp only [hP1, hP11, mul_one] at h'; linarith
    have hPz : P z = 0 := by norm_num [P, hz1, hz2]
    rw [jet3Ext_congr_nhds hevA, bsmReciprocalPde_def, jet3Ext_def]
    simp only [hu0, hu1, hu2, hexp0, hexp01, hexp11, hPz, Real.exp_zero]
    norm_num [z, r, m, beta, k]
  exact ⟨by norm_num, by norm_num, by norm_num, hg, by simp [z, m], hode_val,
    by rw [hode_val]; exact mul_ne_zero (by norm_num) (Real.exp_ne_zero _), hpde_val,
    by rw [hpde_val]; norm_num⟩

/-! ### Erratum 17 (`main.tex:664`): 2.3.4 ODE `+ k β (...) w'` instead of `-` -/

/-- Literal ODE printed in Subsection 2.3.4 (`main.tex:664`), with `+ k β (k + β ρ - 2 k ρ²)`
on `w'`. -/
@[expose] noncomputable def recipZeroPaperOde4 (ρ beta k : ℝ) (w : ℝ → ℝ) (h : ℝ) : ℝ :=
  k ^ 2 * beta ^ 2 * (1 - ρ ^ 2) * deriv (deriv w) h +
    k * beta * (k + beta * ρ - 2 * k * ρ ^ 2) * deriv w h +
    (beta + k * ρ) * (2 * beta - k * ρ) * w h

lemma recipZeroPaperOde4_def (ρ beta k : ℝ) (w : ℝ → ℝ) (h : ℝ) :
    recipZeroPaperOde4 ρ beta k w h =
      k ^ 2 * beta ^ 2 * (1 - ρ ^ 2) * deriv (deriv w) h +
        k * beta * (k + beta * ρ - 2 * k * ρ ^ 2) * deriv w h +
        (beta + k * ρ) * (2 * beta - k * ρ) * w h := rfl

/-- **Erratum 17** (`main.tex:664`): `w(h) = e^{5 h / 6}` solves `recipZeroOde4` everywhere and
`bsmReciprocalPde` at `z = ![1, 1, 1]`, whereas `recipZeroPaperOde4 ... w h = (50 / 3) e^{5/6} ≠ 0`.
-/
theorem erratum17_recipZero_ode4_sign :
    let r : ℝ := 1; let ρ : ℝ := 1 / 2; let m : ℝ := 0; let mu : ℝ := 0
    let alpha : ℝ := 1 / 8; let beta : ℝ := 1; let k : ℝ := 4
    let g := bsmReciprocalSlope r ρ mu alpha beta k
    let w := recipZeroExpSol 1 0 (5 / 6 : ℝ) (5 / 6 : ℝ)
    let z : Fin 3 → ℝ := ![1, 1, 1]
    let h := k * ρ * Real.log (z 1 - m) + beta * (r * z 2 - Real.log (z 0))
    |ρ| < 1 ∧ k ≠ 0 ∧ beta ≠ 0 ∧ 0 < r ∧ g = 0 ∧ (z, (0 : ℝ)) ∈ bsmPositiveTimeDomain m ∧
      (∀ t : ℝ, recipZeroOde4 ρ beta k w t = 0) ∧
      bsmReciprocalPde r ρ m beta k 0 (jet3Ext (recipZeroAnsatz4 r ρ m beta k w) z) = 0 ∧
      recipZeroPaperOde4 ρ beta k w h = (50 / 3 : ℝ) * Real.exp (5 / 6) ∧
      recipZeroPaperOde4 ρ beta k w h ≠ 0 := by
  intro r ρ m mu alpha beta k g w z h
  have hg : g = 0 := by
    dsimp [g]; rw [bsmReciprocalSlope_def]; norm_num [r, ρ, mu, alpha, beta, k]
  have hlam : (k ^ 2 * beta ^ 2 * (1 - ρ ^ 2) * (5 / 6 : ℝ) ^ 2 -
      k * beta * (k + beta * ρ - 2 * k * ρ ^ 2) * (5 / 6 : ℝ) +
      (beta + k * ρ) * (2 * beta - k * ρ) = 0) := by norm_num [k, beta, ρ]
  have hode := fun t : ℝ ↦ recipZeroOde4_expSol ρ beta k 1 0 (5 / 6) (5 / 6) t hlam hlam
  have hpde : bsmReciprocalPde r ρ m beta k 0
      (jet3Ext (recipZeroAnsatz4 r ρ m beta k w) z) = 0 :=
    bsmReciprocalPde_recipZeroExpSol r ρ m beta k 1 0 (5 / 6) (5 / 6) (by norm_num)
      (by norm_num) hlam hlam (by simp [z]) (by simp [z, m]) (by simp [z])
  have hh_val : h = 1 := by simp [h, z, m, r, beta]
  have hw_eq : w = fun s : ℝ ↦ Real.exp ((5 / 6 : ℝ) * s) := by
    ext s; simp [w, recipZeroExpSol_def]
  have hwd : HasDerivAt w ((5 / 6 : ℝ) * Real.exp ((5 / 6 : ℝ) * 1)) 1 := by
    rw [hw_eq]
    exact (((hasDerivAt_id' (1 : ℝ)).const_mul (5 / 6 : ℝ)).exp).congr_deriv (by ring)
  have hpap_val : recipZeroPaperOde4 ρ beta k w h = (50 / 3 : ℝ) * Real.exp (5 / 6) := by
    have hdiff : recipZeroPaperOde4 ρ beta k w 1 - recipZeroOde4 ρ beta k w 1 =
        2 * (k * beta * (k + beta * ρ - 2 * k * ρ ^ 2) * deriv w 1) := by
      rw [recipZeroPaperOde4_def, recipZeroOde4_def]; ring
    rw [hode 1, sub_zero, hwd.deriv] at hdiff
    rw [hh_val, hdiff]; norm_num [k, beta, ρ]; ring
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hg, by simp [z, m], hode, hpde,
    hpap_val, by rw [hpap_val]; positivity⟩

end Papers.arxiv_2212_12476
