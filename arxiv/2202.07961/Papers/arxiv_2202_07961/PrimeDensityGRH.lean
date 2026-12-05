module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Papers.arxiv_2202_07961.Defs
public import Papers.arxiv_2202_07961.ExplicitFormulaBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv
import TauCeti.NumberTheory.LFunctions.Dirichlet.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Growth
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.LogDeriv
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic

/-!
# Primes in Arithmetic Progressions under GRH (`arXiv:2202.07961`, Theorem `th:prime_density` I)

This module constructs `dirichletStandardLData`, plugging every primitive Dirichlet character
`χ : DirichletCharacter ℂ N` (including `ζ` at `N = 1`) into the Riesz-smoothed explicit formula
engine of `ExplicitFormulaBounds.lean`, and proves Part 1 of Theorem `th:prime_density`
(`corp.tex`, Section 4) of N. Balaji, K. Nosan, M. Shirmohammadi, and J. Worrell,
*"Identity Testing for Radical Expressions"* (`arXiv:2202.07961`).

## Main definitions

- `DirichletRiemannHypothesis`: the Generalized Riemann Hypothesis for all complex Dirichlet
  `L`-functions `DirichletCharacter.LFunction χ` (`N ≥ 1`), covering `riemannZeta` at `N = 1`.
- `dirichletStandardLData`: canonical `StandardLData` record for any primitive Dirichlet character.

## Main results

- `le_two_mul_totient_sq` and `sqrt_div_two_le_totient`: elementary lower bound `√(n / 2) ≤ φ(n)`.
- `sum_vonMangoldt_nonprime_le`: higher prime-power summatory bound `∑_{m ≤ x, ¬m.Prime} Λ(m) ≤
  √x * log x`.
- `prime_density_of_grh`: Part 1 of Theorem `th:prime_density` — under `DirichletRiemannHypothesis`,
  `x / (φ(n) * log x) - c * √x * log x ≤ π_{n,a}(x)` for all `0 < n`, `Nat.Coprime a n`, `x ≥ 2`.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Complex Filter Topology Real ArithmeticFunction
open scoped BigOperators LSeries.notation

namespace Papers.arxiv_2202_07961

/-! ### 1. Dirichlet GRH and `StandardLData` for primitive Dirichlet characters -/

/-- The Generalized Riemann Hypothesis for Dirichlet `L`-functions: for every modulus `N ≥ 1`,
every complex Dirichlet character `χ : DirichletCharacter ℂ N`, and every `s : ℂ` in the open
critical strip `0 < Re s < 1`, `L(s, χ) = 0` implies `Re s = 1 / 2`. Note that at `N = 1`,
`χ.LFunction = riemannZeta`, so this includes the classical Riemann Hypothesis. -/
def DirichletRiemannHypothesis : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- Standard analytic `L`-function record for any primitive Dirichlet character `χ` modulo `N`,
recovering the Riemann zeta function at `N = 1`. -/
noncomputable def dirichletStandardLData {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) : StandardLData where
  data := TauCeti.LFunctions.dirichletData χ hχ
  hasDirichlet := TauCeti.LFunctions.dirichletData_hasDirichletAgreement χ hχ
  hasMeromorphic := TauCeti.LFunctions.dirichletData_hasMeromorphicContinuation χ hχ
  hasFE := TauCeti.LFunctions.dirichletData_hasFunctionalEquation χ hχ
  orderLE_one := TauCeti.LFunctions.dirichletData_entireCompletion_orderLE_one χ hχ
  nonvanishing_re_ge_one := fun _ hs =>
    TauCeti.LFunctions.dirichletData_entireCompletion_ne_zero_of_one_le_re χ hχ hs
  gammaR_mem := fun μ hμ => by
    simp only [TauCeti.LFunctions.dirichletData_gammaR, Multiset.mem_singleton] at hμ
    subst hμ
    split_ifs <;> simp
  gammaC_mem := fun ν hν => by
    simp only [TauCeti.LFunctions.dirichletData_gammaC, Multiset.notMem_zero] at hν
  polarOrder_cases := by
    simp only [TauCeti.LFunctions.dirichletData_polarOrder]
    split_ifs <;> simp
  vonMangoldtCoeff := fun n => χ n * (Λ n : ℂ)
  norm_vonMangoldtCoeff_le := fun n => by
    rw [TauCeti.LFunctions.dirichletData_degree, Nat.cast_one, one_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)
  negLogDerivL_eq_LSeries := fun s hs => by
    have hL_eq : LSeries (↗χ * ↗Λ) s = LSeries (fun n => χ n * (Λ n : ℂ)) s :=
      LSeries_congr (fun _ => by simp [Pi.mul_apply]) s
    rw [← hL_eq, ← neg_neg (LSeries (↗χ * ↗Λ) s), ← χ.logDeriv_LFunction_eq_neg_LSeries hs]
    by_cases hN : N = 1
    · subst hN
      rw [TauCeti.LFunctions.dirichletData_modOne, DirichletCharacter.LFunction_modOne_eq,
        negLogDerivL_eq, TauCeti.LFunctions.riemannZetaData_entireCompletion,
        TauCeti.LFunctions.riemannZetaData_polarPolynomial,
        TauCeti.LFunctions.riemannZetaData_conductor]
      have hlog1 : (Real.log ((1 : PNat) : ℕ) : ℂ) / 2 = 0 := by simp
      have hpol_fun : (fun z : ℂ =>
            ((Polynomial.X : Polynomial ℂ) * (Polynomial.X - 1)).eval z) =
          fun z => z * (z - 1) := by funext z; simp
      have hs0 : s ≠ 0 := fun h => by subst h; simp at hs; linarith
      have hs1 : s ≠ 1 := fun h => by subst h; simp at hs
      have hG_ne : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
      have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
      have hev : TauCeti.LFunctions.zetaEntireCompletion =ᶠ[𝓝 s]
          fun z => (z * (z - 1)) * (Gammaℝ z * riemannZeta z) := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
        have hz0 : z ≠ 0 := fun h => by subst h; simp at hz; linarith
        have hz1 : z ≠ 1 := fun h => by subst h; simp at hz
        have hGz : Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
        rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hz0 hz1,
          riemannZeta_def_of_ne_zero hz0, mul_div_cancel₀ _ hGz]
      have hG_diff : DifferentiableAt ℂ Gammaℝ s := by
        have hGeq : Gammaℝ = fun w => (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) :=
          funext Gammaℝ_def
        rw [hGeq]
        refine (DifferentiableAt.const_cpow (differentiableAt_id.neg.div_const 2)
          (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).mul ?_
        refine (Complex.differentiableAt_Gamma _ fun m => ?_).comp s
          (differentiableAt_id.div_const 2)
        intro h; have := congrArg Complex.re h
        simp only [div_ofNat_re, neg_re, natCast_re] at this
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have hζ_diff : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
      have hld_eq : logDeriv TauCeti.LFunctions.zetaEntireCompletion s =
          logDeriv (fun z : ℂ => z * (z - 1)) s + logDeriv Gammaℝ s + logDeriv riemannZeta s := by
        have hhev : logDeriv TauCeti.LFunctions.zetaEntireCompletion s =
            logDeriv (fun z : ℂ => z * (z - 1) * (Gammaℝ z * riemannZeta z)) s := by
          rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
        rw [hhev,
          logDeriv_fun_mul (f := fun z : ℂ => z * (z - 1))
            (g := fun z : ℂ => Gammaℝ z * riemannZeta z) s
            (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (mul_ne_zero hG_ne hζ_ne)
            (differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1)))
            (hG_diff.mul hζ_diff),
          logDeriv_fun_mul (f := Gammaℝ) (g := riemannZeta) s hG_ne hζ_ne hG_diff hζ_diff]
        ring
      have hgf_eq : TauCeti.LFunctions.riemannZetaData.gammaFactor = Gammaℝ :=
        funext TauCeti.LFunctions.riemannZetaData_gammaFactor
      rw [hpol_fun, hlog1, hgf_eq, hld_eq]
      ring
    · have hne : χ ≠ 1 := mt hχ.eq_one_iff.mp hN
      rw [negLogDerivL_eq, TauCeti.LFunctions.dirichletData_polarPolynomial_of_ne_one χ hχ hne]
      have hcond : ((TauCeti.LFunctions.dirichletData χ hχ).conductor : ℕ) = N := by
        simp [TauCeti.LFunctions.dirichletData_conductor]
      have hpol0 : logDeriv (fun z : ℂ => (1 : Polynomial ℂ).eval z) s = 0 := by
        simp [logDeriv]
      have hgf_eq : (TauCeti.LFunctions.dirichletData χ hχ).gammaFactor = χ.gammaFactor :=
        funext (TauCeti.LFunctions.dirichletData_gammaFactor χ hχ)
      have hL_ne : χ.LFunction s ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (.inl hne) hs.le
      rw [hcond, hpol0, hgf_eq,
        TauCeti.LFunctions.logDeriv_dirichletData_entireCompletion χ hχ hne (by linarith) hL_ne]
      ring

/-- The von Mangoldt coefficients of `dirichletStandardLData χ hχ` are `n ↦ χ n * Λ n`. -/
@[simp]
theorem dirichletStandardLData_vonMangoldtCoeff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (n : ℕ) :
    (dirichletStandardLData χ hχ).vonMangoldtCoeff n = χ n * (Λ n : ℂ) := by
  rfl

/-- The conductor of `dirichletStandardLData χ hχ` equals `N`. -/
@[simp]
theorem dirichletStandardLData_conductor {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) :
    ((dirichletStandardLData χ hχ).data.conductor : ℕ) = N := by
  simp [dirichletStandardLData, TauCeti.LFunctions.dirichletData_conductor]

/-- The degree of `dirichletStandardLData χ hχ` equals `1`. -/
@[simp]
theorem dirichletStandardLData_degree {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) :
    (dirichletStandardLData χ hχ).data.degree = 1 := by
  simp [dirichletStandardLData, TauCeti.LFunctions.dirichletData_degree]

/-- The pole order at `1` of `dirichletStandardLData χ hχ` is `1` when `χ = 1`. -/
theorem dirichletStandardLData_poleOrderAtOne_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (h1 : χ = 1) :
    (dirichletStandardLData χ hχ).poleOrderAtOne = 1 := by
  have hN : N = 1 := hχ.eq_one_iff.mp h1
  simp [StandardLData.poleOrderAtOne_eq, dirichletStandardLData,
    TauCeti.LFunctions.dirichletData_polarOrder, hN]

/-- The pole order at `1` of `dirichletStandardLData χ hχ` is `0` when `χ ≠ 1`. -/
theorem dirichletStandardLData_poleOrderAtOne_ne_one {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    (dirichletStandardLData χ hχ).poleOrderAtOne = 0 := by
  have hN : N ≠ 1 := mt hχ.eq_one_iff.mpr hne
  simp [StandardLData.poleOrderAtOne_eq, dirichletStandardLData,
    TauCeti.LFunctions.dirichletData_polarOrder, hN]

/-- For `s` with `0 < Re s` and `s ≠ 1`, `(dirichletStandardLData χ hχ).data.entireCompletion s = 0`
if and only if `χ.LFunction s = 0`. -/
theorem dirichletStandardLData_entireCompletion_eq_zero_iff {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    (dirichletStandardLData χ hχ).data.entireCompletion s = 0 ↔ χ.LFunction s = 0 := by
  by_cases hN : N = 1
  · subst hN
    have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
    simp only [dirichletStandardLData, TauCeti.LFunctions.dirichletData_modOne,
      TauCeti.LFunctions.riemannZetaData_entireCompletion]
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hs0 hs1,
      DirichletCharacter.LFunction_modOne_eq, riemannZeta_def_of_ne_zero hs0]
    have hmul_ne : s * (s - 1) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
    have hG_ne : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
    rw [mul_eq_zero, or_iff_right hmul_ne, div_eq_zero_iff, or_iff_left hG_ne]
  · have hne : χ ≠ 1 := mt hχ.eq_one_iff.mp hN
    exact TauCeti.LFunctions.dirichletData_entireCompletion_eq_zero_iff χ hχ hne hs

/-- Under `DirichletRiemannHypothesis`, every zero of
`(dirichletStandardLData χ hχ).data.entireCompletion` lies on `Re ρ = 1 / 2`. -/
theorem dirichletStandardLData_re_eq_half (hGRH : DirichletRiemannHypothesis)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) :
    ∀ ρ : ℂ, (dirichletStandardLData χ hχ).data.entireCompletion ρ = 0 → ρ.re = 1 / 2 := by
  intro ρ hρ
  have hstrip := (dirichletStandardLData χ hχ).re_mem_Ioo_of_zero hρ
  by_cases hN : N = 1
  · subst hN
    have hρ0 : ρ ≠ 0 := fun h => by subst h; simp at hstrip
    have hρ1 : ρ ≠ 1 := fun h => by subst h; simp at hstrip
    have hζ0 : riemannZeta ρ = 0 := by
      simp only [dirichletStandardLData, TauCeti.LFunctions.dirichletData_modOne,
        TauCeti.LFunctions.riemannZetaData_entireCompletion] at hρ
      rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hρ0 hρ1] at hρ
      have hc0 : completedRiemannZeta ρ = 0 := by
        rcases mul_eq_zero.mp hρ with h1 | h2
        · exfalso; exact mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1) h1
        · exact h2
      rw [riemannZeta_def_of_ne_zero hρ0, hc0, zero_div]
    exact hGRH 1 χ ρ hstrip.1 hstrip.2 (by rw [DirichletCharacter.LFunction_modOne_eq]; exact hζ0)
  · have hne : χ ≠ 1 := mt hχ.eq_one_iff.mp hN
    have hL0 : χ.LFunction ρ = 0 :=
      (TauCeti.LFunctions.dirichletData_entireCompletion_eq_zero_iff χ hχ hne hstrip.1).mp hρ
    exact hGRH N χ ρ hstrip.1 hstrip.2 hL0

/-! ### 2. Elementary totient, prime-factor, and higher-prime-power bounds -/

/-- For every positive odd integer `m`, `m ≤ m.totient ^ 2`. -/
private lemma le_totient_sq_of_odd {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m) :
    m ≤ m.totient ^ 2 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
      have hp3 : 3 ≤ p := by
        have h2 := hp.two_le
        have hne2 : p ≠ 2 := by
          intro h2'
          subst h2'
          have heven : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 hk.ne')
          exact Nat.not_even_iff_odd.mpr hm_odd heven
        omega
      rw [Nat.totient_prime_pow hp hk]
      have h1 : p ≤ (p - 1) ^ 2 := by zify [hp.one_le]; nlinarith
      have h2 : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := Nat.le_self_pow (by omega) _
      calc p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
        _ ≤ (p ^ (k - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul h2 h1
        _ = (p ^ (k - 1) * (p - 1)) ^ 2 := (mul_pow _ _ 2).symm
  | zero => exact absurd hm_pos (lt_irrefl 0)
  | one => simp
  | coprime a b ha hb hcop iha ihb =>
      have hodd_a : Odd a := (Nat.odd_mul.mp hm_odd).1
      have hodd_b : Odd b := (Nat.odd_mul.mp hm_odd).2
      rw [Nat.totient_mul hcop, mul_pow]
      exact Nat.mul_le_mul (iha (by omega) hodd_a) (ihb (by omega) hodd_b)

/-- Elementary lower bound `n ≤ 2 * φ(n) ^ 2` for every `0 < n`. -/
theorem le_two_mul_totient_sq {n : ℕ} (hn : 0 < n) : n ≤ 2 * n.totient ^ 2 := by
  let k := n.factorization 2
  let m := ordCompl[2] n
  have hm_pos : 0 < m := Nat.ordCompl_pos 2 hn.ne'
  have hm_odd : Odd m := Nat.odd_iff.mpr (by
    have hndvd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
    omega)
  have hmul : 2 ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hcop : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.mpr hm_odd).pow_left k
  have hm_le : m ≤ m.totient ^ 2 := le_totient_sq_of_odd hm_pos hm_odd
  have h2k_le : 2 ^ k ≤ 2 * (2 ^ k).totient ^ 2 := by
    cases k with
    | zero => simp
    | succ j =>
        rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos j)]
        have hsub1 : j + 1 - 1 = j := by omega
        have hsub2 : 2 - 1 = 1 := rfl
        rw [hsub1, hsub2, mul_one, ← pow_mul]
        calc 2 ^ (j + 1) ≤ 2 ^ (j * 2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          _ = 2 * 2 ^ (j * 2) := by rw [pow_succ']
  rw [← hmul, Nat.totient_mul hcop, mul_pow]
  exact (Nat.mul_le_mul h2k_le hm_le).trans_eq (by ring)

/-- Real square-root form `√(n / 2) ≤ φ(n)` for every `0 < n`. -/
theorem sqrt_div_two_le_totient {n : ℕ} (hn : 0 < n) :
    Real.sqrt ((n : ℝ) / 2) ≤ (n.totient : ℝ) := by
  rw [Real.sqrt_le_iff]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have hnat : (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by exact_mod_cast le_two_mul_totient_sq hn
  linarith

/-- Sum of `log p` over prime divisors of `n` is at most `log n`. -/
private lemma sum_log_primeFactors_le_log {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ n.primeFactors, Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
  have hprod_pos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hprod_le : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hlog : ∑ p ∈ n.primeFactors, Real.log (p : ℝ) =
      Real.log (∏ p ∈ n.primeFactors, (p : ℝ)) := by
    rw [Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero]
  rw [hlog, ← Nat.cast_prod]
  exact Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (Nat.cast_le.mpr hprod_le)

/-- Sum of `Λ(m)` over non-coprime `m ≤ u` is at most `2 * log n * log u` for `u ≥ 2`, `n ≥ 1`. -/
theorem sum_vonMangoldt_not_coprime_le {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 2 ≤ u) :
    ∑ m ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun m => ¬ Nat.Coprime m n), Λ m ≤
      2 * Real.log (n : ℝ) * Real.log u := by
  have hu_pos : 0 < u := by linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℕ := ⌊Real.log u / Real.log 2⌋₊
  have hK_le : (K : ℝ) ≤ 2 * Real.log u := by
    have h1 : (K : ℝ) ≤ Real.log u / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)
    have h2 : Real.log u / Real.log 2 ≤ 2 * Real.log u := by
      rw [div_le_iff₀ hlog2_pos]
      have : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
      nlinarith
    linarith
  -- Every `m` with `Λ m ≠ 0` and `¬ Coprime m n` is `p ^ k` for `p ∈ n.primeFactors`, `1 ≤ k ≤ K`.
  let S : Finset (ℕ × ℕ) := n.primeFactors ×ˢ Finset.Icc 1 K
  have hsub : ((Finset.Icc 1 ⌊u⌋₊).filter fun m => ¬ Nat.Coprime m n ∧ Λ m ≠ 0) ⊆
      S.image fun pk => pk.1 ^ pk.2 := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    have hpp : IsPrimePow m := by
      by_contra hnp
      exact hm.2.2 (vonMangoldt_eq_zero_iff.mpr hnp)
    rcases (isPrimePow_nat_iff m).mp hpp with ⟨p, k, hp, hk, rfl⟩
    have hpdvd : p ∣ n := by
      by_contra hnd
      exact hm.2.1 ((hp.coprime_iff_not_dvd.mpr hnd).pow_left k)
    have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hn.ne'⟩
    have h2k_le : (2 : ℝ) ^ k ≤ u := by
      have h1 : (2 : ℕ) ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      have h2 : ((p ^ k : ℕ) : ℝ) ≤ u := (Nat.cast_le.mpr hm.1.2).trans (Nat.floor_le hu_pos.le)
      have h1r : (2 : ℝ) ^ k ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hk_le : k ≤ K := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hlog2_pos]
      have hlog_pow : (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := (Real.log_pow 2 k).symm
      rw [hlog_pow]
      exact Real.log_le_log (by positivity) h2k_le
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨hp_mem, Finset.mem_Icc.mpr ⟨hk,
      hk_le⟩⟩,
      rfl⟩
  have hfilt_eq :
      ∑ m ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun m => ¬ Nat.Coprime m n), Λ m =
        ∑ m ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun m => ¬ Nat.Coprime m n ∧ Λ m ≠ 0), Λ m := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h1 : ¬ Nat.Coprime m n <;> by_cases h2 : Λ m = 0 <;> simp [h1, h2]
  rw [hfilt_eq]
  calc ∑ m ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun m => ¬ Nat.Coprime m n ∧ Λ m ≠ 0), Λ m
      ≤ ∑ m ∈ S.image (fun pk => pk.1 ^ pk.2), Λ m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => vonMangoldt_nonneg
    _ ≤ ∑ pk ∈ S, Λ (pk.1 ^ pk.2) := Finset.sum_image_le_of_nonneg fun _ _ => vonMangoldt_nonneg
    _ = ∑ p ∈ n.primeFactors, ∑ k ∈ Finset.Icc 1 K, Λ (p ^ k) := Finset.sum_product _ _ _
    _ = ∑ p ∈ n.primeFactors, ∑ _k ∈ Finset.Icc 1 K, Real.log (p : ℝ) := by
        refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun k hk => ?_
        exact vonMangoldt_apply_pow (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1) |>.trans
          (vonMangoldt_apply_prime (Nat.prime_of_mem_primeFactors hp))
    _ = (K : ℝ) * ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          ← Finset.mul_sum]
    _ ≤ (2 * Real.log u) * Real.log (n : ℝ) :=
        mul_le_mul hK_le (sum_log_primeFactors_le_log hn)
          (Finset.sum_nonneg fun p hp => Real.log_nonneg (by
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
          (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ u)])
    _ = 2 * Real.log (n : ℝ) * Real.log u := by ring

/-- Higher prime-power summatory bound: `∑_{m ≤ x, ¬m.Prime} Λ(m) ≤ √x * log x` for all `x ≥ 1`. -/
theorem sum_vonMangoldt_nonprime_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => ¬ m.Prime), Λ m ≤ Real.sqrt x * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  let P : Finset ℕ := (Finset.Icc 1 ⌊Real.sqrt x⌋₊).filter Nat.Prime
  -- Map each non-prime prime power `p ^ k ≤ x` (`k ≥ 2`) to `p ∈ P`.
  let F : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter fun m => ¬ m.Prime ∧ Λ m ≠ 0
  have hfilt_eq :
      ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => ¬ m.Prime), Λ m = ∑ m ∈ F, Λ m := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h1 : ¬ m.Prime <;> by_cases h2 : Λ m = 0 <;> simp [h1, h2]
  rw [hfilt_eq]
  have hmap : ∀ m ∈ F, m.minFac ∈ P := by
    intro m hm
    simp only [F, Finset.mem_filter, Finset.mem_Icc] at hm
    have hpp : IsPrimePow m := by by_contra h; exact hm.2.2 (vonMangoldt_eq_zero_iff.mpr h)
    rcases (isPrimePow_nat_iff m).mp hpp with ⟨p, k, hp, hk, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; simp [hp] at hm
    have hmf : (p ^ k).minFac = p := by
      have hne1 : p ^ k ≠ 1 := (Nat.one_lt_pow hk.ne' hp.one_lt).ne'
      have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
      exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp (hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k)))
    rw [hmf]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, Nat.le_floor ?_⟩, hp⟩
    rw [Real.le_sqrt (Nat.cast_nonneg _) hx0.le]
    have hpsq : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
    have hle_x : ((p ^ k : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr hm.1.2).trans (Nat.floor_le hx0.le)
    have hpsq_r : (p : ℝ) ^ 2 ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hpsq
    linarith
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hfib_le : ∀ p ∈ P, ∑ m ∈ F.filter (fun m => m.minFac = p), Λ m ≤ Real.log x := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
    set K : ℕ := ⌊Real.log x / Real.log (p : ℝ)⌋₊
    have hsub : F.filter (fun m => m.minFac = p) ⊆ (Finset.Icc 1 K).image (fun k => p ^ k) := by
      intro m hm
      simp only [Finset.mem_filter, F, Finset.mem_Icc] at hm
      have hpp : IsPrimePow m := by by_contra h; exact hm.1.2.2 (vonMangoldt_eq_zero_iff.mpr h)
      rcases (isPrimePow_nat_iff m).mp hpp with ⟨q, k, hq, hk, rfl⟩
      have hqp : q = p := by
        have hne1 : q ^ k ≠ 1 := (Nat.one_lt_pow hk.ne' hq.one_lt).ne'
        have hmp : (q ^ k).minFac.Prime := Nat.minFac_prime hne1
        have hmf := (Nat.prime_dvd_prime_iff_eq hmp hq).mp
          (hmp.dvd_of_dvd_pow (Nat.minFac_dvd (q ^ k)))
        exact hmf.symm.trans hm.2
      subst hqp
      have hk_le : k ≤ K := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ hlogp_pos]
        have hle_x : ((q ^ k : ℕ) : ℝ) ≤ x :=
          (Nat.cast_le.mpr hm.1.1.2).trans (Nat.floor_le hx0.le)
        rw [← Real.log_pow, ← Nat.cast_pow]
        exact Real.log_le_log (Nat.cast_pos.mpr (pow_pos hq.pos k)) hle_x
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hk_le⟩, rfl⟩
    calc ∑ m ∈ F.filter (fun m => m.minFac = p), Λ m
        ≤ ∑ m ∈ (Finset.Icc 1 K).image (fun k => p ^ k), Λ m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => vonMangoldt_nonneg
      _ ≤ ∑ k ∈ Finset.Icc 1 K, Λ (p ^ k) :=
          Finset.sum_image_le_of_nonneg fun _ _ => vonMangoldt_nonneg
      _ = ∑ _k ∈ Finset.Icc 1 K, Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [vonMangoldt_apply_pow (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1),
            vonMangoldt_apply_prime hp_prime]
      _ = (K : ℝ) * Real.log (p : ℝ) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (Real.log x / Real.log (p : ℝ)) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right
            (Nat.floor_le (div_nonneg hlogx_nn hlogp_pos.le)) hlogp_pos.le
      _ = Real.log x := div_mul_cancel₀ _ hlogp_pos.ne'
  calc ∑ p ∈ P, ∑ m ∈ F.filter (fun m => m.minFac = p), Λ m
      ≤ ∑ _p ∈ P, Real.log x := Finset.sum_le_sum hfib_le
    _ = (P.card : ℝ) * Real.log x := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt x * Real.log x := by
        refine mul_le_mul_of_nonneg_right ?_ hlogx_nn
        have hcard : P.card ≤ ⌊Real.sqrt x⌋₊ := by
          calc P.card ≤ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).card := Finset.card_filter_le _ _
            _ = ⌊Real.sqrt x⌋₊ := by simp
        exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (Real.sqrt_nonneg x))

/-- Bound on a finite difference `(rieszPsi1C d u - rieszPsi1C d y) / (u - y)` by the `ℓ¹` sum
`∑_{1 ≤ m ≤ u} ‖d m‖`. -/
private lemma norm_rieszPsi1C_sub_div_le (d : ℕ → ℂ) {y u : ℝ} (hy : 0 ≤ y) (hyu : y < u) :
    ‖(rieszPsi1C d u - rieszPsi1C d y) / ((u - y : ℝ) : ℂ)‖ ≤
      ∑ m ∈ Finset.Icc 1 ⌊u⌋₊, ‖d m‖ := by
  have hh : 0 < u - y := sub_pos.mpr hyu
  have hsub : Finset.Icc 1 ⌊y⌋₊ ⊆ Finset.Icc 1 ⌊u⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono hyu.le)
  have hy_eq : rieszPsi1C d y = ∑ m ∈ Finset.Icc 1 ⌊u⌋₊,
      if m ≤ ⌊y⌋₊ then d m * ((y : ℂ) - (m : ℂ)) else 0 := by
    rw [rieszPsi1C_eq_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun hm => ⟨⟨hm.1, (Finset.mem_Icc.mp (hsub (Finset.mem_Icc.mpr hm))).2⟩, hm.2⟩,
      fun hm => ⟨hm.1.1, hm.2⟩⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, div_le_iff₀ hh]
  rw [hy_eq, rieszPsi1C_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  have hm_le_u : (m : ℝ) ≤ u := (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans
    (Nat.floor_le (by linarith))
  split_ifs with hle
  · have : d m * ((u : ℂ) - m) - d m * ((y : ℂ) - m) = d m * ((u - y : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  · rw [sub_zero, norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hy_lt_m : y < (m : ℝ) := by
      by_contra hcon; push Not at hcon; exact hle (Nat.le_floor hcon)
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

/-! ### 3. Theorem `th:prime_density` Part 1 (GRH lower bound for `π_{n,a}(x)`) -/

/-- **Theorem `th:prime_density`, Part 1 (`corp.tex`)**: there exists an absolute constant `c > 0`
such that under `DirichletRiemannHypothesis`, for every modulus `n ≥ 1`, every `a` coprime to `n`,
and every real `x ≥ 2`, `x / (φ(n) * log x) - c * √x * log x ≤ π_{n,a}(x)`. -/
theorem prime_density_of_grh :
    ∃ c : ℝ, 0 < c ∧ ∀ (_ : DirichletRiemannHypothesis) (n a : ℕ),
      0 < n → Nat.Coprime a n → ∀ x : ℝ, 2 ≤ x →
        x / ((n.totient : ℝ) * Real.log x) - c * Real.sqrt x * Real.log x ≤
          (primesInAPCount n a x : ℝ) := by
  obtain ⟨C_ef, hCef_pos, hCef⟩ := StandardLData.exists_rieszPsi1_diff_bound_of_re_eq_half
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  set c : ℝ := max (max (4 * Real.sqrt 2) (16 / Real.log 2 ^ 2)) (2 * C_ef + 16)
  refine ⟨c, by positivity, fun hGRH n a hn hcop x hx2 => ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2_pos.trans_le hlogx_ge
  have hphi_pos : (0 : ℝ) < (n.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hphi_ge1 : (1 : ℝ) ≤ (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt x := by rw [Real.one_le_sqrt]; linarith
  -- Case 1: small `x < 4` or large modulus `n ≥ x`. In both cases the RHS lower bound is `≤ 0`.
  by_cases hx4 : x < 4
  · have h1 : x / ((n.totient : ℝ) * Real.log x) ≤ 4 / Real.log 2 := by
      have hden : Real.log 2 ≤ (n.totient : ℝ) * Real.log x := by nlinarith
      exact (div_le_div₀ (by linarith) hx4.le hlog2_pos hden)
    have h2 : 4 / Real.log 2 ≤ (16 / Real.log 2 ^ 2) * Real.sqrt x * Real.log x := by
      calc 4 / Real.log 2 ≤ 16 / Real.log 2 :=
            div_le_div_of_nonneg_right (by norm_num) hlog2_pos.le
        _ = (16 / Real.log 2 ^ 2) * 1 * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (16 / Real.log 2 ^ 2) * Real.sqrt x * Real.log x :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_ge1 (by positivity)) hlogx_ge
              hlog2_pos.le (by positivity)
    have hc_ge : 16 / Real.log 2 ^ 2 ≤ c := (le_max_right _ _).trans (le_max_left _ _)
    have h3 : (16 / Real.log 2 ^ 2) * Real.sqrt x * Real.log x ≤
        c * Real.sqrt x * Real.log x := by gcongr
    have hnn : (0 : ℝ) ≤ (primesInAPCount n a x : ℝ) := Nat.cast_nonneg _
    linarith
  push Not at hx4
  rcases le_or_gt x (n : ℝ) with hxn | hnx
  · have hphi_ge : Real.sqrt (x / 2) ≤ (n.totient : ℝ) :=
      (Real.sqrt_le_sqrt (by linarith)).trans (sqrt_div_two_le_totient hn)
    have hsqrt_x2 : Real.sqrt (x / 2) = Real.sqrt x / Real.sqrt 2 := Real.sqrt_div hx_pos.le 2
    have hterm_le : x / ((n.totient : ℝ) * Real.log x) ≤ c * Real.sqrt x * Real.log x := by
      have hc1 : 4 * Real.sqrt 2 ≤ c := (le_max_left _ _).trans (le_max_left _ _)
      have h1 : x / ((n.totient : ℝ) * Real.log x) ≤
          x / (Real.sqrt (x / 2) * Real.log x) := by gcongr
      have h2 : x / (Real.sqrt (x / 2) * Real.log x) =
          Real.sqrt 2 * Real.sqrt x / Real.log x := by
        rw [hsqrt_x2]
        have hsx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
        have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hsx_ne, hs2_ne, hlogx_pos.ne']
        nlinarith [Real.mul_self_sqrt hx_pos.le]
      have h3 : Real.sqrt 2 * Real.sqrt x / Real.log x ≤
          4 * Real.sqrt 2 * Real.sqrt x * Real.log x := by
        rw [div_le_iff₀ hlogx_pos]
        have : Real.sqrt 2 * Real.sqrt x * 1 ≤
            Real.sqrt 2 * Real.sqrt x * (4 * (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        linarith
      calc x / ((n.totient : ℝ) * Real.log x)
          ≤ 4 * Real.sqrt 2 * Real.sqrt x * Real.log x := (h1.trans_eq h2).trans h3
        _ ≤ c * Real.sqrt x * Real.log x := by gcongr
    have hnn : (0 : ℝ) ≤ (primesInAPCount n a x : ℝ) := Nat.cast_nonneg _
    linarith
  -- Case 2: `4 ≤ x` and `n < x`. Apply Riesz backward difference + character orthogonality.
  · classical
    have : NeZero n := ⟨hn.ne'⟩
    have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hsqx_ge2 : (2 : ℝ) ≤ Real.sqrt x := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hx4
    have hsqx_le_half : Real.sqrt x ≤ x / 2 := by
      nlinarith [Real.sq_sqrt hx_pos.le]
    have hy_ge2 : (2 : ℝ) ≤ x - Real.sqrt x := by linarith
    have hlogx_ge1 : (1 : ℝ) ≤ Real.log x := by
      have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) this
    have hlogn_le : Real.log (n : ℝ) ≤ Real.log x :=
      Real.log_le_log (Nat.cast_pos.mpr hn) hnx.le
    let apΛ : ℕ → ℝ := fun m => if m ≡ a [MOD n] then Λ m else 0
    have hapΛ_nn : ∀ m, 0 ≤ apΛ m := fun m => by
      dsimp only [apΛ]; split_ifs <;> [exact vonMangoldt_nonneg; exact le_rfl]
    -- Character orthogonality identity for `rieszPsi1 apΛ u`.
    have ha_unit : IsUnit (a : ZMod n) := (ZMod.isUnit_iff_coprime a n).mpr hcop
    have horth : ∀ u : ℝ, ((n.totient : ℝ) * rieszPsi1 apΛ u : ℂ) =
        ∑ χ : DirichletCharacter ℂ n,
          χ (a : ZMod n)⁻¹ * rieszPsi1C (fun m => χ m * (Λ m : ℂ)) u := by
      intro u
      rw [rieszPsi1_eq_sum]
      simp_rw [rieszPsi1C_eq_sum]
      calc ((n.totient : ℝ) * ∑ m ∈ Finset.Icc 1 ⌊u⌋₊, apΛ m * (u - m) : ℂ)
          = ∑ m ∈ Finset.Icc 1 ⌊u⌋₊,
              (Λ m : ℂ) * ((u : ℂ) - m) *
                (if (a : ZMod n) = (m : ZMod n) then (n.totient : ℂ) else 0) := by
              push_cast; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              have hiff : (a : ZMod n) = (m : ZMod n) ↔ m ≡ a [MOD n] := by
                rw [ZMod.natCast_eq_natCast_iff]; exact Nat.ModEq.comm
              dsimp only [apΛ]
              by_cases h : m ≡ a [MOD n]
              · simp only [h, ↓reduceIte, hiff.mpr h]; ring
              · simp [h, mt hiff.mp h]
        _ = ∑ m ∈ Finset.Icc 1 ⌊u⌋₊, (Λ m : ℂ) * ((u : ℂ) - m) *
              ∑ χ : DirichletCharacter ℂ n, χ (a : ZMod n)⁻¹ * χ m := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [(DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha_unit (m : ZMod n)).symm]
        _ = ∑ m ∈ Finset.Icc 1 ⌊u⌋₊, ∑ χ : DirichletCharacter ℂ n,
              χ (a : ZMod n)⁻¹ * (χ m * (Λ m : ℂ) * ((u : ℂ) - m)) := by
              refine Finset.sum_congr rfl fun m _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ χ : DirichletCharacter ℂ n,
              χ (a : ZMod n)⁻¹ * ∑ m ∈ Finset.Icc 1 ⌊u⌋₊, χ m * (Λ m : ℂ) * ((u : ℂ) - m) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    -- Per-character backward Riesz difference bound via primitive character +
    -- `ExplicitFormulaBounds`.
    have hchar_bd : ∀ χ : DirichletCharacter ℂ n,
        ‖(rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x -
            rieszPsi1C (fun m => χ m * (Λ m : ℂ)) (x - Real.sqrt x)) / (Real.sqrt x : ℂ) -
          (if χ = 1 then (x : ℂ) else 0)‖ ≤
          (2 * C_ef + 8) * Real.sqrt x * (Real.log x) ^ 2 := by
      intro χ
      have hq_pos : 0 < χ.conductor :=
        Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hn
      have : NeZero χ.conductor := ⟨hq_pos.ne'⟩
      let χ' := χ.primitiveCharacter
      have hprim : χ'.IsPrimitive := χ.primitiveCharacter_isPrimitive
      let Lχ := dirichletStandardLData χ' hprim
      have hRH := dirichletStandardLData_re_eq_half hGRH χ' hprim
      have hmain := hCef Lχ hRH hx4 (by linarith) le_rfl (by ring : x - (x - Real.sqrt x) =
        Real.sqrt x)
      have hpo_eq : (Lχ.poleOrderAtOne : ℂ) * (x : ℂ) = if χ = 1 then (x : ℂ) else 0 := by
        simp only [Lχ, StandardLData.poleOrderAtOne_eq, dirichletStandardLData,
          TauCeti.LFunctions.dirichletData_polarOrder]
        by_cases h1 : χ = 1
        · have hq1 : χ.conductor = 1 := χ.eq_one_iff_conductor_eq_one.mp h1
          rw [hq1]
          simp [h1]
        · have hq1 : χ.conductor ≠ 1 := mt χ.eq_one_iff_conductor_eq_one.mpr h1
          simp only [hq1, h1, ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_mul]
      rw [hpo_eq] at hmain
      have hlogq_le : Real.log (Lχ.data.conductor : ℕ) ≤ Real.log x := by
        have hq_le : χ.conductor ≤ n := Nat.le_of_dvd hn χ.conductor_dvd_level
        have hce : (Lχ.data.conductor : ℕ) = χ.conductor := by
          simp [Lχ, dirichletStandardLData]
        rw [hce]
        exact (Real.log_le_log (Nat.cast_pos.mpr hq_pos) (Nat.cast_le.mpr hq_le)).trans hlogn_le
      have hdeg1 : (Lχ.data.degree : ℝ) = 1 := by simp [Lχ, dirichletStandardLData]
      have hmain_le :
          ‖(rieszPsi1C (fun m => χ' m * (Λ m : ℂ)) x -
              rieszPsi1C (fun m => χ' m * (Λ m : ℂ)) (x - Real.sqrt x)) / (Real.sqrt x : ℂ) -
            (if χ = 1 then (x : ℂ) else 0)‖ ≤
            2 * C_ef * Real.sqrt x * (Real.log x) ^ 2 := by
        refine hmain.trans ?_
        rw [hdeg1, one_mul]
        have h1 : Real.log (Lχ.data.conductor : ℕ) + Real.log x ≤ 2 * Real.log x := by linarith
        calc C_ef * Real.sqrt x * Real.log x * (Real.log (Lχ.data.conductor : ℕ) + Real.log x)
            ≤ C_ef * Real.sqrt x * Real.log x * (2 * Real.log x) := by gcongr
          _ = 2 * C_ef * Real.sqrt x * (Real.log x) ^ 2 := by ring
      -- Difference between `χ` and `χ'` at non-coprime indices `m`.
      let d : ℕ → ℂ := fun m => (χ m - χ' m) * (Λ m : ℂ)
      have hdiff_split :
          (rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x -
            rieszPsi1C (fun m => χ m * (Λ m : ℂ)) (x - Real.sqrt x)) / (Real.sqrt x : ℂ) -
          (rieszPsi1C (fun m => χ' m * (Λ m : ℂ)) x -
            rieszPsi1C (fun m => χ' m * (Λ m : ℂ)) (x - Real.sqrt x)) / (Real.sqrt x : ℂ) =
          (rieszPsi1C d x - rieszPsi1C d (x - Real.sqrt x)) / ((x - (x -
            Real.sqrt x) : ℝ) : ℂ) := by
        have hlin : ∀ u : ℝ,
            rieszPsi1C (fun m => χ m * (Λ m : ℂ)) u - rieszPsi1C (fun m => χ' m * (Λ m : ℂ)) u =
              rieszPsi1C d u := fun u => by
          rw [rieszPsi1C_eq_sum, rieszPsi1C_eq_sum, rieszPsi1C_eq_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun m _ => by dsimp only [d]; ring
        have hsq_eq : ((x - (x - Real.sqrt x) : ℝ) : ℂ) = (Real.sqrt x : ℂ) := by
          congr 1; ring
        rw [hsq_eq, ← sub_div,
          show (rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x -
              rieszPsi1C (fun m => χ m * (Λ m : ℂ)) (x - Real.sqrt x)) -
            (rieszPsi1C (fun m => χ' m * (Λ m : ℂ)) x -
              rieszPsi1C (fun m => χ' m * (Λ m : ℂ)) (x - Real.sqrt x)) =
            (rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x - rieszPsi1C (fun m => χ' m * (Λ m : ℂ)) x) -
            (rieszPsi1C (fun m => χ m * (Λ m : ℂ)) (x - Real.sqrt x) -
              rieszPsi1C (fun m => χ' m * (Λ m : ℂ)) (x - Real.sqrt x)) by ring,
          hlin x, hlin (x - Real.sqrt x)]
      have hdiff_le :
          ‖(rieszPsi1C d x - rieszPsi1C d (x - Real.sqrt x)) / ((x - (x - Real.sqrt x) : ℝ) : ℂ)‖ ≤
            8 * Real.sqrt x * (Real.log x) ^ 2 := by
        have h1 := norm_rieszPsi1C_sub_div_le d (by linarith) (by linarith : x - Real.sqrt x < x)
        have hsum_d : ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ‖d m‖ ≤ 4 * Real.log (n : ℝ) * Real.log x := by
          have hpt : ∀ m ∈ Finset.Icc 1 ⌊x⌋₊,
              ‖d m‖ ≤ if ¬ Nat.Coprime m n then 2 * Λ m else 0 := fun m _ => by
            dsimp only [d]
            split_ifs with hc
            · have hcopZ : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
              have heq := χ.primitiveCharacter_apply_of_isCoprime hcopZ
              simp only [Int.cast_natCast] at heq
              rw [show χ' (m : ZMod χ.conductor) = χ (m : ZMod n) from heq, sub_self, zero_mul,
                norm_zero]
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
              have h2 : ‖χ m - χ' m‖ ≤ 2 := by
                have hc1 := χ.norm_le_one (m : ZMod n)
                have hc2 := χ'.norm_le_one (m : ZMod χ.conductor)
                linarith [norm_sub_le (χ m) (χ' m)]
              exact mul_le_mul_of_nonneg_right h2 vonMangoldt_nonneg
          calc ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ‖d m‖
              ≤ ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, (if ¬ Nat.Coprime m n then 2 * Λ m else 0) :=
                Finset.sum_le_sum hpt
            _ = 2 * ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => ¬ Nat.Coprime m n), Λ m := by
                rw [Finset.mul_sum, Finset.sum_filter]
            _ ≤ 2 * (2 * Real.log (n : ℝ) * Real.log x) :=
                mul_le_mul_of_nonneg_left (sum_vonMangoldt_not_coprime_le hn hx2) (by norm_num)
            _ = 4 * Real.log (n : ℝ) * Real.log x := by ring
        have h4 : 4 * Real.log (n : ℝ) * Real.log x ≤ 8 * Real.sqrt x * (Real.log x) ^ 2 := by
          have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
          have h1' : Real.log (n : ℝ) * Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (Real.log x)]
        linarith
      have htri := norm_add_le
        ((rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x -
            rieszPsi1C (fun m => χ m * (Λ m : ℂ)) (x - Real.sqrt x)) / (Real.sqrt x : ℂ) -
          (rieszPsi1C (fun m => χ' m * (Λ m : ℂ)) x -
            rieszPsi1C (fun m => χ' m * (Λ m : ℂ)) (x - Real.sqrt x)) / (Real.sqrt x : ℂ))
        ((rieszPsi1C (fun m => χ' m * (Λ m : ℂ)) x -
            rieszPsi1C (fun m => χ' m * (Λ m : ℂ)) (x - Real.sqrt x)) / (Real.sqrt x : ℂ) -
          (if χ = 1 then (x : ℂ) else 0))
      rw [hdiff_split] at htri
      have heq_sub :
          ((rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x -
              rieszPsi1C (fun m => χ m * (Λ m : ℂ)) (x - Real.sqrt x)) / (Real.sqrt x : ℂ) -
            (rieszPsi1C (fun m => χ' m * (Λ m : ℂ)) x -
              rieszPsi1C (fun m => χ' m * (Λ m : ℂ)) (x - Real.sqrt x)) / (Real.sqrt x : ℂ)) +
          ((rieszPsi1C (fun m => χ' m * (Λ m : ℂ)) x -
              rieszPsi1C (fun m => χ' m * (Λ m : ℂ)) (x - Real.sqrt x)) / (Real.sqrt x : ℂ) -
            (if χ = 1 then (x : ℂ) else 0)) =
          (rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x -
            rieszPsi1C (fun m => χ m * (Λ m : ℂ)) (x - Real.sqrt x)) / (Real.sqrt x : ℂ) -
          (if χ = 1 then (x : ℂ) else 0) := by ring
      rw [← hdiff_split, heq_sub, hdiff_split] at htri
      linarith
    -- Combine all `φ(n)` characters to lower-bound the backward difference of `rieszPsi1 apΛ`.
    have hcard_char : (Finset.univ : Finset (DirichletCharacter ℂ n)).card = n.totient := by
      have h1 := DirichletCharacter.sum_characters_eq (R := ℂ) (1 : ZMod n)
      simp only [map_one, Finset.sum_const, nsmul_eq_mul, mul_one, ↓reduceIte] at h1
      exact_mod_cast h1
    have hdiff_id :
        (((n.totient : ℝ) * ((rieszPsi1 apΛ x - rieszPsi1 apΛ (x - Real.sqrt x)) / Real.sqrt x) -
            x : ℝ) : ℂ) =
          ∑ χ : DirichletCharacter ℂ n,
            χ (a : ZMod n)⁻¹ *
              ((rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x -
                  rieszPsi1C (fun m => χ m * (Λ m : ℂ)) (x - Real.sqrt x)) / (Real.sqrt x : ℂ) -
                (if χ = 1 then (x : ℂ) else 0)) := by
      have h1_sum : ∑ χ : DirichletCharacter ℂ n,
            χ (a : ZMod n)⁻¹ * (if χ = 1 then (x : ℂ) else 0) = (x : ℂ) := by
        rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ n)
          (fun χ _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
        have ha_inv : IsUnit (a : ZMod n)⁻¹ :=
          isUnit_iff_exists_inv.mpr ⟨(a : ZMod n), ZMod.inv_mul_of_unit _ ha_unit⟩
        simp [MulChar.one_apply ha_inv]
      have h2_sum :
          ∑ χ : DirichletCharacter ℂ n,
            χ (a : ZMod n)⁻¹ *
              ((rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x -
                  rieszPsi1C (fun m => χ m * (Λ m : ℂ)) (x - Real.sqrt x)) / (Real.sqrt x : ℂ)) =
          (((n.totient : ℝ) * ((rieszPsi1 apΛ x - rieszPsi1 apΛ (x - Real.sqrt x)) /
            Real.sqrt x) : ℝ) : ℂ) := by
        have hstep :
            ∑ χ : DirichletCharacter ℂ n,
              χ (a : ZMod n)⁻¹ *
                ((rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x -
                    rieszPsi1C (fun m => χ m * (Λ m : ℂ)) (x - Real.sqrt x)) / (Real.sqrt x : ℂ)) =
            ((∑ χ : DirichletCharacter ℂ n,
                χ (a : ZMod n)⁻¹ * rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x) -
              (∑ χ : DirichletCharacter ℂ n,
                χ (a : ZMod n)⁻¹ * rieszPsi1C (fun m => χ m * (Λ m : ℂ)) (x - Real.sqrt x))) /
              (Real.sqrt x : ℂ) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun χ _ => by ring
        rw [hstep, ← horth x, ← horth (x - Real.sqrt x)]
        push_cast; ring
      calc (((n.totient : ℝ) * ((rieszPsi1 apΛ x - rieszPsi1 apΛ (x - Real.sqrt x)) / Real.sqrt x) -
              x : ℝ) : ℂ)
          = (((n.totient : ℝ) * ((rieszPsi1 apΛ x - rieszPsi1 apΛ (x - Real.sqrt x)) /
              Real.sqrt x) : ℝ) : ℂ) - (x : ℂ) := by push_cast; ring
        _ = (∑ χ : DirichletCharacter ℂ n,
              χ (a : ZMod n)⁻¹ *
                ((rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x -
                    rieszPsi1C (fun m => χ m * (Λ m : ℂ)) (x - Real.sqrt x)) / (Real.sqrt x : ℂ))) -
            (∑ χ : DirichletCharacter ℂ n,
              χ (a : ZMod n)⁻¹ * (if χ = 1 then (x : ℂ) else 0)) := by rw [h2_sum, h1_sum]
        _ = _ := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun χ _ => by ring
    have herr_bd :
        |(n.totient : ℝ) * ((rieszPsi1 apΛ x - rieszPsi1 apΛ (x - Real.sqrt x)) / Real.sqrt x) -
            x| ≤
          (n.totient : ℝ) * ((2 * C_ef + 8) * Real.sqrt x * (Real.log x) ^ 2) := by
      have h1 : ‖(((n.totient : ℝ) * ((rieszPsi1 apΛ x - rieszPsi1 apΛ (x - Real.sqrt x)) /
          Real.sqrt x) - x : ℝ) : ℂ)‖ =
          |(n.totient : ℝ) * ((rieszPsi1 apΛ x - rieszPsi1 apΛ (x - Real.sqrt x)) / Real.sqrt x) -
            x| := by rw [Complex.norm_real, Real.norm_eq_abs]
      rw [← h1, hdiff_id]
      calc ‖∑ χ : DirichletCharacter ℂ n, _‖
          ≤ ∑ χ : DirichletCharacter ℂ n,
              ‖χ (a : ZMod n)⁻¹ *
                ((rieszPsi1C (fun m => χ m * (Λ m : ℂ)) x -
                    rieszPsi1C (fun m => χ m * (Λ m : ℂ)) (x - Real.sqrt x)) / (Real.sqrt x : ℂ) -
                  (if χ = 1 then (x : ℂ) else 0))‖ := norm_sum_le _ _
        _ ≤ ∑ _χ : DirichletCharacter ℂ n, (2 * C_ef + 8) * Real.sqrt x * (Real.log x) ^ 2 := by
            refine Finset.sum_le_sum fun χ _ => ?_
            rw [norm_mul]
            exact (mul_le_mul (χ.norm_le_one _) (hchar_bd χ) (norm_nonneg _) zero_le_one).trans
              (by rw [one_mul])
        _ = (n.totient : ℝ) * ((2 * C_ef + 8) * Real.sqrt x * (Real.log x) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_char]
    -- Step from `rieszPsi1` backward difference → `summatory apΛ x` → primes in AP → `π_{n,a}(x)`.
    have hpsi_lower :
        x / (n.totient : ℝ) - (2 * C_ef + 8) * Real.sqrt x * (Real.log x) ^ 2 ≤
          summatory apΛ x := by
      have h1 := (abs_le.mp herr_bd).1
      have h2 : x / (n.totient : ℝ) - (2 * C_ef + 8) * Real.sqrt x * (Real.log x) ^ 2 ≤
          (rieszPsi1 apΛ x - rieszPsi1 apΛ (x - Real.sqrt x)) / Real.sqrt x := by
        have hdiv := div_le_div_of_nonneg_right
          (show x - (n.totient : ℝ) * ((2 * C_ef + 8) * Real.sqrt x * (Real.log x) ^ 2) ≤
            (n.totient : ℝ) * ((rieszPsi1 apΛ x - rieszPsi1 apΛ (x - Real.sqrt x)) / Real.sqrt x)
            by linarith) hphi_pos.le
        rw [mul_div_cancel_left₀ _ hphi_pos.ne'] at hdiv
        have hsub : (x - (n.totient : ℝ) * ((2 * C_ef + 8) * Real.sqrt x * (Real.log x) ^ 2)) /
            (n.totient : ℝ) =
            x / (n.totient : ℝ) - (2 * C_ef + 8) * Real.sqrt x * (Real.log x) ^ 2 := by
          field_simp [hphi_pos.ne']
        rwa [hsub] at hdiv
      exact h2.trans (rieszPsi1_sub_div_le_summatory hapΛ_nn hsqx_pos)
    -- Split `summatory apΛ x` into primes `S_le` and higher prime powers (`≤ √x * log x`).
    let P_le : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
    let S_le : Finset ℕ := P_le.filter fun p => p ≡ a [MOD n]
    let S_lt : Finset ℕ := (Finset.range (Nat.ceil x)).filter fun p => p.Prime ∧ p ≡ a [MOD n]
    have hpsi_le : summatory apΛ x ≤ (∑ p ∈ S_le, Real.log (p : ℝ)) + Real.sqrt x * Real.log x := by
      rw [summatory_eq_sum]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) Nat.Prime apΛ]
      have hprime_part : ∑ m ∈ P_le, apΛ m = ∑ p ∈ S_le, Real.log (p : ℝ) := by
        simp only [S_le, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p hp => ?_
        dsimp only [apΛ]
        by_cases h : p ≡ a [MOD n]
        · simp [h, vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
        · simp [h]
      have hnonprime_part : ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun m => ¬ m.Prime), apΛ m ≤
          Real.sqrt x * Real.log x := by
        refine (Finset.sum_le_sum fun m _ => ?_).trans (sum_vonMangoldt_nonprime_le (by linarith))
        dsimp only [apΛ]; split_ifs <;> [exact le_rfl; exact vonMangoldt_nonneg]
      linarith
    have hSle_le_pi : ∑ p ∈ S_le, Real.log (p : ℝ) ≤
        Real.log x + (primesInAPCount n a x : ℝ) * Real.log x := by
      have hSle_sub : S_le ⊆ insert ⌊x⌋₊ S_lt := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpP := Finset.mem_filter.mp hp'.1
        have hp_le_floor : p ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hpP.1).2
        by_cases hpeq : p = ⌊x⌋₊
        · exact Finset.mem_insert.mpr (Or.inl hpeq)
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
            hpP.2, hp'.2⟩))
          exact Nat.lt_ceil.mpr (lt_of_lt_of_le (Nat.cast_lt.mpr (lt_of_le_of_ne hp_le_floor hpeq))
            (Nat.floor_le hx_pos.le))
      have hlog_nn : ∀ p ∈ insert ⌊x⌋₊ S_lt, 0 ≤ Real.log (p : ℝ) := fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Real.log_nonneg (by
            have : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx2; exact_mod_cast (by omega : 1 ≤ ⌊x⌋₊))
        · exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp').2.1.one_le)
      have h1 : ∑ p ∈ S_le, Real.log (p : ℝ) ≤
          Real.log (⌊x⌋₊ : ℝ) + ∑ p ∈ S_lt, Real.log (p : ℝ) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hSle_sub fun p hp _ => hlog_nn p hp).trans ?_
        by_cases hmem : ⌊x⌋₊ ∈ S_lt
        · rw [Finset.insert_eq_of_mem hmem]
          linarith [hlog_nn ⌊x⌋₊ (Finset.mem_insert_self _ _)]
        · rw [Finset.sum_insert hmem]
      have h2 : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
        Real.log_le_log (by
          have : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx2; exact_mod_cast (by omega : 0 < ⌊x⌋₊))
          (Nat.floor_le hx_pos.le)
      have h3 : ∑ p ∈ S_lt, Real.log (p : ℝ) ≤ (primesInAPCount n a x : ℝ) * Real.log x := by
        calc ∑ p ∈ S_lt, Real.log (p : ℝ)
            ≤ ∑ _p ∈ S_lt, Real.log x := Finset.sum_le_sum fun p hp =>
              Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.1.pos)
                (Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)).le
          _ = (primesInAPCount n a x : ℝ) * Real.log x := by
              rw [Finset.sum_const, nsmul_eq_mul]; rfl
      linarith
    -- Divide by `log x`.
    have hcomb :
        x / (n.totient : ℝ) - (2 * C_ef + 8) * Real.sqrt x * (Real.log x) ^ 2 -
          Real.sqrt x * Real.log x - Real.log x ≤
          (primesInAPCount n a x : ℝ) * Real.log x := by linarith
    have hdiv := div_le_div_of_nonneg_right hcomb hlogx_pos.le
    rw [mul_div_cancel_right₀ _ hlogx_pos.ne'] at hdiv
    have hlhs :
        (x / (n.totient : ℝ) - (2 * C_ef + 8) * Real.sqrt x * (Real.log x) ^ 2 -
            Real.sqrt x * Real.log x - Real.log x) / Real.log x =
          x / ((n.totient : ℝ) * Real.log x) -
            (2 * C_ef + 8) * Real.sqrt x * Real.log x - Real.sqrt x - 1 := by
      field_simp [hphi_pos.ne', hlogx_pos.ne']
    rw [hlhs] at hdiv
    have hc_ge : 2 * C_ef + 16 ≤ c := le_max_right _ _
    have h1_le : Real.sqrt x + 1 ≤ 8 * Real.sqrt x * Real.log x := by nlinarith
    have hmul : (2 * C_ef + 16) * Real.sqrt x * Real.log x ≤
        c * Real.sqrt x * Real.log x := by gcongr
    linarith

end Papers.arxiv_2202_07961

end
