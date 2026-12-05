module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henri Cohen, "Elementary Continued
   Fractions for Linear Combinations of Zeta and L Values", arXiv:2212.01095,
   https://arxiv.org/abs/2212.01095v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2212_01095.Basic

import PaperLib.NumberTheory.LSeries.DirichletOrdered

/-!
# Polygamma Character-Orthogonality Formulas and Rational Special Values

Character-orthogonality formulas for $\psi^{(k)}(r/m)$ at coprime rational arguments, $k = 0$
statement-discrepancy counterexamples and repaired principal-character formula, and all $24$
special-value table entries for $r/m \in \{1, 1/2, 1/3, 2/3, 1/4, 3/4, 1/6, 5/6\}$ across
$\psi(r/m) + \gamma$, $\psi'(r/m)$, and $\psi''(r/m)$, for Henri Cohen, *Elementary Continued
Fractions for Linear Combinations of Zeta and $L$ Values* (`arXiv:2212.01095v1`), formalized in
standard Lean axioms.

## Main declarations

- `polygamma_rat_eq_sum_LFunction`, `polygamma_rat_eq_re_sum_LFunction`: character-orthogonality
  formula expressing $\psi^{(k)}(r/m)$ ($k \ge 1$, $1 \le r \le m$, $\gcd(r, m) = 1$) in terms of
  Dirichlet $L$-values $L(\chi, k + 1)$ modulo $m$.
- `cohenPrincipalLOne`, `repairedPrincipalLOne`, `digamma_orthogonality_cohen_ne_at_one`,
  `digamma_orthogonality_cohen_ne_at_one_half`, `polygamma_zero_rat_eq_repaired_sum`: the printed
  and repaired $k = 0$ principal-character expressions, concrete counterexamples at $r/m = 1$ and
  $r/m = 1/2$, and the exact $k = 0$ character-orthogonality formula for coprime $1 \le r \le m$.
- `digamma_one_add_gamma`, `digamma_one_half_add_gamma`, `digamma_one_third_add_gamma`,
  `digamma_two_thirds_add_gamma`, `digamma_one_quarter_add_gamma`,
  `digamma_three_quarters_add_gamma`, `digamma_one_sixth_add_gamma`,
  `digamma_five_sixths_add_gamma`: all $8$ first-column table evaluations of $\psi(r/m) + \gamma$.
- `polygamma_one_at_one`, `polygamma_one_at_one_half`, `polygamma_one_at_one_third`,
  `polygamma_one_at_two_thirds`, `polygamma_one_at_one_quarter`,
  `polygamma_one_at_three_quarters`, `polygamma_one_at_one_sixth`,
  `polygamma_one_at_five_sixths`: all $8$ second-column table evaluations of $\psi'(r/m)$ in terms
  of $\zeta(2)$, Catalan's constant $G$, and $G_3$.
- `polygamma_two_at_one`, `polygamma_two_at_one_half`, `polygamma_two_at_one_third`,
  `polygamma_two_at_two_thirds`, `polygamma_two_at_one_quarter`,
  `polygamma_two_at_three_quarters`, `polygamma_two_at_one_sixth`,
  `polygamma_two_at_five_sixths`: all $8$ third-column table evaluations of $\psi''(r/m)$ in terms
  of $\zeta(3)$ and $\pi^3$.

## Source correspondence

- `main.tex` lines 377–378: `polygamma_rat_eq_sum_LFunction`, `polygamma_rat_eq_re_sum_LFunction`.
- `main.tex` lines 379–380: `cohenPrincipalLOne`, `repairedPrincipalLOne`,
  `digamma_orthogonality_cohen_ne_at_one`, `digamma_orthogonality_cohen_ne_at_one_half`,
  `polygamma_zero_rat_eq_repaired_sum`.
- `main.tex` lines 388–401 (table of values of $\psi(r/m) + \gamma$, $\psi'(r/m)$, and
  $\psi''(r/m)$ for $\varphi(m) \le 2$): `digamma_one_add_gamma` through
  `polygamma_two_at_five_sixths`.

## Formalization Notes

- On `main.tex` lines 379–380 (`arXiv:2212.01095v1`), interpreting $L(\chi_0, 1)$ in the $k = 0$
  specialization of line 378 (prefactor $-m / \varphi(m)$) as
  $\sum_{d \mid m} (\mu(d)/d)\log d - \varphi(m)\log(m)/m$ omits the $(\varphi(m)/m)\gamma$ term
  and reverses the sign of the logarithmic terms: at $m = 1, r = 1$ the printed formula evaluates
  to $0$ rather than $\psi(1) = -\gamma$ (`digamma_orthogonality_cohen_ne_at_one`), and at
  $m = 2, r = 1$ it evaluates to $+2\log 2$ rather than $\psi(1/2) = -\gamma - 2\log 2$
  (`digamma_orthogonality_cohen_ne_at_one_half`). Setting
  $L(\chi_0, 1) = (\varphi(m)/m)(\gamma + \log m) - \sum_{d \mid m} (\mu(d)/d)\log d$
  (`repairedPrincipalLOne`) yields the exact identity for all coprime $1 \le r \le m$
  (`polygamma_zero_rat_eq_repaired_sum`), and all $8$ entries in the table on lines 392–399 are
  unaffected and hold as printed.
-/

public section

open Filter Finset
open scoped ArithmeticFunction.Moebius Topology

namespace Papers.arxiv_2212_01095

/-! ### 1. Character-Orthogonality Formula for $\psi^{(k)}(r / m)$ ($k \ge 1$) -/

private lemma dirichletCharacter_inv_apply_eq_conj {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) {a : ZMod m} (ha : IsUnit a) :
    χ⁻¹ a = starRingEnd ℂ (χ a) ∧ χ a⁻¹ = starRingEnd ℂ (χ a) := by
  have hu : (ha.unit : ZMod m) ^ Fintype.card (ZMod m)ˣ = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
  have hpow : (χ a) ^ Fintype.card (ZMod m)ˣ = 1 := by
    rw [← ha.unit_spec, ← map_pow, hu, map_one]
  have hnorm : ‖χ a‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp
      (by rw [← norm_pow, hpow, norm_one])
  have hconj : χ a * starRingEnd ℂ (χ a) = 1 := by
    rw [Complex.mul_conj', hnorm]; norm_num
  have hinv1 : χ a * χ⁻¹ a = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply ha]
  have hinv2 : χ a * χ a⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit a ha, map_one]
  have hne : χ a ≠ 0 := left_ne_zero_of_mul_eq_one hinv1
  exact ⟨mul_left_cancel₀ hne (hinv1.trans hconj.symm),
    mul_left_cancel₀ hne (hinv2.trans hconj.symm)⟩

private lemma exists_nat_add_mul_of_zmod_eq {m r j : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (hj : 1 ≤ j)
    (heq : (j : ZMod m) = (r : ZMod m)) :
    r + ((j - 1) / m) * m = j := by
  have hsub : ((j - 1 : ℕ) : ZMod m) = ((r - 1 : ℕ) : ZMod m) := by
    have hj' : ((j - 1 + 1 : ℕ) : ZMod m) = (j : ZMod m) := congrArg Nat.cast (by omega)
    have hr' : ((r - 1 + 1 : ℕ) : ZMod m) = (r : ZMod m) := congrArg Nat.cast (by omega)
    push_cast at hj' hr'
    exact add_right_cancel (hj'.trans (heq.trans hr'.symm))
  have hmod : (j - 1) % m = r - 1 := by
    rw [(ZMod.natCast_eq_natCast_iff' (j - 1) (r - 1) m).mp hsub,
      Nat.mod_eq_of_lt (by omega : r - 1 < m)]
  have hdiv := Nat.mod_add_div (j - 1) m
  rw [hmod, mul_comm m] at hdiv
  omega

/-- Character-orthogonality formula for positive-order polygamma values at coprime rational
arguments $r / m \in (0, 1]$ ($k \ge 1$, $1 \le r \le m$, $\gcd(r, m) = 1$):
$$\psi^{(k)}(r/m) = (-1)^{k-1}\frac{k!\,m^{k+1}}{\varphi(m)}
  \sum_{\chi \bmod m} \overline{\chi}(r)\,L(\chi, k+1).$$ -/
theorem polygamma_rat_eq_sum_LFunction {k m r : ℕ} [NeZero m] (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hrm : r ≤ m) (hcop : Nat.Coprime r m) :
    (Real.polygamma k ((r : ℝ) / (m : ℝ)) : ℂ) =
      (-1 : ℂ) ^ (k - 1) * ((k.factorial : ℂ) * (m : ℂ) ^ (k + 1) / (m.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ m, starRingEnd ℂ (χ r) * χ.LFunction (k + 1) := by
  have hm_pos : 0 < m := NeZero.pos m
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hx_pos : 0 < (r : ℝ) / (m : ℝ) := by positivity
  have ha : IsUnit (r : ZMod m) := (ZMod.isUnit_iff_coprime r m).mpr hcop
  have hs_re : 1 < (((k : ℂ) + 1)).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    exact_mod_cast (by omega : 1 < k + 1)
  let ind : ℕ → ℂ := fun j ↦ if (j : ZMod m) = (r : ZMod m) then 1 else 0
  let g : ℕ → ℕ := fun n ↦ r + n * m
  have hg_inj : Function.Injective g := fun n₁ n₂ h ↦
    Nat.eq_of_mul_eq_mul_right hm_pos (Nat.add_left_cancel h)
  have hL_hasSum : HasSum (fun n : ℕ ↦ (1 : ℂ) / ((r + n * m : ℕ) : ℂ) ^ (k + 1))
      (LSeries ind (k + 1)) := by
    classical
    have hind := (HurwitzZeta.LSeriesSummable_indicator_zmod (r : ZMod m) hs_re).LSeriesHasSum
    have hcomp := (hg_inj.hasSum_iff (f := LSeries.term ind (k + 1)) (fun j hj ↦ by
      by_cases hj0 : j = 0
      · subst hj0; exact LSeries.term_zero _ _
      · rw [LSeries.term_of_ne_zero hj0]
        by_cases hmod : (j : ZMod m) = (r : ZMod m)
        · exact False.elim (hj ⟨(j - 1) / m,
            exists_nat_add_mul_of_zmod_eq hr hrm (Nat.pos_of_ne_zero hj0) hmod⟩)
        · simp [ind, hmod])).mpr hind
    refine hcomp.congr_fun fun n ↦ ?_
    have hgn0 : g n ≠ 0 := by dsimp [g]; omega
    have hgn_mod : ((g n : ℕ) : ZMod m) = (r : ZMod m) := by
      dsimp [g]; push_cast; simp
    rw [Function.comp_apply, LSeries.term_of_ne_zero hgn0]
    dsimp only [ind]
    rw [ite_eq_left hgn_mod, show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.cpow_natCast]
  have hpoly_real := Real.hasSum_polygamma_of_pos hk hx_pos
  have hsign : (-1 : ℝ) ^ (k + 1) = (-1 : ℝ) ^ (k - 1) := by
    rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; ring
  have hpoly_c : HasSum
      (fun n : ℕ ↦ (-1 : ℂ) ^ (k - 1) * (k.factorial : ℂ) * (m : ℂ) ^ (k + 1) *
        ((1 : ℂ) / ((r + n * m : ℕ) : ℂ) ^ (k + 1)))
      (Real.polygamma k ((r : ℝ) / (m : ℝ)) : ℂ) := by
    refine (Complex.hasSum_ofReal.mpr hpoly_real).congr_fun fun n ↦ ?_
    have hterm : (-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) / ((r : ℝ) / (m : ℝ) + n) ^ (k + 1) =
        (-1 : ℝ) ^ (k - 1) * (k.factorial : ℝ) * (m : ℝ) ^ (k + 1) *
          (1 / ((r + n * m : ℕ) : ℝ) ^ (k + 1)) := by
      have hden : (r : ℝ) / (m : ℝ) + (n : ℝ) = ((r + n * m : ℕ) : ℝ) / (m : ℝ) := by
        push_cast; field_simp [hmR]
      rw [hsign, hden, div_pow, div_div_eq_mul_div]; ring
    rw [hterm]; push_cast; rfl
  have heq := hpoly_c.unique
    (hL_hasSum.mul_left ((-1 : ℂ) ^ (k - 1) * (k.factorial : ℂ) * (m : ℂ) ^ (k + 1)))
  rw [heq, HurwitzZeta.LSeries_indicator_zmod_eq_sum_LFunction ha hs_re]
  have hsum_congr : (∑ χ : DirichletCharacter ℂ m, χ⁻¹ (r : ZMod m) * χ.LFunction (k + 1)) =
      ∑ χ : DirichletCharacter ℂ m, starRingEnd ℂ (χ r) * χ.LFunction (k + 1) :=
    Finset.sum_congr rfl fun χ _ ↦ by
      rw [(dirichletCharacter_inv_apply_eq_conj χ ha).1]
  rw [hsum_congr, div_eq_mul_inv]; ring

/-- Real-part form of `polygamma_rat_eq_sum_LFunction` for $k \ge 1$ and coprime $1 \le r \le m$. -/
theorem polygamma_rat_eq_re_sum_LFunction {k m r : ℕ} [NeZero m] (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hrm : r ≤ m) (hcop : Nat.Coprime r m) :
    Real.polygamma k ((r : ℝ) / (m : ℝ)) =
      ((-1 : ℂ) ^ (k - 1) * ((k.factorial : ℂ) * (m : ℂ) ^ (k + 1) / (m.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ m, starRingEnd ℂ (χ r) * χ.LFunction (k + 1)).re := by
  have h := congrArg Complex.re (polygamma_rat_eq_sum_LFunction hk hr hrm hcop)
  rwa [Complex.ofReal_re] at h

/-! ### 2. $k = 0$ Source Discrepancy Counterexamples & Repaired Formula -/

/-- The principal-character $s = 1$ expression printed in the source for $k = 0$:
$$\sum_{d \mid m} \frac{\mu(d)}{d}\log d - \frac{\varphi(m)\log m}{m}.$$ -/
noncomputable def cohenPrincipalLOne (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, (μ d : ℝ) / (d : ℝ) * Real.log d -
    (m.totient : ℝ) * Real.log m / (m : ℝ)

/-- Definitional unfolding of `cohenPrincipalLOne`. -/
theorem cohenPrincipalLOne_def (m : ℕ) :
    cohenPrincipalLOne m =
      ∑ d ∈ m.divisors, (μ d : ℝ) / (d : ℝ) * Real.log d -
        (m.totient : ℝ) * Real.log m / (m : ℝ) := by rfl

/-- Repaired principal-character $s = 1$ constant term for the $k = 0$ digamma formula:
$$\frac{\varphi(m)}{m}(\gamma + \log m) - \sum_{d \mid m} \frac{\mu(d)}{d}\log d.$$ -/
noncomputable def repairedPrincipalLOne (m : ℕ) : ℝ :=
  (m.totient : ℝ) / (m : ℝ) * (Real.eulerMascheroniConstant + Real.log m) -
    ∑ d ∈ m.divisors, (μ d : ℝ) / (d : ℝ) * Real.log d

/-- Definitional unfolding of `repairedPrincipalLOne`. -/
theorem repairedPrincipalLOne_def (m : ℕ) :
    repairedPrincipalLOne m =
      (m.totient : ℝ) / (m : ℝ) * (Real.eulerMascheroniConstant + Real.log m) -
        ∑ d ∈ m.divisors, (μ d : ℝ) / (d : ℝ) * Real.log d := by rfl

/-- At $m = 1$, `cohenPrincipalLOne 1 = 0`. -/
@[simp, grind =]
theorem cohenPrincipalLOne_one : cohenPrincipalLOne 1 = 0 := by
  simp [cohenPrincipalLOne]

/-- At $m = 1$, `repairedPrincipalLOne 1 = Real.eulerMascheroniConstant`. -/
@[simp, grind =]
theorem repairedPrincipalLOne_one : repairedPrincipalLOne 1 = Real.eulerMascheroniConstant := by
  simp [repairedPrincipalLOne]

/-- At $m = 2$, `cohenPrincipalLOne 2 = -Real.log 2`. -/
theorem cohenPrincipalLOne_two : cohenPrincipalLOne 2 = -Real.log 2 := by
  rw [cohenPrincipalLOne_def, show (2 : ℕ).divisors = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two, show Nat.totient 2 = 1 by decide]
  simp only [Int.cast_one, Nat.cast_one, Real.log_one, mul_zero, zero_add, Int.cast_neg,
    Nat.cast_ofNat]
  ring

/-- Counterexample to the printed $k = 0$ principal-character formula at $m = 1, r = 1$
($\gcd(1, 1) = 1$): the printed right-hand side evaluates to $0$, whereas
$\psi(1/1) = -\gamma \neq 0$. -/
theorem digamma_orthogonality_cohen_ne_at_one :
    Nat.Coprime 1 1 ∧
      -(((1 : ℕ) : ℂ) / ((Nat.totient 1 : ℕ) : ℂ)) *
          ((cohenPrincipalLOne 1 : ℂ) +
            @Finset.sum (DirichletCharacter ℂ 1) ℂ _
              (@Finset.erase _ (Classical.decEq _) Finset.univ 1)
              (fun χ ↦ starRingEnd ℂ (χ 1) * χ.LFunction 1)) = 0 ∧
      (Real.polygamma 0 ((1 : ℝ) / (1 : ℝ)) : ℂ) ≠
        -(((1 : ℕ) : ℂ) / ((Nat.totient 1 : ℕ) : ℂ)) *
          ((cohenPrincipalLOne 1 : ℂ) +
            @Finset.sum (DirichletCharacter ℂ 1) ℂ _
              (@Finset.erase _ (Classical.decEq _) Finset.univ 1)
              (fun χ ↦ starRingEnd ℂ (χ 1) * χ.LFunction 1)) := by
  have hempty : @Finset.erase (DirichletCharacter ℂ 1) (Classical.decEq _) Finset.univ 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro χ hχ
    rw [@Finset.mem_erase (DirichletCharacter ℂ 1) (Classical.decEq _)] at hχ
    exact hχ.1 (MulChar.ext' fun x ↦ by rw [Subsingleton.elim x 1, map_one, map_one])
  have hrhs : -(((1 : ℕ) : ℂ) / ((Nat.totient 1 : ℕ) : ℂ)) *
      ((cohenPrincipalLOne 1 : ℂ) +
        @Finset.sum (DirichletCharacter ℂ 1) ℂ _
          (@Finset.erase _ (Classical.decEq _) Finset.univ 1)
          (fun χ ↦ starRingEnd ℂ (χ 1) * χ.LFunction 1)) = 0 := by
    rw [hempty, Finset.sum_empty, add_zero, cohenPrincipalLOne_one]
    simp
  refine ⟨Nat.coprime_one_left 1, hrhs, ?_⟩
  rw [hrhs, Real.polygamma_zero, div_one, Real.digamma_one, Complex.ofReal_neg, ne_eq,
    neg_eq_zero, Complex.ofReal_eq_zero]
  linarith [Real.one_half_lt_eulerMascheroniConstant]

/-- Counterexample to the printed $k = 0$ principal-character formula at $m = 2, r = 1$
($\gcd(1, 2) = 1$): the printed right-hand side evaluates to $+2\log 2$, whereas
$\psi(1/2) = -\gamma - 2\log 2 \neq 2\log 2$. -/
theorem digamma_orthogonality_cohen_ne_at_one_half :
    Nat.Coprime 1 2 ∧
      -(((2 : ℕ) : ℂ) / ((Nat.totient 2 : ℕ) : ℂ)) *
          ((cohenPrincipalLOne 2 : ℂ) +
            @Finset.sum (DirichletCharacter ℂ 2) ℂ _
              (@Finset.erase _ (Classical.decEq _) Finset.univ 1)
              (fun χ ↦ starRingEnd ℂ (χ 1) * χ.LFunction 1)) = ((2 * Real.log 2 : ℝ) : ℂ) ∧
      (Real.polygamma 0 ((1 : ℝ) / (2 : ℝ)) : ℂ) ≠
        -(((2 : ℕ) : ℂ) / ((Nat.totient 2 : ℕ) : ℂ)) *
          ((cohenPrincipalLOne 2 : ℂ) +
            @Finset.sum (DirichletCharacter ℂ 2) ℂ _
              (@Finset.erase _ (Classical.decEq _) Finset.univ 1)
              (fun χ ↦ starRingEnd ℂ (χ 1) * χ.LFunction 1)) := by
  have hempty : @Finset.erase (DirichletCharacter ℂ 2) (Classical.decEq _) Finset.univ 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro χ hχ
    rw [@Finset.mem_erase (DirichletCharacter ℂ 2) (Classical.decEq _)] at hχ
    apply hχ.1
    refine MulChar.ext' fun x ↦ ?_
    rcases (by revert x; decide : x = 0 ∨ x = 1) with rfl | rfl
    · rw [χ.map_zero' (by decide), (1 : DirichletCharacter ℂ 2).map_zero' (by decide)]
    · simp
  have hrhs : -(((2 : ℕ) : ℂ) / ((Nat.totient 2 : ℕ) : ℂ)) *
      ((cohenPrincipalLOne 2 : ℂ) +
        @Finset.sum (DirichletCharacter ℂ 2) ℂ _
          (@Finset.erase _ (Classical.decEq _) Finset.univ 1)
          (fun χ ↦ starRingEnd ℂ (χ 1) * χ.LFunction 1)) = ((2 * Real.log 2 : ℝ) : ℂ) := by
    rw [hempty, Finset.sum_empty, add_zero, cohenPrincipalLOne_two,
      show Nat.totient 2 = 1 by decide]
    push_cast; ring
  have hlhs : Real.digamma (1 / 2) = -Real.eulerMascheroniConstant - 2 * Real.log 2 := by
    have hc := Complex.digamma_one_half
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.digamma_ofReal,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)] at hc
    have hre := congrArg Complex.re hc
    simp only [Complex.ofReal_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_im, mul_zero, sub_zero] at hre
    linarith
  refine ⟨by decide, hrhs, ?_⟩
  rw [hrhs, Real.polygamma_zero, show ((1 : ℝ) / (2 : ℝ)) = 1 / 2 by norm_num, hlhs]
  intro heq
  have hreal : -Real.eulerMascheroniConstant - 2 * Real.log 2 = 2 * Real.log 2 :=
    Complex.ofReal_injective heq
  linarith [Real.one_half_lt_eulerMascheroniConstant, Real.log_pos one_lt_two]

private lemma sum_Icc_one_div_eq_harmonic (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, 1 / (j : ℝ)) = (harmonic N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, harmonic_succ]
    push_cast; ring

private lemma sum_moebius_divisors_dvd_eq_coprime {m : ℕ} (hm : 0 < m) (j : ℕ) :
    (∑ d ∈ m.divisors, if d ∣ j then (μ d : ℝ) else 0) =
      if Nat.Coprime j m then 1 else 0 := by
  classical
  have hg0 : j.gcd m ≠ 0 := (Nat.gcd_pos_of_pos_right j hm).ne'
  have hfilt : m.divisors.filter (fun d ↦ d ∣ j) = (j.gcd m).divisors := by
    ext d
    rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨⟨hdm, _⟩, hdj⟩ ↦ ⟨⟨hdj, hdm⟩, hg0⟩, fun ⟨⟨hdj, hdm⟩, _⟩ ↦ ⟨⟨hdm, hm.ne'⟩, hdj⟩⟩
  have hconv : (∑ d ∈ (j.gcd m).divisors, μ d) = if j.gcd m = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  rw [← Finset.sum_filter, hfilt, ← Int.cast_sum, hconv]
  change (↑(if j.gcd m = 1 then (1 : ℤ) else 0) : ℝ) = if Nat.Coprime j m then 1 else 0
  by_cases hcop : Nat.Coprime j m
  · rw [ite_eq_left hcop, ite_eq_left hcop, Int.cast_one]
  · rw [ite_eq_right hcop, ite_eq_right hcop, Int.cast_zero]

private lemma sum_divisors_moebius_div_eq_totient_div {m : ℕ} (hm : 0 < m) :
    (∑ d ∈ m.divisors, (μ d : ℝ) / (d : ℝ)) = (m.totient : ℝ) / (m : ℝ) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmoeb : (∑ x ∈ m.divisorsAntidiagonal, (μ x.fst : ℤ) * (x.snd : ℤ)) = (m.totient : ℤ) :=
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
      (f := fun d ↦ (d.totient : ℤ)) (g := fun n ↦ (n : ℤ))).mp
      (fun n _ ↦ by exact_mod_cast Nat.sum_totient n) m hm
  have hcast : (∑ d ∈ m.divisors, (μ d : ℝ) * ((m / d : ℕ) : ℝ)) = (m.totient : ℝ) := by
    rw [← Nat.sum_divisorsAntidiagonal fun d q ↦ (μ d : ℝ) * (q : ℝ)]
    exact_mod_cast hmoeb
  have hmul : (m : ℝ) * (∑ d ∈ m.divisors, (μ d : ℝ) / (d : ℝ)) = (m.totient : ℝ) := by
    rw [← hcast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div hd_dvd hdR]; ring
  exact eq_div_of_mul_eq hmR (by linarith)

private lemma sum_Icc_principal_div_eq_moebius_harmonic {m : ℕ} [NeZero m] (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 (m * N), ((1 : DirichletCharacter ℂ m) j) / (j : ℂ)) =
      (((∑ d ∈ m.divisors, ((μ d : ℝ) / (d : ℝ)) * (harmonic ((m / d) * N) : ℝ)) : ℝ) : ℂ) := by
  have hm : 0 < m := NeZero.pos m
  have hterm (j : ℕ) : (1 : DirichletCharacter ℂ m) j =
      ((if Nat.Coprime j m then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    by_cases hcop : Nat.Coprime j m
    · rw [ite_eq_left hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime j m).mpr hcop),
        Complex.ofReal_one]
    · rw [ite_eq_right hcop,
        MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime j m).mp hcop), Complex.ofReal_zero]
  have hreal : (∑ j ∈ Finset.Icc 1 (m * N), (if Nat.Coprime j m then (1 : ℝ) else 0) / (j : ℝ)) =
      ∑ d ∈ m.divisors, ((μ d : ℝ) / (d : ℝ)) * (harmonic ((m / d) * N) : ℝ) := by
    simp_rw [← sum_moebius_divisors_dvd_eq_coprime hm, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    let q := m / d
    have hdq : d * q = m := Nat.mul_div_cancel' hd_dvd
    have hbij : (∑ j ∈ Finset.Icc 1 (m * N), (if d ∣ j then (μ d : ℝ) else 0) / (j : ℝ)) =
        ∑ i ∈ Finset.Icc 1 (q * N), ((μ d : ℝ) / (d : ℝ)) * (1 / (i : ℝ)) := by
      have hfilt : (∑ j ∈ (Finset.Icc 1 (m * N)).filter (fun j ↦ d ∣ j), (μ d : ℝ) / (j : ℝ)) =
          ∑ j ∈ Finset.Icc 1 (m * N), (if d ∣ j then (μ d : ℝ) else 0) / (j : ℝ) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp
      rw [← hfilt]
      refine Finset.sum_nbij' (fun j ↦ j / d) (fun i ↦ d * i) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨hj_mem, ⟨k, rfl⟩⟩ := Finset.mem_filter.mp hj
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj_mem
        rw [Nat.mul_div_right k hd_pos, Finset.mem_Icc]
        have hk1 : 1 ≤ k := by
          rcases eq_or_ne k 0 with rfl | hk0
          · simp at hj1
          · omega
        have hk2 : k ≤ q * N := Nat.le_of_mul_le_mul_left (by rwa [← mul_assoc, hdq]) hd_pos
        exact ⟨hk1, hk2⟩
      · intro i hi
        obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d i⟩
        · exact le_trans (by omega : 1 ≤ 1 * 1) (Nat.mul_le_mul hd_pos hi1)
        · calc d * i ≤ d * (q * N) := Nat.mul_le_mul_left d hi2
            _ = m * N := by rw [← mul_assoc, hdq]
      · intro j hj; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2
      · intro i _; exact Nat.mul_div_right i hd_pos
      · intro j hj
        obtain ⟨_, ⟨k, rfl⟩⟩ := Finset.mem_filter.mp hj
        rw [Nat.mul_div_right k hd_pos]; push_cast; ring
    rw [hbij, ← Finset.mul_sum, sum_Icc_one_div_eq_harmonic]
  rw [← hreal, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hterm j, Complex.ofReal_div, Complex.ofReal_natCast]

private lemma tendsto_sum_finset {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℕ → M} {g : ι → M}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun N ↦ ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_harmonic_sub_principal_sum {m : ℕ} [NeZero m] :
    Filter.Tendsto
      (fun N : ℕ ↦ (harmonic N : ℝ) -
        ((m : ℝ) / (m.totient : ℝ)) *
          ∑ d ∈ m.divisors, ((μ d : ℝ) / (d : ℝ)) * (harmonic ((m / d) * N) : ℝ))
      Filter.atTop
      (nhds (-Real.log m +
        ((m : ℝ) / (m.totient : ℝ)) * ∑ d ∈ m.divisors, ((μ d : ℝ) / (d : ℝ)) * Real.log d)) := by
  have hm : 0 < m := NeZero.pos m
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hphiR : (m.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hm).ne'
  let δ : ℕ → ℝ := fun K ↦ (harmonic K : ℝ) - Real.log K - Real.eulerMascheroniConstant
  have hδ : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    simpa [δ, sub_eq_zero] using
      Real.tendsto_harmonic_sub_log.sub_const Real.eulerMascheroniConstant
  have hδ_mul : ∀ c : ℕ, 1 ≤ c → Filter.Tendsto (fun N : ℕ ↦ δ (c * N)) Filter.atTop (nhds 0) :=
    fun c hc ↦ hδ.comp (tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N hc) tendsto_id)
  have hsum_δ : Filter.Tendsto
      (fun N : ℕ ↦ ∑ d ∈ m.divisors, ((μ d : ℝ) / (d : ℝ)) * δ ((m / d) * N))
      Filter.atTop (nhds 0) := by
    rw [← Finset.sum_const_zero (s := m.divisors)]
    refine tendsto_sum_finset m.divisors
      (f := fun d N ↦ ((μ d : ℝ) / (d : ℝ)) * δ ((m / d) * N)) (g := fun _ ↦ 0) fun d hd ↦ ?_
    have hq : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd))
      (Nat.pos_of_mem_divisors hd)
    simpa using (hδ_mul (m / d) hq).const_mul ((μ d : ℝ) / (d : ℝ))
  let C : ℝ := -Real.log m +
    ((m : ℝ) / (m.totient : ℝ)) * ∑ d ∈ m.divisors, ((μ d : ℝ) / (d : ℝ)) * Real.log d
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ δ N - ((m : ℝ) / (m.totient : ℝ)) *
        (∑ d ∈ m.divisors, ((μ d : ℝ) / (d : ℝ)) * δ ((m / d) * N)) + C)
      Filter.atTop (nhds C) := by
    simpa using (hδ.sub (hsum_δ.const_mul ((m : ℝ) / (m.totient : ℝ)))).add_const C
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hharmN : (harmonic N : ℝ) = δ N + Real.log N + Real.eulerMascheroniConstant := by
    dsimp [δ]; ring
  have hdiv_sum : (∑ d ∈ m.divisors, ((μ d : ℝ) / (d : ℝ)) * (harmonic ((m / d) * N) : ℝ)) =
      (∑ d ∈ m.divisors, ((μ d : ℝ) / (d : ℝ)) * δ ((m / d) * N)) +
        ((m.totient : ℝ) / (m : ℝ)) * (Real.log m + Real.log N + Real.eulerMascheroniConstant) -
        ∑ d ∈ m.divisors, ((μ d : ℝ) / (d : ℝ)) * Real.log d := by
    have hexp : ∀ d ∈ m.divisors, ((μ d : ℝ) / (d : ℝ)) * (harmonic ((m / d) * N) : ℝ) =
        ((μ d : ℝ) / (d : ℝ)) * δ ((m / d) * N) +
          ((μ d : ℝ) / (d : ℝ)) * (Real.log m + Real.log N + Real.eulerMascheroniConstant) -
          ((μ d : ℝ) / (d : ℝ)) * Real.log d := fun d hd ↦ by
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hd_dvd) hd_pos
      have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      have hqR : (0 : ℝ) < ((m / d : ℕ) : ℝ) := Nat.cast_pos.mpr hq_pos
      have hlog_mul : Real.log (((m / d) * N : ℕ) : ℝ) = Real.log m - Real.log d + Real.log N := by
        rw [Nat.cast_mul, Real.log_mul hqR.ne' hNR.ne', Nat.cast_div hd_dvd hdR.ne',
          Real.log_div hmR hdR.ne']
      have hh : (harmonic ((m / d) * N) : ℝ) =
          δ ((m / d) * N) + Real.log (((m / d) * N : ℕ) : ℝ) + Real.eulerMascheroniConstant := by
        dsimp [δ]; ring
      rw [hh, hlog_mul]; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, sum_divisors_moebius_div_eq_totient_div hm]
  rw [hharmN, hdiv_sum]
  dsimp [C]
  field_simp [hmR, hphiR]
  ring

/-- **Repaired $k = 0$ character-orthogonality formula for $\psi(r/m)$**: for all coprime integers
$1 \le r \le m$,
$$\psi(r/m) = -\frac{m}{\varphi(m)}\left(\mathrm{repairedPrincipalLOne}(m) +
  \sum_{\chi \neq 1 \bmod m} \overline{\chi}(r)\,L(\chi, 1)\right).$$ -/
theorem polygamma_zero_rat_eq_repaired_sum {m r : ℕ} [NeZero m]
    (hr : 1 ≤ r) (hrm : r ≤ m) (hcop : Nat.Coprime r m) :
    (Real.polygamma 0 ((r : ℝ) / (m : ℝ)) : ℂ) =
      -((m : ℂ) / (m.totient : ℂ)) *
        ((repairedPrincipalLOne m : ℂ) +
          @Finset.sum (DirichletCharacter ℂ m) ℂ _
            (@Finset.erase _ (Classical.decEq _) Finset.univ 1)
            (fun χ ↦ starRingEnd ℂ (χ r) * χ.LFunction 1)) := by
  classical
  have hm_pos : 0 < m := NeZero.pos m
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hphiC : (m.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hm_pos).ne'
  have ha : IsUnit (r : ZMod m) := (ZMod.isUnit_iff_coprime r m).mpr hcop
  let x : ℝ := (r : ℝ) / (m : ℝ)
  have hx_nonpole : ∀ k : ℕ, (x : ℂ) ≠ -(k : ℂ) := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    have hx_pos : 0 < x := by dsimp [x]; positivity
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hgauss_tend : Filter.Tendsto
      (fun N : ℕ ↦ -(Real.eulerMascheroniConstant : ℂ) +
        ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n)))
      Filter.atTop (nhds (Real.polygamma 0 x : ℂ)) := by
    have ht := ((Complex.summable_gaussSeries (x : ℂ)).hasSum.tendsto_sum_nat).const_add
      (-(Real.eulerMascheroniConstant : ℂ))
    rwa [← Complex.digamma_eq_gaussSeries hx_nonpole, Complex.digamma_ofReal,
      ← Real.polygamma_zero] at ht
  have hpartial : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n))) =
        (((harmonic N : ℝ) - ((m : ℝ) / (m.totient : ℝ)) *
            ∑ d ∈ m.divisors, ((μ d : ℝ) / (d : ℝ)) * (harmonic ((m / d) * N) : ℝ) : ℝ) : ℂ) -
          ((m : ℂ) / (m.totient : ℂ)) *
            ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m),
              starRingEnd ℂ (χ r) * (∑ j ∈ Finset.Icc 1 (m * N), χ j / (j : ℂ)) := fun N ↦ by
    have h1 : (∑ n ∈ Finset.range N, (1 : ℂ) / ((n : ℂ) + 1)) = ((harmonic N : ℝ) : ℂ) := by
      rw [harmonic]; push_cast
      exact Finset.sum_congr rfl fun n _ ↦ by simp [one_div]
    have hbij : (∑ n ∈ Finset.range N, 1 / ((x : ℂ) + n)) =
        (m : ℂ) * ∑ j ∈ Finset.Icc 1 (m * N),
          if (j : ZMod m) = (r : ZMod m) then 1 / (j : ℂ) else 0 := by
      have hfilt : (∑ j ∈ (Finset.Icc 1 (m * N)).filter
          (fun j : ℕ ↦ (j : ZMod m) = (r : ZMod m)), (m : ℂ) / (j : ℂ)) =
          (m : ℂ) * ∑ j ∈ Finset.Icc 1 (m * N),
            if (j : ZMod m) = (r : ZMod m) then 1 / (j : ℂ) else 0 := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rw [← hfilt]
      refine Finset.sum_nbij' (fun n : ℕ ↦ r + n * m) (fun j : ℕ ↦ (j - 1) / m) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        have hnN : n < N := Finset.mem_range.mp hn
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by push_cast; simp⟩
        calc r + n * m ≤ m + n * m := Nat.add_le_add_right hrm _
          _ = (n + 1) * m := by ring
          _ ≤ N * m := Nat.mul_le_mul_right m hnN
          _ = m * N := mul_comm N m
      · intro j hj
        obtain ⟨hj_mem, hj_mod⟩ := Finset.mem_filter.mp hj
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj_mem
        have heq := exists_nat_add_mul_of_zmod_eq hr hrm hj1 hj_mod
        rw [Finset.mem_range]
        have hlt : ((j - 1) / m) * m < N * m := by
          rw [mul_comm m N] at hj2
          have : r + ((j - 1) / m) * m ≤ N * m := by rwa [heq]
          omega
        exact (Nat.mul_lt_mul_right hm_pos).mp hlt
      · intro n _
        have h1' : r + n * m - 1 = (r - 1) + n * m := by omega
        rw [h1', Nat.add_mul_div_right _ _ hm_pos,
          Nat.div_eq_of_lt (by omega : r - 1 < m), zero_add]
      · intro j hj
        obtain ⟨hj_mem, hj_mod⟩ := Finset.mem_filter.mp hj
        exact exists_nat_add_mul_of_zmod_eq hr hrm (Finset.mem_Icc.mp hj_mem).1 hj_mod
      · intro n _
        have hden : (x : ℂ) + (n : ℂ) = ((r + n * m : ℕ) : ℂ) / (m : ℂ) := by
          dsimp [x]; push_cast; field_simp [hmC]
        rw [hden, one_div_div]
    have horth : ((m : ℂ) * ∑ j ∈ Finset.Icc 1 (m * N),
          if (j : ZMod m) = (r : ZMod m) then 1 / (j : ℂ) else 0) =
        ((m : ℂ) / (m.totient : ℂ)) *
          ∑ χ : DirichletCharacter ℂ m,
            starRingEnd ℂ (χ r) * (∑ j ∈ Finset.Icc 1 (m * N), χ j / (j : ℂ)) := by
      have hj_orth (j : ℕ) :
          (if (j : ZMod m) = (r : ZMod m) then (1 : ℂ) / (j : ℂ) else 0) =
            (1 / (m.totient : ℂ)) *
              ∑ χ : DirichletCharacter ℂ m, starRingEnd ℂ (χ r) * (χ j / (j : ℂ)) := by
        have hs := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (j : ZMod m)
        have hs' : (∑ χ : DirichletCharacter ℂ m, starRingEnd ℂ (χ r) * χ j) =
            if (j : ZMod m) = (r : ZMod m) then (m.totient : ℂ) else 0 := by
          have hsum_eq : (∑ χ : DirichletCharacter ℂ m, starRingEnd ℂ (χ r) * χ j) =
              ∑ χ : DirichletCharacter ℂ m, χ (r : ZMod m)⁻¹ * χ j :=
            Finset.sum_congr rfl fun χ _ ↦ by rw [(dirichletCharacter_inv_apply_eq_conj χ ha).2]
          rw [hsum_eq, hs]
          by_cases hjr : (j : ZMod m) = (r : ZMod m)
          · rw [ite_eq_left hjr.symm, ite_eq_left hjr]
          · rw [ite_eq_right (Ne.symm hjr), ite_eq_right hjr]
        have hmul : (∑ χ : DirichletCharacter ℂ m, starRingEnd ℂ (χ r) * (χ j / (j : ℂ))) =
            (∑ χ : DirichletCharacter ℂ m, starRingEnd ℂ (χ r) * χ j) / (j : ℂ) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hmul, hs']
        by_cases hjr : (j : ZMod m) = (r : ZMod m)
        · simp only [hjr, ↓reduceIte]; field_simp [hphiC]
        · simp only [hjr, ↓reduceIte, zero_div, mul_zero]
      simp_rw [hj_orth, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hbody : (∑ x_1 : DirichletCharacter ℂ m,
          ∑ y ∈ Finset.Icc 1 (m * N), starRingEnd ℂ (x_1 r) * (x_1 y / (y : ℂ))) =
          ∑ χ : DirichletCharacter ℂ m,
            starRingEnd ℂ (χ r) * ∑ j ∈ Finset.Icc 1 (m * N), χ j / (j : ℂ) :=
        Finset.sum_congr rfl fun χ _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hbody]; ring
    have hsplit : (∑ χ : DirichletCharacter ℂ m,
          starRingEnd ℂ (χ r) * (∑ j ∈ Finset.Icc 1 (m * N), χ j / (j : ℂ))) =
        (∑ j ∈ Finset.Icc 1 (m * N), ((1 : DirichletCharacter ℂ m) j) / (j : ℂ)) +
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m),
            starRingEnd ℂ (χ r) * (∑ j ∈ Finset.Icc 1 (m * N), χ j / (j : ℂ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ m)),
        MulChar.one_apply ha, map_one, one_mul]
    rw [Finset.sum_sub_distrib, h1, hbij, horth, hsplit, sum_Icc_principal_div_eq_moebius_harmonic]
    push_cast; ring
  have hnonprinc : Filter.Tendsto
      (fun N : ℕ ↦ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m),
        starRingEnd ℂ (χ r) * (∑ j ∈ Finset.Icc 1 (m * N), χ j / (j : ℂ)))
      Filter.atTop
      (nhds (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m),
        starRingEnd ℂ (χ r) * χ.LFunction 1)) := by
    refine tendsto_sum_finset _ fun χ hχ_mem ↦ ?_
    have hχ : χ ≠ 1 := (Finset.mem_erase.mp hχ_mem).1
    have hord :=
      (DirichletCharacter.tendsto_sum_Icc_logPow_mul_div_cpow_eq_iteratedDeriv_LFunction
        hχ 0 (s := 1) (by norm_num)).comp
        (tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N hm_pos) tendsto_id)
    have hord' : Filter.Tendsto
        (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 1 (m * N), χ j / (j : ℂ))
        Filter.atTop (nhds (χ.LFunction 1)) := by
      simpa [Function.comp_def] using hord
    exact hord'.const_mul (starRingEnd ℂ (χ r))
  have hprinc_c : Filter.Tendsto
      (fun N : ℕ ↦ (((harmonic N : ℝ) - ((m : ℝ) / (m.totient : ℝ)) *
        ∑ d ∈ m.divisors, ((μ d : ℝ) / (d : ℝ)) * (harmonic ((m / d) * N) : ℝ) : ℝ) : ℂ))
      Filter.atTop
      (nhds (((-Real.log m + ((m : ℝ) / (m.totient : ℝ)) *
        ∑ d ∈ m.divisors, ((μ d : ℝ) / (d : ℝ)) * Real.log d : ℝ) : ℂ))) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_harmonic_sub_principal_sum
  have hrhs_tend := (hprinc_c.sub (hnonprinc.const_mul ((m : ℂ) / (m.totient : ℂ)))).const_add
    (-(Real.eulerMascheroniConstant : ℂ))
  have hrhs_tend' : Filter.Tendsto
      (fun N : ℕ ↦ -(Real.eulerMascheroniConstant : ℂ) +
        ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n)))
      Filter.atTop
      (nhds (-(Real.eulerMascheroniConstant : ℂ) +
        ((((-Real.log m + ((m : ℝ) / (m.totient : ℝ)) *
          ∑ d ∈ m.divisors, ((μ d : ℝ) / (d : ℝ)) * Real.log d : ℝ) : ℂ)) -
          ((m : ℂ) / (m.totient : ℂ)) *
            ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m),
              starRingEnd ℂ (χ r) * χ.LFunction 1))) :=
    hrhs_tend.congr fun N ↦ by rw [hpartial N]
  have heq := tendsto_nhds_unique hgauss_tend hrhs_tend'
  change (Real.polygamma 0 x : ℂ) =
      -((m : ℂ) / (m.totient : ℂ)) *
        ((repairedPrincipalLOne m : ℂ) +
          ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ m),
            starRingEnd ℂ (χ r) * χ.LFunction 1)
  rw [heq, repairedPrincipalLOne_def]
  push_cast
  field_simp [hmC, hphiC]
  ring

/-! ### 3. Functional-Equation Helpers for the 24 Special-Value Table Entries -/

private lemma real_digamma_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.digamma (1 - x) - Real.digamma x =
      Real.pi * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) := by
  have hne : ∀ n : ℤ, (x : ℂ) ≠ (n : ℂ) := fun n hn ↦ by
    have hxr : x = (n : ℝ) := by exact_mod_cast hn
    have h0 : (0 : ℤ) < n := by exact_mod_cast (hxr ▸ hx0 : (0 : ℝ) < n)
    have h1 : n < (1 : ℤ) := by exact_mod_cast (hxr ▸ hx1 : (n : ℝ) < 1)
    omega
  have hc := Complex.digamma_one_sub hne
  have hcot : Complex.cot (Real.pi * (x : ℂ)) =
      ((Real.cos (Real.pi * x) / Real.sin (Real.pi * x) : ℝ) : ℂ) := by
    rw [Complex.cot, ← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_div]
  rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
    Complex.digamma_ofReal, Complex.digamma_ofReal, hcot, ← Complex.ofReal_mul,
    ← Complex.ofReal_add] at hc
  linarith [Complex.ofReal_injective hc]

private lemma real_digamma_two_mul {x : ℝ} (hx : 0 < x) :
    2 * Real.digamma (2 * x) = Real.digamma x + Real.digamma (x + 1 / 2) + 2 * Real.log 2 := by
  have hs : ∀ m : ℕ, 2 * (x : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hc := Complex.digamma_two_mul hs
  have hlog2 : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by simp
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [show 2 * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; rfl,
    show (x : ℂ) + 1 / 2 = ((x + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    hhalf, hlog2, Complex.digamma_ofReal, Complex.digamma_ofReal, Complex.digamma_ofReal,
    ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_add] at hc
  linarith [Complex.ofReal_injective hc]

private lemma real_digamma_one_third_add_two_thirds :
    (Real.digamma (1 / 3) + Real.eulerMascheroniConstant) +
      (Real.digamma (2 / 3) + Real.eulerMascheroniConstant) = -3 * Real.log 3 := by
  have hgauss_real {x : ℝ} (hx : 0 < x) :
      HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / (x + (n : ℝ)))
        (Real.digamma x + Real.eulerMascheroniConstant) := by
    have hnp : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hc := Complex.hasSum_re (Complex.summable_gaussSeries (x : ℂ)).hasSum
    have hval : (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n))).re =
        Real.digamma x + Real.eulerMascheroniConstant := by
      have heq := Complex.digamma_eq_gaussSeries hnp
      rw [Complex.digamma_ofReal] at heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re, Complex.add_re, Complex.neg_re] at hre
      linarith
    rw [hval] at hc
    refine hc.congr_fun fun n ↦ ?_
    have hcast : (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + n)) =
        (((1 / ((n : ℝ) + 1) - 1 / (x + (n : ℝ))) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have hsum12 := (hgauss_real (by norm_num : (0 : ℝ) < 1 / 3)).add
    (hgauss_real (by norm_num : (0 : ℝ) < 2 / 3))
  have hharm3 : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, ((1 / ((n : ℝ) + 1) - 1 / ((1 / 3 : ℝ) + (n : ℝ))) +
        (1 / ((n : ℝ) + 1) - 1 / ((2 / 3 : ℝ) + (n : ℝ))))) =
      3 * ((harmonic N : ℝ) - (harmonic (3 * N) : ℝ)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have h3 : 3 * (N + 1) = 3 * N + 1 + 1 + 1 := by omega
      rw [Finset.sum_range_succ, ih, h3, harmonic_succ, harmonic_succ, harmonic_succ,
        harmonic_succ]
      have hn1 : ((N : ℝ) + 1) ≠ 0 := by positivity
      have hn2 : (3 * (N : ℝ) + 1) ≠ 0 := by positivity
      have hn3 : (3 * (N : ℝ) + 2) ≠ 0 := by positivity
      push_cast
      field_simp [hn1, hn2, hn3]
      ring
  have hlim : Filter.Tendsto (fun N : ℕ ↦ 3 * ((harmonic N : ℝ) - (harmonic (3 * N) : ℝ)))
      Filter.atTop (nhds (-3 * Real.log 3)) := by
    have h1 := Real.tendsto_harmonic_sub_log
    have h3 := Real.tendsto_harmonic_sub_log.comp
      (tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N (by omega : 0 < 3)) tendsto_id)
    have hdiff := (h1.sub h3).sub_const (Real.log 3)
    rw [sub_self, zero_sub] at hdiff
    have hmul := hdiff.const_mul 3
    rw [show 3 * -Real.log 3 = -3 * Real.log 3 by ring] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    dsimp only [Function.comp_apply]
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hNR.ne']
    ring
  exact tendsto_nhds_unique hsum12.tendsto_sum_nat (hlim.congr fun N ↦ (hharm3 N).symm)

private lemma three_pow_mul_polygamma_three_mul_of_pos {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    (3 : ℝ) ^ (m + 1) * Real.polygamma m (3 * x) =
      Real.polygamma m x + Real.polygamma m (x + 1 / 3) + Real.polygamma m (x + 2 / 3) := by
  let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) / (3 * x + k) ^ (m + 1)
  have h3_ne : (3 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (by norm_num)
  have h3x := (Real.hasSum_polygamma_of_pos hm (by positivity : 0 < 3 * x)).mul_left
    ((3 : ℝ) ^ (m + 1))
  have hr (r : ℕ) : HasSum (fun n : ℕ ↦ (3 : ℝ) ^ (m + 1) * f (3 * n + r))
      (Real.polygamma m (x + (r : ℝ) / 3)) := by
    refine (Real.hasSum_polygamma_of_pos hm (by positivity : 0 < x + (r : ℝ) / 3)).congr_fun
      fun n ↦ ?_
    have hden : x + (r : ℝ) / 3 + (n : ℝ) = (3 * x + ((3 * n + r : ℕ) : ℝ)) / 3 := by
      push_cast; ring
    dsimp only [f]
    rw [hden, div_pow, div_div_eq_mul_div]; ring
  have h0 : HasSum (fun n : ℕ ↦ (3 : ℝ) ^ (m + 1) * f (3 * n)) (Real.polygamma m x) := by
    simpa using hr 0
  have h1 : HasSum (fun n : ℕ ↦ (3 : ℝ) ^ (m + 1) * f (3 * n + 1))
      (Real.polygamma m (x + 1 / 3)) := by simpa using hr 1
  have h2 : HasSum (fun n : ℕ ↦ (3 : ℝ) ^ (m + 1) * f (3 * n + 2))
      (Real.polygamma m (x + 2 / 3)) := by simpa using hr 2
  have hsum3 := (h0.add h1).add h2
  have hpart : ∀ N : ℕ, (∑ k ∈ Finset.range (3 * N), (3 : ℝ) ^ (m + 1) * f k) =
      ∑ n ∈ Finset.range N, ((3 : ℝ) ^ (m + 1) * f (3 * n) +
        (3 : ℝ) ^ (m + 1) * f (3 * n + 1) + (3 : ℝ) ^ (m + 1) * f (3 * n + 2)) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have h3N : 3 * (N + 1) = 3 * N + 1 + 1 + 1 := by omega
      rw [h3N, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ]
      ring
  have hsub := h3x.tendsto_sum_nat.comp
    (tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N (by omega : 0 < 3)) tendsto_id)
  exact tendsto_nhds_unique hsub (hsum3.tendsto_sum_nat.congr fun N ↦ (hpart N).symm)

private lemma polygamma_two_one_sub_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.polygamma 2 (1 - x) - Real.polygamma 2 x =
      2 * Real.pi ^ 3 * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3 := by
  have hev : (fun w : ℝ ↦ Real.polygamma 1 (1 - w) + Real.polygamma 1 w) =ᶠ[nhds x]
      fun w : ℝ ↦ (Real.pi / Real.sin (Real.pi * w)) ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩] with w hw
    refine Real.polygamma_one_one_sub_add fun k hwk ↦ ?_
    have h0 : (0 : ℤ) < k := by exact_mod_cast (hwk ▸ hw.1 : (0 : ℝ) < k)
    have h1 : k < (1 : ℤ) := by exact_mod_cast (hwk ▸ hw.2 : (k : ℝ) < 1)
    omega
  have hd_p1 {y : ℝ} (hy : 0 < y) : HasDerivAt (Real.polygamma 1) (Real.polygamma 2 y) y := by
    rw [Real.polygamma_succ 1 y]
    exact (Real.differentiableAt_polygamma 1 fun k ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k]).hasDerivAt
  have hd_lhs : HasDerivAt (fun w : ℝ ↦ Real.polygamma 1 (1 - w) + Real.polygamma 1 w)
      (Real.polygamma 2 x - Real.polygamma 2 (1 - x)) x := by
    have hsub := (hd_p1 (by linarith : 0 < 1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
    exact (hsub.add (hd_p1 hx0)).congr_deriv (by ring)
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos])
  have hsin_ne : Real.sin (Real.pi * x) ≠ 0 := hsin_pos.ne'
  have hd_rhs : HasDerivAt (fun w : ℝ ↦ (Real.pi / Real.sin (Real.pi * w)) ^ 2)
      (-(2 * Real.pi ^ 3 * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 3)) x := by
    have hmul : HasDerivAt (fun w : ℝ ↦ Real.pi * w) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have hsin : HasDerivAt (fun w : ℝ ↦ Real.sin (Real.pi * w))
        (Real.cos (Real.pi * x) * Real.pi) x := (Real.hasDerivAt_sin (Real.pi * x)).comp x hmul
    have hsq := (hsin.pow 2).inv (pow_ne_zero 2 hsin_ne)
    have hsc := hsq.const_mul (Real.pi ^ 2)
    refine (hsc.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · simp only [Pi.inv_apply, Pi.pow_apply, div_eq_mul_inv]; ring
    · simp only [Pi.pow_apply]
      field_simp [hsin_ne]
      ring
  have heq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  linarith

/-! ### 4. Column 1 Special Values: $\psi(r/m) + \gamma$ (`main.tex` lines 392–399) -/

/-- Evaluation $\psi(1) + \gamma = 0$. -/
theorem digamma_one_add_gamma : Real.digamma 1 + Real.eulerMascheroniConstant = 0 := by
  linarith [Real.digamma_one]

/-- Evaluation $\psi(1/2) + \gamma = -2\log 2$. -/
theorem digamma_one_half_add_gamma :
    Real.digamma (1 / 2) + Real.eulerMascheroniConstant = -2 * Real.log 2 := by
  have hc := Complex.digamma_one_half
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.digamma_ofReal,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)] at hc
  have hre := congrArg Complex.re hc
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_im,
    mul_zero, sub_zero] at hre
  linarith

/-- Evaluation $\psi(1/3) + \gamma = -3\log(3)/2 - \pi/(2\sqrt{3})$. -/
theorem digamma_one_third_add_gamma :
    Real.digamma (1 / 3) + Real.eulerMascheroniConstant =
      -3 * Real.log 3 / 2 - Real.pi / (2 * Real.sqrt 3) := by
  have hsum := real_digamma_one_third_add_two_thirds
  have hrefl := real_digamma_one_sub (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three,
    Real.sin_pi_div_three] at hrefl
  have hcot : Real.pi * ((1 / 2 : ℝ) / (Real.sqrt 3 / 2)) = Real.pi / Real.sqrt 3 := by
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hs3]
  rw [hcot] at hrefl
  have hgoal : 2 * (Real.digamma (1 / 3) + Real.eulerMascheroniConstant) =
      -3 * Real.log 3 - Real.pi / Real.sqrt 3 := by linarith
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  calc Real.digamma (1 / 3) + Real.eulerMascheroniConstant
      = (-3 * Real.log 3 - Real.pi / Real.sqrt 3) / 2 := by linarith
    _ = -3 * Real.log 3 / 2 - Real.pi / (2 * Real.sqrt 3) := by field_simp [hs3]

/-- Evaluation $\psi(2/3) + \gamma = -3\log(3)/2 + \pi/(2\sqrt{3})$. -/
theorem digamma_two_thirds_add_gamma :
    Real.digamma (2 / 3) + Real.eulerMascheroniConstant =
      -3 * Real.log 3 / 2 + Real.pi / (2 * Real.sqrt 3) := by
  linarith [real_digamma_one_third_add_two_thirds, digamma_one_third_add_gamma]

/-- Evaluation $\psi(1/4) + \gamma = -3\log 2 - \pi/2$. -/
theorem digamma_one_quarter_add_gamma :
    Real.digamma (1 / 4) + Real.eulerMascheroniConstant = -3 * Real.log 2 - Real.pi / 2 := by
  have hdup := real_digamma_two_mul (by norm_num : (0 : ℝ) < 1 / 4)
  rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
    show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num] at hdup
  have hrefl := real_digamma_one_sub (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four,
    Real.sin_pi_div_four, div_self (by positivity : Real.sqrt 2 / 2 ≠ 0), mul_one] at hrefl
  linarith [digamma_one_half_add_gamma]

/-- Evaluation $\psi(3/4) + \gamma = -3\log 2 + \pi/2$. -/
theorem digamma_three_quarters_add_gamma :
    Real.digamma (3 / 4) + Real.eulerMascheroniConstant = -3 * Real.log 2 + Real.pi / 2 := by
  have hdup := real_digamma_two_mul (by norm_num : (0 : ℝ) < 1 / 4)
  rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
    show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num] at hdup
  linarith [digamma_one_half_add_gamma, digamma_one_quarter_add_gamma]

/-- Evaluation $\psi(1/6) + \gamma = -\log(432)/2 - 3\pi/(2\sqrt{3})$. -/
theorem digamma_one_sixth_add_gamma :
    Real.digamma (1 / 6) + Real.eulerMascheroniConstant =
      -Real.log 432 / 2 - 3 * Real.pi / (2 * Real.sqrt 3) := by
  have hdup := real_digamma_two_mul (by norm_num : (0 : ℝ) < 1 / 6)
  rw [show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num,
    show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by norm_num] at hdup
  have hlog432 : Real.log 432 = 4 * Real.log 2 + 3 * Real.log 3 := by
    rw [show (432 : ℝ) = (2 : ℝ) ^ 4 * (3 : ℝ) ^ 3 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hstep : Real.digamma (1 / 6) + Real.eulerMascheroniConstant =
      2 * (Real.digamma (1 / 3) + Real.eulerMascheroniConstant) -
        (Real.digamma (2 / 3) + Real.eulerMascheroniConstant) - 2 * Real.log 2 := by linarith
  rw [hstep, digamma_one_third_add_gamma, digamma_two_thirds_add_gamma, hlog432]
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hs3]; ring

/-- Evaluation $\psi(5/6) + \gamma = -\log(432)/2 + 3\pi/(2\sqrt{3})$. -/
theorem digamma_five_sixths_add_gamma :
    Real.digamma (5 / 6) + Real.eulerMascheroniConstant =
      -Real.log 432 / 2 + 3 * Real.pi / (2 * Real.sqrt 3) := by
  have hrefl := real_digamma_one_sub (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num)
  rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num,
    show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring, Real.cos_pi_div_six,
    Real.sin_pi_div_six] at hrefl
  have hstep : Real.digamma (5 / 6) + Real.eulerMascheroniConstant =
      (Real.digamma (1 / 6) + Real.eulerMascheroniConstant) +
        Real.pi * (Real.sqrt 3 / 2 / (1 / 2)) := by linarith
  rw [hstep, digamma_one_sixth_add_gamma]
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs3]
  linear_combination 2 * Real.pi * hsq

/-! ### 5. Column 2 Special Values: $\psi'(r/m)$ (`main.tex` lines 392–399) -/

/-- Evaluation $\psi'(1) = \zeta(2)$. -/
theorem polygamma_one_at_one : Real.polygamma 1 1 = cohenZeta 2 := by
  rw [Real.polygamma_one_one, cohenZeta_two]

/-- Evaluation $\psi'(1/2) = 3\zeta(2)$. -/
theorem polygamma_one_at_one_half : Real.polygamma 1 (1 / 2) = 3 * cohenZeta 2 := by
  rw [Real.polygamma_one_one_half, cohenZeta_two]; ring

private lemma polygamma_one_one_third_sub_two_thirds :
    Real.polygamma 1 (1 / 3) - Real.polygamma 1 (2 / 3) = 9 * g3Constant := by
  have h1 : HasSum (fun n : ℕ ↦ 9 / (3 * (n : ℝ) + 1) ^ 2) (Real.polygamma 1 (1 / 3)) := by
    refine (Real.hasSum_polygamma_of_pos le_rfl (by norm_num : (0 : ℝ) < 1 / 3)).congr_fun
      fun n ↦ ?_
    have hd1 : 3 * (n : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (1 : ℝ) / 3 + (n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hd1, hd2]; ring
  have h2 : HasSum (fun n : ℕ ↦ 9 / (3 * (n : ℝ) + 2) ^ 2) (Real.polygamma 1 (2 / 3)) := by
    refine (Real.hasSum_polygamma_of_pos le_rfl (by norm_num : (0 : ℝ) < 2 / 3)).congr_fun
      fun n ↦ ?_
    have hd1 : 3 * (n : ℝ) + 2 ≠ 0 := by positivity
    have hd2 : (2 : ℝ) / 3 + (n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hd1, hd2]; ring
  exact (h1.sub h2).unique ((hasSum_g3Constant.mul_left 9).congr_fun fun n ↦ by ring)

/-- Evaluation $\psi'(1/3) = 4\zeta(2) + 9G_3 / 2$. -/
theorem polygamma_one_at_one_third :
    Real.polygamma 1 (1 / 3) = 4 * cohenZeta 2 + 9 * g3Constant / 2 := by
  have htrip := three_pow_mul_polygamma_three_mul_of_pos le_rfl (by norm_num : (0 : ℝ) < 1 / 3)
  rw [show (3 : ℝ) * (1 / 3) = 1 by norm_num, show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num,
    show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, show (3 : ℝ) ^ (1 + 1) = 9 by norm_num,
    polygamma_one_at_one] at htrip
  linarith [polygamma_one_one_third_sub_two_thirds]

/-- Evaluation $\psi'(2/3) = 4\zeta(2) - 9G_3 / 2$. -/
theorem polygamma_one_at_two_thirds :
    Real.polygamma 1 (2 / 3) = 4 * cohenZeta 2 - 9 * g3Constant / 2 := by
  linarith [polygamma_one_at_one_third, polygamma_one_one_third_sub_two_thirds]

private lemma polygamma_one_one_quarter_sub_three_quarters :
    Real.polygamma 1 (1 / 4) - Real.polygamma 1 (3 / 4) = 16 * catalanConstant := by
  let f : ℕ → ℝ := fun k ↦ 16 * ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 2)
  have heven : HasSum (fun n : ℕ ↦ f (2 * n)) (Real.polygamma 1 (1 / 4)) := by
    refine (Real.hasSum_polygamma_of_pos le_rfl (by norm_num : (0 : ℝ) < 1 / 4)).congr_fun
      fun n ↦ ?_
    have hd1 : 2 * ((2 * n : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (1 : ℝ) / 4 + (n : ℝ) ≠ 0 := by positivity
    dsimp only [f]
    rw [pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow]
    push_cast; field_simp [hd1, hd2]; ring
  have hodd : HasSum (fun n : ℕ ↦ f (2 * n + 1)) (-Real.polygamma 1 (3 / 4)) := by
    refine (Real.hasSum_polygamma_of_pos le_rfl (by norm_num : (0 : ℝ) < 3 / 4)).neg.congr_fun
      fun n ↦ ?_
    have hd1 : 2 * ((2 * n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (3 : ℝ) / 4 + (n : ℝ) ≠ 0 := by positivity
    dsimp only [f]
    rw [pow_succ, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow]
    push_cast; field_simp [hd1, hd2]; ring
  have hcat16 : HasSum f (Real.polygamma 1 (1 / 4) - Real.polygamma 1 (3 / 4)) := by
    rw [sub_eq_add_neg]; exact HasSum.even_add_odd (f := f) heven hodd
  exact hcat16.unique (hasSum_catalanConstant.mul_left 16)

/-- Evaluation $\psi'(1/4) = 6\zeta(2) + 8G$. -/
theorem polygamma_one_at_one_quarter :
    Real.polygamma 1 (1 / 4) = 6 * cohenZeta 2 + 8 * catalanConstant := by
  have hdup := Real.two_pow_mul_polygamma_two_mul_of_pos le_rfl (by norm_num : (0 : ℝ) < 1 / 4)
  rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
    show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num,
    show (2 : ℝ) ^ (1 + 1) = 4 by norm_num, polygamma_one_at_one_half] at hdup
  linarith [polygamma_one_one_quarter_sub_three_quarters]

/-- Evaluation $\psi'(3/4) = 6\zeta(2) - 8G$. -/
theorem polygamma_one_at_three_quarters :
    Real.polygamma 1 (3 / 4) = 6 * cohenZeta 2 - 8 * catalanConstant := by
  linarith [polygamma_one_at_one_quarter, polygamma_one_one_quarter_sub_three_quarters]

/-- Evaluation $\psi'(1/6) = 12\zeta(2) + 45G_3 / 2$. -/
theorem polygamma_one_at_one_sixth :
    Real.polygamma 1 (1 / 6) = 12 * cohenZeta 2 + 45 * g3Constant / 2 := by
  have hdup := Real.two_pow_mul_polygamma_two_mul_of_pos le_rfl (by norm_num : (0 : ℝ) < 1 / 6)
  rw [show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num,
    show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by norm_num,
    show (2 : ℝ) ^ (1 + 1) = 4 by norm_num, polygamma_one_at_one_third,
    polygamma_one_at_two_thirds] at hdup
  linarith

/-- Evaluation $\psi'(5/6) = 12\zeta(2) - 45G_3 / 2$. -/
theorem polygamma_one_at_five_sixths :
    Real.polygamma 1 (5 / 6) = 12 * cohenZeta 2 - 45 * g3Constant / 2 := by
  have hdup := Real.two_pow_mul_polygamma_two_mul_of_pos le_rfl (by norm_num : (0 : ℝ) < 1 / 3)
  rw [show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num,
    show (1 / 3 : ℝ) + 1 / 2 = 5 / 6 by norm_num,
    show (2 : ℝ) ^ (1 + 1) = 4 by norm_num, polygamma_one_at_one_third,
    polygamma_one_at_two_thirds] at hdup
  linarith

/-! ### 6. Column 3 Special Values: $\psi''(r/m)$ (`main.tex` lines 392–399) -/

/-- Evaluation $\psi''(1) = -2\zeta(3)$. -/
theorem polygamma_two_at_one : Real.polygamma 2 1 = -2 * cohenZeta 3 := by
  have hs := Real.hasSum_polygamma_of_pos (by omega : 1 ≤ 2) zero_lt_one
  have hz := (hasSum_cohenZeta (by omega : 2 ≤ 3)).mul_left (-2)
  refine hs.unique (hz.congr_fun fun n ↦ ?_)
  push_cast; norm_num; ring

/-- Evaluation $\psi''(1/2) = -14\zeta(3)$. -/
theorem polygamma_two_at_one_half : Real.polygamma 2 (1 / 2) = -14 * cohenZeta 3 := by
  have hdup := Real.two_pow_mul_polygamma_two_mul_of_pos (by omega : 1 ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    show (2 : ℝ) ^ (2 + 1) = 8 by norm_num, polygamma_two_at_one] at hdup
  linarith

/-- Evaluation $\psi''(1/3) = -26\zeta(3) - 4\pi^3 / (3\sqrt{3})$. -/
theorem polygamma_two_at_one_third :
    Real.polygamma 2 (1 / 3) = -26 * cohenZeta 3 - 4 * Real.pi ^ 3 / (3 * Real.sqrt 3) := by
  have htrip := three_pow_mul_polygamma_three_mul_of_pos (by omega : 1 ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 3)
  rw [show (3 : ℝ) * (1 / 3) = 1 by norm_num, show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num,
    show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, show (3 : ℝ) ^ (2 + 1) = 27 by norm_num,
    polygamma_two_at_one] at htrip
  have hrefl := polygamma_two_one_sub_sub (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three,
    Real.sin_pi_div_three] at hrefl
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrhs : 2 * Real.pi ^ 3 * (1 / 2) / (Real.sqrt 3 / 2) ^ 3 =
      8 * Real.pi ^ 3 / (3 * Real.sqrt 3) := by
    rw [div_pow, show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, hsq]
    field_simp [hs3]; ring
  rw [hrhs] at hrefl
  have h2 : 2 * Real.polygamma 2 (1 / 3) =
      -52 * cohenZeta 3 - 8 * Real.pi ^ 3 / (3 * Real.sqrt 3) := by linarith
  calc Real.polygamma 2 (1 / 3)
      = (-52 * cohenZeta 3 - 8 * Real.pi ^ 3 / (3 * Real.sqrt 3)) / 2 := by linarith
    _ = -26 * cohenZeta 3 - 4 * Real.pi ^ 3 / (3 * Real.sqrt 3) := by field_simp [hs3]; ring

/-- Evaluation $\psi''(2/3) = -26\zeta(3) + 4\pi^3 / (3\sqrt{3})$. -/
theorem polygamma_two_at_two_thirds :
    Real.polygamma 2 (2 / 3) = -26 * cohenZeta 3 + 4 * Real.pi ^ 3 / (3 * Real.sqrt 3) := by
  have htrip := three_pow_mul_polygamma_three_mul_of_pos (by omega : 1 ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 3)
  rw [show (3 : ℝ) * (1 / 3) = 1 by norm_num, show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num,
    show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, show (3 : ℝ) ^ (2 + 1) = 27 by norm_num,
    polygamma_two_at_one, polygamma_two_at_one_third] at htrip
  linarith

/-- Evaluation $\psi''(1/4) = -56\zeta(3) - 2\pi^3$. -/
theorem polygamma_two_at_one_quarter :
    Real.polygamma 2 (1 / 4) = -56 * cohenZeta 3 - 2 * Real.pi ^ 3 := by
  have hdup := Real.two_pow_mul_polygamma_two_mul_of_pos (by omega : 1 ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 4)
  rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
    show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num,
    show (2 : ℝ) ^ (2 + 1) = 8 by norm_num, polygamma_two_at_one_half] at hdup
  have hrefl := polygamma_two_one_sub_sub (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four,
    Real.sin_pi_div_four] at hrefl
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrhs : 2 * Real.pi ^ 3 * (Real.sqrt 2 / 2) / (Real.sqrt 2 / 2) ^ 3 = 4 * Real.pi ^ 3 := by
    rw [div_pow, show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, hsq]
    field_simp [hs2]; ring
  rw [hrhs] at hrefl
  linarith

/-- Evaluation $\psi''(3/4) = -56\zeta(3) + 2\pi^3$. -/
theorem polygamma_two_at_three_quarters :
    Real.polygamma 2 (3 / 4) = -56 * cohenZeta 3 + 2 * Real.pi ^ 3 := by
  have hdup := Real.two_pow_mul_polygamma_two_mul_of_pos (by omega : 1 ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 4)
  rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
    show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num,
    show (2 : ℝ) ^ (2 + 1) = 8 by norm_num, polygamma_two_at_one_half,
    polygamma_two_at_one_quarter] at hdup
  linarith

/-- Evaluation $\psi''(1/6) = -182\zeta(3) - 12\pi^3 / \sqrt{3}$. -/
theorem polygamma_two_at_one_sixth :
    Real.polygamma 2 (1 / 6) = -182 * cohenZeta 3 - 12 * Real.pi ^ 3 / Real.sqrt 3 := by
  have hdup := Real.two_pow_mul_polygamma_two_mul_of_pos (by omega : 1 ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 6)
  rw [show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num,
    show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by norm_num,
    show (2 : ℝ) ^ (2 + 1) = 8 by norm_num, polygamma_two_at_one_third,
    polygamma_two_at_two_thirds] at hdup
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have h1 : Real.polygamma 2 (1 / 6) =
      8 * (-26 * cohenZeta 3 - 4 * Real.pi ^ 3 / (3 * Real.sqrt 3)) -
        (-26 * cohenZeta 3 + 4 * Real.pi ^ 3 / (3 * Real.sqrt 3)) := by linarith
  rw [h1]; field_simp [hs3]; ring

/-- Evaluation $\psi''(5/6) = -182\zeta(3) + 12\pi^3 / \sqrt{3}$. -/
theorem polygamma_two_at_five_sixths :
    Real.polygamma 2 (5 / 6) = -182 * cohenZeta 3 + 12 * Real.pi ^ 3 / Real.sqrt 3 := by
  have hdup := Real.two_pow_mul_polygamma_two_mul_of_pos (by omega : 1 ≤ 2)
    (by norm_num : (0 : ℝ) < 1 / 3)
  rw [show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num,
    show (1 / 3 : ℝ) + 1 / 2 = 5 / 6 by norm_num,
    show (2 : ℝ) ^ (2 + 1) = 8 by norm_num, polygamma_two_at_one_third,
    polygamma_two_at_two_thirds] at hdup
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have h1 : Real.polygamma 2 (5 / 6) =
      8 * (-26 * cohenZeta 3 + 4 * Real.pi ^ 3 / (3 * Real.sqrt 3)) -
        (-26 * cohenZeta 3 - 4 * Real.pi ^ 3 / (3 * Real.sqrt 3)) := by linarith
  rw [h1]; field_simp [hs3]; ring

end Papers.arxiv_2212_01095
