module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Confluences of
   exceptional points and a systematic classification of quantum catastrophes", arXiv:2202.02554
   (v1), https://arxiv.org/abs/2202.02554, DOI: https://doi.org/10.1038/s41598-022-07345-7.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02554.ChebyshevSpectrum

/-!
# Ten-Dimensional Spectral Curves, Branch Expansions, and Canonical $\mathrm{EP10}$ Form

Formalization of Sections 5.2 and 6.1 of Miloslav Znojil, *Confluences of exceptional points and a
systematic classification of quantum catastrophes* (`arXiv:2202.02554v1`):

1. **Secular polynomial at $N = 10$ (`Eq. \ref{desit}`) and $\mathrm{EP10}$ factorization
   (`Eq. \ref{fac10}`)**:
   $P^{(10)}(F, w) = F^{10} + (-9 + w^2)F^8 + (28 - 6w^2)F^6 + (-35 + 11w^2)F^4 +
   (15 - 6w^2)F^2 - 1 + w^2$, specializing at $w = \pm 1$ to
   $F^2 (F^2 - 1)^2 (F^2 - 3)^2$.
2. **Closed-form coupling inversion curves $w_\pm(F)$ (`Section 5.2`)**: exact implicit-function
   branches $w_\pm(F) = \pm \bigl((F^2 - 1)^2 - F^2\bigr)^{-1} \sqrt{1 - F^{10} + 9F^8 - 28F^6 +
   35F^4 - 15F^2}$ solving $P^{(10)}(F, w_\pm(F)) = 0$.
3. **Fourth-order local Taylor approximations near $F = 0$, $F = 1$, and $F = \sqrt{3}$
   (`Section 5.2`)**: rigorous remainder bounds establishing the local well profiles
   $-1 + \frac{9}{2}F^2 + \frac{201}{8}F^4 + O(F^6)$ near $F = 0$,
   $-1 + 8(F - 1)^2 - 24(F - 1)^3 + 122(F - 1)^4 + O((F - 1)^5)$ near $F = 1$, and
   $-1 + 72(F - \sqrt{3})^2 - 648\sqrt{3}(F - \sqrt{3})^3 + 16782(F - \sqrt{3})^4 +
   O((F - \sqrt{3})^5)$ near $F = \sqrt{3}$.
4. **Canonical $10 \times 10$ Jordan normal form at $w = 1$ (`Section 6.1`, `Eq. \ref{eosset}`)**:
   explicit evaluation of the five confluent energies
   $(-\sqrt{3}, -1, 0, 1, \sqrt{3})$ and similarity of $H^{(10)}(0, 1)$ to
   $\mathrm{diag}(J^{(2)}(-\sqrt{3}), J^{(2)}(-1), J^{(2)}(0), J^{(2)}(1), J^{(2)}(\sqrt{3}))$.

## Main declarations

* `secularPoly10`, `centralToyHam4_charpoly_eval`, `secularPoly10_at_one`,
  `secularPoly10_at_neg_one`.
* `couplingCurveRadicand`, `couplingCurveDenom`, `couplingCurvePlus`, `couplingCurveMinus`,
  `secularPoly10_couplingCurvePlus_eq_zero`, `secularPoly10_couplingCurveMinus_eq_zero`.
* `couplingCurveMinus_taylor_zero`, `couplingCurvePlus_taylor_one`,
  `couplingCurveMinus_taylor_sqrt_three`.
* `epConfluenceEnergy5_eq`, `isSimilar_centralToyHam4_one_canonical10`.

## Source correspondence

* `parlme.tex` (`arXiv:2202.02554v1`):
  * Eq.  (Section 5.2): `secularPoly10`, `centralToyHam4_charpoly_eval`.
  * Eq.  (Section 5.2): `secularPoly10_at_one`, `secularPoly10_at_neg_one`.
  * Section 5.2 implicit curve $w_\pm(F)$ and local Taylor approximations:
    `couplingCurveRadicand`, `couplingCurveDenom`, `couplingCurvePlus`, `couplingCurveMinus`,
    `secularPoly10_couplingCurvePlus_eq_zero`, `secularPoly10_couplingCurveMinus_eq_zero`,
    `couplingCurveMinus_taylor_zero`, `couplingCurvePlus_taylor_one`,
    `couplingCurveMinus_taylor_sqrt_three`.
  * Eq.  (Section 6.1): `epConfluenceEnergy5_eq`,
    `isSimilar_centralToyHam4_one_canonical10`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2202_02554

/-! ### Part 1: Ten-Dimensional Secular Polynomial (`Eq. \ref{desit}`) -/

/-- Exact secular polynomial $P^{(10)}(F, w)$ (`Eq. \ref{desit}`) of the $10 \times 10$
central-interaction Hamiltonian $H^{(10)}(w)$. -/
def secularPoly10 (F w : ℂ) : ℂ :=
  F ^ 10 + (-9 + w ^ 2) * F ^ 8 + (28 - 6 * w ^ 2) * F ^ 6 +
    (-35 + 11 * w ^ 2) * F ^ 4 + (15 - 6 * w ^ 2) * F ^ 2 - 1 + w ^ 2

/-- Definitional expansion of `secularPoly10`. -/
theorem secularPoly10_def (F w : ℂ) :
    secularPoly10 F w =
      F ^ 10 + (-9 + w ^ 2) * F ^ 8 + (28 - 6 * w ^ 2) * F ^ 6 +
        (-35 + 11 * w ^ 2) * F ^ 4 + (15 - 6 * w ^ 2) * F ^ 2 - 1 + w ^ 2 :=
  rfl

private lemma chebyshevU_four (x : ℂ) :
    (Polynomial.Chebyshev.U ℂ 4).eval x = 16 * x ^ 4 - 12 * x ^ 2 + 1 := by
  have h2 : (Polynomial.Chebyshev.U ℂ 2).eval x = 4 * x ^ 2 - 1 := by
    simp [Polynomial.Chebyshev.U_two]
  have h3 : (Polynomial.Chebyshev.U ℂ 3).eval x = 8 * x ^ 3 - 4 * x := by
    have h := congrArg (fun p : ℂ[X] ↦ p.eval x) (Polynomial.Chebyshev.U_add_two ℂ 1)
    simp only [Int.reduceAdd, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.Chebyshev.U_one] at h
    rw [h2] at h
    linear_combination h
  have h4 := congrArg (fun p : ℂ[X] ↦ p.eval x) (Polynomial.Chebyshev.U_add_two ℂ 2)
  simp only [Int.reduceAdd, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at h4
  rw [h3, h2] at h4
  linear_combination h4

private lemma chebyshevU_five (x : ℂ) :
    (Polynomial.Chebyshev.U ℂ 5).eval x = 32 * x ^ 5 - 32 * x ^ 3 + 6 * x := by
  have h3 : (Polynomial.Chebyshev.U ℂ 3).eval x = 8 * x ^ 3 - 4 * x := by
    have h2 : (Polynomial.Chebyshev.U ℂ 2).eval x = 4 * x ^ 2 - 1 := by
      simp [Polynomial.Chebyshev.U_two]
    have h := congrArg (fun p : ℂ[X] ↦ p.eval x) (Polynomial.Chebyshev.U_add_two ℂ 1)
    simp only [Int.reduceAdd, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.Chebyshev.U_one] at h
    rw [h2] at h
    linear_combination h
  have h4 := chebyshevU_four x
  have h5 := congrArg (fun p : ℂ[X] ↦ p.eval x) (Polynomial.Chebyshev.U_add_two ℂ 3)
  simp only [Int.reduceAdd, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at h5
  rw [h4, h3] at h5
  linear_combination h5

/-- For $N = 10$ ($J = 4$), the characteristic polynomial of `centralToyHam 4 w` evaluates at $F$
to `secularPoly10 F w` (`Eq. \ref{desit}`). -/
theorem centralToyHam4_charpoly_eval (w F : ℂ) :
    (centralToyHam 4 w).charpoly.eval F = secularPoly10 F w := by
  rw [centralToyHam_charpoly_eval 4 w F]
  norm_num only
  rw [chebyshevU_five (F / 2), chebyshevU_four (F / 2), secularPoly10_def]
  ring

/-- Factorization $P^{(10)}(F, 1) = F^2 (F^2 - 1)^2 (F^2 - 3)^2$ at the right $\mathrm{EP10}$
boundary $w = 1$ (`Eq. \ref{fac10}`). -/
theorem secularPoly10_at_one (F : ℂ) :
    secularPoly10 F 1 = F ^ 2 * (F ^ 2 - 1) ^ 2 * (F ^ 2 - 3) ^ 2 := by
  rw [secularPoly10_def]
  ring

/-- Factorization $P^{(10)}(F, -1) = F^2 (F^2 - 1)^2 (F^2 - 3)^2$ at the left $\mathrm{EP10}$
boundary $w = -1$ (`Eq. \ref{fac10}`). -/
theorem secularPoly10_at_neg_one (F : ℂ) :
    secularPoly10 F (-1) = F ^ 2 * (F ^ 2 - 1) ^ 2 * (F ^ 2 - 3) ^ 2 := by
  rw [secularPoly10_def]
  ring

/-! ### Part 2: Closed-Form Coupling Curves $w_\pm(F)$ and Local Taylor Approximations -/

/-- Radicand $R(F) = 1 - F^{10} + 9F^8 - 28F^6 + 35F^4 - 15F^2$ in the explicit coupling formula
$w_\pm(F)$ (`Section 5.2`). -/
def couplingCurveRadicand (F : ℝ) : ℝ :=
  1 - F ^ 10 + 9 * F ^ 8 - 28 * F ^ 6 + 35 * F ^ 4 - 15 * F ^ 2

/-- Denominator $D(F) = (F^2 - 1)^2 - F^2$ in the explicit coupling formula $w_\pm(F)$
(`Section 5.2`). -/
def couplingCurveDenom (F : ℝ) : ℝ :=
  (F ^ 2 - 1) ^ 2 - F ^ 2

/-- Positive branch $w_+(F) = ((F^2 - 1)^2 - F^2)^{-1} \sqrt{R(F)}$ (`Section 5.2`). -/
noncomputable def couplingCurvePlus (F : ℝ) : ℝ :=
  (couplingCurveDenom F)⁻¹ * Real.sqrt (couplingCurveRadicand F)

/-- Negative branch $w_-(F) = -((F^2 - 1)^2 - F^2)^{-1} \sqrt{R(F)}$ (`Section 5.2`). -/
noncomputable def couplingCurveMinus (F : ℝ) : ℝ :=
  -(couplingCurveDenom F)⁻¹ * Real.sqrt (couplingCurveRadicand F)

private lemma secularPoly10_ofReal (F w : ℝ) :
    secularPoly10 (F : ℂ) (w : ℂ) =
      (((couplingCurveDenom F) ^ 2 * w ^ 2 - couplingCurveRadicand F : ℝ) : ℂ) := by
  simp only [secularPoly10, couplingCurveDenom, couplingCurveRadicand, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  ring

/-- Wherever `couplingCurveDenom F ≠ 0` and `0 ≤ couplingCurveRadicand F`, `w = couplingCurvePlus F`
solves $P^{(10)}(F, w) = 0$. -/
theorem secularPoly10_couplingCurvePlus_eq_zero {F : ℝ}
    (hden : couplingCurveDenom F ≠ 0) (hrad : 0 ≤ couplingCurveRadicand F) :
    secularPoly10 (F : ℂ) (couplingCurvePlus F : ℂ) = 0 := by
  rw [secularPoly10_ofReal, Complex.ofReal_eq_zero]
  dsimp [couplingCurvePlus]
  rw [mul_pow, Real.sq_sqrt hrad, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hden),
    one_mul, sub_self]

/-- Wherever `couplingCurveDenom F ≠ 0` and `0 ≤ couplingCurveRadicand F`,
`w = couplingCurveMinus F` solves $P^{(10)}(F, w) = 0$. -/
theorem secularPoly10_couplingCurveMinus_eq_zero {F : ℝ}
    (hden : couplingCurveDenom F ≠ 0) (hrad : 0 ≤ couplingCurveRadicand F) :
    secularPoly10 (F : ℂ) (couplingCurveMinus F : ℂ) = 0 := by
  rw [secularPoly10_ofReal, Complex.ofReal_eq_zero]
  dsimp [couplingCurveMinus]
  rw [mul_pow, neg_pow, Even.neg_one_pow (by decide : Even 2), one_mul, Real.sq_sqrt hrad,
    inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hden), one_mul, sub_self]

private lemma abs_mul_pow_le {s h B : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) {k : ℕ}
    (hk : |h| ^ k ≤ B) : |s * h ^ k| ≤ 2 * B := by
  rw [abs_mul, abs_of_nonneg hs0, abs_pow]
  have hk0 : 0 ≤ |h| ^ k := pow_nonneg (abs_nonneg h) k
  nlinarith

/-- **Fourth-order local Taylor approximation near $F = 0$ (`Section 5.2`)**:
$w_-(F) = -1 + \frac{9}{2}F^2 + \frac{201}{8}F^4 + O(F^6)$, proved with an explicit remainder
bound for $|F| \le 1/4$. -/
theorem couplingCurveMinus_taylor_zero {F : ℝ} (hF : |F| ≤ 1 / 4) :
    |couplingCurveMinus F - (-1 + (9 / 2) * F ^ 2 + (201 / 8) * F ^ 4)| ≤ 1000 * |F| ^ 6 := by
  have hF2 : F ^ 2 ≤ 1 / 16 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg F]
  have hF2_nn : 0 ≤ F ^ 2 := sq_nonneg F
  have hF4_nn : 0 ≤ F ^ 4 := by nlinarith
  have hF4 : F ^ 4 ≤ 1 / 256 := by nlinarith
  have hF6_nn : 0 ≤ F ^ 6 := by nlinarith
  have hF6 : F ^ 6 ≤ 1 / 4096 := by nlinarith
  have hF8_nn : 0 ≤ F ^ 8 := by nlinarith
  have hF8 : F ^ 8 ≤ 1 / 65536 := by nlinarith
  have hF10_nn : 0 ≤ F ^ 10 := by nlinarith
  have hF10 : F ^ 10 ≤ 1 / 1048576 := by nlinarith
  have hrad : 1 / 32 ≤ couplingCurveRadicand F := by
    dsimp [couplingCurveRadicand]; linarith
  have hden : 3 / 4 ≤ couplingCurveDenom F := by
    dsimp [couplingCurveDenom]; nlinarith
  let T0 : ℝ := -1 + (9 / 2) * F ^ 2 + (201 / 8) * F ^ 4
  have hT0_neg : T0 ≤ -1 / 2 := by dsimp [T0]; nlinarith
  have hsqrt_pos : 1 / 6 ≤ Real.sqrt (couplingCurveRadicand F) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hsum_pos : 1 / 2 ≤ Real.sqrt (couplingCurveRadicand F) - couplingCurveDenom F * T0 := by
    nlinarith
  have hdiff_eq : couplingCurveMinus F - T0 =
      (couplingCurveDenom F ^ 2 * T0 ^ 2 - couplingCurveRadicand F) /
        (couplingCurveDenom F * (Real.sqrt (couplingCurveRadicand F) -
          couplingCurveDenom F * T0)) := by
    dsimp [couplingCurveMinus]
    have hsq : Real.sqrt (couplingCurveRadicand F) ^ 2 = couplingCurveRadicand F :=
      Real.sq_sqrt (by linarith)
    have hden_ne : couplingCurveDenom F ≠ 0 := by linarith
    have hsum_ne : Real.sqrt (couplingCurveRadicand F) - couplingCurveDenom F * T0 ≠ 0 := by
      linarith
    field_simp [hden_ne, hsum_ne]
    linear_combination -hsq
  have hnum_fac : couplingCurveDenom F ^ 2 * T0 ^ 2 - couplingCurveRadicand F =
      F ^ 6 * ((2633 / 8) - (64607 / 64) * F ^ 2 - (36103 / 32) * F ^ 4 +
        (355659 / 64) * F ^ 6 - (113967 / 32) * F ^ 8 + (40401 / 64) * F ^ 10) := by
    dsimp [couplingCurveDenom, couplingCurveRadicand, T0]
    ring
  have hpoly_bound :
      |(2633 / 8) - (64607 / 64) * F ^ 2 - (36103 / 32) * F ^ 4 +
        (355659 / 64) * F ^ 6 - (113967 / 32) * F ^ 8 + (40401 / 64) * F ^ 10| ≤ 338 := by
    rw [abs_le]
    constructor <;> linarith
  have hden_prod : 3 / 8 ≤ couplingCurveDenom F *
      (Real.sqrt (couplingCurveRadicand F) - couplingCurveDenom F * T0) := by
    nlinarith
  rw [hdiff_eq, abs_div, hnum_fac, abs_mul, abs_pow,
    abs_of_pos (show 0 < couplingCurveDenom F *
      (Real.sqrt (couplingCurveRadicand F) - couplingCurveDenom F * T0) by linarith)]
  rw [div_le_iff₀ (by linarith)]
  have h6_nn : 0 ≤ |F| ^ 6 := pow_nonneg (abs_nonneg F) 6
  have h1 := mul_le_mul_of_nonneg_right hpoly_bound h6_nn
  have h2 := mul_le_mul_of_nonneg_left hden_prod (show (0 : ℝ) ≤ 1000 * |F| ^ 6 by positivity)
  linarith

/-- **Fourth-order local Taylor approximation near $F = 1$ (`Section 5.2`)**:
$w_+(F) = -1 + 8(F - 1)^2 - 24(F - 1)^3 + 122(F - 1)^4 + O((F - 1)^5)$, proved with an explicit
remainder bound for $|F - 1| \le 1/20$. -/
theorem couplingCurvePlus_taylor_one {F : ℝ} (hF : |F - 1| ≤ 1 / 20) :
    |couplingCurvePlus F -
      (-1 + 8 * (F - 1) ^ 2 - 24 * (F - 1) ^ 3 + 122 * (F - 1) ^ 4)| ≤
      10 ^ 7 * |F - 1| ^ 5 := by
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, F - 1 = h := ⟨F - 1, rfl⟩
  rw [hh_def] at hF ⊢
  have hF_eq : F = 1 + h := by linear_combination hh_def
  have hh_abs : |h| ≤ 1 / 20 := hF
  have hh_lo : -(1 / 20) ≤ h := (abs_le.mp hh_abs).1
  have hh_hi : h ≤ 1 / 20 := (abs_le.mp hh_abs).2
  have hh2 : h ^ 2 ≤ 1 / 400 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg h]
  have hrad_eq : couplingCurveRadicand F =
      1 + 4 * h - 18 * h ^ 2 - 36 * h ^ 3 + 35 * h ^ 4 + 84 * h ^ 5 + 14 * h ^ 6 -
        48 * h ^ 7 - 36 * h ^ 8 - 10 * h ^ 9 - h ^ 10 := by
    dsimp [couplingCurveRadicand]; rw [hF_eq]; ring
  have hden_eq : couplingCurveDenom F = -1 - 2 * h + 3 * h ^ 2 + 4 * h ^ 3 + h ^ 4 := by
    dsimp [couplingCurveDenom]; rw [hF_eq]; ring
  have hrad_nn : 0 ≤ couplingCurveRadicand F := by
    have h1 : 0 ≤ h ^ 2 := sq_nonneg h
    have h3_lo : -(1 / 20 : ℝ) * h ^ 2 ≤ h ^ 3 := by nlinarith
    have h3_hi : h ^ 3 ≤ (1 / 20 : ℝ) * h ^ 2 := by nlinarith
    have h4 : 0 ≤ h ^ 4 := by nlinarith
    have h5 : -(1 / 20 : ℝ) * h ^ 4 ≤ h ^ 5 := by nlinarith
    have h6 : 0 ≤ h ^ 6 := by nlinarith
    have h7 : h ^ 7 ≤ (1 / 20 : ℝ) * h ^ 6 := by nlinarith
    have h8_nn : 0 ≤ h ^ 8 := by nlinarith
    have h8 : h ^ 8 ≤ (1 / 400 : ℝ) * h ^ 6 := by nlinarith
    have h9 : h ^ 9 ≤ (1 / 20 : ℝ) * h ^ 8 := by nlinarith
    have h10 : h ^ 10 ≤ (1 / 400 : ℝ) * h ^ 8 := by nlinarith
    rw [hrad_eq]; linarith
  have hden_neg : couplingCurveDenom F ≤ -4 / 5 := by
    have h1 : 0 ≤ h ^ 2 := sq_nonneg h
    have h3 : h ^ 3 ≤ (1 / 20 : ℝ) * h ^ 2 := by nlinarith
    have h4 : h ^ 4 ≤ (1 / 400 : ℝ) * h ^ 2 := by nlinarith
    rw [hden_eq]; linarith
  let T1 : ℝ := -1 + 8 * h ^ 2 - 24 * h ^ 3 + 122 * h ^ 4
  have hT1_lo : -3 / 2 ≤ T1 := by
    dsimp [T1]
    have h3 : h ^ 3 ≤ (1 / 20 : ℝ) * h ^ 2 := by nlinarith [sq_nonneg h]
    nlinarith [sq_nonneg h, sq_nonneg (h ^ 2)]
  have hT1_hi : T1 ≤ -1 / 2 := by
    dsimp [T1]
    have h3 : -(1 / 20 : ℝ) * h ^ 2 ≤ h ^ 3 := by nlinarith [sq_nonneg h]
    have h4 : h ^ 4 ≤ (1 / 400 : ℝ) * h ^ 2 := by nlinarith [sq_nonneg h]
    nlinarith [sq_nonneg h]
  have hsum_pos : 2 / 5 ≤ Real.sqrt (couplingCurveRadicand F) + couplingCurveDenom F * T1 := by
    have hsq_nn : 0 ≤ Real.sqrt (couplingCurveRadicand F) := Real.sqrt_nonneg _
    nlinarith
  have hdiff_eq : couplingCurvePlus F - T1 =
      (couplingCurveRadicand F - couplingCurveDenom F ^ 2 * T1 ^ 2) /
        (couplingCurveDenom F * (Real.sqrt (couplingCurveRadicand F) +
          couplingCurveDenom F * T1)) := by
    dsimp [couplingCurvePlus]
    have hsq : Real.sqrt (couplingCurveRadicand F) ^ 2 = couplingCurveRadicand F :=
      Real.sq_sqrt hrad_nn
    have hden_ne : couplingCurveDenom F ≠ 0 := by linarith
    have hsum_ne : Real.sqrt (couplingCurveRadicand F) + couplingCurveDenom F * T1 ≠ 0 := by
      linarith
    field_simp [hden_ne, hsum_ne]
    linear_combination hsq
  have hnum_fac :
      ∃ Q : ℝ, |Q| ≤ 2000000 ∧
        couplingCurveRadicand F - couplingCurveDenom F ^ 2 * T1 ^ 2 = h ^ 5 * Q := by
    let Q : ℝ :=
      944 - 544 * h - 7928 * h ^ 2 + 3651 * h ^ 3 - 21482 * h ^ 4 - 53329 * h ^ 5 +
        204256 * h ^ 6 + 198712 * h ^ 7 - 188688 * h ^ 8 - 283128 * h ^ 9 - 113216 * h ^ 10 -
        14884 * h ^ 11
    refine ⟨Q, ?_, ?_⟩
    · dsimp [Q]
      have ha1 : |h| ≤ 1 := by linarith
      have hpow (k : ℕ) : |h| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg h) ha1
      have hp1 := hpow 1
      have hp2 := hpow 2
      have hp3 := hpow 3
      have hp4 := hpow 4
      have hp5 := hpow 5
      have hp6 := hpow 6
      have hp7 := hpow 7
      have hp8 := hpow 8
      have hp9 := hpow 9
      have hp10 := hpow 10
      have hp11 := hpow 11
      have hb1 := abs_sub (944 - 544 * h - 7928 * h ^ 2 + 3651 * h ^ 3 - 21482 * h ^ 4 -
        53329 * h ^ 5 + 204256 * h ^ 6 + 198712 * h ^ 7 - 188688 * h ^ 8 - 283128 * h ^ 9 -
        113216 * h ^ 10) (14884 * h ^ 11)
      have hb2 := abs_sub (944 - 544 * h - 7928 * h ^ 2 + 3651 * h ^ 3 - 21482 * h ^ 4 -
        53329 * h ^ 5 + 204256 * h ^ 6 + 198712 * h ^ 7 - 188688 * h ^ 8 - 283128 * h ^ 9)
        (113216 * h ^ 10)
      have hb3 := abs_sub (944 - 544 * h - 7928 * h ^ 2 + 3651 * h ^ 3 - 21482 * h ^ 4 -
        53329 * h ^ 5 + 204256 * h ^ 6 + 198712 * h ^ 7 - 188688 * h ^ 8) (283128 * h ^ 9)
      have hb4 := abs_sub (944 - 544 * h - 7928 * h ^ 2 + 3651 * h ^ 3 - 21482 * h ^ 4 -
        53329 * h ^ 5 + 204256 * h ^ 6 + 198712 * h ^ 7) (188688 * h ^ 8)
      have hb5 := abs_add_le (944 - 544 * h - 7928 * h ^ 2 + 3651 * h ^ 3 - 21482 * h ^ 4 -
        53329 * h ^ 5 + 204256 * h ^ 6) (198712 * h ^ 7)
      have hb6 := abs_add_le (944 - 544 * h - 7928 * h ^ 2 + 3651 * h ^ 3 - 21482 * h ^ 4 -
        53329 * h ^ 5) (204256 * h ^ 6)
      have hb7 := abs_sub (944 - 544 * h - 7928 * h ^ 2 + 3651 * h ^ 3 - 21482 * h ^ 4)
        (53329 * h ^ 5)
      have hb8 := abs_sub (944 - 544 * h - 7928 * h ^ 2 + 3651 * h ^ 3) (21482 * h ^ 4)
      have hb9 := abs_add_le (944 - 544 * h - 7928 * h ^ 2) (3651 * h ^ 3)
      have hb10 := abs_sub (944 - 544 * h) (7928 * h ^ 2)
      have hb11 := abs_sub (944 : ℝ) (544 * h)
      simp only [abs_mul, abs_pow, Nat.abs_ofNat] at hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11
      rw [pow_one] at hp1
      linarith
    · rw [hrad_eq, hden_eq]; dsimp [T1, Q]; ring
  obtain ⟨Q, hQ_bound, hnum_eq⟩ := hnum_fac
  have habs_den : 4 / 5 ≤ |couplingCurveDenom F| := by
    rw [abs_of_neg (by linarith)]; linarith
  have habs_sum : 2 / 5 ≤ |Real.sqrt (couplingCurveRadicand F) + couplingCurveDenom F * T1| := by
    rw [abs_of_pos (by linarith)]; exact hsum_pos
  have habs_prod : 8 / 25 ≤ |couplingCurveDenom F *
      (Real.sqrt (couplingCurveRadicand F) + couplingCurveDenom F * T1)| := by
    rw [abs_mul]; nlinarith [abs_nonneg (couplingCurveDenom F)]
  change |couplingCurvePlus F - T1| ≤ 10 ^ 7 * |h| ^ 5
  rw [hdiff_eq, abs_div, hnum_eq, abs_mul, abs_pow, div_le_iff₀ (by linarith)]
  have h5_nn : 0 ≤ |h| ^ 5 := pow_nonneg (abs_nonneg h) 5
  have h1 := mul_le_mul_of_nonneg_right hQ_bound h5_nn
  have h2 := mul_le_mul_of_nonneg_left habs_prod (show (0 : ℝ) ≤ 10 ^ 7 * |h| ^ 5 by positivity)
  linarith

private lemma sqrt_three_taylor_expansions {F s h : ℝ} (hs2 : s ^ 2 = 3) (hF_eq : F = s + h) :
    couplingCurveRadicand F =
      1 + 12 * s * h - 6 * h ^ 2 - 244 * s * h ^ 3 - 1225 * h ^ 4 - 924 * s * h ^ 5 -
        1162 * h ^ 6 - 288 * s * h ^ 7 - 126 * h ^ 8 - 10 * s * h ^ 9 - h ^ 10 ∧
    couplingCurveDenom F = 1 + 6 * s * h + 15 * h ^ 2 + 4 * s * h ^ 3 + h ^ 4 ∧
    (couplingCurveDenom F) ^ 2 * (-1 + 72 * h ^ 2 - 648 * s * h ^ 3 + 16782 * h ^ 4) ^ 2 -
      couplingCurveRadicand F =
      h ^ 5 * (-281040 * s - 2920592 * h + 4615976 * s * h ^ 2 - 56668145 * h ^ 3 +
        1031082346 * s * h ^ 4 + 27923780593 * h ^ 5 + 45356194560 * s * h ^ 6 +
        96158473584 * h ^ 7 + 35508747600 * s * h ^ 8 + 21449259864 * h ^ 9 +
        2231334720 * s * h ^ 10 + 281635524 * h ^ 11) := by
  have hs3 : s ^ 3 = 3 * s := by linear_combination s * hs2
  have hs4 : s ^ 4 = 9 := by linear_combination (s ^ 2 + 3) * hs2
  have hs5 : s ^ 5 = 9 * s := by linear_combination s * hs4
  have hs6 : s ^ 6 = 27 := by linear_combination (s ^ 4 + 3 * s ^ 2 + 9) * hs2
  have hs7 : s ^ 7 = 27 * s := by linear_combination s * hs6
  have hs8 : s ^ 8 = 81 := by linear_combination (s ^ 6 + 3 * s ^ 4 + 9 * s ^ 2 + 27) * hs2
  have hs9 : s ^ 9 = 81 * s := by linear_combination s * hs8
  have hs10 : s ^ 10 = 243 := by
    linear_combination (s ^ 8 + 3 * s ^ 6 + 9 * s ^ 4 + 27 * s ^ 2 + 81) * hs2
  have hrad : couplingCurveRadicand F =
      1 + 12 * s * h - 6 * h ^ 2 - 244 * s * h ^ 3 - 1225 * h ^ 4 - 924 * s * h ^ 5 -
        1162 * h ^ 6 - 288 * s * h ^ 7 - 126 * h ^ 8 - 10 * s * h ^ 9 - h ^ 10 := by
    dsimp [couplingCurveRadicand]; rw [hF_eq]
    ring_nf
    simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10]
    ring
  have hden : couplingCurveDenom F = 1 + 6 * s * h + 15 * h ^ 2 + 4 * s * h ^ 3 + h ^ 4 := by
    dsimp [couplingCurveDenom]; rw [hF_eq]
    ring_nf
    simp only [hs2, hs3, hs4]
    ring
  refine ⟨hrad, hden, ?_⟩
  rw [hrad, hden]
  ring_nf
  simp only [hs2, hs3, hs4]
  ring

private lemma sqrt_three_rad_den_bounds {F s h : ℝ} (hs_nn : 0 ≤ s) (hs_le2 : s ≤ 2)
    (hh_abs : |h| ≤ 1 / 100)
    (hrad_eq : couplingCurveRadicand F =
      1 + 12 * s * h - 6 * h ^ 2 - 244 * s * h ^ 3 - 1225 * h ^ 4 - 924 * s * h ^ 5 -
        1162 * h ^ 6 - 288 * s * h ^ 7 - 126 * h ^ 8 - 10 * s * h ^ 9 - h ^ 10)
    (hden_eq : couplingCurveDenom F = 1 + 6 * s * h + 15 * h ^ 2 + 4 * s * h ^ 3 + h ^ 4) :
    0 ≤ couplingCurveRadicand F ∧ 4 / 5 ≤ couplingCurveDenom F := by
  have ha1 : |h| ≤ 1 := by linarith
  have hp1 : |h| ^ 1 ≤ 1 / 100 := by rw [pow_one]; exact hh_abs
  have hp2 : |h| ^ 2 ≤ 1 / 10000 := by nlinarith [abs_nonneg h, hh_abs]
  have hge2 {k : ℕ} (hk : 2 ≤ k) : |h| ^ k ≤ 1 / 10000 :=
    (pow_le_pow_of_le_one (abs_nonneg h) ha1 hk).trans hp2
  have hp3 := hge2 (by omega : 2 ≤ 3)
  have hp4 := hge2 (by omega : 2 ≤ 4)
  have hp5 := hge2 (by omega : 2 ≤ 5)
  have hp6 := hge2 (by omega : 2 ≤ 6)
  have hp7 := hge2 (by omega : 2 ≤ 7)
  have hp8 := hge2 (by omega : 2 ≤ 8)
  have hp9 := hge2 (by omega : 2 ≤ 9)
  have hp10 := hge2 (by omega : 2 ≤ 10)
  have hsh1 := abs_mul_pow_le hs_nn hs_le2 hp1
  have hsh3 := abs_mul_pow_le hs_nn hs_le2 hp3
  have hsh5 := abs_mul_pow_le hs_nn hs_le2 hp5
  have hsh7 := abs_mul_pow_le hs_nn hs_le2 hp7
  have hsh9 := abs_mul_pow_le hs_nn hs_le2 hp9
  simp only [abs_mul, abs_pow, abs_of_nonneg hs_nn, pow_one] at hsh1 hsh3 hsh5 hsh7 hsh9
  refine ⟨?_, ?_⟩
  · have hc1 := abs_sub (12 * (s * h) - 6 * h ^ 2 - 244 * (s * h ^ 3) - 1225 * h ^ 4 -
      924 * (s * h ^ 5) - 1162 * h ^ 6 - 288 * (s * h ^ 7) - 126 * h ^ 8 - 10 * (s * h ^ 9))
      (h ^ 10)
    have hc2 := abs_sub (12 * (s * h) - 6 * h ^ 2 - 244 * (s * h ^ 3) - 1225 * h ^ 4 -
      924 * (s * h ^ 5) - 1162 * h ^ 6 - 288 * (s * h ^ 7) - 126 * h ^ 8) (10 * (s * h ^ 9))
    have hc3 := abs_sub (12 * (s * h) - 6 * h ^ 2 - 244 * (s * h ^ 3) - 1225 * h ^ 4 -
      924 * (s * h ^ 5) - 1162 * h ^ 6 - 288 * (s * h ^ 7)) (126 * h ^ 8)
    have hc4 := abs_sub (12 * (s * h) - 6 * h ^ 2 - 244 * (s * h ^ 3) - 1225 * h ^ 4 -
      924 * (s * h ^ 5) - 1162 * h ^ 6) (288 * (s * h ^ 7))
    have hc5 := abs_sub (12 * (s * h) - 6 * h ^ 2 - 244 * (s * h ^ 3) - 1225 * h ^ 4 -
      924 * (s * h ^ 5)) (1162 * h ^ 6)
    have hc6 := abs_sub (12 * (s * h) - 6 * h ^ 2 - 244 * (s * h ^ 3) - 1225 * h ^ 4)
      (924 * (s * h ^ 5))
    have hc7 := abs_sub (12 * (s * h) - 6 * h ^ 2 - 244 * (s * h ^ 3)) (1225 * h ^ 4)
    have hc8 := abs_sub (12 * (s * h) - 6 * h ^ 2) (244 * (s * h ^ 3))
    have hc9 := abs_sub (12 * (s * h)) (6 * h ^ 2)
    simp only [abs_mul, abs_pow, Nat.abs_ofNat, abs_of_nonneg hs_nn] at hc1 hc2 hc3 hc4 hc5
    simp only [abs_mul, abs_pow, Nat.abs_ofNat, abs_of_nonneg hs_nn] at hc6 hc7 hc8 hc9
    have htail_small :
        |12 * (s * h) - 6 * h ^ 2 - 244 * (s * h ^ 3) - 1225 * h ^ 4 - 924 * (s * h ^ 5) -
          1162 * h ^ 6 - 288 * (s * h ^ 7) - 126 * h ^ 8 - 10 * (s * h ^ 9) - h ^ 10| ≤
          9 / 10 := by linarith
    have hlo := (abs_le.mp htail_small).1
    rw [hrad_eq]; linarith
  · have hd1 := abs_add_le (6 * (s * h) + 15 * h ^ 2 + 4 * (s * h ^ 3)) (h ^ 4)
    have hd2 := abs_add_le (6 * (s * h) + 15 * h ^ 2) (4 * (s * h ^ 3))
    have hd3 := abs_add_le (6 * (s * h)) (15 * h ^ 2)
    simp only [abs_mul, abs_pow, Nat.abs_ofNat, abs_of_nonneg hs_nn] at hd1 hd2 hd3
    have hden_small : |6 * (s * h) + 15 * h ^ 2 + 4 * (s * h ^ 3) + h ^ 4| ≤ 1 / 5 := by linarith
    have hlo := (abs_le.mp hden_small).1
    rw [hden_eq]; linarith

private lemma sqrt_three_Q_bound {s h : ℝ} (hs_nn : 0 ≤ s) (hs_le2 : s ≤ 2) (ha1 : |h| ≤ 1) :
    |-281040 * s - 2920592 * h + 4615976 * s * h ^ 2 - 56668145 * h ^ 3 +
      1031082346 * s * h ^ 4 + 27923780593 * h ^ 5 + 45356194560 * s * h ^ 6 +
      96158473584 * h ^ 7 + 35508747600 * s * h ^ 8 + 21449259864 * h ^ 9 +
      2231334720 * s * h ^ 10 + 281635524 * h ^ 11| ≤ 400000000000 := by
  have hpow (k : ℕ) : |h| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg h) ha1
  have hp1 := hpow 1
  have hp2 := hpow 2
  have hp3 := hpow 3
  have hp4 := hpow 4
  have hp5 := hpow 5
  have hp6 := hpow 6
  have hp7 := hpow 7
  have hp8 := hpow 8
  have hp9 := hpow 9
  have hp10 := hpow 10
  have hp11 := hpow 11
  have hsh2 := abs_mul_pow_le hs_nn hs_le2 hp2
  have hsh4 := abs_mul_pow_le hs_nn hs_le2 hp4
  have hsh6 := abs_mul_pow_le hs_nn hs_le2 hp6
  have hsh8 := abs_mul_pow_le hs_nn hs_le2 hp8
  have hsh10 := abs_mul_pow_le hs_nn hs_le2 hp10
  simp only [abs_mul, abs_pow, abs_of_nonneg hs_nn] at hsh2 hsh4 hsh6 hsh8 hsh10
  have hassoc :
      -281040 * s - 2920592 * h + 4615976 * s * h ^ 2 - 56668145 * h ^ 3 +
        1031082346 * s * h ^ 4 + 27923780593 * h ^ 5 + 45356194560 * s * h ^ 6 +
        96158473584 * h ^ 7 + 35508747600 * s * h ^ 8 + 21449259864 * h ^ 9 +
        2231334720 * s * h ^ 10 + 281635524 * h ^ 11 =
      -281040 * s - 2920592 * h + 4615976 * (s * h ^ 2) - 56668145 * h ^ 3 +
        1031082346 * (s * h ^ 4) + 27923780593 * h ^ 5 + 45356194560 * (s * h ^ 6) +
        96158473584 * h ^ 7 + 35508747600 * (s * h ^ 8) + 21449259864 * h ^ 9 +
        2231334720 * (s * h ^ 10) + 281635524 * h ^ 11 := by ring
  rw [hassoc]
  have hc1 := abs_add_le (-281040 * s - 2920592 * h + 4615976 * (s * h ^ 2) -
    56668145 * h ^ 3 + 1031082346 * (s * h ^ 4) + 27923780593 * h ^ 5 +
    45356194560 * (s * h ^ 6) + 96158473584 * h ^ 7 + 35508747600 * (s * h ^ 8) +
    21449259864 * h ^ 9 + 2231334720 * (s * h ^ 10)) (281635524 * h ^ 11)
  have hc2 := abs_add_le (-281040 * s - 2920592 * h + 4615976 * (s * h ^ 2) -
    56668145 * h ^ 3 + 1031082346 * (s * h ^ 4) + 27923780593 * h ^ 5 +
    45356194560 * (s * h ^ 6) + 96158473584 * h ^ 7 + 35508747600 * (s * h ^ 8) +
    21449259864 * h ^ 9) (2231334720 * (s * h ^ 10))
  have hc3 := abs_add_le (-281040 * s - 2920592 * h + 4615976 * (s * h ^ 2) -
    56668145 * h ^ 3 + 1031082346 * (s * h ^ 4) + 27923780593 * h ^ 5 +
    45356194560 * (s * h ^ 6) + 96158473584 * h ^ 7 + 35508747600 * (s * h ^ 8))
    (21449259864 * h ^ 9)
  have hc4 := abs_add_le (-281040 * s - 2920592 * h + 4615976 * (s * h ^ 2) -
    56668145 * h ^ 3 + 1031082346 * (s * h ^ 4) + 27923780593 * h ^ 5 +
    45356194560 * (s * h ^ 6) + 96158473584 * h ^ 7) (35508747600 * (s * h ^ 8))
  have hc5 := abs_add_le (-281040 * s - 2920592 * h + 4615976 * (s * h ^ 2) -
    56668145 * h ^ 3 + 1031082346 * (s * h ^ 4) + 27923780593 * h ^ 5 +
    45356194560 * (s * h ^ 6)) (96158473584 * h ^ 7)
  have hc6 := abs_add_le (-281040 * s - 2920592 * h + 4615976 * (s * h ^ 2) -
    56668145 * h ^ 3 + 1031082346 * (s * h ^ 4) + 27923780593 * h ^ 5)
    (45356194560 * (s * h ^ 6))
  have hc7 := abs_add_le (-281040 * s - 2920592 * h + 4615976 * (s * h ^ 2) -
    56668145 * h ^ 3 + 1031082346 * (s * h ^ 4)) (27923780593 * h ^ 5)
  have hc8 := abs_add_le (-281040 * s - 2920592 * h + 4615976 * (s * h ^ 2) -
    56668145 * h ^ 3) (1031082346 * (s * h ^ 4))
  have hc9 := abs_sub (-281040 * s - 2920592 * h + 4615976 * (s * h ^ 2)) (56668145 * h ^ 3)
  have hc10 := abs_add_le (-281040 * s - 2920592 * h) (4615976 * (s * h ^ 2))
  have hc11 := abs_sub (-281040 * s) (2920592 * h)
  simp only [abs_mul, abs_pow, Nat.abs_ofNat] at hc1
  simp only [abs_mul, abs_pow, Nat.abs_ofNat, abs_of_nonneg hs_nn] at hc2 hc3 hc4 hc5 hc6 hc7 hc8
  simp only [abs_mul, abs_pow, Nat.abs_ofNat] at hc9
  simp only [abs_neg, abs_mul, abs_pow, Nat.abs_ofNat, abs_of_nonneg hs_nn] at hc10 hc11
  rw [pow_one] at hp1
  linarith

/-- **Fourth-order local Taylor approximation near $F = \sqrt{3}$ (`Section 5.2`)**:
$w_-(F) = -1 + 72(F - \sqrt{3})^2 - 648\sqrt{3}(F - \sqrt{3})^3 + 16782(F - \sqrt{3})^4 +
O((F - \sqrt{3})^5)$, proved with an explicit remainder bound for $|F - \sqrt{3}| \le 1/100$. -/
theorem couplingCurveMinus_taylor_sqrt_three {F : ℝ} (hF : |F - Real.sqrt 3| ≤ 1 / 100) :
    |couplingCurveMinus F -
      (-1 + 72 * (F - Real.sqrt 3) ^ 2 - 648 * Real.sqrt 3 * (F - Real.sqrt 3) ^ 3 +
        16782 * (F - Real.sqrt 3) ^ 4)| ≤
      10 ^ 13 * |F - Real.sqrt 3| ^ 5 := by
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, Real.sqrt 3 = s := ⟨Real.sqrt 3, rfl⟩
  rw [hs_def] at hF ⊢
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, F - s = h := ⟨F - s, rfl⟩
  rw [hh_def] at hF ⊢
  have hs_nn : 0 ≤ s := by rw [← hs_def]; exact Real.sqrt_nonneg 3
  have hs2 : s ^ 2 = 3 := by rw [← hs_def]; exact Real.sq_sqrt (by norm_num)
  have hs_le2 : s ≤ 2 := by
    rw [← hs_def, Real.sqrt_le_iff]; norm_num
  have hF_eq : F = s + h := by linear_combination hh_def
  obtain ⟨hrad_eq, hden_eq, hnum_eq⟩ := sqrt_three_taylor_expansions hs2 hF_eq
  obtain ⟨hrad_nn, hden_pos⟩ := sqrt_three_rad_den_bounds hs_nn hs_le2 hF hrad_eq hden_eq
  let T3 : ℝ := -1 + 72 * h ^ 2 - 648 * s * h ^ 3 + 16782 * h ^ 4
  have hT3_hi : T3 ≤ -1 / 2 := by
    have hp2 : |h| ^ 2 ≤ 1 / 10000 := by nlinarith [abs_nonneg h, hF]
    have hp3 : |h| ^ 3 ≤ 1 / 1000000 := by
      have : |h| ^ 3 = |h| ^ 2 * |h| := by ring
      rw [this]; nlinarith [abs_nonneg h, sq_nonneg |h|]
    have hp4 : |h| ^ 4 ≤ 1 / 100000000 := by
      have : |h| ^ 4 = |h| ^ 2 * |h| ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg |h|]
    have hsh3 := abs_mul_pow_le hs_nn hs_le2 hp3
    simp only [abs_mul, abs_pow, abs_of_nonneg hs_nn] at hsh3
    have hb1 := abs_add_le (72 * h ^ 2 - 648 * (s * h ^ 3)) (16782 * h ^ 4)
    have hb2 := abs_sub (72 * h ^ 2) (648 * (s * h ^ 3))
    simp only [abs_mul, abs_pow, Nat.abs_ofNat, abs_of_nonneg hs_nn] at hb1 hb2
    have hsmall : |72 * h ^ 2 - 648 * (s * h ^ 3) + 16782 * h ^ 4| ≤ 1 / 2 := by linarith
    have hhi := (abs_le.mp hsmall).2
    dsimp [T3]; linarith
  have hsum_pos : 2 / 5 ≤ Real.sqrt (couplingCurveRadicand F) - couplingCurveDenom F * T3 := by
    have hsq_nn : 0 ≤ Real.sqrt (couplingCurveRadicand F) := Real.sqrt_nonneg _
    nlinarith
  have hdiff_eq : couplingCurveMinus F - T3 =
      (couplingCurveDenom F ^ 2 * T3 ^ 2 - couplingCurveRadicand F) /
        (couplingCurveDenom F * (Real.sqrt (couplingCurveRadicand F) -
          couplingCurveDenom F * T3)) := by
    dsimp [couplingCurveMinus]
    have hsq : Real.sqrt (couplingCurveRadicand F) ^ 2 = couplingCurveRadicand F :=
      Real.sq_sqrt hrad_nn
    have hden_ne : couplingCurveDenom F ≠ 0 := by linarith
    have hsum_ne : Real.sqrt (couplingCurveRadicand F) - couplingCurveDenom F * T3 ≠ 0 := by
      linarith
    field_simp [hden_ne, hsum_ne]
    linear_combination -hsq
  have hQ_bound := sqrt_three_Q_bound hs_nn hs_le2 (show |h| ≤ 1 by linarith)
  have hden_prod : 8 / 25 ≤ couplingCurveDenom F *
      (Real.sqrt (couplingCurveRadicand F) - couplingCurveDenom F * T3) := by
    nlinarith
  change |couplingCurveMinus F - T3| ≤ 10 ^ 13 * |h| ^ 5
  rw [hdiff_eq, abs_div, hnum_eq, abs_mul, abs_pow,
    abs_of_pos (show 0 < couplingCurveDenom F *
      (Real.sqrt (couplingCurveRadicand F) - couplingCurveDenom F * T3) by linarith),
    div_le_iff₀ (by linarith)]
  have h5_nn : 0 ≤ |h| ^ 5 := pow_nonneg (abs_nonneg h) 5
  have h1 := mul_le_mul_of_nonneg_left hQ_bound h5_nn
  have h2 := mul_le_mul_of_nonneg_left hden_prod (show (0 : ℝ) ≤ 10 ^ 13 * |h| ^ 5 by positivity)
  linarith

/-! ### Part 3: Canonical $10 \times 10$ Jordan Normal Form at $w = 1$ (`Eq. \ref{eosset}`) -/

private lemma epConfluenceEnergy_five_eq :
    (fun j : Fin 5 ↦ (epConfluenceEnergy 5 j : ℂ)) =
      ![(-Real.sqrt 3 : ℂ), -1, 0, 1, Real.sqrt 3] := by
  have hpi6 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hpi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hpi2 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have h2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.cos_pi_sub, hpi3]; ring
  have h5pi6 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    have h : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
    rw [h, Real.cos_pi_sub, hpi6]
  have hreal : (fun j : Fin 5 ↦ epConfluenceEnergy 5 j) =
      ![-Real.sqrt 3, -1, 0, 1, Real.sqrt 3] := by
    ext j
    fin_cases j
    · rw [epConfluenceEnergy_def]; norm_num [hpi6]; ring
    · rw [epConfluenceEnergy_def]; norm_num
      rw [show (2 : ℝ) * Real.pi / 6 = Real.pi / 3 by ring, hpi3]; ring
    · rw [epConfluenceEnergy_def]; norm_num
      rw [show (3 : ℝ) * Real.pi / 6 = Real.pi / 2 by ring, hpi2]
    · rw [epConfluenceEnergy_def]; norm_num
      rw [show (4 : ℝ) * Real.pi / 6 = 2 * Real.pi / 3 by ring, h2pi3]; ring
    · rw [epConfluenceEnergy_def]; norm_num [h5pi6]; ring
  ext j
  have hj := congrFun hreal j
  fin_cases j <;> simpa using congrArg (fun x : ℝ ↦ (x : ℂ)) hj

/-- **Canonical $10 \times 10$ Jordan normal form (`Section 6.1`, `Eq. \ref{eosset}`)**: at
$\varrho = 0$ and $w = 1$, $H^{(10)}(0, 1)$ is similar to
$\mathrm{diag}\bigl(J^{(2)}(-\sqrt{3}), J^{(2)}(-1), J^{(2)}(0), J^{(2)}(1),
J^{(2)}(\sqrt{3})\bigr)$. -/
theorem isSimilar_centralToyHam4_one_canonical10 :
    Matrix.IsSimilar (centralToyHam 4 1)
      (Matrix.jordanNormalMatrix ![2, 2, 2, 2, 2]
        ![(-Real.sqrt 3 : ℂ), -1, 0, 1, Real.sqrt 3] (by decide)) := by
  have h := isSimilar_twoParamHam_zero_one_jordan 5
  rw [epConfluenceEnergy_five_eq] at h
  have hr : (fun _ : Fin 5 ↦ 2) = ![2, 2, 2, 2, 2] := by
    ext i; fin_cases i <;> rfl
  refine h.trans (Matrix.isSimilar_jordanNormalMatrix_equiv (by simp [mul_comm]) (by decide)
    (Equiv.refl (Fin 5)) (fun i ↦ ?_) (fun i ↦ ?_))
  · fin_cases i <;> rfl
  · rfl

end Papers.arxiv_2202_02554
