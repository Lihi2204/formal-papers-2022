module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Towards the Generalized
   Riemann Hypothesis using only zeros of the Riemann zeta function", arXiv:2205.04576,
   https://arxiv.org/abs/2205.04576, DOI: https://doi.org/10.1007/s40993-023-00426-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Papers.arxiv_2205_04576.Defs
public import Papers.arxiv_2205_04576.ZetaZeroPhase

import PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis
import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Papers.arxiv_2205_04576.CharacterSums
import Papers.arxiv_2205_04576.CharacterSumsAux
import Papers.arxiv_2205_04576.ExplicitFormula
import Papers.arxiv_2205_04576.MainTheorems
import Papers.arxiv_2205_04576.VonMangoldtTwist

/-!
# Binder-Free RH-Pillar and Dirichlet-GRH-Pillar Headline Forms

This module instantiates the six forward conditional theorems of Banks (`arXiv:2205.04576`) into
binder-free headline corollaries by discharging `RiemannHypothesis`,
`DirichletCharacter.QuasiRiemannHypothesis`, `DirichletCharacter.ModQuasiRiemannHypothesis`, and
`GeneralizedQuasiRiemannHypothesis` via the canonical `RH` and `Dirichlet GRH` pillars
`PaperLib.RiemannZeta.re_eq_half_of_eq_zero` and
`PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`
(Levent Alpöge, November 20, 2026, `https://alpo.ge/remark.pdf`).

Every declaration in this module retains its zero-conjecture-axiom conditional companion proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`MainTheorems.lean`, `VonMangoldtTwist.lean`, `ExplicitFormula.lean`, `CharacterSums.lean`, and
`CharacterSumsAux.lean`.

## Main declarations

- `Papers.arxiv_2205_04576.exists_norm_zetaZero_sum_add_moebius_le`: binder-free `RH` +
  `Dirichlet GRH` headline form of Theorem 1.2 (companion:
  `exists_norm_zetaZero_sum_add_moebius_le_of_GQRH`).
- `Papers.arxiv_2205_04576.exists_norm_vonMangoldt_twist_add_zetaZero_sum_le'`: binder-free `RH`
  headline form of Theorem 4.1 (companion:
  `exists_norm_vonMangoldt_twist_add_zetaZero_sum_le`).
- `Papers.arxiv_2205_04576.exists_norm_vonMangoldt_testFunction_sub_main_le`: binder-free `RH`
  headline form of the unweighted smoothed von Mangoldt asymptotic from eq. `(4.1)`
  (companion: `exists_norm_vonMangoldt_testFunction_sub_main_le_of_RH`).
- `Papers.arxiv_2205_04576.not_literal_eq_superbound`: binder-free `RH` headline form of the
  disproof of literal eq. `(1.3)` (companion:
  `not_literal_eq_superbound_of_RH`).
- `Papers.arxiv_2205_04576.exists_norm_vonMangoldt_fourierChar_sub_moebius_le'` and
  `Papers.arxiv_2205_04576.exists_norm_vonMangoldt_fourierChar_sub_moebius_le_half`:
  binder-free `Dirichlet GRH` headline forms of Lemma 5.2 for any
  $\beta_0 \ge 1 / 2$ and optimal $\beta_0 = 1 / 2$ (companion:
  `exists_norm_vonMangoldt_fourierChar_sub_moebius_le`).
- `Papers.arxiv_2205_04576.exists_testFunction_bound` and
  `Papers.arxiv_2205_04576.exists_testFunction_bound_half`: binder-free `Dirichlet GRH`
  headline forms of Lemma 5.1 `(i) ⇒ (ii)` for any $\beta_0 \ge 1 / 2$
  and optimal $\beta_0 = 1 / 2$ (companion: `exists_testFunction_bound_of_quasiRiemannHypothesis`).
-/

public section

namespace Papers.arxiv_2205_04576

open scoped Distributions

/-- Binder-free `RH` + `Dirichlet GRH` headline form of Theorem 1.2:
for every smooth compactly supported test function $B \in C_c^\infty(\mathbb{R}^+)$, every reduced
positive rational $\xi = m / q$ with $0 < m$ and $(m, q) = 1$, and every $\varepsilon > 0$, there
exists $C > 0$ such that for all $X > X_B$,
$$\left\|\sum_{\rho} \xi^{-1/2 - i\mathrm{Im}\,\rho}\,\mathcal{Z}(\rho)\,
    B\!\left(\frac{\mathrm{Im}\,\rho}{2\pi \xi X}\right)
  + \frac{\mu(q)}{\varphi(q)} \sum_{n \ge 1} \Lambda(n)\,B\!\left(\frac{n}{X}\right)\right\|
  \le C X^{9 / 10 + \varepsilon}.$$
Zero-conjecture-axiom companion: `exists_norm_zetaZero_sum_add_moebius_le_of_GQRH`. -/
theorem exists_norm_zetaZero_sum_add_moebius_le
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    {q m : ℕ} [NeZero q] (hm_pos : 0 < m) (hcop : Nat.Coprime m q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, cutoffX B < X →
      ‖(∑' i : Complex.ZetaZeroIdx,
            (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) ^
              ((-1 / 2 : ℂ) - ((Complex.zetaZeroVal i).im : ℂ) * Complex.I) *
            zetaZeroPhase (Complex.zetaZeroVal i) *
            B ((Complex.zetaZeroVal i).im /
              (2 * Real.pi * ((m : ℝ) / (q : ℝ)) * X))) +
          ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
            (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X))‖ ≤
        C * X ^ (9 / 10 + ε) :=
  exists_norm_zetaZero_sum_add_moebius_le_of_GQRH
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero
    (PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero.generalizedQuasiRiemannHypothesis
      (by norm_num))
    B hm_pos hcop hε

/-- Binder-free `RH` headline form of Theorem 4.1: for every
$\xi > 0$ and every smooth compactly supported test function $B \in C_c^\infty(\mathbb{R}^+)$,
there exists $C > 0$ such that for all $X > X_B$,
$$\left\|\sum_{n \ge 1} \Lambda(n)\,\mathbf{e}(-n \xi)\,B\!\left(\frac{n}{X}\right)
  + \sum_{\rho} \xi^{-1/2 - i \mathrm{Im}\,\rho}\,\mathcal{Z}(\rho)\,
      B\!\left(\frac{\mathrm{Im}\,\rho}{2\pi \xi X}\right)\right\|
  \le C X^{9 / 10}.$$
Zero-conjecture-axiom companion: `exists_norm_vonMangoldt_twist_add_zetaZero_sum_le`. -/
theorem exists_norm_vonMangoldt_twist_add_zetaZero_sum_le'
    {ξ : ℝ} (hξ : 0 < ξ) (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, cutoffX B < X →
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
            (Real.fourierChar (-(n : ℝ) * ξ) : ℂ) * B ((n : ℝ) / X)) +
          ∑' i : Complex.ZetaZeroIdx,
            (ξ : ℂ) ^ ((-1 / 2 : ℂ) - ((Complex.zetaZeroVal i).im : ℂ) * Complex.I) *
              zetaZeroPhase (Complex.zetaZeroVal i) *
              B ((Complex.zetaZeroVal i).im / (2 * Real.pi * ξ * X))‖ ≤
        C * X ^ (9 / 10 : ℝ) :=
  exists_norm_vonMangoldt_twist_add_zetaZero_sum_le
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero hξ B

/-- Binder-free `RH` headline form of the unweighted smoothed von Mangoldt asymptotic from
eq. `(4.1)`: for any $B \in C_c^\infty(\mathbb{R}^+)$,
$$\sum_{n \ge 1} \Lambda(n) B(n / X) = X \int_0^\infty B(u) \, du + O_B(X^{1 / 2})$$
for all $X > X_B$.
Zero-conjecture-axiom companion: `exists_norm_vonMangoldt_testFunction_sub_main_le_of_RH`. -/
theorem exists_norm_vonMangoldt_testFunction_sub_main_le
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, cutoffX B < X →
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X)) -
          (X : ℂ) * ∫ u in Set.Ioi (0 : ℝ), (B u : ℂ)‖ ≤
        C * X ^ (1 / 2 : ℝ) :=
  exists_norm_vonMangoldt_testFunction_sub_main_le_of_RH
    PaperLib.RiemannZeta.re_eq_half_of_eq_zero B

/-- Binder-free `RH` headline form of the refutation of literal eq. `(1.3)`:
the unrescaled weighted zeta-zero sum bound—omitting $\xi^{-1/2}$ and
evaluating $B(\gamma / (2\pi X))$ instead of $B(\gamma / (2\pi \xi X))$—fails at $q = 2$,
$m = 1$ ($\xi = 1 / 2$), $B = \mathrm{bumpIoi}$, and $\varepsilon = 1 / 20$.
Zero-conjecture-axiom companion: `not_literal_eq_superbound_of_RH`. -/
theorem not_literal_eq_superbound :
    ¬ ∀ (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {q m : ℕ} [NeZero q],
        0 < m → m < q → Nat.Coprime m q → ∀ {ε : ℝ}, 0 < ε →
          ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, cutoffX B < X →
            ‖(∑' i : Complex.ZetaZeroIdx,
                  (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (-((Complex.zetaZeroVal i).im : ℂ) * Complex.I) *
                  zetaZeroPhase (Complex.zetaZeroVal i) *
                  B ((Complex.zetaZeroVal i).im / (2 * Real.pi * X))) +
                ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
                  (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X))‖ ≤
              C * X ^ (9 / 10 + ε) :=
  not_literal_eq_superbound_of_RH PaperLib.RiemannZeta.re_eq_half_of_eq_zero

/-- Binder-free `Dirichlet GRH` headline form of Lemma 5.2 for any
$\beta_0 \ge 1 / 2$: for any modulus $q \ge 1$, integer $m$ coprime to $q$, $\beta_0 \ge 1 / 2$,
smooth test function $B \in C_c^\infty(\mathbb{R}^+)$, and $\varepsilon > 0$,
$$\sum_{n \ge 1} \Lambda(n) \mathbf{e}(-n m / q) B(n / X)
  = \frac{\mu(q)}{\varphi(q)} \sum_{n \ge 1} \Lambda(n) B(n / X)
    + O_{m/q, B, \varepsilon}(X^{\beta_0 + \varepsilon})$$
for all $X \ge 1$.
Zero-conjecture-axiom companion: `exists_norm_vonMangoldt_fourierChar_sub_moebius_le`. -/
theorem exists_norm_vonMangoldt_fourierChar_sub_moebius_le'
    {q m : ℕ} [NeZero q] (hcop : Nat.Coprime m q)
    {β₀ : ℝ} (hβ₀_lo : 1 / 2 ≤ β₀)
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
            (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) * B ((n : ℝ) / X)) -
          ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
            (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X))‖ ≤
        C * X ^ (β₀ + ε) :=
  exists_norm_vonMangoldt_fourierChar_sub_moebius_le hcop hβ₀_lo
    (PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero.modQuasiRiemannHypothesis q hβ₀_lo)
    B hε

/-- Binder-free `Dirichlet GRH` headline form of Lemma 5.2 at the
optimal exponent $\beta_0 = 1 / 2$: for any modulus $q \ge 1$, integer $m$ coprime to $q$,
smooth test function $B \in C_c^\infty(\mathbb{R}^+)$, and $\varepsilon > 0$,
$$\sum_{n \ge 1} \Lambda(n) \mathbf{e}(-n m / q) B(n / X)
  = \frac{\mu(q)}{\varphi(q)} \sum_{n \ge 1} \Lambda(n) B(n / X)
    + O_{m/q, B, \varepsilon}(X^{1 / 2 + \varepsilon})$$
for all $X \ge 1$.
Zero-conjecture-axiom companion: `exists_norm_vonMangoldt_fourierChar_sub_moebius_le`. -/
theorem exists_norm_vonMangoldt_fourierChar_sub_moebius_le_half
    {q m : ℕ} [NeZero q] (hcop : Nat.Coprime m q)
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
            (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) * B ((n : ℝ) / X)) -
          ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
            (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X))‖ ≤
        C * X ^ (1 / 2 + ε) :=
  exists_norm_vonMangoldt_fourierChar_sub_moebius_le hcop le_rfl
    (PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero.modQuasiRiemannHypothesis q le_rfl)
    B hε

/-- Binder-free `Dirichlet GRH` headline form of Lemma 5.1 (forward
direction `(i) ⇒ (ii)`) for any $\beta_0 \ge 1 / 2$: for a nonprincipal character $\chi$ modulo
$q$, every smooth compactly supported test function $B \in C_c^\infty(\mathbb{R}^+)$ and
$\varepsilon > 0$ satisfy
$\|\sum_{n \ge 1} \Lambda(n) \chi(n) B(n / X)\| \le C X^{\beta_0 + \varepsilon}$ for all
$X \ge 1$.
Zero-conjecture-axiom companion: `exists_testFunction_bound_of_quasiRiemannHypothesis`. -/
theorem exists_testFunction_bound
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {β₀ : ℝ} (hβ₀_lo : 1 / 2 ≤ β₀)
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ‖∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B (n / X)‖ ≤
        C * X ^ (β₀ + ε) :=
  exists_testFunction_bound_of_quasiRiemannHypothesis hχ hβ₀_lo
    (PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero.dirichletQuasiRiemannHypothesis
      χ hβ₀_lo)
    B hε

/-- Binder-free `Dirichlet GRH` headline form of Lemma 5.1 (forward
direction `(i) ⇒ (ii)`) at the optimal exponent $\beta_0 = 1 / 2$: for a nonprincipal character
$\chi$ modulo $q$, every smooth compactly supported test function $B \in C_c^\infty(\mathbb{R}^+)$
and $\varepsilon > 0$ satisfy
$\|\sum_{n \ge 1} \Lambda(n) \chi(n) B(n / X)\| \le C X^{1 / 2 + \varepsilon}$ for all
$X \ge 1$.
Zero-conjecture-axiom companion: `exists_testFunction_bound_of_quasiRiemannHypothesis`. -/
theorem exists_testFunction_bound_half
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ‖∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B (n / X)‖ ≤
        C * X ^ (1 / 2 + ε) :=
  exists_testFunction_bound_of_quasiRiemannHypothesis hχ le_rfl
    (PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero.dirichletQuasiRiemannHypothesis
      χ le_rfl)
    B hε

end Papers.arxiv_2205_04576
