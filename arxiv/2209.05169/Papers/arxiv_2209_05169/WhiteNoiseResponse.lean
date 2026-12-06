module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Gowdridge, Nikolaos Dervilis, Keith
   Worden, "On the application of the generating series for nonlinear systems with polynomial
   stiffness", arXiv:2209.05169, https://arxiv.org/abs/2209.05169. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05169.DuffingAndNoise
public import Papers.arxiv_2209_05169.ConsolidatedDiagrams

/-!
# Response to Gaussian White Noise for the Asymmetric Duffing Oscillator

This module formalizes Section 6 (`\label{sec:noise}`, Eqs. 50–54, lines 778–870) of Gowdridge,
Dervilis, and Worden (`arXiv:2209.05169v1`):

- `whiteNoiseExpectation_cons_x₀`, `whiteNoiseExpectation_cons_x₁_x₁`,
  `whiteNoiseExpectation_cons_x₁_nil`, `whiteNoiseExpectation_cons_x₁_x₀`,
  `whiteNoiseExpectation_odd_x₁_eq_zero`, and `whiteNoiseExpectation_coeff_eq_zero_of_not_pow_x₀`:
  the Gaussian white noise ensemble-average recursion (Eq. 51 `\label{eq:cond}`), vanishing of
  odd excitation moments (line 808), and single-letter $x_0$-support of expected series
  (line 809).
- `whiteNoiseExpectation_duffing_firstOrder`, `whiteNoiseExpectation_duffing_linear_and_cubic_zero`,
  `whiteNoiseExpectation_duffing_secondOrder_generatingArrays`, and `erratum_eq54_pole_signs`:
  evaluation of the asymmetric Duffing mean generating series $\langle g \rangle$ (Eq. 53
  `\label{eq:gwn_resp}`) from the 6-entry and 12-entry `rationalBlock`s of Section 4.2, together
  with witnesses in $\mathbb{Q}\langle\langle x_0, x_1 \rangle\rangle$ for the column-8
  pole-sign discrepancies in Eq. 53 (lines 831 and 836).
- `duffing_numerical_params_exact`, `erratum_line849_a2_sign`, `erratum_eq55_sigma_sq`, and
  `resolvent_mul_resolvent_eq_sub`: exact dimensionless parameters for the numerical Duffing
  example (line 849), partial-fraction resolvent decomposition, and witnesses for the printed
  $a_2$ sign (line 849) and missing $(\sigma^2 / 2)^2$ square in Eq. 54 (line 857).
-/

public section

namespace Papers.arxiv_2209_05169

open scoped BigOperators
open scoped TauCeti.WordSeries
open scoped Papers.arxiv_2209_05169

/-! ### 1. Gaussian White Noise Ensemble-Average Recursion (Section 6, Eq. 51) -/

section WhiteNoiseRecursion

variable {R X : Type*}

/-- Branch $i_1 = 0$ of the Gaussian white noise ensemble-average recursion (Eq. 51
`\label{eq:cond}`): an $x_0$ letter passes outside the expectation with its preceding resolvent
$(1 - b_0 x_0)^{-1}$. -/
theorem whiteNoiseExpectation_cons_x₀ [CommRing R] [DecidableEq X]
    (x₀ x₁ : X) (halfSigmaSq b₀ b₁ : R) (rest : List (X × R)) :
    whiteNoiseExpectation x₀ x₁ halfSigmaSq b₀ ((x₀, b₁) :: rest) =
      resolvent b₀ x₀ * TauCeti.WordSeries.X x₀ *
        whiteNoiseExpectation x₀ x₁ halfSigmaSq b₁ rest := by
  rw [whiteNoiseExpectation_cons]
  simp

/-- Branch $i_1 = i_2 = 1$ of the Gaussian white noise ensemble-average recursion (Eq. 51
`\label{eq:cond}`): a pair of adjacent excitation letters $x_1$ contracts to $(\sigma^2 / 2) x_0$
while dropping the intermediate pole $b_1$. -/
theorem whiteNoiseExpectation_cons_x₁_x₁ [CommRing R] [DecidableEq X]
    (x₀ x₁ : X) (hx : x₀ ≠ x₁) (halfSigmaSq b₀ b₁ b₂ : R) (rest : List (X × R)) :
    whiteNoiseExpectation x₀ x₁ halfSigmaSq b₀ ((x₁, b₁) :: (x₁, b₂) :: rest) =
      halfSigmaSq • (resolvent b₀ x₀ * TauCeti.WordSeries.X x₀ *
        whiteNoiseExpectation x₀ x₁ halfSigmaSq b₂ rest) := by
  rw [whiteNoiseExpectation_cons]
  simp [hx.symm]

/-- Boundary "otherwise" branch of Eq. 51 (`\label{eq:cond}`): a trailing unpaired $x_1$ yields
$0$. -/
theorem whiteNoiseExpectation_cons_x₁_nil [CommRing R] [DecidableEq X]
    (x₀ x₁ : X) (hx : x₀ ≠ x₁) (halfSigmaSq b₀ b₁ : R) :
    whiteNoiseExpectation x₀ x₁ halfSigmaSq b₀ [(x₁, b₁)] = 0 := by
  rw [whiteNoiseExpectation_cons]
  simp [hx.symm]

/-- Boundary "otherwise" branch of Eq. 51 (`\label{eq:cond}`): an $x_1$ immediately followed by
$x_0$ yields $0$. -/
theorem whiteNoiseExpectation_cons_x₁_x₀ [CommRing R] [DecidableEq X]
    (x₀ x₁ : X) (hx : x₀ ≠ x₁) (halfSigmaSq b₀ b₁ b₂ : R) (rest : List (X × R)) :
    whiteNoiseExpectation x₀ x₁ halfSigmaSq b₀ ((x₁, b₁) :: (x₀, b₂) :: rest) = 0 := by
  rw [whiteNoiseExpectation_cons]
  simp [hx.symm, hx]

private lemma whiteNoiseExpectation_cons_other [CommRing R] [DecidableEq X]
    (x₀ x₁ a₁ : X) (ha₀ : a₁ ≠ x₀) (ha₁ : a₁ ≠ x₁) (halfSigmaSq b₀ b₁ : R)
    (rest : List (X × R)) :
    whiteNoiseExpectation x₀ x₁ halfSigmaSq b₀ ((a₁, b₁) :: rest) = 0 := by
  rw [whiteNoiseExpectation_cons]
  simp [ha₀, ha₁]

private lemma whiteNoiseExpectation_odd_aux [CommRing R] [DecidableEq X]
    (x₀ x₁ : X) (hx : x₀ ≠ x₁) (halfSigmaSq : R) :
    ∀ (n : ℕ) (b₀ : R) (pairs : List (X × R)),
      pairs.length = n → Odd (countExcitationLetters x₁ pairs) →
        whiteNoiseExpectation x₀ x₁ halfSigmaSq b₀ pairs = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b₀ pairs hlen hodd
    cases pairs with
    | nil =>
      rw [countExcitationLetters_nil] at hodd
      simp at hodd
    | cons p rest =>
      rcases p with ⟨a₁, b₁⟩
      by_cases ha₀ : a₁ = x₀
      · rcases ha₀.symm with rfl
        rw [whiteNoiseExpectation_cons_x₀]
        rw [countExcitationLetters_cons] at hodd
        simp only [hx, ↓reduceIte, zero_add] at hodd
        rw [ih rest.length (by simp [← hlen]) b₁ rest rfl hodd, mul_zero]
      · by_cases ha₁ : a₁ = x₁
        · rcases ha₁.symm with rfl
          cases rest with
          | nil => exact whiteNoiseExpectation_cons_x₁_nil x₀ x₁ hx halfSigmaSq b₀ b₁
          | cons p₂ rest₂ =>
            rcases p₂ with ⟨a₂, b₂⟩
            by_cases ha₂ : a₂ = x₁
            · rcases ha₂.symm with rfl
              rw [whiteNoiseExpectation_cons_x₁_x₁ x₀ x₁ hx]
              rw [countExcitationLetters_cons, countExcitationLetters_cons] at hodd
              simp only [↓reduceIte] at hodd
              have hodd₂ : Odd (countExcitationLetters x₁ rest₂) := by
                rcases hodd with ⟨m, hm⟩
                exact ⟨m - 1, by omega⟩
              rw [ih rest₂.length (by simp [← hlen]) b₂ rest₂ rfl hodd₂, mul_zero, smul_zero]
            · rw [whiteNoiseExpectation_cons]
              simp [hx.symm, ha₂]
        · exact whiteNoiseExpectation_cons_other x₀ x₁ a₁ ha₀ ha₁ halfSigmaSq b₀ b₁ rest

/-- Odd Gaussian moments vanish (Section 6, line 808): any rational block containing an odd
number of excitation letters $x_1$ has zero white-noise expectation. -/
theorem whiteNoiseExpectation_odd_x₁_eq_zero [CommRing R] [DecidableEq X]
    (x₀ x₁ : X) (hx : x₀ ≠ x₁) (halfSigmaSq : R) (b₀ : R) (pairs : List (X × R))
    (hodd : Odd (countExcitationLetters x₁ pairs)) :
    whiteNoiseExpectation x₀ x₁ halfSigmaSq b₀ pairs = 0 :=
  whiteNoiseExpectation_odd_aux x₀ x₁ hx halfSigmaSq pairs.length b₀ pairs rfl hodd

private def OnlyLetterX₀ [Semiring R] (x₀ : X) (f : TauCeti.WordSeries X R) : Prop :=
  ∀ w : FreeMonoid X, w ≠ (FreeMonoid.of x₀) ^ w.toList.length →
    TauCeti.WordSeries.coeff w f = 0

private lemma onlyLetterX₀_zero [Semiring R] (x₀ : X) :
    OnlyLetterX₀ x₀ (0 : TauCeti.WordSeries X R) := fun w _ ↦
  TauCeti.WordSeries.coeff_zero w

private lemma onlyLetterX₀_smul [CommRing R] (x₀ : X) (c : R) {f : TauCeti.WordSeries X R}
    (hf : OnlyLetterX₀ x₀ f) : OnlyLetterX₀ x₀ (c • f) := fun w hw ↦ by
  rw [TauCeti.WordSeries.coeff_smul, hf w hw, smul_eq_mul, mul_zero]

private lemma onlyLetterX₀_resolvent [CommRing R] (x₀ : X) (b : R) :
    OnlyLetterX₀ x₀ (resolvent b x₀) := fun w hw ↦ by
  classical
  rw [resolvent_coeff, ite_eq_right]
  intro h; exact absurd h hw

private lemma onlyLetterX₀_X_mul [CommRing R] (x₀ : X)
    {f : TauCeti.WordSeries X R} (hf : OnlyLetterX₀ x₀ f) :
    OnlyLetterX₀ x₀ (TauCeti.WordSeries.X x₀ * f) := by
  classical
  intro w hw
  rw [coeff_X_mul]
  cases hwl : w.toList with
  | nil => rfl
  | cons y rest =>
    by_cases hy : y = x₀
    · rcases hy.symm with rfl
      simp only [↓reduceIte]
      refine hf (FreeMonoid.ofList rest) fun hrest ↦ hw ?_
      have hrl : (FreeMonoid.ofList rest).toList = List.replicate rest.length x₀ := by
        have htl := congrArg (FreeMonoid.toList : FreeMonoid X → List X) hrest
        simpa [toList_of_pow] using htl
      apply FreeMonoid.toListEquiv.injective
      change w.toList = ((FreeMonoid.of x₀) ^ w.toList.length).toList
      rw [hwl, toList_of_pow, List.length_cons, List.replicate_succ]
      exact congrArg (x₀ :: ·) hrl
    · simp [hy]

private lemma onlyLetterX₀_resolvent_mul [CommRing R] (x₀ : X) (b : R)
    {f : TauCeti.WordSeries X R} (hf : OnlyLetterX₀ x₀ f) :
    OnlyLetterX₀ x₀ (resolvent b x₀ * f) := by
  classical
  intro w hw
  rw [TauCeti.WordSeries.coeff_mul, Finset.sum_eq_zero]
  intro p hp
  have hmul : p.1 * p.2 = w := Finset.mem_mulAntidiagonal.mp hp
  by_cases hp1 : p.1 = (FreeMonoid.of x₀) ^ p.1.toList.length
  · have hp2 : p.2 ≠ (FreeMonoid.of x₀) ^ p.2.toList.length := by
      intro hp2
      apply hw
      rw [← hmul, hp1, hp2, ← pow_add]
      congr 1
      rw [toList_of_pow, List.length_replicate]
    rw [hf p.2 hp2, mul_zero]
  · rw [onlyLetterX₀_resolvent x₀ b p.1 hp1, zero_mul]

private lemma onlyLetterX₀_whiteNoiseExpectation [CommRing R] [DecidableEq X]
    (x₀ x₁ : X) (halfSigmaSq : R) :
    ∀ (n : ℕ) (b₀ : R) (pairs : List (X × R)),
      pairs.length = n → OnlyLetterX₀ x₀ (whiteNoiseExpectation x₀ x₁ halfSigmaSq b₀ pairs) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b₀ pairs hlen
    cases pairs with
    | nil =>
      rw [whiteNoiseExpectation_nil]
      exact onlyLetterX₀_resolvent x₀ b₀
    | cons p rest =>
      rcases p with ⟨a₁, b₁⟩
      by_cases ha₀ : a₁ = x₀
      · rcases ha₀.symm with rfl
        rw [whiteNoiseExpectation_cons_x₀, mul_assoc]
        exact onlyLetterX₀_resolvent_mul x₀ b₀
          (onlyLetterX₀_X_mul x₀ (ih rest.length (by simp [← hlen]) b₁ rest rfl))
      · by_cases ha₁ : a₁ = x₁
        · rcases ha₁.symm with rfl
          have hx : x₀ ≠ x₁ := Ne.symm ha₀
          cases rest with
          | nil =>
            rw [whiteNoiseExpectation_cons_x₁_nil x₀ x₁ hx]
            exact onlyLetterX₀_zero x₀
          | cons p₂ rest₂ =>
            rcases p₂ with ⟨a₂, b₂⟩
            by_cases ha₂ : a₂ = x₁
            · rcases ha₂.symm with rfl
              rw [whiteNoiseExpectation_cons_x₁_x₁ x₀ x₁ hx, mul_assoc]
              exact onlyLetterX₀_smul x₀ halfSigmaSq
                (onlyLetterX₀_resolvent_mul x₀ b₀
                  (onlyLetterX₀_X_mul x₀ (ih rest₂.length (by simp [← hlen]) b₂ rest₂ rfl)))
            · rw [whiteNoiseExpectation_cons]
              simp only [hx.symm, ↓reduceIte, ha₂]
              exact onlyLetterX₀_zero x₀
        · rw [whiteNoiseExpectation_cons_other x₀ x₁ a₁ ha₀ ha₁]
          exact onlyLetterX₀_zero x₀

/-- Single-letter support theorem (Section 6, line 809): the white-noise expectation of any
rational block contains only the drift letter $x_0$ (all coefficients off $\{x_0^k\}_{k \ge 0}$
vanish). -/
theorem whiteNoiseExpectation_coeff_eq_zero_of_not_pow_x₀ [CommRing R] [DecidableEq X]
    (x₀ x₁ : X) (halfSigmaSq b₀ : R) (pairs : List (X × R)) (w : FreeMonoid X)
    (hw : w ≠ (FreeMonoid.of x₀) ^ w.toList.length) :
    TauCeti.WordSeries.coeff w (whiteNoiseExpectation x₀ x₁ halfSigmaSq b₀ pairs) = 0 :=
  onlyLetterX₀_whiteNoiseExpectation x₀ x₁ halfSigmaSq pairs.length b₀ pairs rfl w hw

end WhiteNoiseRecursion

/-! ### 2. Asymmetric Duffing White Noise Mean Generating Series (Section 6, Eq. 53) -/

section AsymmetricDuffingWhiteNoise

variable {R X : Type*}

/-- First-order ($\varepsilon_1$) Gaussian white noise ensemble average of the asymmetric Duffing
generating series (Section 6, Eq. 53 `\label{eq:gwn_resp}`, lines 823–827): on the two 6-entry
quadratic `rationalBlock`s of $g_1$ (`imac_21_TG_1.tex:677–693`,
`duffingFirstNonlinearIter_eq_rationalBlocks`), the first block has separated $x_1$ letters and
vanishes, while the second contracts $(x_1, x_1)$ to $(\sigma^2 / 2) x_0$ with prefactor
$-4 \varepsilon_1 (\sigma^2 / 2)$ and 5-column `generatingArray`
`[(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -2 * a₂)]`. -/
theorem whiteNoiseExpectation_duffing_firstOrder [CommRing R] [DecidableEq X]
    (x₀ x₁ : X) (hx : x₀ ≠ x₁) (a₁ a₂ ε₁ halfSigmaSq : R) :
    (-2 * ε₁) • whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁
        [(x₀, a₂), (x₀, 2 * a₁), (x₀, a₁ + a₂), (x₁, a₁), (x₀, a₂), (x₁, 0)] +
      (-4 * ε₁) • whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁
        [(x₀, a₂), (x₀, 2 * a₁), (x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂), (x₁, 0)] =
      (-4 * ε₁ * halfSigmaSq) •
        generatingArray x₀
          [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -2 * a₂)] := by
  have ht1 :
      whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁
          [(x₀, a₂), (x₀, 2 * a₁), (x₀, a₁ + a₂), (x₁, a₁), (x₀, a₂), (x₁, 0)] = 0 := by
    rw [whiteNoiseExpectation_cons_x₀, whiteNoiseExpectation_cons_x₀,
      whiteNoiseExpectation_cons_x₀, whiteNoiseExpectation_cons_x₁_x₀ x₀ x₁ hx,
      mul_zero, mul_zero, mul_zero]
  have ht2 :
      whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁
          [(x₀, a₂), (x₀, 2 * a₁), (x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂), (x₁, 0)] =
        halfSigmaSq •
          generatingArray x₀
            [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -2 * a₂)] := by
    have h1 : -(-a₁ - a₂) = a₁ + a₂ := by ring
    have h2 : -(-2 * a₁) = 2 * a₁ := by ring
    have h3 : -(-2 * a₂) = 2 * a₂ := by ring
    simp only [whiteNoiseExpectation_cons_x₀, whiteNoiseExpectation_cons_x₁_x₁ x₀ x₁ hx,
      whiteNoiseExpectation_nil, generatingArray_def_cons, generatingArray_def_nil, neg_neg,
      h1, h2, h3, resolvent_zero, mul_smul_comm, mul_assoc]
  rw [ht1, ht2, smul_zero, zero_add, smul_smul]

/-- Vanishing of the linear ($g_{\text{lin}}$) and all five cubic ($\varepsilon_2$) rational blocks
of the 7-term display table (`imac_21_TG_1.tex:677–693`) under Gaussian white noise expectation
(`whiteNoiseExpectation_odd_x₁_eq_zero`), as each contains an odd number ($1$ or $3$) of
excitation letters $x_1$. -/
theorem whiteNoiseExpectation_duffing_linear_and_cubic_zero [CommRing R] [DecidableEq X]
    (x₀ x₁ : X) (hx : x₀ ≠ x₁) (a₁ a₂ halfSigmaSq : R) :
    whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁ [(x₀, a₂), (x₁, 0)] = 0 ∧
    whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁
        [(x₀, a₂), (x₀, 3 * a₁), (x₀, 2 * a₁ + a₂), (x₁, 2 * a₁),
         (x₀, a₁ + a₂), (x₁, a₁), (x₀, a₂), (x₁, 0)] = 0 ∧
    whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁
        [(x₀, a₂), (x₀, 3 * a₁), (x₀, 2 * a₁ + a₂), (x₁, 2 * a₁),
         (x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂), (x₁, 0)] = 0 ∧
    whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁
        [(x₀, a₂), (x₀, 3 * a₁), (x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂),
         (x₁, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂), (x₁, 0)] = 0 ∧
    whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁
        [(x₀, a₂), (x₀, 3 * a₁), (x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂),
         (x₁, a₁ + a₂), (x₁, a₁), (x₀, a₂), (x₁, 0)] = 0 ∧
    whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁
        [(x₀, a₂), (x₀, 3 * a₁), (x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂),
         (x₀, 3 * a₂), (x₁, 2 * a₂), (x₁, a₂), (x₁, 0)] = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply whiteNoiseExpectation_odd_x₁_eq_zero x₀ x₁ hx
    simp only [countExcitationLetters_cons, countExcitationLetters_nil, hx, ↓reduceIte,
      zero_add, add_zero]
    decide

private lemma whiteNoiseExpectation_secondOrder_block [CommRing R] [DecidableEq X]
    (x₀ x₁ : X) (hx : x₀ ≠ x₁) (halfSigmaSq b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ p b₈ b₉ q : R) :
    whiteNoiseExpectation x₀ x₁ halfSigmaSq b₀
        [(x₀, b₁), (x₀, b₂), (x₀, b₃), (x₀, b₄), (x₀, b₅), (x₀, b₆), (x₀, b₇),
         (x₁, p), (x₁, b₈), (x₀, b₉), (x₁, q), (x₁, 0)] =
      halfSigmaSq ^ 2 •
        generatingArray x₀ [(x₀, -b₀), (x₀, -b₁), (x₀, -b₂), (x₀, -b₃), (x₀, -b₄),
          (x₀, -b₅), (x₀, -b₆), (x₀, -b₇), (x₀, -b₈), (x₀, -b₉)] := by
  simp only [whiteNoiseExpectation_cons_x₀, whiteNoiseExpectation_cons_x₁_x₁ x₀ x₁ hx,
    whiteNoiseExpectation_nil, generatingArray_def_cons, generatingArray_def_nil, neg_neg,
    resolvent_zero, mul_smul_comm, smul_smul, ← sq, mul_assoc]

/-- Second-order ($\varepsilon_1 \varepsilon_2$) Gaussian white noise ensemble average of the two
displayed second-order 12-entry `rationalBlock`s in Eq. 53 (`\label{eq:gwn_resp}`, lines 828–837,
with corrected pole $-2 a_1$ in column 8): for arbitrary intermediate contracted poles
$p_1, q_1, p_2, q_2$, each block contains two disjoint pairs of adjacent $x_1$ letters ending in
$(x_1, 0)$ and contracts directly to its 10-column `generatingArray` with prefactor
$48 \varepsilon_1 \varepsilon_2 (\sigma^2 / 2)^2$. -/
theorem whiteNoiseExpectation_duffing_secondOrder_generatingArrays [CommRing R] [DecidableEq X]
    (x₀ x₁ : X) (hx : x₀ ≠ x₁) (a₁ a₂ ε₁ ε₂ halfSigmaSq p₁ q₁ p₂ q₂ : R) :
    (48 * ε₁ * ε₂) •
        (whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁
            [(x₀, a₂), (x₀, 2 * a₁), (x₀, a₁ + a₂), (x₀, 4 * a₁), (x₀, 3 * a₁ + a₂),
             (x₀, 2 * a₁ + 2 * a₂), (x₀, 2 * a₁), (x₁, p₁), (x₁, a₁ + a₂), (x₀, 2 * a₂),
             (x₁, q₁), (x₁, 0)] +
          whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁
            [(x₀, a₂), (x₀, 2 * a₁), (x₀, a₁ + a₂), (x₀, 2 * a₁), (x₀, 3 * a₁ + a₂),
             (x₀, 2 * a₁ + 2 * a₂), (x₀, 2 * a₁), (x₁, p₂), (x₁, a₁ + a₂), (x₀, 2 * a₂),
             (x₁, q₂), (x₁, 0)]) =
      (48 * ε₁ * ε₂ * halfSigmaSq ^ 2) •
        (generatingArray x₀ [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -4 * a₁),
           (x₀, -3 * a₁ - a₂), (x₀, -2 * a₁ - 2 * a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂),
           (x₀, -2 * a₂)] +
         generatingArray x₀ [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -2 * a₁),
           (x₀, -3 * a₁ - a₂), (x₀, -2 * a₁ - 2 * a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂),
           (x₀, -2 * a₂)]) := by
  rw [whiteNoiseExpectation_secondOrder_block x₀ x₁ hx,
    whiteNoiseExpectation_secondOrder_block x₀ x₁ hx, ← smul_add, smul_smul]
  rw [show -(2 * a₁) = -2 * a₁ by ring, show -(a₁ + a₂) = -a₁ - a₂ by ring,
    show -(4 * a₁) = -4 * a₁ by ring, show -(3 * a₁ + a₂) = -3 * a₁ - a₂ by ring,
    show -(2 * a₁ + 2 * a₂) = -2 * a₁ - 2 * a₂ by ring, show -(2 * a₂) = -2 * a₂ by ring]

private lemma X_mem_filtration_one [Semiring R] (x₀ : X) :
    (TauCeti.WordSeries.X x₀ : TauCeti.WordSeries X R) ∈ TauCeti.WordSeries.filtration 1 := by
  rw [TauCeti.WordSeries.mem_filtration]
  intro u hu
  rw [TauCeti.WordSeries.coeff_X, ite_eq_right]
  intro h; subst h; simp at hu

private lemma rationalBlock_all_x₀_mem_filtration [Ring R] (x₀ : X) :
    ∀ (b₀ : R) (bs : List R),
      rationalBlock x₀ b₀ (bs.map fun b ↦ (x₀, b)) ∈ TauCeti.WordSeries.filtration bs.length
  | b₀, [] => by simp [TauCeti.WordSeries.filtration_zero]
  | b₀, b₁ :: rest => by
    simp only [List.length_cons, List.map_cons, rationalBlock_def_cons, mul_assoc]
    rw [add_comm]
    exact Ideal.mul_mem_left _ _
      (TauCeti.WordSeries.mul_mem_filtration (X_mem_filtration_one x₀)
        (rationalBlock_all_x₀_mem_filtration x₀ b₁ rest))

private lemma coeff_of_pow_len_rationalBlock_all_x₀ [Ring R] (x₀ : X) :
    ∀ (b₀ : R) (bs : List R),
      TauCeti.WordSeries.coeff ((FreeMonoid.of x₀) ^ bs.length)
        (rationalBlock x₀ b₀ (bs.map fun b ↦ (x₀, b))) = 1
  | b₀, [] => by simp
  | b₀, b₁ :: rest => by
    classical
    simp only [List.length_cons, List.map_cons, rationalBlock_def_cons, mul_assoc]
    rw [TauCeti.WordSeries.coeff_mul,
      Finset.sum_eq_single ((1 : FreeMonoid X), (FreeMonoid.of x₀) ^ (rest.length + 1))]
    · rw [resolvent_coeff_one, one_mul, pow_succ', coeff_X_mul, FreeMonoid.toList_mul,
        FreeMonoid.toList_of, List.singleton_append]
      simp only [↓reduceIte, FreeMonoid.ofList_toList]
      exact coeff_of_pow_len_rationalBlock_all_x₀ x₀ b₁ rest
    · intro p hp hpne
      have hmul := congrArg FreeMonoid.toList (Finset.mem_mulAntidiagonal.mp hp)
      rw [FreeMonoid.toList_mul, toList_of_pow] at hmul
      cases hp1l : p.1.toList with
      | nil =>
        have hp1 : p.1 = 1 := FreeMonoid.toListEquiv.injective hp1l
        exfalso; apply hpne
        have hp2l : p.2.toList = ((FreeMonoid.of x₀) ^ (rest.length + 1)).toList := by
          rw [toList_of_pow]; simpa [hp1l] using hmul
        exact Prod.ext hp1 (FreeMonoid.toListEquiv.injective hp2l)
      | cons _ _ =>
        have hp2_len : p.2.toList.length ≤ rest.length := by
          have hlen := congrArg List.length hmul
          simp [hp1l] at hlen; omega
        have hmem2 : TauCeti.WordSeries.X x₀ *
            rationalBlock x₀ b₁ (rest.map fun b ↦ (x₀, b)) ∈
            TauCeti.WordSeries.filtration (rest.length + 1) := by
          rw [add_comm]
          exact TauCeti.WordSeries.mul_mem_filtration (X_mem_filtration_one x₀)
            (rationalBlock_all_x₀_mem_filtration x₀ b₁ rest)
        rw [(TauCeti.WordSeries.mem_filtration _ _).mp hmem2 p.2 (by omega), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_mulAntidiagonal.mpr (one_mul _)))

private lemma eq_replicate_of_append_eq_replicate {α : Type*} {x : α} {m : ℕ}
    {l₁ l₂ : List α} (h : l₁ ++ l₂ = List.replicate m x) :
    l₁ = List.replicate l₁.length x ∧ l₂ = List.replicate l₂.length x := by
  have hall : ∀ y ∈ l₁ ++ l₂, y = x := fun y hy ↦ by
    rw [h] at hy; exact List.eq_of_mem_replicate hy
  exact ⟨List.eq_replicate_iff.mpr ⟨rfl, fun y hy ↦ hall y (List.mem_append_left l₂ hy)⟩,
    List.eq_replicate_iff.mpr ⟨rfl, fun y hy ↦ hall y (List.mem_append_right l₁ hy)⟩⟩

private lemma eq_of_toList_eq {w₁ w₂ : FreeMonoid X} (h : w₁.toList = w₂.toList) :
    w₁ = w₂ :=
  FreeMonoid.toListEquiv.injective h

private lemma coeff_of_pow_succ_rationalBlock_all_x₀ [CommRing R] (x₀ : X) :
    ∀ (b₀ : R) (bs : List R),
      TauCeti.WordSeries.coeff ((FreeMonoid.of x₀) ^ (bs.length + 1))
        (rationalBlock x₀ b₀ (bs.map fun b ↦ (x₀, b))) = b₀ + bs.sum
  | b₀, [] => by
    simp only [List.length_nil, zero_add, List.map_nil, rationalBlock_def_nil, List.sum_nil,
      add_zero]
    rw [resolvent_coeff_of_pow, pow_one]
  | b₀, b₁ :: rest => by
    classical
    simp only [List.length_cons, List.map_cons, rationalBlock_def_cons]
    set n := rest.length + 1
    set g := rationalBlock x₀ b₁ (rest.map fun b ↦ (x₀, b))
    rw [TauCeti.WordSeries.coeff_mul]
    let p₁ : FreeMonoid X × FreeMonoid X := (FreeMonoid.of x₀, (FreeMonoid.of x₀) ^ n)
    let p₂ : FreeMonoid X × FreeMonoid X := ((FreeMonoid.of x₀) ^ 2, (FreeMonoid.of x₀) ^ (n - 1))
    have hp₁_mem : p₁ ∈ Finset.mulAntidiagonal ((FreeMonoid.of x₀) ^ (n + 1)) :=
      Finset.mem_mulAntidiagonal.mpr (by simp [p₁, pow_succ'])
    have hp₂_mem : p₂ ∈ Finset.mulAntidiagonal ((FreeMonoid.of x₀) ^ (n + 1)) :=
      Finset.mem_mulAntidiagonal.mpr (by dsimp [p₂]; rw [← pow_add]; congr 1; omega)
    have hp12 : p₁ ≠ p₂ := by
      intro h; have hl := congrArg (fun q ↦ q.1.toList.length) h
      simp [p₁, p₂, toList_of_pow] at hl
    rw [← Finset.add_sum_erase _ _ hp₁_mem,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp12.symm, hp₂_mem⟩), ← add_assoc]
    have hrest :
        ∑ p ∈ (Finset.mulAntidiagonal ((FreeMonoid.of x₀) ^ (n + 1))).erase p₁ |>.erase p₂,
          TauCeti.WordSeries.coeff p.1 (resolvent b₀ x₀ * TauCeti.WordSeries.X x₀) *
            TauCeti.WordSeries.coeff p.2 g = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_ne₂ := (Finset.mem_erase.mp hp).1
      have hp_ne₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      have hmul := congrArg FreeMonoid.toList
        (Finset.mem_mulAntidiagonal.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2)
      rw [FreeMonoid.toList_mul, toList_of_pow] at hmul
      have hlen_sum : p.1.toList.length + p.2.toList.length = n + 1 := by
        have := congrArg List.length hmul
        simp only [List.length_append, List.length_replicate] at this
        exact this
      rcases eq_replicate_of_append_eq_replicate hmul with ⟨hl₁, hl₂⟩
      by_cases hk0 : p.1.toList.length = 0
      · rw [eq_of_toList_eq (List.length_eq_zero_iff.mp hk0), coeff_mul_X]; simp
      · by_cases hk1 : p.1.toList.length = 1
        · exact absurd (Prod.ext
            (eq_of_toList_eq (by rw [hl₁, hk1, List.replicate_one, FreeMonoid.toList_of]))
            (eq_of_toList_eq (by rw [hl₂, toList_of_pow]; congr 1; omega))) hp_ne₁
        · by_cases hk2 : p.1.toList.length = 2
          · exact absurd (Prod.ext
              (eq_of_toList_eq (by rw [hl₁, hk2, toList_of_pow]))
              (eq_of_toList_eq (by rw [hl₂, toList_of_pow]; congr 1; omega))) hp_ne₂
          · rw [(TauCeti.WordSeries.mem_filtration _ _).mp
              (rationalBlock_all_x₀_mem_filtration x₀ b₁ rest) p.2 (by omega), mul_zero]
    rw [hrest, add_zero]
    have hc1 : TauCeti.WordSeries.coeff (FreeMonoid.of x₀)
        (resolvent b₀ x₀ * TauCeti.WordSeries.X x₀) = 1 := by
      rw [coeff_mul_X]; simp
    have hc2 : TauCeti.WordSeries.coeff ((FreeMonoid.of x₀) ^ 2)
        (resolvent b₀ x₀ * TauCeti.WordSeries.X x₀) = b₀ := by
      have hrev : ((FreeMonoid.of x₀) ^ 2).toList.reverse = [x₀, x₀] := by
        simp [sq, FreeMonoid.toList_mul, FreeMonoid.toList_of]
      rw [coeff_mul_X, hrev]
      simp only [↓reduceIte, List.reverse_singleton]
      have h1 : FreeMonoid.ofList [x₀] = (FreeMonoid.of x₀) ^ 1 := by simp
      rw [h1, resolvent_coeff_of_pow, pow_one]
    have hgn : TauCeti.WordSeries.coeff ((FreeMonoid.of x₀) ^ n) g = b₁ + rest.sum :=
      coeff_of_pow_succ_rationalBlock_all_x₀ x₀ b₁ rest
    have hgn1 : TauCeti.WordSeries.coeff ((FreeMonoid.of x₀) ^ (n - 1)) g = 1 := by
      simpa [n] using coeff_of_pow_len_rationalBlock_all_x₀ x₀ b₁ rest
    rw [hc1, hc2, hgn, hgn1, List.sum_cons]
    ring

private lemma generatingArray_all_x₀_eq_rationalBlock [Ring R] (x₀ : X) :
    ∀ (b₀ : R) (bs : List R),
      generatingArray x₀ ((x₀, -b₀) :: bs.map fun b ↦ (x₀, -b)) =
        rationalBlock x₀ b₀ ((bs ++ [0]).map fun b ↦ (x₀, b))
  | b₀, [] => by simp
  | b₀, b₁ :: rest => by
    change generatingArray x₀ ((x₀, -b₀) :: (x₀, -b₁) :: rest.map fun b ↦ (x₀, -b)) =
      rationalBlock x₀ b₀ ((x₀, b₁) :: (rest ++ [0]).map fun b ↦ (x₀, b))
    rw [generatingArray_def_cons, neg_neg, rationalBlock_def_cons,
      generatingArray_all_x₀_eq_rationalBlock x₀ b₁ rest]

private lemma coeff_pow10_generatingArray_10 [Ring R] (x₀ : X)
    (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ : R) :
    TauCeti.WordSeries.coeff ((FreeMonoid.of x₀) ^ 10)
      (generatingArray x₀ [(x₀, -b₀), (x₀, -b₁), (x₀, -b₂), (x₀, -b₃), (x₀, -b₄),
        (x₀, -b₅), (x₀, -b₆), (x₀, -b₇), (x₀, -b₈), (x₀, -b₉)]) = 1 := by
  have h := coeff_of_pow_len_rationalBlock_all_x₀ x₀ b₀
    [b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, 0]
  have hga := generatingArray_all_x₀_eq_rationalBlock x₀ b₀
    [b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.length_cons, List.length_nil] at h hga
  rw [hga, h]

private lemma coeff_pow11_generatingArray_10 [CommRing R] (x₀ : X)
    (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ : R) :
    TauCeti.WordSeries.coeff ((FreeMonoid.of x₀) ^ 11)
      (generatingArray x₀ [(x₀, -b₀), (x₀, -b₁), (x₀, -b₂), (x₀, -b₃), (x₀, -b₄),
        (x₀, -b₅), (x₀, -b₆), (x₀, -b₇), (x₀, -b₈), (x₀, -b₉)]) =
      b₀ + b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈ + b₉ := by
  have h := coeff_of_pow_succ_rationalBlock_all_x₀ x₀ b₀
    [b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, 0]
  have hga := generatingArray_all_x₀_eq_rationalBlock x₀ b₀
    [b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] at h hga
  rw [hga, h]
  ring

/-- Counterexample in $\mathbb{Q}\langle\langle x_0, x_1 \rangle\rangle$ witnessing the two
column-8 pole-sign discrepancies in Eq. 53 (`\label{eq:gwn_resp}`, lines 831 and 836 of
`imac_21_TG_1.tex`): in both 10-column second-order arrays, printing $+2a_1$ instead of $-2a_1$
in column 8 changes the $x_0^{11}$ coefficient from $24$ to $20$ and from $22$ to $18$ at
$a_1 = a_2 = 1$ and $\sigma^2 / 2 = 1$. -/
theorem erratum_eq54_pole_signs (p₁ q₁ p₂ q₂ : ℚ) :
    let x₀ : MultipleZeta.HoffmanLetter := .x
    let x₁ : MultipleZeta.HoffmanLetter := .y
    let a₁ : ℚ := 1
    let a₂ : ℚ := 1
    let halfSigmaSq : ℚ := 1
    (TauCeti.WordSeries.coeff ((FreeMonoid.of x₀) ^ 11)
        (whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁
          [(x₀, a₂), (x₀, 2 * a₁), (x₀, a₁ + a₂), (x₀, 4 * a₁), (x₀, 3 * a₁ + a₂),
           (x₀, 2 * a₁ + 2 * a₂), (x₀, 2 * a₁), (x₁, p₁), (x₁, a₁ + a₂), (x₀, 2 * a₂),
           (x₁, q₁), (x₁, 0)]) ≠
      TauCeti.WordSeries.coeff ((FreeMonoid.of x₀) ^ 11)
        (halfSigmaSq ^ 2 • generatingArray x₀
          [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -4 * a₁),
           (x₀, -3 * a₁ - a₂), (x₀, -2 * a₁ - 2 * a₂), (x₀, 2 * a₁), (x₀, -a₁ - a₂),
           (x₀, -2 * a₂)])) ∧
    (TauCeti.WordSeries.coeff ((FreeMonoid.of x₀) ^ 11)
        (whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁
          [(x₀, a₂), (x₀, 2 * a₁), (x₀, a₁ + a₂), (x₀, 2 * a₁), (x₀, 3 * a₁ + a₂),
           (x₀, 2 * a₁ + 2 * a₂), (x₀, 2 * a₁), (x₁, p₂), (x₁, a₁ + a₂), (x₀, 2 * a₂),
           (x₁, q₂), (x₁, 0)]) ≠
      TauCeti.WordSeries.coeff ((FreeMonoid.of x₀) ^ 11)
        (halfSigmaSq ^ 2 • generatingArray x₀
          [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -2 * a₁),
           (x₀, -3 * a₁ - a₂), (x₀, -2 * a₁ - 2 * a₂), (x₀, 2 * a₁), (x₀, -a₁ - a₂),
           (x₀, -2 * a₂)])) := by
  dsimp only
  set x₀ : MultipleZeta.HoffmanLetter := .x
  set x₁ : MultipleZeta.HoffmanLetter := .y
  have hx : x₀ ≠ x₁ := by decide
  rw [whiteNoiseExpectation_secondOrder_block x₀ x₁ hx,
    whiteNoiseExpectation_secondOrder_block x₀ x₁ hx]
  refine ⟨?_, ?_⟩
  · have hL := coeff_pow11_generatingArray_10 (R := ℚ) x₀
      1 1 (2 * 1) (1 + 1) (4 * 1) (3 * 1 + 1) (2 * 1 + 2 * 1) (2 * 1) (1 + 1) (2 * 1)
    have hR := coeff_pow11_generatingArray_10 (R := ℚ) x₀
      1 1 (2 * 1) (1 + 1) (4 * 1) (3 * 1 + 1) (2 * 1 + 2 * 1) (-(2 * 1)) (1 + 1) (2 * 1)
    rw [neg_neg, show (-(2 * 1) : ℚ) = -2 * 1 by norm_num,
      show (-(1 + 1) : ℚ) = -1 - 1 by norm_num, show (-(4 * 1) : ℚ) = -4 * 1 by norm_num,
      show (-(3 * 1 + 1) : ℚ) = -3 * 1 - 1 by norm_num,
      show (-(2 * 1 + 2 * 1) : ℚ) = -2 * 1 - 2 * 1 by norm_num] at hR
    rw [TauCeti.WordSeries.coeff_smul, TauCeti.WordSeries.coeff_smul, smul_eq_mul, smul_eq_mul,
      hL, hR]
    norm_num
  · have hL := coeff_pow11_generatingArray_10 (R := ℚ) x₀
      1 1 (2 * 1) (1 + 1) (2 * 1) (3 * 1 + 1) (2 * 1 + 2 * 1) (2 * 1) (1 + 1) (2 * 1)
    have hR := coeff_pow11_generatingArray_10 (R := ℚ) x₀
      1 1 (2 * 1) (1 + 1) (2 * 1) (3 * 1 + 1) (2 * 1 + 2 * 1) (-(2 * 1)) (1 + 1) (2 * 1)
    rw [neg_neg, show (-(2 * 1) : ℚ) = -2 * 1 by norm_num,
      show (-(1 + 1) : ℚ) = -1 - 1 by norm_num,
      show (-(3 * 1 + 1) : ℚ) = -3 * 1 - 1 by norm_num,
      show (-(2 * 1 + 2 * 1) : ℚ) = -2 * 1 - 2 * 1 by norm_num] at hR
    rw [TauCeti.WordSeries.coeff_smul, TauCeti.WordSeries.coeff_smul, smul_eq_mul, smul_eq_mul,
      hL, hR]
    norm_num

end AsymmetricDuffingWhiteNoise

/-! ### 3. Numerical Parameters, Partial Fractions, and Eq. 54 Witnesses (Lines 849–858) -/

section NumericalExampleAndPartialFractions

variable {R X : Type*}

/-- Exact dimensionless parameters for the numerical asymmetric Duffing example (Section 6,
line 849): for $m = 1$, $c = 15$, $k_1 = 25$, $k_2 = 625$, $k_3 = 7500$, and $y_0 = 1/25$, one
obtains $\omega_0 = 5$, $a = 3$, characteristic roots $a_{1,2} = -(3 \pm \sqrt{5})/2$ satisfying
$a_1 + a_2 = -3$ and $a_1 a_2 = 1$, $\varepsilon_1 = 1$, and $\varepsilon_2 = 12/25$ ($0.48$,
approximated as $0.5$ in the paper). -/
theorem duffing_numerical_params_exact :
    let m : ℝ := 1
    let c : ℝ := 15
    let k₁ : ℝ := 25
    let k₂ : ℝ := 625
    let k₃ : ℝ := 7500
    let y₀ : ℝ := (1 : ℝ) / 25
    let a₁ : ℝ := -(3 + Real.sqrt 5) / 2
    let a₂ : ℝ := -(3 - Real.sqrt 5) / 2
    duffingNatFreq m k₁ = 5 ∧
      duffingScaledDamping m c k₁ = 3 ∧
      a₁ + a₂ = -3 ∧
      a₁ * a₂ = 1 ∧
      duffingScaledQuad k₁ k₂ y₀ = 1 ∧
      duffingScaledCubic k₁ k₃ y₀ = 12 / 25 := by
  dsimp only
  have hω₀ : duffingNatFreq 1 25 = 5 := by
    rw [duffingNatFreq_def]
    have h25 : (25 : ℝ) / 1 = 5 ^ 2 := by norm_num
    rw [h25, Real.sqrt_sq (by norm_num)]
  refine ⟨hω₀, ?_, by ring, ?_, ?_, ?_⟩
  · rw [duffingScaledDamping_def, hω₀]
    norm_num
  · have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc -(3 + Real.sqrt 5) / 2 * (-(3 - Real.sqrt 5) / 2)
      _ = (9 - Real.sqrt 5 ^ 2) / 4 := by ring
      _ = 1 := by rw [hsq]; norm_num
  · rw [duffingScaledQuad_def]
    norm_num
  · rw [duffingScaledCubic_def]
    norm_num

/-- Counterexample witnessing the sign typo in the printed root $a_2 = -\frac{1}{2}(3 + \sqrt{5})$
(Section 6, line 849): duplicating $a_1$ fails both $a_1 + a_2 = -3$ and $a_1 a_2 = 1$. -/
theorem erratum_line849_a2_sign :
    let a₁ : ℝ := -(3 + Real.sqrt 5) / 2
    let a₂Printed : ℝ := -(3 + Real.sqrt 5) / 2
    a₁ + a₂Printed ≠ -3 ∧ a₁ * a₂Printed ≠ 1 := by
  dsimp only
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨fun h ↦ by linarith, fun h ↦ ?_⟩
  have hprod : -(3 + Real.sqrt 5) / 2 * (-(3 + Real.sqrt 5) / 2) =
      (9 + 6 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 := by ring
  rw [hprod, hsq] at h
  linarith

/-- Counterexample witnessing the missing square on $\sigma^2 / 2$ in the second-order prefactor
of Eq. 54 (line 857 of `imac_21_TG_1.tex`, which prints
$48 \varepsilon_1 \varepsilon_2 (\sigma^2 / 2)$ instead of
$48 \varepsilon_1 \varepsilon_2 (\sigma^2 / 2)^2$ from Eq. 53 `\label{eq:gwn_resp}` line 828): at
$a_1 = a_2 = 0$, $\varepsilon_1 = \varepsilon_2 = 1$, and $\sigma = 1$ ($\sigma^2 / 2 = 1/2$), the
$x_0^{10}$ coefficient of the Eq. 53 second-order white-noise expectation is $24$, whereas the
Eq. 54 printed prefactor gives $48$. -/
theorem erratum_eq55_sigma_sq (p₁ q₁ p₂ q₂ : ℝ) :
    let x₀ : MultipleZeta.HoffmanLetter := .x
    let x₁ : MultipleZeta.HoffmanLetter := .y
    let a₁ : ℝ := 0
    let a₂ : ℝ := 0
    let ε₁ : ℝ := 1
    let ε₂ : ℝ := 1
    let σ : ℝ := 1
    let halfSigmaSq : ℝ := σ ^ 2 / 2
    let eq54SecondOrder : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℝ :=
      (48 * ε₁ * ε₂) •
        (whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁
            [(x₀, a₂), (x₀, 2 * a₁), (x₀, a₁ + a₂), (x₀, 4 * a₁), (x₀, 3 * a₁ + a₂),
             (x₀, 2 * a₁ + 2 * a₂), (x₀, 2 * a₁), (x₁, p₁), (x₁, a₁ + a₂), (x₀, 2 * a₂),
             (x₁, q₁), (x₁, 0)] +
          whiteNoiseExpectation x₀ x₁ halfSigmaSq a₁
            [(x₀, a₂), (x₀, 2 * a₁), (x₀, a₁ + a₂), (x₀, 2 * a₁), (x₀, 3 * a₁ + a₂),
             (x₀, 2 * a₁ + 2 * a₂), (x₀, 2 * a₁), (x₁, p₂), (x₁, a₁ + a₂), (x₀, 2 * a₂),
             (x₁, q₂), (x₁, 0)])
    let eq55PrintedSecondOrder : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℝ :=
      (48 * ε₁ * ε₂ * halfSigmaSq) •
        (generatingArray x₀
            [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -4 * a₁),
             (x₀, -3 * a₁ - a₂), (x₀, -2 * a₁ - 2 * a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂),
             (x₀, -2 * a₂)] +
          generatingArray x₀
            [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -2 * a₁),
             (x₀, -3 * a₁ - a₂), (x₀, -2 * a₁ - 2 * a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂),
             (x₀, -2 * a₂)])
    (((1 : ℝ) ^ 2 / 2) ^ 2 ≠ (1 : ℝ) ^ 2 / 2) ∧
      TauCeti.WordSeries.coeff ((FreeMonoid.of x₀) ^ 10) eq54SecondOrder ≠
        TauCeti.WordSeries.coeff ((FreeMonoid.of x₀) ^ 10) eq55PrintedSecondOrder := by
  refine ⟨by norm_num, ?_⟩
  set x₀ : MultipleZeta.HoffmanLetter := .x
  set x₁ : MultipleZeta.HoffmanLetter := .y
  have hx : x₀ ≠ x₁ := by decide
  rw [whiteNoiseExpectation_duffing_secondOrder_generatingArrays x₀ x₁ hx]
  have hz1 :
      TauCeti.WordSeries.coeff ((FreeMonoid.of x₀) ^ 10)
        (generatingArray x₀ [(x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)), (x₀, -2 * 0), (x₀, -0 - 0),
          (x₀, -4 * 0), (x₀, -3 * 0 - 0), (x₀, -2 * 0 - 2 * 0), (x₀, -2 * 0), (x₀, -0 - 0),
          (x₀, -2 * 0)]) = 1 := by
    have ha : [(x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)), (x₀, -2 * 0), (x₀, -0 - 0), (x₀, -4 * 0),
        (x₀, -3 * 0 - 0), (x₀, -2 * 0 - 2 * 0), (x₀, -2 * 0), (x₀, -0 - 0), (x₀, -2 * 0)] =
        [(x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)),
         (x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)), (x₀, -(0 : ℝ))] := by
      simp
    rw [ha]
    exact coeff_pow10_generatingArray_10 x₀ 0 0 0 0 0 0 0 0 0 0
  have hz2 :
      TauCeti.WordSeries.coeff ((FreeMonoid.of x₀) ^ 10)
        (generatingArray x₀ [(x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)), (x₀, -2 * 0), (x₀, -0 - 0),
          (x₀, -2 * 0), (x₀, -3 * 0 - 0), (x₀, -2 * 0 - 2 * 0), (x₀, -2 * 0), (x₀, -0 - 0),
          (x₀, -2 * 0)]) = 1 := by
    have ha : [(x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)), (x₀, -2 * 0), (x₀, -0 - 0), (x₀, -2 * 0),
        (x₀, -3 * 0 - 0), (x₀, -2 * 0 - 2 * 0), (x₀, -2 * 0), (x₀, -0 - 0), (x₀, -2 * 0)] =
        [(x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)),
         (x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)), (x₀, -(0 : ℝ)), (x₀, -(0 : ℝ))] := by
      simp
    rw [ha]
    exact coeff_pow10_generatingArray_10 x₀ 0 0 0 0 0 0 0 0 0 0
  rw [TauCeti.WordSeries.coeff_smul, TauCeti.WordSeries.coeff_smul,
    TauCeti.WordSeries.coeff_add, hz1, hz2]
  simp only [smul_eq_mul]
  norm_num

/-- Partial-fraction product identity for simple-pole resolvents:
$(a - b)\,(1 - a x_0)^{-1} (1 - b x_0)^{-1} = a\,(1 - a x_0)^{-1} - b\,(1 - b x_0)^{-1}$. -/
theorem resolvent_mul_resolvent_eq_sub [CommRing R] (a b : R) (x₀ : X) :
    (a - b) • (resolvent a x₀ * resolvent b x₀) =
      a • resolvent a x₀ - b • resolvent b x₀ := by
  have ha : resolvent a x₀ = 1 + a • (resolvent a x₀ * TauCeti.WordSeries.X x₀) := by
    have h := resolvent_mul_one_sub a x₀
    rw [mul_sub, mul_one, mul_smul_comm] at h
    exact sub_eq_iff_eq_add.mp h
  have hprod : resolvent a x₀ * resolvent b x₀ =
      resolvent b x₀ + a • (resolvent a x₀ * TauCeti.WordSeries.X x₀ * resolvent b x₀) := by
    conv_lhs => rw [ha]
    rw [add_mul, one_mul, smul_mul_assoc]
  calc
    (a - b) • (resolvent a x₀ * resolvent b x₀)
      = (a - b) • resolvent b x₀ +
          a • ((a - b) • (resolvent a x₀ * TauCeti.WordSeries.X x₀ * resolvent b x₀)) := by
        rw [hprod, smul_add, smul_smul, mul_comm (a - b) a, ← smul_smul]
    _ = (a - b) • resolvent b x₀ + a • (resolvent a x₀ - resolvent b x₀) := by
        rw [resolvent_mul_X_mul_resolvent]
    _ = a • resolvent a x₀ - b • resolvent b x₀ := by
        rw [sub_smul, smul_sub]
        abel

end NumericalExampleAndPartialFractions

end Papers.arxiv_2209_05169
