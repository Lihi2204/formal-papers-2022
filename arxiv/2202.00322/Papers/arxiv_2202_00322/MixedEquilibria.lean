module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Götz, "Analysis of an SIR--model
   with global and local infections", arXiv:2202.00322 (v1), https://arxiv.org/abs/2202.00322.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00322.ModelAndJacobian
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Mixed Global and Local Equilibria (`0 < p < 1`) and Bifurcation Threshold

This module formalizes Subsection 3.3 and the Section 5 threshold verification of Thomas Götz,
*"Analysis of an SIR--model with global and local infections"*, analyzing the mixed regime
`0 < p < 1` (`q = 1 - p`):

1. **Quintic equilibrium polynomial `P_p(S)` (`\eqref{E:Pp}`)**: positivity of the denominator
   `Q(S)` on `[0, 1]`, definition of `mixedQuinticP`, equivalence with the unexpanded clearing of
   `S * Q(S) * G_p(S)`, proof that `deg P_p = 5` with leading coefficient
   `μ * p ^ 3 * β ^ 2 / ((1 - p) * (γ + μ) ^ 3) > 0`, boundary values `P_p(0) < 0` and
   `P_p(1)`, and existence of at least one positive root `S > 0`.
2. **Critical transmission rate `\tilde{\beta}_p` (`\eqref{E:tilde_beta_p}`) and endemic
   equilibrium**: positivity of `\tilde{\beta}_p`, bounds
   `γ + μ < \tilde{\beta}_p < (γ + μ) / p`, equivalence `P_p(1) > 0 ↔ \tilde{\beta}_p < β`,
   existence of an interior endemic equilibrium `(S*, I*, X*, Y*)` with `S* ∈ (0, 1)` and all
   four compartments strictly positive whenever `\tilde{\beta}_p < β`, subcritical uniqueness of
   the disease-free equilibrium on `S ∈ (0, 1]` whenever `0 < β ≤ \tilde{\beta}_p`, limiting
   values as `p → 0⁺` and `p → 1⁻`, and the Section 5 numerical bracket at
   `(γ, μ, p) = (1, 3/4, 2/5)`.
3. **Disease-free Jacobian `J_p⁰` and linear instability**: explicit entries, exact complex
   spectrum `{-μ, -2 μ, λ₃, λ₄}`, positivity equivalence `0 < λ₃ ↔ \tilde{\beta}_p < β`,
   negativity `λ₄ < 0`, and linear asymptotic stability equivalence `β < \tilde{\beta}_p`.

## Main declarations

- `Papers.arxiv_2202_00322.eqSusceptibleDenom_pos`: positivity of `Q(S)` on `[0, 1]`.
- `Papers.arxiv_2202_00322.mixedQuinticP`, `Papers.arxiv_2202_00322.mixedQuinticP_natDegree`,
  `Papers.arxiv_2202_00322.mixedQuinticP_leadingCoeff`,
  `Papers.arxiv_2202_00322.exists_pos_root_mixedQuinticP`: quintic equilibrium polynomial and
  positive root existence.
- `Papers.arxiv_2202_00322.mixedThreshold`,
  `Papers.arxiv_2202_00322.mixedQuad_pos_iff`,
  `Papers.arxiv_2202_00322.mixedQuad_eq_zero_iff`,
  `Papers.arxiv_2202_00322.mixedQuad_neg_iff`,
  `Papers.arxiv_2202_00322.add_lt_mixedThreshold`,
  `Papers.arxiv_2202_00322.mixedThreshold_lt_div`,
  `Papers.arxiv_2202_00322.mixedQuinticP_eval_one_pos_iff`,
  `Papers.arxiv_2202_00322.exists_mixedEndemicEq`,
  `Papers.arxiv_2202_00322.mixedQuinticP_neg_on_Ioo_of_le`,
  `Papers.arxiv_2202_00322.pairModelRHS_mixed_eq_zero_of_le`,
  `Papers.arxiv_2202_00322.tendsto_mixedThreshold_zero`,
  `Papers.arxiv_2202_00322.tendsto_mixedThreshold_one`,
  `Papers.arxiv_2202_00322.mixedThreshold_benchmark`: epidemic threshold `\tilde{\beta}_p`,
  endemic equilibrium existence, subcritical DFE uniqueness, extremal limits, and numerical check.
- `Papers.arxiv_2202_00322.mixedDiseaseFreeJacobian`,
  `Papers.arxiv_2202_00322.spectrum_mixedDiseaseFreeJacobian`,
  `Papers.arxiv_2202_00322.mixedDFEEigenvalue3_pos_iff`,
  `Papers.arxiv_2202_00322.mixedDiseaseFree_linearlyStable_iff`: spectrum and stability of
  `J_p⁰`.

## Source correspondence

- `goetz_sir_globallocal.tex` (`arXiv:2202.00322v1`), Subsection 3.3
  (lines 231–326, `\eqref{E:Pp}`, `\eqref{E:tilde_beta_p}`) and Section 5 (line 414).

## Formalization Notes

- In `goetz_sir_globallocal.tex` (Subsection 3.3, line 277), the
  displayed simplification of the leading coefficient of `P_p(S)` omits the factor `μ` in the
  numerator (`p^3 β^2 / (q (γ + μ)^3)` instead of `μ p^3 β^2 / (q (γ + μ)^3)`).
-/

public section

namespace Papers.arxiv_2202_00322

/-! ### Quintic equilibrium polynomial `P_p(S)` -/

/-- The denominator `Q(S) = S + 3 + (p * β / (γ + μ)) * S * (1 - S)` is strictly positive
on `[0, 1]` for `β, γ, μ > 0` and `p ≥ 0`. -/
theorem eqSusceptibleDenom_pos {β γ μ p S : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp : 0 ≤ p) (hS : S ∈ Set.Icc 0 1) :
    0 < eqSusceptibleDenom β γ μ p S := by
  rcases hS with ⟨hS0, hS1⟩
  have h1S : 0 ≤ 1 - S := sub_nonneg.mpr hS1
  have hγμ : 0 < γ + μ := add_pos hγ hμ
  have hterm : 0 ≤ p * β / (γ + μ) * S * (1 - S) := by positivity
  simp only [eqSusceptibleDenom_def]
  linarith

/-- Quintic equilibrium polynomial `P_p(S)` (`\eqref{E:Pp}`) obtained by clearing denominators
in `S * Q(S) * G_p(S)`. -/
noncomputable def mixedQuinticP (β γ μ p : ℝ) : Polynomial ℝ :=
  let Q_poly : Polynomial ℝ :=
    Polynomial.X + Polynomial.C 3 +
      Polynomial.C (p * β / (γ + μ)) * Polynomial.X * (1 - Polynomial.X)
  let Y_poly : Polynomial ℝ :=
    Polynomial.C (4 * μ / ((1 - p) * β)) *
      (1 - Polynomial.C (p * β / (γ + μ)) * Polynomial.X) * (1 - Polynomial.X)
  Polynomial.C (4 * (p * β / (γ + μ))) * Polynomial.X ^ 3 +
    Polynomial.C 12 * Polynomial.X ^ 2 +
    Q_poly * (Polynomial.C (4 * μ / (γ + μ)) * Polynomial.X -
      (Polynomial.C (4 * μ / ((1 - p) * β)) + Polynomial.X +
        Polynomial.C (4 * (γ + μ) / ((1 - p) * β)) * Polynomial.X -
        Polynomial.C (1 / 4 : ℝ) * Y_poly) *
      (1 - Polynomial.C (p * β / (γ + μ)) * Polynomial.X))

/-- Unfolding lemma for `mixedQuinticP`. -/
theorem mixedQuinticP_def (β γ μ p : ℝ) :
    mixedQuinticP β γ μ p =
      let Q_poly : Polynomial ℝ :=
        Polynomial.X + Polynomial.C 3 +
          Polynomial.C (p * β / (γ + μ)) * Polynomial.X * (1 - Polynomial.X)
      let Y_poly : Polynomial ℝ :=
        Polynomial.C (4 * μ / ((1 - p) * β)) *
          (1 - Polynomial.C (p * β / (γ + μ)) * Polynomial.X) * (1 - Polynomial.X)
      Polynomial.C (4 * (p * β / (γ + μ))) * Polynomial.X ^ 3 +
        Polynomial.C 12 * Polynomial.X ^ 2 +
        Q_poly * (Polynomial.C (4 * μ / (γ + μ)) * Polynomial.X -
          (Polynomial.C (4 * μ / ((1 - p) * β)) + Polynomial.X +
            Polynomial.C (4 * (γ + μ) / ((1 - p) * β)) * Polynomial.X -
            Polynomial.C (1 / 4 : ℝ) * Y_poly) *
          (1 - Polynomial.C (p * β / (γ + μ)) * Polynomial.X)) := by
  unfold mixedQuinticP; rfl

@[simp]
theorem mixedQuinticP_eval (β γ μ p S : ℝ) :
    (mixedQuinticP β γ μ p).eval S =
      4 * (p * β / (γ + μ)) * S ^ 3 + 12 * S ^ 2 +
        eqSusceptibleDenom β γ μ p S *
          (4 * μ / (γ + μ) * S -
            (4 * μ / ((1 - p) * β) + S + 4 * (γ + μ) / ((1 - p) * β) * S -
              1 / 4 * eqActivePairs β γ μ p S) *
            (1 - p * β / (γ + μ) * S)) := by
  simp only [mixedQuinticP_def, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
    eqSusceptibleDenom_def, eqActivePairs_def]

/-- Equivalence of `mixedQuinticP` with the unexpanded clearing of `S * Q(S) * G_p(S)`. -/
theorem mixedQuinticP_eval_eq_alt {β γ μ p S : ℝ}
    (hβ : β ≠ 0) (hγμ : γ + μ ≠ 0) (hq : 1 - p ≠ 0) :
    (mixedQuinticP β γ μ p).eval S =
      (4 * μ / (γ + μ) -
        (1 + (8 * μ + 4 * γ) / ((1 - p) * β)) * (1 - p * β / (γ + μ) * S)) *
        S * eqSusceptibleDenom β γ μ p S +
      (p * β / (4 * (γ + μ)) * S + 3 / 4) *
        (16 * S ^ 2 - eqActivePairs β γ μ p S * eqSusceptibleDenom β γ μ p S) := by
  simp only [mixedQuinticP_eval, eqSusceptibleDenom_def, eqActivePairs_def]
  field_simp [hβ, hγμ, hq]
  ring

/-- Relation `(mixedQuinticP β γ μ p).eval S = S * Q(S) * G_p(S)`. -/
theorem mixedQuinticP_eval_eq_mul_eqFactorG {β γ μ p S : ℝ}
    (hβ : β ≠ 0) (hγμ : γ + μ ≠ 0) (hq : 1 - p ≠ 0)
    (hS : S ≠ 0) (hQ : eqSusceptibleDenom β γ μ p S ≠ 0) :
    (mixedQuinticP β γ μ p).eval S =
      S * eqSusceptibleDenom β γ μ p S * eqFactorG β γ μ p S := by
  rw [mixedQuinticP_eval_eq_alt hβ hγμ hq]
  simp only [eqFactorG_def, eqSusceptiblePairs_def]
  field_simp [hS, hQ]
  ring

private lemma mixedQuinticP_eq_monomials (β γ μ p : ℝ) :
    let k := p * β / (γ + μ)
    let m := μ / (γ + μ)
    let c := 4 * μ / ((1 - p) * β)
    let d := 4 * (γ + μ) / ((1 - p) * β)
    let b₃ := -(1 / 4) * c * k ^ 2
    let b₂ := k * (1 + d) + (1 / 4) * c * k * (2 + k)
    let b₁ := 4 * m - (1 + d) + (1 / 4) * c * (2 * k - 1)
    let b₀ := -(3 / 4) * c
    mixedQuinticP β γ μ p =
      Polynomial.C ((1 / 4) * c * k ^ 3) * Polynomial.X ^ 5 +
      Polynomial.C (-k * b₂ + (1 + k) * b₃) * Polynomial.X ^ 4 +
      Polynomial.C (4 * k - k * b₁ + (1 + k) * b₂ + 3 * b₃) * Polynomial.X ^ 3 +
      Polynomial.C (12 - k * b₀ + (1 + k) * b₁ + 3 * b₂) * Polynomial.X ^ 2 +
      Polynomial.C ((1 + k) * b₀ + 3 * b₁) * Polynomial.X +
      Polynomial.C (3 * b₀) := by
  intro k m c d b₃ b₂ b₁ b₀
  apply Polynomial.funext
  intro S
  simp only [mixedQuinticP_eval, eqSusceptibleDenom_def, eqActivePairs_def,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  dsimp only [b₃, b₂, b₁, b₀, k, m, c, d]
  ring

/-- The polynomial `P_p(S)` has exact degree `5` for `β, γ, μ > 0` and `0 < p < 1`. -/
theorem mixedQuinticP_natDegree {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    (mixedQuinticP β γ μ p).natDegree = 5 := by
  rw [mixedQuinticP_eq_monomials]
  set k := p * β / (γ + μ)
  set m := μ / (γ + μ)
  set c := 4 * μ / ((1 - p) * β)
  set d := 4 * (γ + μ) / ((1 - p) * β)
  set b₃ := -(1 / 4) * c * k ^ 2
  set b₂ := k * (1 + d) + (1 / 4) * c * k * (2 + k)
  set b₁ := 4 * m - (1 + d) + (1 / 4) * c * (2 * k - 1)
  set b₀ := -(3 / 4) * c
  have hγμ : 0 < γ + μ := add_pos hγ hμ
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hk : 0 < k := by dsimp [k]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have ha₅ : (1 / 4 : ℝ) * c * k ^ 3 ≠ 0 := by positivity
  have hdeg5 : (Polynomial.C ((1 / 4 : ℝ) * c * k ^ 3) * Polynomial.X ^ 5).natDegree = 5 :=
    Polynomial.natDegree_C_mul_X_pow 5 _ ha₅
  have hlt4 : (Polynomial.C (-k * b₂ + (1 + k) * b₃) * Polynomial.X ^ 4).natDegree < 5 :=
    lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ 4) (by norm_num)
  have hlt3 :
      (Polynomial.C (4 * k - k * b₁ + (1 + k) * b₂ + 3 * b₃) * Polynomial.X ^ 3).natDegree < 5 :=
    lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ 3) (by norm_num)
  have hlt2 :
      (Polynomial.C (12 - k * b₀ + (1 + k) * b₁ + 3 * b₂) * Polynomial.X ^ 2).natDegree < 5 :=
    lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ 2) (by norm_num)
  have hlt1 : (Polynomial.C ((1 + k) * b₀ + 3 * b₁) * Polynomial.X).natDegree < 5 := by
    simpa using lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le ((1 + k) * b₀ + 3 * b₁) 1)
      (by norm_num : 1 < 5)
  have hlt0 : (Polynomial.C (3 * b₀)).natDegree < 5 := by
    rw [Polynomial.natDegree_C]; norm_num
  have hdeg4 : (Polynomial.C ((1 / 4 : ℝ) * c * k ^ 3) * Polynomial.X ^ 5 +
      Polynomial.C (-k * b₂ + (1 + k) * b₃) * Polynomial.X ^ 4).natDegree = 5 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hdeg5]; exact hlt4), hdeg5]
  have hdeg3 : (Polynomial.C ((1 / 4 : ℝ) * c * k ^ 3) * Polynomial.X ^ 5 +
      Polynomial.C (-k * b₂ + (1 + k) * b₃) * Polynomial.X ^ 4 +
      Polynomial.C (4 * k - k * b₁ + (1 + k) * b₂ + 3 * b₃) * Polynomial.X ^ 3).natDegree = 5 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hdeg4]; exact hlt3), hdeg4]
  have hdeg2 : (Polynomial.C ((1 / 4 : ℝ) * c * k ^ 3) * Polynomial.X ^ 5 +
      Polynomial.C (-k * b₂ + (1 + k) * b₃) * Polynomial.X ^ 4 +
      Polynomial.C (4 * k - k * b₁ + (1 + k) * b₂ + 3 * b₃) * Polynomial.X ^ 3 +
      Polynomial.C (12 - k * b₀ + (1 + k) * b₁ + 3 * b₂) * Polynomial.X ^ 2).natDegree = 5 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hdeg3]; exact hlt2), hdeg3]
  have hdeg1 : (Polynomial.C ((1 / 4 : ℝ) * c * k ^ 3) * Polynomial.X ^ 5 +
      Polynomial.C (-k * b₂ + (1 + k) * b₃) * Polynomial.X ^ 4 +
      Polynomial.C (4 * k - k * b₁ + (1 + k) * b₂ + 3 * b₃) * Polynomial.X ^ 3 +
      Polynomial.C (12 - k * b₀ + (1 + k) * b₁ + 3 * b₂) * Polynomial.X ^ 2 +
      Polynomial.C ((1 + k) * b₀ + 3 * b₁) * Polynomial.X).natDegree = 5 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hdeg2]; exact hlt1), hdeg2]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hdeg1]; exact hlt0), hdeg1]

/-- Leading coefficient of `P_p(S)`: `a₅ = μ * p ^ 3 * β ^ 2 / ((1 - p) * (γ + μ) ^ 3)`. -/
theorem mixedQuinticP_leadingCoeff {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    (mixedQuinticP β γ μ p).leadingCoeff =
      μ * p ^ 3 * β ^ 2 / ((1 - p) * (γ + μ) ^ 3) := by
  have hdeg : (mixedQuinticP β γ μ p).natDegree = 5 :=
    mixedQuinticP_natDegree hβ hγ hμ hp0 hp1
  rw [Polynomial.leadingCoeff, hdeg, mixedQuinticP_eq_monomials]
  have hγμ : γ + μ ≠ 0 := (add_pos hγ hμ).ne'
  have hq : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num
  field_simp [hβ.ne', hγμ, hq]

/-- The leading coefficient of `P_p(S)` is strictly positive for `β, γ, μ > 0` and `0 < p < 1`. -/
theorem mixedQuinticP_leadingCoeff_pos {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < (mixedQuinticP β γ μ p).leadingCoeff := by
  rw [mixedQuinticP_leadingCoeff hβ hγ hμ hp0 hp1]
  have hγμ : 0 < γ + μ := add_pos hγ hμ
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  positivity

/-- Value at `S = 0`: `P_p(0) = -9 * μ / ((1 - p) * β)`. -/
theorem mixedQuinticP_eval_zero (β γ μ p : ℝ) :
    (mixedQuinticP β γ μ p).eval 0 = -9 * μ / ((1 - p) * β) := by
  simp only [mixedQuinticP_eval, eqSusceptibleDenom_zero, eqActivePairs_def]
  ring

/-- `P_p(0) < 0` for `β > 0`, `μ > 0`, and `p < 1`. -/
theorem mixedQuinticP_eval_zero_neg {β γ μ p : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (hp1 : p < 1) :
    (mixedQuinticP β γ μ p).eval 0 < 0 := by
  rw [mixedQuinticP_eval_zero]
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hpos : 0 < 9 * μ / ((1 - p) * β) := by positivity
  have hneg : -9 * μ / ((1 - p) * β) = -(9 * μ / ((1 - p) * β)) := by ring
  linarith

/-- Value at `S = 1` in the first displayed form (line 264). -/
theorem mixedQuinticP_eval_one {β γ μ p : ℝ}
    (hβ : β ≠ 0) (hγμ : γ + μ ≠ 0) (hq : 1 - p ≠ 0) :
    (mixedQuinticP β γ μ p).eval 1 =
      8 + (16 * μ + 8 * p * β) / (γ + μ) +
        4 * (8 * μ + 4 * γ) / ((1 - p) * β) * (p * β / (γ + μ) - 1) := by
  simp only [mixedQuinticP_eval, eqSusceptibleDenom_one, eqActivePairs_one]
  field_simp [hβ, hγμ, hq]
  ring

/-- Value at `S = 1` in the factored form (line 291). -/
theorem mixedQuinticP_eval_one_eq_factored {β γ μ p : ℝ}
    (hβ : β ≠ 0) (hγμ : γ + μ ≠ 0) (hq : 1 - p ≠ 0) :
    (mixedQuinticP β γ μ p).eval 1 =
      8 / ((1 - p) * β * (γ + μ)) *
        (β * (3 * μ + γ + p * β) + p * β * (μ + γ - p * β) -
          (4 * μ + 2 * γ) * (γ + μ)) := by
  rw [mixedQuinticP_eval_one hβ hγμ hq]
  field_simp [hβ, hγμ, hq]
  ring

/-- Value at `S = 1` expressed as a quadratic in `β` (line 293). -/
theorem mixedQuinticP_eval_one_eq_quad {β γ μ p : ℝ}
    (hβ : β ≠ 0) (hγμ : γ + μ ≠ 0) (hq : 1 - p ≠ 0) :
    (mixedQuinticP β γ μ p).eval 1 =
      8 / ((1 - p) * β * (γ + μ)) *
        ((p - p ^ 2) * β ^ 2 + ((3 + p) * μ + (1 + p) * γ) * β -
          2 * (2 * μ + γ) * (γ + μ)) := by
  rw [mixedQuinticP_eval_one_eq_factored hβ hγμ hq]
  ring

/-- Every quintic `P_p(S)` with `β, γ, μ > 0` and `0 < p < 1` has at least one root `S > 0`. -/
theorem exists_pos_root_mixedQuinticP {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ S > 0, (mixedQuinticP β γ μ p).eval S = 0 := by
  have hnat : (mixedQuinticP β γ μ p).natDegree = 5 :=
    mixedQuinticP_natDegree hβ hγ hμ hp0 hp1
  have hne : mixedQuinticP β γ μ p ≠ 0 := by
    intro hzero
    rw [hzero, Polynomial.natDegree_zero] at hnat
    norm_num at hnat
  have hdeg : 0 < (mixedQuinticP β γ μ p).degree := by
    rw [Polynomial.degree_eq_natDegree hne, hnat]
    norm_num
  have hlead : 0 ≤ (mixedQuinticP β γ μ p).leadingCoeff :=
    (mixedQuinticP_leadingCoeff_pos hβ hγ hμ hp0 hp1).le
  have htend := (mixedQuinticP β γ μ p).tendsto_atTop_of_leadingCoeff_nonneg hdeg hlead
  obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_gt_atTop 0))
  set B := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hPB : 0 < (mixedQuinticP β γ μ p).eval B := hB₀ B (le_max_left _ _)
  have hP0 : (mixedQuinticP β γ μ p).eval 0 < 0 := mixedQuinticP_eval_zero_neg hβ hμ hp1
  have h0_mem : (0 : ℝ) ∈ Set.Icc ((mixedQuinticP β γ μ p).eval 0)
      ((mixedQuinticP β γ μ p).eval B) := ⟨hP0.le, hPB.le⟩
  have hcont : Continuous (fun S : ℝ ↦ (mixedQuinticP β γ μ p).eval S) := by
    simp only [mixedQuinticP_eval, eqSusceptibleDenom_def, eqActivePairs_def]
    fun_prop
  obtain ⟨S, ⟨hS0, _⟩, hPS⟩ := intermediate_value_Icc hB_pos.le hcont.continuousOn h0_mem
  have hSne0 : S ≠ 0 := by rintro rfl; linarith
  exact ⟨S, lt_of_le_of_ne hS0 hSne0.symm, hPS⟩

/-! ### Critical transmission rate `\tilde{\beta}_p` and endemic equilibrium -/

/-- Critical transmission rate `\tilde{\beta}_p` (`\eqref{E:tilde_beta_p}`) in the mixed
regime `0 < p < 1`. -/
noncomputable def mixedThreshold (γ μ p : ℝ) : ℝ :=
  1 / (2 * (p - p ^ 2)) *
    (√(((3 + p) * μ + (1 + p) * γ) ^ 2 +
        8 * (2 * μ + γ) * (γ + μ) * (p - p ^ 2)) -
      ((3 + p) * μ + (1 + p) * γ))

/-- Unfolding lemma for `mixedThreshold`. -/
theorem mixedThreshold_def (γ μ p : ℝ) :
    mixedThreshold γ μ p =
      1 / (2 * (p - p ^ 2)) *
        (√(((3 + p) * μ + (1 + p) * γ) ^ 2 +
            8 * (2 * μ + γ) * (γ + μ) * (p - p ^ 2)) -
          ((3 + p) * μ + (1 + p) * γ)) := by
  unfold mixedThreshold; rfl

/-- `\tilde{\beta}_p > 0` for `γ, μ > 0` and `0 < p < 1`. -/
theorem mixedThreshold_pos {γ μ p : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < mixedThreshold γ μ p := by
  have hA : 0 < p - p ^ 2 := by nlinarith
  have hB : 0 < (3 + p) * μ + (1 + p) * γ := by positivity
  have hC : 0 < 8 * (2 * μ + γ) * (γ + μ) * (p - p ^ 2) := by positivity
  have hlt : (3 + p) * μ + (1 + p) * γ <
      √(((3 + p) * μ + (1 + p) * γ) ^ 2 +
        8 * (2 * μ + γ) * (γ + μ) * (p - p ^ 2)) := by
    calc (3 + p) * μ + (1 + p) * γ
        = √(((3 + p) * μ + (1 + p) * γ) ^ 2) := (Real.sqrt_sq hB.le).symm
      _ < √(((3 + p) * μ + (1 + p) * γ) ^ 2 +
            8 * (2 * μ + γ) * (γ + μ) * (p - p ^ 2)) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  simp only [mixedThreshold_def]
  positivity

private lemma mixedThreshold_quad_eq_zero {γ μ p : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    (p - p ^ 2) * (mixedThreshold γ μ p) ^ 2 +
      ((3 + p) * μ + (1 + p) * γ) * (mixedThreshold γ μ p) -
      2 * (2 * μ + γ) * (γ + μ) = 0 := by
  have hA : 0 < p - p ^ 2 := by nlinarith
  have hD_nonneg : 0 ≤ ((3 + p) * μ + (1 + p) * γ) ^ 2 +
      8 * (2 * μ + γ) * (γ + μ) * (p - p ^ 2) := by positivity
  set r := √(((3 + p) * μ + (1 + p) * γ) ^ 2 +
    8 * (2 * μ + γ) * (γ + μ) * (p - p ^ 2))
  have hr2 : r ^ 2 = ((3 + p) * μ + (1 + p) * γ) ^ 2 +
      8 * (2 * μ + γ) * (γ + μ) * (p - p ^ 2) := Real.sq_sqrt hD_nonneg
  simp only [mixedThreshold_def]
  change (p - p ^ 2) * (1 / (2 * (p - p ^ 2)) * (r - ((3 + p) * μ + (1 + p) * γ))) ^ 2 +
    ((3 + p) * μ + (1 + p) * γ) *
      (1 / (2 * (p - p ^ 2)) * (r - ((3 + p) * μ + (1 + p) * γ))) -
    2 * (2 * μ + γ) * (γ + μ) = 0
  field_simp [hA.ne']
  linear_combination hr2

/-- Positivity of the threshold quadratic in `β` is equivalent to `mixedThreshold γ μ p < β`. -/
theorem mixedQuad_pos_iff {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < (p - p ^ 2) * β ^ 2 + ((3 + p) * μ + (1 + p) * γ) * β -
      2 * (2 * μ + γ) * (γ + μ) ↔ mixedThreshold γ μ p < β := by
  have hA : 0 < p - p ^ 2 := by nlinarith
  have hB : 0 < (3 + p) * μ + (1 + p) * γ := by positivity
  have hroot := mixedThreshold_quad_eq_zero hγ hμ hp0 hp1
  set β₀ := mixedThreshold γ μ p
  have hβ₀_pos : 0 < β₀ := mixedThreshold_pos hγ hμ hp0 hp1
  have hfac : (p - p ^ 2) * β ^ 2 + ((3 + p) * μ + (1 + p) * γ) * β -
      2 * (2 * μ + γ) * (γ + μ) =
      (β - β₀) * ((p - p ^ 2) * (β + β₀) + ((3 + p) * μ + (1 + p) * γ)) := by
    linear_combination hroot
  rw [hfac]
  have hpos : 0 < (p - p ^ 2) * (β + β₀) + ((3 + p) * μ + (1 + p) * γ) := by positivity
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have : (β - β₀) * ((p - p ^ 2) * (β + β₀) + ((3 + p) * μ + (1 + p) * γ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hpos.le
    linarith
  · intro hlt
    exact mul_pos (sub_pos.mpr hlt) hpos

/-- Negativity of the threshold quadratic in `β` is equivalent to `β < mixedThreshold γ μ p`. -/
theorem mixedQuad_neg_iff {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    (p - p ^ 2) * β ^ 2 + ((3 + p) * μ + (1 + p) * γ) * β -
      2 * (2 * μ + γ) * (γ + μ) < 0 ↔ β < mixedThreshold γ μ p := by
  have hA : 0 < p - p ^ 2 := by nlinarith
  have hB : 0 < (3 + p) * μ + (1 + p) * γ := by positivity
  have hroot := mixedThreshold_quad_eq_zero hγ hμ hp0 hp1
  set β₀ := mixedThreshold γ μ p
  have hβ₀_pos : 0 < β₀ := mixedThreshold_pos hγ hμ hp0 hp1
  have hfac : (p - p ^ 2) * β ^ 2 + ((3 + p) * μ + (1 + p) * γ) * β -
      2 * (2 * μ + γ) * (γ + μ) =
      (β - β₀) * ((p - p ^ 2) * (β + β₀) + ((3 + p) * μ + (1 + p) * γ)) := by
    linear_combination hroot
  rw [hfac]
  have hpos : 0 < (p - p ^ 2) * (β + β₀) + ((3 + p) * μ + (1 + p) * γ) := by positivity
  constructor
  · intro h
    by_contra hge
    push Not at hge
    have : 0 ≤ (β - β₀) * ((p - p ^ 2) * (β + β₀) + ((3 + p) * μ + (1 + p) * γ)) :=
      mul_nonneg (sub_nonneg.mpr hge) hpos.le
    linarith
  · intro hlt
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hpos

/-- Vanishing of the threshold quadratic in `β` is equivalent to `β = mixedThreshold γ μ p`. -/
theorem mixedQuad_eq_zero_iff {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    (p - p ^ 2) * β ^ 2 + ((3 + p) * μ + (1 + p) * γ) * β -
      2 * (2 * μ + γ) * (γ + μ) = 0 ↔ β = mixedThreshold γ μ p := by
  have hpos := mixedQuad_pos_iff hβ hγ hμ hp0 hp1
  have hneg := mixedQuad_neg_iff hβ hγ hμ hp0 hp1
  constructor
  · intro heq
    rcases lt_trichotomy β (mixedThreshold γ μ p) with hlt | rfl | hgt
    · have := hneg.mpr hlt; linarith
    · rfl
    · have := hpos.mpr hgt; linarith
  · rintro rfl
    exact mixedThreshold_quad_eq_zero hγ hμ hp0 hp1

/-- Strict lower bound `γ + μ < \tilde{\beta}_p` for `γ, μ > 0` and `0 < p < 1`. -/
theorem add_lt_mixedThreshold {γ μ p : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    γ + μ < mixedThreshold γ μ p := by
  have hγμ : 0 < γ + μ := add_pos hγ hμ
  rw [← mixedQuad_neg_iff hγμ hγ hμ hp0 hp1]
  have hid : (p - p ^ 2) * (γ + μ) ^ 2 + ((3 + p) * μ + (1 + p) * γ) * (γ + μ) -
      2 * (2 * μ + γ) * (γ + μ) = -(1 - p) ^ 2 * (γ + μ) ^ 2 := by ring
  rw [hid]
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  nlinarith [sq_pos_of_pos hq, sq_pos_of_pos hγμ]

/-- Strict upper bound `\tilde{\beta}_p < (γ + μ) / p` for `γ, μ > 0` and `0 < p < 1`. -/
theorem mixedThreshold_lt_div {γ μ p : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    mixedThreshold γ μ p < (γ + μ) / p := by
  have hγμ : 0 < γ + μ := add_pos hγ hμ
  have hdiv : 0 < (γ + μ) / p := div_pos hγμ hp0
  rw [← mixedQuad_pos_iff hdiv hγ hμ hp0 hp1]
  have hid : (p - p ^ 2) * ((γ + μ) / p) ^ 2 +
      ((3 + p) * μ + (1 + p) * γ) * ((γ + μ) / p) -
      2 * (2 * μ + γ) * (γ + μ) =
      2 * (1 - p) * (γ + 2 * μ) * (γ + μ) / p := by
    field_simp [hp0.ne']
    ring
  rw [hid]
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  positivity

/-- Boundary positivity equivalence `P_p(1) > 0 ↔ \tilde{\beta}_p < β`. -/
theorem mixedQuinticP_eval_one_pos_iff {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < (mixedQuinticP β γ μ p).eval 1 ↔ mixedThreshold γ μ p < β := by
  have hγμ : 0 < γ + μ := add_pos hγ hμ
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  rw [mixedQuinticP_eval_one_eq_quad hβ.ne' hγμ.ne' hq.ne']
  have hpref : 0 < 8 / ((1 - p) * β * (γ + μ)) := by positivity
  rw [mul_pos_iff_of_pos_left hpref]
  exact mixedQuad_pos_iff hβ hγ hμ hp0 hp1

/-- At any root `S ∈ (0, 1)` of `G_p(S) = 0`, we have `(p * β / (γ + μ)) * S < 1` and hence
`Y(S) > 0`. -/
theorem eqActivePairs_pos_of_eqFactorG_eq_zero {β γ μ p S : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1)
    (hS : S ∈ Set.Ioo 0 1) (hG : eqFactorG β γ μ p S = 0) :
    p * β / (γ + μ) * S < 1 ∧ 0 < eqActivePairs β γ μ p S := by
  rcases hS with ⟨hS0, hS1⟩
  have hγμ : 0 < γ + μ := add_pos hγ hμ
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hQ : 0 < eqSusceptibleDenom β γ μ p S :=
    eqSusceptibleDenom_pos hβ hγ hμ hp0.le ⟨hS0.le, hS1.le⟩
  have hX : 0 < eqSusceptiblePairs β γ μ p S := by
    simp only [eqSusceptiblePairs_def]
    positivity
  have hlt1 : p * β / (γ + μ) * S < 1 := by
    by_contra hge
    push Not at hge
    have hY_nonpos : eqActivePairs β γ μ p S ≤ 0 := by
      simp only [eqActivePairs_def]
      have h1 : 0 < 4 * μ / ((1 - p) * β) := by positivity
      have h2 : 1 - p * β / (γ + μ) * S ≤ 0 := sub_nonpos.mpr hge
      have h3 : 0 < 1 - S := sub_pos.mpr hS1
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1.le h2) h3.le
    have h2XY : 0 < 2 * eqSusceptiblePairs β γ μ p S - eqActivePairs β γ μ p S := by linarith
    have ht1 : 0 < 4 * μ / (γ + μ) := by positivity
    have ht2 : 0 ≤ -(1 + (8 * μ + 4 * γ) / ((1 - p) * β)) *
        (1 - p * β / (γ + μ) * S) := by
      have ha : 0 < 1 + (8 * μ + 4 * γ) / ((1 - p) * β) := by positivity
      have hb : 1 - p * β / (γ + μ) * S ≤ 0 := sub_nonpos.mpr hge
      nlinarith
    have ht3 : 0 < (1 / 4 * (p * β / (γ + μ)) + 3 / (4 * S)) *
        (2 * eqSusceptiblePairs β γ μ p S - eqActivePairs β γ μ p S) := by positivity
    simp only [eqFactorG_def] at hG
    linarith
  refine ⟨hlt1, ?_⟩
  simp only [eqActivePairs_def]
  have h1 : 0 < 4 * μ / ((1 - p) * β) := by positivity
  have h2 : 0 < 1 - p * β / (γ + μ) * S := sub_pos.mpr hlt1
  have h3 : 0 < 1 - S := sub_pos.mpr hS1
  positivity

/-- Existence of an interior endemic equilibrium `(S*, I*, X*, Y*)` with `S* ∈ (0, 1)` and
strictly positive compartments whenever `β > \tilde{\beta}_p`. -/
theorem exists_mixedEndemicEq {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1)
    (hcrit : mixedThreshold γ μ p < β) :
    ∃ S ∈ Set.Ioo (0 : ℝ) 1,
      (mixedQuinticP β γ μ p).eval S = 0 ∧
      pairModelRHS β γ μ p
        ![S, eqInfected γ μ S, eqSusceptiblePairs β γ μ p S, eqActivePairs β γ μ p S] = 0 ∧
      0 < eqInfected γ μ S ∧
      0 < eqSusceptiblePairs β γ μ p S ∧
      0 < eqActivePairs β γ μ p S := by
  have hP0 : (mixedQuinticP β γ μ p).eval 0 < 0 := mixedQuinticP_eval_zero_neg hβ hμ hp1
  have hP1 : 0 < (mixedQuinticP β γ μ p).eval 1 :=
    (mixedQuinticP_eval_one_pos_iff hβ hγ hμ hp0 hp1).mpr hcrit
  have h0_mem : (0 : ℝ) ∈ Set.Icc ((mixedQuinticP β γ μ p).eval 0)
      ((mixedQuinticP β γ μ p).eval 1) := ⟨hP0.le, hP1.le⟩
  have hcont : Continuous (fun S : ℝ ↦ (mixedQuinticP β γ μ p).eval S) := by
    simp only [mixedQuinticP_eval, eqSusceptibleDenom_def, eqActivePairs_def]
    fun_prop
  obtain ⟨S, ⟨hS0, hS1⟩, hPS⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn h0_mem
  dsimp only at hPS
  have hSne0 : S ≠ 0 := by rintro rfl; linarith
  have hSne1 : S ≠ 1 := by rintro rfl; linarith
  have hS_mem : S ∈ Set.Ioo 0 1 := ⟨lt_of_le_of_ne hS0 hSne0.symm, lt_of_le_of_ne hS1 hSne1⟩
  have hγμ : 0 < γ + μ := add_pos hγ hμ
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hQ : 0 < eqSusceptibleDenom β γ μ p S :=
    eqSusceptibleDenom_pos hβ hγ hμ hp0.le ⟨hS0, hS1⟩
  have hG : eqFactorG β γ μ p S = 0 := by
    have hmul := mixedQuinticP_eval_eq_mul_eqFactorG hβ.ne' hγμ.ne' hq.ne' hSne0 hQ.ne'
    rw [hPS] at hmul
    exact (mul_eq_zero.mp hmul.symm).resolve_left (mul_ne_zero hSne0 hQ.ne')
  have hF : eqResidualF β γ μ p S = 0 := by
    rw [eqResidualF_eq_mul_eqFactorG hβ.ne' hγμ.ne' hq.ne' hSne0, hG, mul_zero]
  have hrhs : pairModelRHS β γ μ p
      ![S, eqInfected γ μ S, eqSusceptiblePairs β γ μ p S, eqActivePairs β γ μ p S] = 0 :=
    (pairModelRHS_eq_zero_iff hβ.ne' hμ.ne' hγμ.ne' hq.ne' hSne0 hQ.ne').mpr
      ⟨rfl, rfl, rfl, hF⟩
  have hI : 0 < eqInfected γ μ S := by
    simp only [eqInfected_def]
    have : 0 < 1 - S := sub_pos.mpr hS_mem.2
    positivity
  have hX : 0 < eqSusceptiblePairs β γ μ p S := by
    simp only [eqSusceptiblePairs_def]
    have := hS_mem.1
    positivity
  have hY : 0 < eqActivePairs β γ μ p S :=
    (eqActivePairs_pos_of_eqFactorG_eq_zero hβ hγ hμ hp0 hp1 hS_mem hG).2
  exact ⟨S, hS_mem, hPS, hrhs, hI, hX, hY⟩

/-- For `0 < β ≤ \tilde{\beta}_p`, the quintic equilibrium polynomial satisfies
`P_p(S) < 0` on the entire open interval `S ∈ (0, 1)`. -/
theorem mixedQuinticP_neg_on_Ioo_of_le {β γ μ p S : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1)
    (hle : β ≤ mixedThreshold γ μ p) (hS : S ∈ Set.Ioo (0 : ℝ) 1) :
    (mixedQuinticP β γ μ p).eval S < 0 := by
  rcases hS with ⟨hS0, hS1⟩
  have hγμ : 0 < γ + μ := add_pos hγ hμ
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have h1S : 0 < 1 - S := sub_pos.mpr hS1
  have hQ : 0 < eqSusceptibleDenom β γ μ p S :=
    eqSusceptibleDenom_pos hβ hγ hμ hp0.le ⟨hS0.le, hS1.le⟩
  have hβ_lt : β < (γ + μ) / p := lt_of_le_of_lt hle (mixedThreshold_lt_div hγ hμ hp0 hp1)
  set k := p * β / (γ + μ)
  have hk_pos : 0 < k := by dsimp [k]; positivity
  have hk_lt1 : k < 1 := by
    dsimp [k]
    rw [div_lt_one hγμ]
    have hmul := (lt_div_iff₀' hp0).mp hβ_lt
    linarith
  have hP1_le : (mixedQuinticP β γ μ p).eval 1 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hgt := (mixedQuinticP_eval_one_pos_iff hβ hγ hμ hp0 hp1).mp hpos
    linarith
  have hG1_le : eqFactorG β γ μ p 1 ≤ 0 := by
    have hmul := mixedQuinticP_eval_eq_mul_eqFactorG hβ.ne' hγμ.ne' hq.ne' one_ne_zero
      (by simp only [eqSusceptibleDenom_one]; norm_num)
    simp only [one_mul, eqSusceptibleDenom_one] at hmul
    linarith
  have hG_diff : eqFactorG β γ μ p S - eqFactorG β γ μ p 1 =
      -(1 + (8 * μ + 4 * γ) / ((1 - p) * β)) * k * (1 - S) -
      (1 / 4 * k + 3 / (4 * S)) * eqActivePairs β γ μ p S -
      (1 - S) * ((k ^ 2 + 7 * k) * S + 3 * k + 9) / eqSusceptibleDenom β γ μ p S := by
    simp only [eqFactorG_def, eqSusceptiblePairs_def, eqSusceptibleDenom_one, eqActivePairs_one]
    have hQ_ne : eqSusceptibleDenom β γ μ p S ≠ 0 := hQ.ne'
    have hQ_eq : eqSusceptibleDenom β γ μ p S = S + 3 + k * S * (1 - S) := by
      simp only [eqSusceptibleDenom_def, k]
    change 4 * μ / (γ + μ) - (1 + (8 * μ + 4 * γ) / ((1 - p) * β)) * (1 - k * S) +
        (1 / 4 * k + 3 / (4 * S)) *
          (2 * (8 * S ^ 2 / eqSusceptibleDenom β γ μ p S) - eqActivePairs β γ μ p S) -
        (4 * μ / (γ + μ) - (1 + (8 * μ + 4 * γ) / ((1 - p) * β)) * (1 - k * 1) +
          (1 / 4 * k + 3 / (4 * 1)) * (2 * (8 * 1 ^ 2 / 4) - 0)) = _
    field_simp [hS0.ne', hQ_ne]
    rw [hQ_eq]
    ring
  have ht1 : 0 < (1 + (8 * μ + 4 * γ) / ((1 - p) * β)) * k * (1 - S) := by positivity
  have hY_pos : 0 < eqActivePairs β γ μ p S := by
    simp only [eqActivePairs_def]
    have h1kS : 0 < 1 - p * β / (γ + μ) * S := by
      change 0 < 1 - k * S
      nlinarith
    positivity
  have ht2 : 0 < (1 / 4 * k + 3 / (4 * S)) * eqActivePairs β γ μ p S := by positivity
  have ht3 : 0 < (1 - S) * ((k ^ 2 + 7 * k) * S + 3 * k + 9) /
      eqSusceptibleDenom β γ μ p S := by positivity
  have hG_neg : eqFactorG β γ μ p S < 0 := by linarith
  rw [mixedQuinticP_eval_eq_mul_eqFactorG hβ.ne' hγμ.ne' hq.ne' hS0.ne' hQ.ne']
  exact mul_neg_of_pos_of_neg (mul_pos hS0 hQ) hG_neg

/-- Subcritical uniqueness of the disease-free equilibrium in the mixed model (`0 < p < 1`):
for `0 < β ≤ \tilde{\beta}_p`, the only equilibrium `(S, I, X, Y)` with `S ∈ (0, 1]` is the
disease-free equilibrium `(1, 0, 2, 0)`. -/
theorem pairModelRHS_mixed_eq_zero_of_le {β γ μ p S I X Y : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1)
    (hle : β ≤ mixedThreshold γ μ p) (hS : S ∈ Set.Ioc (0 : ℝ) 1)
    (heq : pairModelRHS β γ μ p ![S, I, X, Y] = 0) :
    ![S, I, X, Y] = ![1, 0, 2, 0] := by
  rcases hS with ⟨hS0, hS1⟩
  have hγμ : 0 < γ + μ := add_pos hγ hμ
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hQ : 0 < eqSusceptibleDenom β γ μ p S :=
    eqSusceptibleDenom_pos hβ hγ hμ hp0.le ⟨hS0.le, hS1⟩
  obtain ⟨hI, hY, hX, hF⟩ :=
    (pairModelRHS_eq_zero_iff hβ.ne' hμ.ne' hγμ.ne' hq.ne' hS0.ne' hQ.ne').mp heq
  rw [eqResidualF_eq_mul_eqFactorG hβ.ne' hγμ.ne' hq.ne' hS0.ne'] at hF
  have hS_eq : S = 1 := by
    by_contra hne
    have hS_lt : S < 1 := lt_of_le_of_ne hS1 hne
    have h1S : 1 - S ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hG : eqFactorG β γ μ p S = 0 :=
      (mul_eq_zero.mp hF).resolve_left (mul_ne_zero hμ.ne' h1S)
    have hP0 : (mixedQuinticP β γ μ p).eval S = 0 := by
      rw [mixedQuinticP_eval_eq_mul_eqFactorG hβ.ne' hγμ.ne' hq.ne' hS0.ne' hQ.ne', hG, mul_zero]
    have hP_neg : (mixedQuinticP β γ μ p).eval S < 0 :=
      mixedQuinticP_neg_on_Ioo_of_le hβ hγ hμ hp0 hp1 hle ⟨hS0, hS_lt⟩
    linarith
  subst hS_eq
  simp only [eqInfected_one, eqActivePairs_one, eqSusceptiblePairs_one] at hI hY hX
  rw [hI, hY, hX]

/-- Rationalized form of `\tilde{\beta}_p` removing the `p = 0` and `p = 1` removable
singularities. -/
theorem mixedThreshold_eq_div {γ μ p : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    mixedThreshold γ μ p =
      4 * (2 * μ + γ) * (γ + μ) /
        (√(((3 + p) * μ + (1 + p) * γ) ^ 2 +
            8 * (2 * μ + γ) * (γ + μ) * (p - p ^ 2)) +
          ((3 + p) * μ + (1 + p) * γ)) := by
  have hA : 0 < p - p ^ 2 := by nlinarith
  set B := (3 + p) * μ + (1 + p) * γ
  set D := B ^ 2 + 8 * (2 * μ + γ) * (γ + μ) * (p - p ^ 2)
  have hD_nonneg : 0 ≤ D := by dsimp [D, B]; positivity
  set r := √D
  have hr2 : r ^ 2 = D := Real.sq_sqrt hD_nonneg
  have hden : r + B ≠ 0 := by
    have : 0 < B := by dsimp [B]; positivity
    have : 0 ≤ r := Real.sqrt_nonneg _
    linarith
  simp only [mixedThreshold_def]
  change 1 / (2 * (p - p ^ 2)) * (r - B) = 4 * (2 * μ + γ) * (γ + μ) / (r + B)
  rw [one_div_mul_eq_div, div_eq_div_iff (mul_ne_zero two_ne_zero hA.ne') hden]
  have hdiff : (r - B) * (r + B) = 8 * (2 * μ + γ) * (γ + μ) * (p - p ^ 2) := by
    calc (r - B) * (r + B) = r ^ 2 - B ^ 2 := by ring
      _ = D - B ^ 2 := by rw [hr2]
      _ = 8 * (2 * μ + γ) * (γ + μ) * (p - p ^ 2) := by dsimp [D]; ring
  linear_combination hdiff

private noncomputable def mixedThresholdDenom (γ μ p : ℝ) : ℝ :=
  √(((3 + p) * μ + (1 + p) * γ) ^ 2 +
      8 * (2 * μ + γ) * (γ + μ) * (p - p ^ 2)) +
    ((3 + p) * μ + (1 + p) * γ)

private lemma continuous_mixedThresholdDenom (γ μ : ℝ) :
    Continuous (mixedThresholdDenom γ μ) := by
  unfold mixedThresholdDenom
  fun_prop

/-- Right-hand limit `lim_{p → 0⁺} \tilde{\beta}_p = 2 (γ + 2 μ)(γ + μ) / (γ + 3 μ)`. -/
theorem tendsto_mixedThreshold_zero {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) :
    Filter.Tendsto (fun p ↦ mixedThreshold γ μ p) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * (γ + 2 * μ) * (γ + μ) / (γ + 3 * μ))) := by
  have hden0 : mixedThresholdDenom γ μ 0 = 2 * (γ + 3 * μ) := by
    simp only [mixedThresholdDenom]
    have hsq : ((3 + (0 : ℝ)) * μ + (1 + (0 : ℝ)) * γ) ^ 2 +
        8 * (2 * μ + γ) * (γ + μ) * ((0 : ℝ) - (0 : ℝ) ^ 2) = (γ + 3 * μ) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
    ring
  have hden0_ne : mixedThresholdDenom γ μ 0 ≠ 0 := by rw [hden0]; positivity
  have hcont : Filter.Tendsto (fun p ↦ 4 * (2 * μ + γ) * (γ + μ) / mixedThresholdDenom γ μ p)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (4 * (2 * μ + γ) * (γ + μ) / mixedThresholdDenom γ μ 0)) :=
    (tendsto_const_nhds.div
      ((continuous_mixedThresholdDenom γ μ).tendsto 0) hden0_ne).mono_left nhdsWithin_le_nhds
  have hval : 4 * (2 * μ + γ) * (γ + μ) / mixedThresholdDenom γ μ 0 =
      2 * (γ + 2 * μ) * (γ + μ) / (γ + 3 * μ) := by
    rw [hden0]
    have : γ + 3 * μ ≠ 0 := by positivity
    field_simp [this]
    ring
  rw [hval] at hcont
  refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
  exact (mixedThreshold_eq_div hγ hμ hp.1 hp.2).symm

/-- Left-hand limit `lim_{p → 1⁻} \tilde{\beta}_p = γ + μ`. -/
theorem tendsto_mixedThreshold_one {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) :
    Filter.Tendsto (fun p ↦ mixedThreshold γ μ p) (nhdsWithin 1 (Set.Iio 1))
      (nhds (γ + μ)) := by
  have hden1 : mixedThresholdDenom γ μ 1 = 4 * (2 * μ + γ) := by
    simp only [mixedThresholdDenom]
    have hsq : ((3 + (1 : ℝ)) * μ + (1 + (1 : ℝ)) * γ) ^ 2 +
        8 * (2 * μ + γ) * (γ + μ) * ((1 : ℝ) - (1 : ℝ) ^ 2) =
        (2 * (2 * μ + γ)) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
    ring
  have hden1_ne : mixedThresholdDenom γ μ 1 ≠ 0 := by rw [hden1]; positivity
  have hcont : Filter.Tendsto (fun p ↦ 4 * (2 * μ + γ) * (γ + μ) / mixedThresholdDenom γ μ p)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (4 * (2 * μ + γ) * (γ + μ) / mixedThresholdDenom γ μ 1)) :=
    (tendsto_const_nhds.div
      ((continuous_mixedThresholdDenom γ μ).tendsto 1) hden1_ne).mono_left nhdsWithin_le_nhds
  have hval : 4 * (2 * μ + γ) * (γ + μ) / mixedThresholdDenom γ μ 1 = γ + μ := by
    rw [hden1]
    have : 2 * μ + γ ≠ 0 := by positivity
    field_simp [this]
  rw [hval] at hcont
  refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
  exact (mixedThreshold_eq_div hγ hμ hp.1 hp.2).symm

/-- Section 5 numerical check: for `γ = 1`, `μ = 3 / 4`, and `p = 2 / 5` (`\tilde{\beta}_{0.4} ≈
1.978`), `7 / 4 < \tilde{\beta}_{2/5} < 2`. -/
theorem mixedThreshold_benchmark :
    7 / 4 < mixedThreshold 1 (3 / 4) (2 / 5) ∧ mixedThreshold 1 (3 / 4) (2 / 5) < 2 := by
  have hhi : mixedThreshold 1 (3 / 4) (2 / 5) < 2 :=
    (mixedQuad_pos_iff (by norm_num) zero_lt_one (by norm_num) (by norm_num) (by norm_num)).mp
      (by norm_num)
  have hlo : 7 / 4 < mixedThreshold 1 (3 / 4) (2 / 5) :=
    (mixedQuad_neg_iff (by norm_num) zero_lt_one (by norm_num) (by norm_num) (by norm_num)).mp
      (by norm_num)
  exact ⟨hlo, hhi⟩

/-! ### Disease-free Jacobian `J_p⁰` eigenvalues and linear instability -/

/-- Disease-free Jacobian `J_p⁰ = J_p(1, 0, 2, 0)` in the mixed model. -/
noncomputable def mixedDiseaseFreeJacobian (β γ μ p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  jacobianMatrix β γ μ p ![1, 0, 2, 0]

/-- Explicit matrix entries of `mixedDiseaseFreeJacobian` (lines 316–319). -/
theorem mixedDiseaseFreeJacobian_def (β γ μ p : ℝ) :
    mixedDiseaseFreeJacobian β γ μ p =
      ![![-μ, -p * β, 0, -(1 - p) * β / 4],
        ![0, p * β - (γ + μ), 0, (1 - p) * β / 4],
        ![4 * μ, -4 * p * β, -2 * μ, -3 * (1 - p) * β / 4],
        ![0, 4 * μ + 4 * p * β, 0, -(γ + 2 * μ) + (1 - p) * β / 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixedDiseaseFreeJacobian, jacobianMatrix_0_0, jacobianMatrix_0_1,
      jacobianMatrix_0_2, jacobianMatrix_0_3, jacobianMatrix_1_0, jacobianMatrix_1_1,
      jacobianMatrix_1_2, jacobianMatrix_1_3, jacobianMatrix_2_0, jacobianMatrix_2_1,
      jacobianMatrix_2_2, jacobianMatrix_2_3, jacobianMatrix_3_0, jacobianMatrix_3_1,
      jacobianMatrix_3_2, jacobianMatrix_3_3] <;>
    ring

/-- Third eigenvalue `λ₃` of `J_p⁰` (line 323). -/
noncomputable def mixedDFEEigenvalue3 (β γ μ p : ℝ) : ℝ :=
  1 / 4 * ((1 + p) * β - 4 * γ - 6 * μ +
    √(((1 + p) * β + 2 * μ) ^ 2 + 8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β))

/-- Unfolding lemma for `mixedDFEEigenvalue3`. -/
theorem mixedDFEEigenvalue3_def (β γ μ p : ℝ) :
    mixedDFEEigenvalue3 β γ μ p =
      1 / 4 * ((1 + p) * β - 4 * γ - 6 * μ +
        √(((1 + p) * β + 2 * μ) ^ 2 + 8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β)) := by
  unfold mixedDFEEigenvalue3; rfl

/-- Fourth eigenvalue `λ₄` of `J_p⁰` (line 323). -/
noncomputable def mixedDFEEigenvalue4 (β γ μ p : ℝ) : ℝ :=
  1 / 4 * ((1 + p) * β - 4 * γ - 6 * μ -
    √(((1 + p) * β + 2 * μ) ^ 2 + 8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β))

/-- Unfolding lemma for `mixedDFEEigenvalue4`. -/
theorem mixedDFEEigenvalue4_def (β γ μ p : ℝ) :
    mixedDFEEigenvalue4 β γ μ p =
      1 / 4 * ((1 + p) * β - 4 * γ - 6 * μ -
        √(((1 + p) * β + 2 * μ) ^ 2 + 8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β)) := by
  unfold mixedDFEEigenvalue4; rfl

/-- Exact complex spectrum `{-μ, -2 μ, λ₃, λ₄}` of `mixedDiseaseFreeJacobian`. -/
theorem spectrum_mixedDiseaseFreeJacobian {β γ μ p : ℝ}
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    spectrum ℂ ((mixedDiseaseFreeJacobian β γ μ p).map Complex.ofReal) =
      {((-μ : ℝ) : ℂ), ((-2 * μ : ℝ) : ℂ),
        (mixedDFEEigenvalue3 β γ μ p : ℂ), (mixedDFEEigenvalue4 β γ μ p : ℂ)} := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hD : 0 ≤ ((1 + p) * β + 2 * μ) ^ 2 +
      8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β := by positivity
  set r := √(((1 + p) * β + 2 * μ) ^ 2 + 8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β)
  have hr2 : r ^ 2 = ((1 + p) * β + 2 * μ) ^ 2 +
      8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β := Real.sq_sqrt hD
  ext w
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  set M : Matrix (Fin 4) (Fin 4) ℂ :=
    algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) w -
      (mixedDiseaseFreeJacobian β γ μ p).map Complex.ofReal
  have hdet : M.det =
      (w - ((-μ : ℝ) : ℂ)) * (w - ((-2 * μ : ℝ) : ℂ)) *
        ((w - (mixedDFEEigenvalue3 β γ μ p : ℂ)) *
          (w - (mixedDFEEigenvalue4 β γ μ p : ℂ))) := by
    have hM (i j : Fin 4) :
        M i j = (if i = j then w else 0) - ((mixedDiseaseFreeJacobian β γ μ p i j : ℝ) : ℂ) := by
      simp [M, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
    have h00 : M 0 0 = w + (μ : ℂ) := by rw [hM, mixedDiseaseFreeJacobian_def]; norm_num
    have h01 : M 0 1 = (p : ℂ) * (β : ℂ) := by rw [hM, mixedDiseaseFreeJacobian_def]; norm_num
    have h02 : M 0 2 = 0 := by rw [hM, mixedDiseaseFreeJacobian_def]; norm_num
    have h03 : M 0 3 = (1 - (p : ℂ)) * (β : ℂ) / 4 := by
      rw [hM, mixedDiseaseFreeJacobian_def]; norm_num; ring
    have h10 : M 1 0 = 0 := by rw [hM, mixedDiseaseFreeJacobian_def]; norm_num
    have h11 : M 1 1 = w - (p : ℂ) * (β : ℂ) + (γ : ℂ) + (μ : ℂ) := by
      rw [hM, mixedDiseaseFreeJacobian_def]; norm_num; ring
    have h12 : M 1 2 = 0 := by rw [hM, mixedDiseaseFreeJacobian_def]; norm_num
    have h13 : M 1 3 = -(1 - (p : ℂ)) * (β : ℂ) / 4 := by
      rw [hM, mixedDiseaseFreeJacobian_def]; norm_num; ring
    have h20 : M 2 0 = -4 * (μ : ℂ) := by rw [hM, mixedDiseaseFreeJacobian_def]; norm_num
    have h21 : M 2 1 = 4 * (p : ℂ) * (β : ℂ) := by rw [hM, mixedDiseaseFreeJacobian_def]; norm_num
    have h22 : M 2 2 = w + 2 * (μ : ℂ) := by rw [hM, mixedDiseaseFreeJacobian_def]; norm_num
    have h23 : M 2 3 = 3 * (1 - (p : ℂ)) * (β : ℂ) / 4 := by
      rw [hM, mixedDiseaseFreeJacobian_def]; norm_num; ring
    have h30 : M 3 0 = 0 := by rw [hM, mixedDiseaseFreeJacobian_def]; norm_num
    have h31 : M 3 1 = -4 * (μ : ℂ) - 4 * (p : ℂ) * (β : ℂ) := by
      rw [hM, mixedDiseaseFreeJacobian_def]; norm_num; ring
    have h32 : M 3 2 = 0 := by rw [hM, mixedDiseaseFreeJacobian_def]; norm_num
    have h33 : M 3 3 = w + (γ : ℂ) + 2 * (μ : ℂ) - (1 - (p : ℂ)) * (β : ℂ) / 2 := by
      rw [hM, mixedDiseaseFreeJacobian_def]; norm_num; ring
    have hquad : (w - (mixedDFEEigenvalue3 β γ μ p : ℂ)) *
        (w - (mixedDFEEigenvalue4 β γ μ p : ℂ)) =
        (w - (p : ℂ) * (β : ℂ) + (γ : ℂ) + (μ : ℂ)) *
          (w + (γ : ℂ) + 2 * (μ : ℂ) - (1 - (p : ℂ)) * (β : ℂ) / 2) -
        ((1 - (p : ℂ)) * (β : ℂ) / 4) * (4 * (μ : ℂ) + 4 * (p : ℂ) * (β : ℂ)) := by
      simp only [mixedDFEEigenvalue3_def, mixedDFEEigenvalue4_def]
      change (w - ((1 / 4 * ((1 + p) * β - 4 * γ - 6 * μ + r) : ℝ) : ℂ)) *
        (w - ((1 / 4 * ((1 + p) * β - 4 * γ - 6 * μ - r) : ℝ) : ℂ)) = _
      have hr2C : (r : ℂ) ^ 2 = ((1 + (p : ℂ)) * (β : ℂ) + 2 * (μ : ℂ)) ^ 2 +
          8 * (p : ℂ) * (1 - (p : ℂ)) * (β : ℂ) ^ 2 +
          8 * (1 - (p : ℂ)) * (μ : ℂ) * (β : ℂ) := by
        exact_mod_cast hr2
      push_cast
      linear_combination -(1 / 16 : ℂ) * hr2C
    rw [Matrix.det_fin_four, h00, h01, h02, h03, h10, h11, h12, h13,
      h20, h21, h22, h23, h30, h31, h32, h33, hquad]
    push_cast
    ring
  rw [hdet]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mul_eq_zero, sub_eq_zero]
  tauto

private lemma mixedQuad_pos_of_le {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1)
    (hsign : 4 * γ + 6 * μ - (1 + p) * β ≤ 0) :
    0 < (p - p ^ 2) * β ^ 2 + ((3 + p) * μ + (1 + p) * γ) * β -
      2 * (2 * μ + γ) * (γ + μ) := by
  have h1 : 0 ≤ (1 + p) * β - (4 * γ + 6 * μ) := by linarith
  have h2 : 0 < (3 + p) * μ + (1 + p) * γ := by positivity
  have h3 : 0 ≤ (1 + p) * (p - p ^ 2) * β ^ 2 := by
    have : 0 < p - p ^ 2 := by nlinarith
    positivity
  have h4 : 0 < (14 + 2 * p) * μ ^ 2 + (12 + 4 * p) * γ * μ + (2 + 2 * p) * γ ^ 2 := by
    positivity
  have hid : (1 + p) * ((p - p ^ 2) * β ^ 2 + ((3 + p) * μ + (1 + p) * γ) * β -
      2 * (2 * μ + γ) * (γ + μ)) =
      (1 + p) * (p - p ^ 2) * β ^ 2 +
        ((3 + p) * μ + (1 + p) * γ) * ((1 + p) * β - (4 * γ + 6 * μ)) +
        ((14 + 2 * p) * μ ^ 2 + (12 + 4 * p) * γ * μ + (2 + 2 * p) * γ ^ 2) := by ring
  have hprod : 0 < (1 + p) * ((p - p ^ 2) * β ^ 2 + ((3 + p) * μ + (1 + p) * γ) * β -
      2 * (2 * μ + γ) * (γ + μ)) := by
    rw [hid]
    nlinarith
  exact pos_of_mul_pos_right hprod (by positivity)

/-- The dominant eigenvalue `λ₃` is strictly positive iff `β > \tilde{\beta}_p`. -/
theorem mixedDFEEigenvalue3_pos_iff {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < mixedDFEEigenvalue3 β γ μ p ↔ mixedThreshold γ μ p < β := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hD_pos : 0 < ((1 + p) * β + 2 * μ) ^ 2 +
      8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β := by positivity
  set r := √(((1 + p) * β + 2 * μ) ^ 2 + 8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β)
  have hr2 : r ^ 2 = ((1 + p) * β + 2 * μ) ^ 2 +
      8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β := Real.sq_sqrt hD_pos.le
  rw [← mixedQuad_pos_iff hβ hγ hμ hp0 hp1]
  simp only [mixedDFEEigenvalue3_def]
  change 0 < 1 / 4 * ((1 + p) * β - 4 * γ - 6 * μ + r) ↔ _
  constructor
  · intro h
    by_cases hsign : 4 * γ + 6 * μ - (1 + p) * β ≤ 0
    · exact mixedQuad_pos_of_le hβ hγ hμ hp0 hp1 hsign
    · push Not at hsign
      have hlt : 4 * γ + 6 * μ - (1 + p) * β < r := by linarith
      have hsq : (4 * γ + 6 * μ - (1 + p) * β) ^ 2 < r ^ 2 := sq_lt_sq' (by linarith) hlt
      rw [hr2] at hsq
      nlinarith
  · intro h
    by_cases hsign : 4 * γ + 6 * μ - (1 + p) * β ≤ 0
    · have hr_pos : 0 < r := Real.sqrt_pos.mpr hD_pos
      linarith
    · push Not at hsign
      have hsq : (4 * γ + 6 * μ - (1 + p) * β) ^ 2 <
          ((1 + p) * β + 2 * μ) ^ 2 + 8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β := by
        nlinarith
      have hlt : 4 * γ + 6 * μ - (1 + p) * β < r := by
        rw [← Real.sqrt_sq hsign.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      linarith

/-- The fourth eigenvalue `λ₄` is strictly negative for `β, γ, μ > 0` and `0 < p < 1`. -/
theorem mixedDFEEigenvalue4_neg {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    mixedDFEEigenvalue4 β γ μ p < 0 := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hpos : 0 < (1 + p) * β + 2 * μ := by positivity
  have hle : (1 + p) * β + 2 * μ ≤
      √(((1 + p) * β + 2 * μ) ^ 2 + 8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β) := by
    have hrem : 0 ≤ 8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β := by positivity
    calc (1 + p) * β + 2 * μ
        = √(((1 + p) * β + 2 * μ) ^ 2) := (Real.sqrt_sq hpos.le).symm
      _ ≤ √(((1 + p) * β + 2 * μ) ^ 2 +
            8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β) :=
          Real.sqrt_le_sqrt (by linarith)
  simp only [mixedDFEEigenvalue4_def]
  linarith

/-- For `β, γ, μ > 0` and `0 < p < 1`, the disease-free equilibrium `(1, 0, 2, 0)` of the
mixed model is linearly asymptotically stable if and only if `β < \tilde{\beta}_p`. -/
theorem mixedDiseaseFree_linearlyStable_iff {β γ μ p : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hμ : 0 < μ) (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ w ∈ spectrum ℂ ((mixedDiseaseFreeJacobian β γ μ p).map Complex.ofReal), w.re < 0) ↔
      β < mixedThreshold γ μ p := by
  rw [spectrum_mixedDiseaseFreeJacobian hβ.le hμ.le hp0.le hp1.le]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Complex.ofReal_re]
  have h1 : -μ < 0 := by linarith
  have h2 : -2 * μ < 0 := by linarith
  have h4 : mixedDFEEigenvalue4 β γ μ p < 0 := mixedDFEEigenvalue4_neg hβ hγ hμ hp0 hp1
  simp only [h1, h2, h4, true_and, and_true]
  constructor
  · intro h3
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hgt | rfl
    · exact absurd h3 (not_lt.mpr ((mixedDFEEigenvalue3_pos_iff hβ hγ hμ hp0 hp1).mpr hgt).le)
    · have hroot := mixedThreshold_quad_eq_zero hγ hμ hp0 hp1
      have hq : 0 < 1 - p := sub_pos.mpr hp1
      have hsign : 0 ≤ 4 * γ + 6 * μ - (1 + p) * mixedThreshold γ μ p := by
        by_contra hneg
        push Not at hneg
        have hpos := mixedQuad_pos_of_le hβ hγ hμ hp0 hp1 hneg.le
        linarith
      have harg : ((1 + p) * mixedThreshold γ μ p + 2 * μ) ^ 2 +
          8 * p * (1 - p) * (mixedThreshold γ μ p) ^ 2 +
          8 * (1 - p) * μ * mixedThreshold γ μ p =
          (4 * γ + 6 * μ - (1 + p) * mixedThreshold γ μ p) ^ 2 := by
        linear_combination 8 * hroot
      have h0 : mixedDFEEigenvalue3 (mixedThreshold γ μ p) γ μ p = 0 := by
        simp only [mixedDFEEigenvalue3_def, harg, Real.sqrt_sq hsign]
        ring
      linarith
  · intro hlt
    by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with hpos | heq0
    · exact absurd ((mixedDFEEigenvalue3_pos_iff hβ hγ hμ hp0 hp1).mp hpos) (not_lt.mpr hlt.le)
    · have h0 : mixedDFEEigenvalue3 β γ μ p = 0 := heq0.symm
      have hq : 0 < 1 - p := sub_pos.mpr hp1
      have hD_pos : 0 < ((1 + p) * β + 2 * μ) ^ 2 +
          8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β := by positivity
      set r := √(((1 + p) * β + 2 * μ) ^ 2 + 8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β)
      have hr2 : r ^ 2 = ((1 + p) * β + 2 * μ) ^ 2 +
          8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β := Real.sq_sqrt hD_pos.le
      simp only [mixedDFEEigenvalue3_def] at h0
      have hr_eq : r = 4 * γ + 6 * μ - (1 + p) * β := by linarith
      have hsq : (4 * γ + 6 * μ - (1 + p) * β) ^ 2 =
          ((1 + p) * β + 2 * μ) ^ 2 + 8 * p * (1 - p) * β ^ 2 + 8 * (1 - p) * μ * β := by
        rw [← hr_eq, hr2]
      have hquad_zero : (p - p ^ 2) * β ^ 2 + ((3 + p) * μ + (1 + p) * γ) * β -
          2 * (2 * μ + γ) * (γ + μ) = 0 := by linarith
      have hquad_neg := (mixedQuad_neg_iff hβ hγ hμ hp0 hp1).mpr hlt
      linarith

end Papers.arxiv_2202_00322
