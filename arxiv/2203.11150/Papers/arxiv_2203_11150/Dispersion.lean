module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelu I. Pasa, "On the growth rates for a
   three-layer flow in porous media", arXiv:2203.11150, https://arxiv.org/abs/2203.11150. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_11150.Model

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dispersion Determinant and High-Wavenumber Asymptotics (Proposition 1)

Homogeneous interfacial linear system Eq. (14), dispersion determinant Eq. (15), quadratic
dispersion equation Eqs. (16)–(17), and high-wavenumber asymptotic growth-rate limits
Eqs. (19)–(20) (Proposition 1) for Gelu I. Pașa, *On the growth rates for a three-layer flow
in porous media* (`arXiv:2203.11150`).

## Main declarations

- Homogeneous boundary system and dispersion determinant (Eqs. (14), (15)):
  `coeffC`, `coeffD`, `coeffG`, `coeffH`, `LinearSystemF3A`, `charDet`,
  `exists_nontrivial_linearSystemF3A_iff_charDet`, `linearSystemF3A_ratioF_left`,
  `linearSystemF3A_ratioF_right`, `linearSystemF3A_implies_ratioCompatibility`.
- Dispersion quadratic and discriminant (Eqs. (16), (17)):
  `quadParamQ`, `quadParamI`, `quadParamJ`, `quadParamM`, `quadParamN`, `dispQuadA`, `dispQuadB`,
  `dispQuadC`, `dispDiscr`, `charDet_eq_zero_iff_dispQuad`, `dispDiscr_eq`.
- High-wavenumber asymptotics and Proposition 1 (Eqs. (18), (19), (20)):
  `tendsto_Ea_div_k4`, `tendsto_Eb_div_k4`, `tendsto_Eb_div_Ea`, `tendsto_quadParamQ_mul_pow`,
  `proposition1_asymptotic_min`, `proposition1_asymptotic_dichotomy`,
  `proposition1_exists_both_branches`.

## Source correspondence

- `main.tex` Section 3 (Eqs. (14), (15), lines 333–369): `coeffC`, `coeffD`,
  `coeffG`, `coeffH`, `LinearSystemF3A`, `charDet`,
  `exists_nontrivial_linearSystemF3A_iff_charDet`.
- `main.tex` Section 3 Proposition 1 (Eqs. (16)–(20), lines 372–462): `quadParamQ`,
  `quadParamI`, `quadParamJ`, `quadParamM`, `quadParamN`, `dispQuadA`, `dispQuadB`, `dispQuadC`,
  `dispDiscr`, `proposition1_asymptotic_min`, `proposition1_asymptotic_dichotomy`,
  `proposition1_exists_both_branches`.

## Formalization Notes

In `main.tex` lines 376–381, the statement of Proposition 1 prints `E_b(k)/\sigma(k)` in both
limits and connects the two branches by conjunction, whereas Eqs. (19) and (20) in lines
443–459 give the two branches `E_b(k)/\sigma(k) \to \mu_R + \mu` and
`E_a(k)/\sigma(k) \to \mu_L + \mu`. Both the branch dichotomy for a single continuous branch
(`proposition1_asymptotic_dichotomy`) and the unconditional existence of the two distinct root
branches realizing Eqs. (19) and (20) (`proposition1_exists_both_branches`) are proved here.
-/

public section

namespace Papers.arxiv_2203_11150

open Filter Topology

/-- Coefficient `c = μ_L - μ - E_a / σ` in Eq. (14). -/
@[nolint defsWithUnderscore]
noncomputable def coeffC (μL μ Ta U k σ : ℝ) : ℝ :=
  μL - μ - Ea μL μ Ta U k / σ

theorem coeffC_def (μL μ Ta U k σ : ℝ) :
    coeffC μL μ Ta U k σ = μL - μ - Ea μL μ Ta U k / σ := by
  rfl

/-- Coefficient `d = μ_L + μ - E_a / σ` in Eq. (14). -/
@[nolint defsWithUnderscore]
noncomputable def coeffD (μL μ Ta U k σ : ℝ) : ℝ :=
  μL + μ - Ea μL μ Ta U k / σ

theorem coeffD_def (μL μ Ta U k σ : ℝ) :
    coeffD μL μ Ta U k σ = μL + μ - Ea μL μ Ta U k / σ := by
  rfl

/-- Coefficient `g = μ_R + μ - E_b / σ` in Eq. (14). -/
@[nolint defsWithUnderscore]
noncomputable def coeffG (μ μR Tb U k σ : ℝ) : ℝ :=
  μR + μ - Eb μ μR Tb U k / σ

theorem coeffG_def (μ μR Tb U k σ : ℝ) :
    coeffG μ μR Tb U k σ = μR + μ - Eb μ μR Tb U k / σ := by
  rfl

/-- Coefficient `h = μ_R - μ - E_b / σ` in Eq. (14). -/
@[nolint defsWithUnderscore]
noncomputable def coeffH (μ μR Tb U k σ : ℝ) : ℝ :=
  μR - μ - Eb μ μR Tb U k / σ

theorem coeffH_def (μ μR Tb U k σ : ℝ) :
    coeffH μ μR Tb U k σ = μR - μ - Eb μ μR Tb U k / σ := by
  rfl

/-- Homogeneous `2 × 2` linear system Eq. (14) for the amplitude coefficients `(A, B)`. -/
@[nolint defsWithUnderscore]
noncomputable def LinearSystemF3A (μL μ μR Ta Tb U a b k σ A B : ℝ) : Prop :=
  A * Real.exp (k * a) * coeffC μL μ Ta U k σ +
      B * Real.exp (-k * a) * coeffD μL μ Ta U k σ = 0 ∧
    A * Real.exp (k * b) * coeffG μ μR Tb U k σ +
      B * Real.exp (-k * b) * coeffH μ μR Tb U k σ = 0

theorem linearSystemF3A_iff (μL μ μR Ta Tb U a b k σ A B : ℝ) :
    LinearSystemF3A μL μ μR Ta Tb U a b k σ A B ↔
      A * Real.exp (k * a) * coeffC μL μ Ta U k σ +
          B * Real.exp (-k * a) * coeffD μL μ Ta U k σ = 0 ∧
        A * Real.exp (k * b) * coeffG μ μR Tb U k σ +
          B * Real.exp (-k * b) * coeffH μ μR Tb U k σ = 0 :=
  Iff.rfl

/-- Dispersion determinant `e^{2 k (a - b)} c h - g d` in Eq. (15). -/
@[nolint defsWithUnderscore]
noncomputable def charDet (μL μ μR Ta Tb U a b k σ : ℝ) : ℝ :=
  Real.exp (2 * k * (a - b)) * coeffC μL μ Ta U k σ * coeffH μ μR Tb U k σ -
    coeffG μ μR Tb U k σ * coeffD μL μ Ta U k σ

theorem charDet_def (μL μ μR Ta Tb U a b k σ : ℝ) :
    charDet μL μ μR Ta Tb U a b k σ =
      Real.exp (2 * k * (a - b)) * coeffC μL μ Ta U k σ * coeffH μ μR Tb U k σ -
        coeffG μ μR Tb U k σ * coeffD μL μ Ta U k σ := by
  rfl

/-- A nontrivial pair `(A, B) ≠ (0, 0)` solves the homogeneous linear system Eq. (14) iff the
dispersion determinant Eq. (15) vanishes. -/
theorem exists_nontrivial_linearSystemF3A_iff_charDet
    (μL μ μR Ta Tb U a b k σ : ℝ) :
    (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ LinearSystemF3A μL μ μR Ta Tb U a b k σ A B) ↔
      charDet μL μ μR Ta Tb U a b k σ = 0 := by
  set c := coeffC μL μ Ta U k σ
  set d := coeffD μL μ Ta U k σ
  set g := coeffG μ μR Tb U k σ
  set h := coeffH μ μR Tb U k σ
  have hexp_rel :
      Real.exp (k * a) * Real.exp (-k * b) =
        Real.exp (2 * k * (a - b)) * (Real.exp (-k * a) * Real.exp (k * b)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [linearSystemF3A_iff, charDet_def]
  dsimp [c, d, g, h] at *
  constructor
  · rintro ⟨A, B, hAB, h1, h2⟩
    have hcross :
        (A * Real.exp (k * a) * c + B * Real.exp (-k * a) * d) * (Real.exp (k * b) * g) -
          (A * Real.exp (k * b) * g + B * Real.exp (-k * b) * h) * (Real.exp (k * a) * c) = 0 := by
      rw [h1, h2]; ring
    have hB : B * (Real.exp (-k * a) * Real.exp (k * b)) *
        (Real.exp (2 * k * (a - b)) * c * h - g * d) = 0 := by
      linear_combination -hcross - B * c * h * hexp_rel
    have hcross2 :
        (A * Real.exp (k * a) * c + B * Real.exp (-k * a) * d) * (Real.exp (-k * b) * h) -
          (A * Real.exp (k * b) * g + B * Real.exp (-k * b) * h) * (Real.exp (-k * a) * d) = 0 := by
      rw [h1, h2]; ring
    have hA : A * (Real.exp (-k * a) * Real.exp (k * b)) *
        (Real.exp (2 * k * (a - b)) * c * h - g * d) = 0 := by
      linear_combination hcross2 - A * c * h * hexp_rel
    have hexp_ne : Real.exp (-k * a) * Real.exp (k * b) ≠ 0 :=
      mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)
    rcases hAB with hA0 | hB0
    · exact (mul_eq_zero.mp hA).resolve_left (mul_ne_zero hA0 hexp_ne)
    · exact (mul_eq_zero.mp hB).resolve_left (mul_ne_zero hB0 hexp_ne)
  · intro hdet
    by_cases hA_all : Real.exp (k * a) * c = 0 ∧ Real.exp (k * b) * g = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
      · linear_combination hA_all.1
      · linear_combination hA_all.2
    · rw [not_and_or] at hA_all
      rcases hA_all with hc0 | hg0
      · refine ⟨-(Real.exp (-k * a) * d), Real.exp (k * a) * c, Or.inr hc0, ?_, ?_⟩
        · ring
        · have hB_eq : Real.exp (k * a) * Real.exp (-k * b) =
              Real.exp (2 * k * (a - b)) * Real.exp (-k * a) * Real.exp (k * b) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          calc
            -(Real.exp (-k * a) * d) * Real.exp (k * b) * g +
                Real.exp (k * a) * c * Real.exp (-k * b) * h
              = Real.exp (-k * a) * Real.exp (k * b) *
                  (Real.exp (2 * k * (a - b)) * c * h - g * d) +
                c * h * (Real.exp (k * a) * Real.exp (-k * b) -
                  Real.exp (2 * k * (a - b)) * Real.exp (-k * a) * Real.exp (k * b)) := by ring
            _ = 0 := by rw [hdet, hB_eq]; ring
      · refine ⟨-(Real.exp (-k * b) * h), Real.exp (k * b) * g, Or.inr hg0, ?_, ?_⟩
        · have hB_eq : Real.exp (k * a) * Real.exp (-k * b) =
              Real.exp (2 * k * (a - b)) * Real.exp (-k * a) * Real.exp (k * b) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          calc
            -(Real.exp (-k * b) * h) * Real.exp (k * a) * c +
                Real.exp (k * b) * g * Real.exp (-k * a) * d
              = -(Real.exp (-k * a) * Real.exp (k * b) *
                  (Real.exp (2 * k * (a - b)) * c * h - g * d)) -
                c * h * (Real.exp (k * a) * Real.exp (-k * b) -
                  Real.exp (2 * k * (a - b)) * Real.exp (-k * a) * Real.exp (k * b)) := by ring
            _ = 0 := by rw [hdet, hB_eq]; ring
        · ring

/-- Any nontrivial solution `(A, B) ≠ (0, 0)` of the first equation of Eq. (14) satisfies
`μ_L - μ F(k, a) = E_a(k) / σ` (Eq. (21)). -/
theorem linearSystemF3A_ratioF_left
    {μL μ Ta U a k σ A B : ℝ} (hμ : μ ≠ 0) (hAB : A ≠ 0 ∨ B ≠ 0)
    (heq : A * Real.exp (k * a) * coeffC μL μ Ta U k σ +
      B * Real.exp (-k * a) * coeffD μL μ Ta U k σ = 0) :
    expAmplitude A B k a ≠ 0 ∧
      μL - μ * ratioF A B k a = Ea μL μ Ta U k / σ := by
  rw [coeffC_def, coeffD_def] at heq
  rw [expAmplitude_def, ratioF_def]
  have hsum_ne : A * Real.exp (k * a) + B * Real.exp (-k * a) ≠ 0 := by
    intro hzero
    have hB : B * Real.exp (-k * a) = -(A * Real.exp (k * a)) := eq_neg_of_add_eq_zero_right hzero
    rw [hB] at heq
    have hA : A * Real.exp (k * a) * (-2 * μ) = 0 := by linear_combination heq
    have hA0 : A = 0 := by
      have := (mul_eq_zero.mp hA).resolve_right (mul_ne_zero (by norm_num) hμ)
      exact (mul_eq_zero.mp this).resolve_right (Real.exp_ne_zero _)
    rw [hA0, zero_mul, neg_zero] at hB
    have hB0 : B = 0 := (mul_eq_zero.mp hB).resolve_right (Real.exp_ne_zero _)
    rcases hAB with h | h <;> exact h (by assumption)
  refine ⟨hsum_ne, ?_⟩
  have hcomb :
      μ * (A * Real.exp (k * a) - B * Real.exp (-k * a)) =
        (μL - Ea μL μ Ta U k / σ) * (A * Real.exp (k * a) + B * Real.exp (-k * a)) := by
    linear_combination -heq
  have hdiv :
      μ * ((A * Real.exp (k * a) - B * Real.exp (-k * a)) /
        (A * Real.exp (k * a) + B * Real.exp (-k * a))) =
      μL - Ea μL μ Ta U k / σ := by
    rw [← mul_div_assoc, div_eq_iff hsum_ne]
    exact hcomb
  linear_combination -hdiv

/-- Any nontrivial solution `(A, B) ≠ (0, 0)` of the second equation of Eq. (14) satisfies
`μ F(k, b) + μ_R = E_b(k) / σ` (Eq. (21)). -/
theorem linearSystemF3A_ratioF_right
    {μ μR Tb U b k σ A B : ℝ} (hμ : μ ≠ 0) (hAB : A ≠ 0 ∨ B ≠ 0)
    (heq : A * Real.exp (k * b) * coeffG μ μR Tb U k σ +
      B * Real.exp (-k * b) * coeffH μ μR Tb U k σ = 0) :
    expAmplitude A B k b ≠ 0 ∧
      μ * ratioF A B k b + μR = Eb μ μR Tb U k / σ := by
  rw [coeffG_def, coeffH_def] at heq
  rw [expAmplitude_def, ratioF_def]
  have hsum_ne : A * Real.exp (k * b) + B * Real.exp (-k * b) ≠ 0 := by
    intro hzero
    have hB : B * Real.exp (-k * b) = -(A * Real.exp (k * b)) := eq_neg_of_add_eq_zero_right hzero
    rw [hB] at heq
    have hA : A * Real.exp (k * b) * (2 * μ) = 0 := by linear_combination heq
    have hA0 : A = 0 := by
      have := (mul_eq_zero.mp hA).resolve_right (mul_ne_zero two_ne_zero hμ)
      exact (mul_eq_zero.mp this).resolve_right (Real.exp_ne_zero _)
    rw [hA0, zero_mul, neg_zero] at hB
    have hB0 : B = 0 := (mul_eq_zero.mp hB).resolve_right (Real.exp_ne_zero _)
    rcases hAB with h | h <;> exact h (by assumption)
  refine ⟨hsum_ne, ?_⟩
  have hcomb :
      μ * (A * Real.exp (k * b) - B * Real.exp (-k * b)) =
        (Eb μ μR Tb U k / σ - μR) * (A * Real.exp (k * b) + B * Real.exp (-k * b)) := by
    linear_combination heq
  have hdiv :
      μ * ((A * Real.exp (k * b) - B * Real.exp (-k * b)) /
        (A * Real.exp (k * b) + B * Real.exp (-k * b))) =
      Eb μ μR Tb U k / σ - μR := by
    rw [← mul_div_assoc, div_eq_iff hsum_ne]
    exact hcomb
  linear_combination hdiv

/-- Any nontrivial solution of Eq. (14) with `σ ≠ 0` and `μ ≠ 0` automatically satisfies
Eq. (21) and `RatioCompatibility` (Eq. (12)). -/
theorem linearSystemF3A_implies_ratioCompatibility
    {μL μ μR Ta Tb U a b k σ A B : ℝ}
    (hμ : μ ≠ 0) (hσ : σ ≠ 0)
    (hAB : A ≠ 0 ∨ B ≠ 0) (hsys : LinearSystemF3A μL μ μR Ta Tb U a b k σ A B) :
    RatioCompatibility μL μ μR Ta Tb U a b A B k := by
  have hleft := (linearSystemF3A_ratioF_left hμ hAB hsys.1).2
  have hright := (linearSystemF3A_ratioF_right hμ hAB hsys.2).2
  rw [ratioCompatibility_iff, hright, hleft]
  exact (div_div_div_cancel_right₀ hσ (Eb μ μR Tb U k) (Ea μL μ Ta U k)).symm

/-- Exponential damping factor `Q(k) = e^{2 k (a - b)}` in Eq. (16). -/
@[nolint defsWithUnderscore]
noncomputable def quadParamQ (a b k : ℝ) : ℝ :=
  Real.exp (2 * k * (a - b))

theorem quadParamQ_def (a b k : ℝ) :
    quadParamQ a b k = Real.exp (2 * k * (a - b)) := by
  rfl

/-- Viscosity difference `i = μ_L - μ` in Eq. (16). -/
@[nolint defsWithUnderscore]
def quadParamI (μL μ : ℝ) : ℝ := μL - μ

theorem quadParamI_def (μL μ : ℝ) : quadParamI μL μ = μL - μ := by
  rfl

/-- Viscosity difference `j = μ_R - μ` in Eq. (16). -/
@[nolint defsWithUnderscore]
def quadParamJ (μ μR : ℝ) : ℝ := μR - μ

theorem quadParamJ_def (μ μR : ℝ) : quadParamJ μ μR = μR - μ := by
  rfl

/-- Viscosity sum `m = μ_L + μ` in Eq. (16). -/
@[nolint defsWithUnderscore]
def quadParamM (μL μ : ℝ) : ℝ := μL + μ

theorem quadParamM_def (μL μ : ℝ) : quadParamM μL μ = μL + μ := by
  rfl

/-- Viscosity sum `n = μ_R + μ` in Eq. (16). -/
@[nolint defsWithUnderscore]
def quadParamN (μ μR : ℝ) : ℝ := μR + μ

theorem quadParamN_def (μ μR : ℝ) : quadParamN μ μR = μR + μ := by
  rfl

/-- Leading quadratic coefficient `Q i j - m n` in Eq. (16). -/
@[nolint defsWithUnderscore]
noncomputable def dispQuadA (μL μ μR a b k : ℝ) : ℝ :=
  quadParamQ a b k * quadParamI μL μ * quadParamJ μ μR -
    quadParamM μL μ * quadParamN μ μR

theorem dispQuadA_def (μL μ μR a b k : ℝ) :
    dispQuadA μL μ μR a b k =
      quadParamQ a b k * quadParamI μL μ * quadParamJ μ μR -
        quadParamM μL μ * quadParamN μ μR := by
  rfl

/-- Linear quadratic coefficient `(m E_b + n E_a) - Q (i E_b + j E_a)` in Eq. (16). -/
@[nolint defsWithUnderscore]
noncomputable def dispQuadB (μL μ μR Ta Tb U a b k : ℝ) : ℝ :=
  (quadParamM μL μ * Eb μ μR Tb U k + quadParamN μ μR * Ea μL μ Ta U k) -
    quadParamQ a b k * (quadParamI μL μ * Eb μ μR Tb U k + quadParamJ μ μR * Ea μL μ Ta U k)

theorem dispQuadB_def (μL μ μR Ta Tb U a b k : ℝ) :
    dispQuadB μL μ μR Ta Tb U a b k =
      (quadParamM μL μ * Eb μ μR Tb U k + quadParamN μ μR * Ea μL μ Ta U k) -
        quadParamQ a b k *
          (quadParamI μL μ * Eb μ μR Tb U k + quadParamJ μ μR * Ea μL μ Ta U k) := by
  rfl

/-- Constant quadratic coefficient `(Q - 1) E_a E_b` in Eq. (16). -/
@[nolint defsWithUnderscore]
noncomputable def dispQuadC (μL μ μR Ta Tb U a b k : ℝ) : ℝ :=
  (quadParamQ a b k - 1) * Ea μL μ Ta U k * Eb μ μR Tb U k

theorem dispQuadC_def (μL μ μR Ta Tb U a b k : ℝ) :
    dispQuadC μL μ μR Ta Tb U a b k =
      (quadParamQ a b k - 1) * Ea μL μ Ta U k * Eb μ μR Tb U k := by
  rfl

/-- Discriminant `Δ` of the dispersion quadratic in Eq. (17). -/
@[nolint defsWithUnderscore]
noncomputable def dispDiscr (μL μ μR Ta Tb U a b k : ℝ) : ℝ :=
  (quadParamM μL μ * Eb μ μR Tb U k + quadParamN μ μR * Ea μL μ Ta U k) ^ 2 -
    2 * quadParamQ a b k * (quadParamM μL μ * Eb μ μR Tb U k + quadParamN μ μR * Ea μL μ Ta U k) *
      (quadParamI μL μ * Eb μ μR Tb U k + quadParamJ μ μR * Ea μL μ Ta U k) +
    quadParamQ a b k ^ 2 *
      (quadParamI μL μ * Eb μ μR Tb U k + quadParamJ μ μR * Ea μL μ Ta U k) ^ 2 -
    4 * dispQuadA μL μ μR a b k * dispQuadC μL μ μR Ta Tb U a b k

theorem dispDiscr_def (μL μ μR Ta Tb U a b k : ℝ) :
    dispDiscr μL μ μR Ta Tb U a b k =
      (quadParamM μL μ * Eb μ μR Tb U k + quadParamN μ μR * Ea μL μ Ta U k) ^ 2 -
        2 * quadParamQ a b k *
            (quadParamM μL μ * Eb μ μR Tb U k + quadParamN μ μR * Ea μL μ Ta U k) *
          (quadParamI μL μ * Eb μ μR Tb U k + quadParamJ μ μR * Ea μL μ Ta U k) +
        quadParamQ a b k ^ 2 *
          (quadParamI μL μ * Eb μ μR Tb U k + quadParamJ μ μR * Ea μL μ Ta U k) ^ 2 -
        4 * dispQuadA μL μ μR a b k * dispQuadC μL μ μR Ta Tb U a b k := by
  rfl

/-- For `σ ≠ 0`, vanishing of the dispersion determinant Eq. (15) is equivalent to the
quadratic equation Eq. (16). -/
theorem charDet_eq_zero_iff_dispQuad (μL μ μR Ta Tb U a b k : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    charDet μL μ μR Ta Tb U a b k σ = 0 ↔
      dispQuadA μL μ μR a b k * σ ^ 2 + dispQuadB μL μ μR Ta Tb U a b k * σ +
        dispQuadC μL μ μR Ta Tb U a b k = 0 := by
  have hid :
      σ ^ 2 * charDet μL μ μR Ta Tb U a b k σ =
        dispQuadA μL μ μR a b k * σ ^ 2 + dispQuadB μL μ μR Ta Tb U a b k * σ +
          dispQuadC μL μ μR Ta Tb U a b k := by
    rw [charDet_def, coeffC_def, coeffD_def, coeffG_def, coeffH_def,
      dispQuadA, dispQuadB, dispQuadC,
      quadParamQ, quadParamI, quadParamJ, quadParamM, quadParamN]
    field_simp [hσ]
    ring
  rw [← hid, mul_eq_zero, or_iff_right (pow_ne_zero 2 hσ)]

/-- Algebraic identity equating the quadratic discriminant `B^2 - 4 A C` with `Δ` in
Eq. (17). -/
theorem dispDiscr_eq (μL μ μR Ta Tb U a b k : ℝ) :
    dispQuadB μL μ μR Ta Tb U a b k ^ 2 -
      4 * dispQuadA μL μ μR a b k * dispQuadC μL μ μR Ta Tb U a b k =
    dispDiscr μL μ μR Ta Tb U a b k := by
  rw [dispQuadB, dispDiscr]
  ring

/-- `E_a(k) / k^4 → -T(a) / μ` as `k → +∞`. -/
theorem tendsto_Ea_div_k4 (μL μ Ta U : ℝ) (hμ : μ ≠ 0) :
    Tendsto (fun k ↦ Ea μL μ Ta U k / k ^ 4) atTop (nhds (-Ta / μ)) := by
  have hev : (fun k ↦ Ea μL μ Ta U k / k ^ 4) =ᶠ[atTop]
      fun k ↦ ((μ - μL) * U / μ) * (k ^ 2)⁻¹ + (-Ta / μ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    have hk0 : k ≠ 0 := ne_of_gt hk
    rw [Ea_def]
    field_simp [hμ, hk0]
    ring
  refine Tendsto.congr' hev.symm ?_
  have hk2 : Tendsto (fun k : ℝ ↦ k ^ 2) atTop atTop :=
    tendsto_pow_atTop (by decide : 2 ≠ 0)
  have hinv : Tendsto (fun k : ℝ ↦ (k ^ 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hk2
  simpa using (tendsto_const_nhds.mul hinv).add tendsto_const_nhds

/-- `E_b(k) / k^4 → -T(b) / μ` as `k → +∞`. -/
theorem tendsto_Eb_div_k4 (μ μR Tb U : ℝ) (hμ : μ ≠ 0) :
    Tendsto (fun k ↦ Eb μ μR Tb U k / k ^ 4) atTop (nhds (-Tb / μ)) := by
  have hev : (fun k ↦ Eb μ μR Tb U k / k ^ 4) =ᶠ[atTop]
      fun k ↦ ((μR - μ) * U / μ) * (k ^ 2)⁻¹ + (-Tb / μ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    have hk0 : k ≠ 0 := ne_of_gt hk
    rw [Eb_def]
    field_simp [hμ, hk0]
    ring
  refine Tendsto.congr' hev.symm ?_
  have hk2 : Tendsto (fun k : ℝ ↦ k ^ 2) atTop atTop :=
    tendsto_pow_atTop (by decide : 2 ≠ 0)
  have hinv : Tendsto (fun k : ℝ ↦ (k ^ 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hk2
  simpa using (tendsto_const_nhds.mul hinv).add tendsto_const_nhds

/-- Ratio limit `E_b(k) / E_a(k) → T(b) / T(a)` as `k → +∞` when `μ ≠ 0` and `T(a) > 0`. -/
theorem tendsto_Eb_div_Ea (μL μ μR Ta Tb U : ℝ) (hμ : μ ≠ 0) (hTa : 0 < Ta) :
    Tendsto (fun k ↦ Eb μ μR Tb U k / Ea μL μ Ta U k) atTop (nhds (Tb / Ta)) := by
  have hEa_lim := tendsto_Ea_div_k4 μL μ Ta U hμ
  have hEb_lim := tendsto_Eb_div_k4 μ μR Tb U hμ
  have hne : -Ta / μ ≠ 0 := div_ne_zero (neg_ne_zero.mpr (ne_of_gt hTa)) hμ
  have hev : (fun k ↦ Eb μ μR Tb U k / Ea μL μ Ta U k) =ᶠ[atTop]
      fun k ↦ (Eb μ μR Tb U k / k ^ 4) / (Ea μL μ Ta U k / k ^ 4) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    have hk4 : k ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hk)
    rw [div_div_div_cancel_right₀ hk4]
  refine Tendsto.congr' hev.symm ?_
  have hdiv := hEb_lim.div hEa_lim hne
  have hval : (-Tb / μ) / (-Ta / μ) = Tb / Ta := by
    field_simp [hμ, ne_of_gt hTa]
  rwa [hval] at hdiv

/-- Exponential damping `e^{2 k (a - b)} k^n → 0` as `k → +∞` for `a < b` (lines 412–416). -/
theorem tendsto_quadParamQ_mul_pow {a b : ℝ} (hab : a < b) (n : ℕ) :
    Tendsto (fun k ↦ quadParamQ a b k * k ^ n) atTop (nhds 0) := by
  have hc : 0 < 2 * (b - a) := by linarith
  have hbase : Tendsto (fun x : ℝ ↦ x ^ n * Real.exp (-x)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have hcomp : Tendsto (fun k : ℝ ↦ (2 * (b - a) * k) ^ n * Real.exp (-(2 * (b - a) * k)))
      atTop (nhds 0) :=
    hbase.comp (Tendsto.const_mul_atTop hc tendsto_id)
  have heq : (fun k ↦ quadParamQ a b k * k ^ n) =
      fun k ↦ (2 * (b - a))⁻¹ ^ n *
        ((2 * (b - a) * k) ^ n * Real.exp (-(2 * (b - a) * k))) := by
    ext k
    rw [quadParamQ]
    have hexp : 2 * k * (a - b) = -(2 * (b - a) * k) := by ring
    rw [hexp, mul_pow, ← mul_assoc, ← mul_assoc, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero n (ne_of_gt hc)), one_mul, mul_comm]
  rw [heq]
  simpa using tendsto_const_nhds.mul hcomp

private theorem tendsto_dispQuadA_atTop {μL μ μR a b : ℝ} (hab : a < b) :
    Tendsto (dispQuadA μL μ μR a b) atTop
      (nhds (-(quadParamM μL μ * quadParamN μ μR))) := by
  have hQ : Tendsto (quadParamQ a b) atTop (nhds 0) := by
    simpa using tendsto_quadParamQ_mul_pow hab 0
  have heq : dispQuadA μL μ μR a b =
      fun k ↦ quadParamQ a b k * (quadParamI μL μ * quadParamJ μ μR) +
        -(quadParamM μL μ * quadParamN μ μR) := by
    ext k; rw [dispQuadA]; ring
  rw [heq]
  simpa using (hQ.mul tendsto_const_nhds).add tendsto_const_nhds

private theorem tendsto_dispQuadB_div_k4_atTop {μL μ μR Ta Tb U a b : ℝ}
    (hμ : μ ≠ 0) (hab : a < b) :
    Tendsto (fun k ↦ dispQuadB μL μ μR Ta Tb U a b k / k ^ 4) atTop
      (nhds (-(quadParamM μL μ * Tb + quadParamN μ μR * Ta) / μ)) := by
  have hEa := tendsto_Ea_div_k4 μL μ Ta U hμ
  have hEb := tendsto_Eb_div_k4 μ μR Tb U hμ
  have hQ : Tendsto (quadParamQ a b) atTop (nhds 0) := by
    simpa using tendsto_quadParamQ_mul_pow hab 0
  have heq : (fun k ↦ dispQuadB μL μ μR Ta Tb U a b k / k ^ 4) =
      fun k ↦ (quadParamM μL μ * (Eb μ μR Tb U k / k ^ 4) +
        quadParamN μ μR * (Ea μL μ Ta U k / k ^ 4)) -
        quadParamQ a b k * (quadParamI μL μ * (Eb μ μR Tb U k / k ^ 4) +
          quadParamJ μ μR * (Ea μL μ Ta U k / k ^ 4)) := by
    ext k; rw [dispQuadB]; ring
  rw [heq]
  have hlim := ((hEb.const_mul (quadParamM μL μ)).add (hEa.const_mul (quadParamN μ μR))).sub
    (hQ.mul ((hEb.const_mul (quadParamI μL μ)).add (hEa.const_mul (quadParamJ μ μR))))
  convert hlim using 2
  ring

private theorem tendsto_dispQuadC_div_k8_atTop {μL μ μR Ta Tb U a b : ℝ}
    (hμ : μ ≠ 0) (hab : a < b) :
    Tendsto (fun k ↦ dispQuadC μL μ μR Ta Tb U a b k / k ^ 8) atTop
      (nhds (-(Ta * Tb / μ ^ 2))) := by
  have hEa := tendsto_Ea_div_k4 μL μ Ta U hμ
  have hEb := tendsto_Eb_div_k4 μ μR Tb U hμ
  have hQ : Tendsto (quadParamQ a b) atTop (nhds 0) := by
    simpa using tendsto_quadParamQ_mul_pow hab 0
  have heq : (fun k ↦ dispQuadC μL μ μR Ta Tb U a b k / k ^ 8) =
      fun k ↦ (quadParamQ a b k - 1) * (Ea μL μ Ta U k / k ^ 4) * (Eb μ μR Tb U k / k ^ 4) := by
    ext k; rw [dispQuadC]; ring
  rw [heq]
  have hlim := ((hQ.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul hEa).mul hEb
  convert hlim using 2
  ring

private theorem tendsto_dispQuad_coeffs {μL μ μR Ta Tb U a b : ℝ}
    (hμ : μ ≠ 0) (hab : a < b) :
    Tendsto (dispQuadA μL μ μR a b) atTop
      (nhds (-(quadParamM μL μ * quadParamN μ μR))) ∧
    Tendsto (fun k ↦ dispQuadB μL μ μR Ta Tb U a b k / k ^ 4) atTop
      (nhds (-(quadParamM μL μ * Tb + quadParamN μ μR * Ta) / μ)) ∧
    Tendsto (fun k ↦ dispQuadC μL μ μR Ta Tb U a b k / k ^ 8) atTop
      (nhds (-(Ta * Tb / μ ^ 2))) :=
  ⟨tendsto_dispQuadA_atTop hab,
    tendsto_dispQuadB_div_k4_atTop hμ hab,
    tendsto_dispQuadC_div_k8_atTop hμ hab⟩

private theorem eventually_root_ne_zero_and_poly
    {μL μ μR Ta Tb U a b : ℝ} (h : AdmissibleLayerParams μL μ μR Ta Tb a b)
    {σ : ℝ → ℝ} (hroot : ∀ᶠ k in atTop, charDet μL μ μR Ta Tb U a b k (σ k) = 0) :
    (∀ᶠ k in atTop, σ k ≠ 0) ∧
    (∀ᶠ k in atTop,
      (quadParamM μL μ + Ta / μ * (k ^ 4 / σ k)) *
        (quadParamN μ μR + Tb / μ * (k ^ 4 / σ k)) =
      (dispQuadA μL μ μR a b k + quadParamM μL μ * quadParamN μ μR) +
        (dispQuadB μL μ μR Ta Tb U a b k / k ^ 4 +
          (quadParamM μL μ * Tb + quadParamN μ μR * Ta) / μ) * (k ^ 4 / σ k) +
        (dispQuadC μL μ μR Ta Tb U a b k / k ^ 8 + Ta * Tb / μ ^ 2) * (k ^ 4 / σ k) ^ 2) := by
  have hμ := h.mu_ne_zero
  have hab := h.a_lt_b
  have hTa := h.Ta_pos
  have hTb := h.Tb_pos
  have hEa_lim := tendsto_Ea_div_k4 μL μ Ta U hμ
  have hEb_lim := tendsto_Eb_div_k4 μ μR Tb U hμ
  have hσ_ne : ∀ᶠ k in atTop, σ k ≠ 0 := by
    have hEa_neg : ∀ᶠ k in atTop, Ea μL μ Ta U k / k ^ 4 < 0 :=
      hEa_lim.eventually (gt_mem_nhds (div_neg_of_neg_of_pos (neg_lt_zero.mpr hTa) h.mu_pos))
    have hEb_neg : ∀ᶠ k in atTop, Eb μ μR Tb U k / k ^ 4 < 0 :=
      hEb_lim.eventually (gt_mem_nhds (div_neg_of_neg_of_pos (neg_lt_zero.mpr hTb) h.mu_pos))
    have hQ_lt : ∀ᶠ k in atTop, quadParamQ a b k < 1 :=
      (by simpa using tendsto_quadParamQ_mul_pow hab 0 :
        Tendsto (quadParamQ a b) atTop (nhds 0)).eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hroot, eventually_gt_atTop (0 : ℝ), hEa_neg, hEb_neg, hQ_lt] with
      k hk hkp hEa4 hEb4 hQ1 hσ0
    have hk4 : 0 < k ^ 4 := pow_pos hkp 4
    have hEa0 : Ea μL μ Ta U k ≠ 0 := by
      have := (div_lt_iff₀ hk4).mp hEa4; linarith
    have hEb0 : Eb μ μR Tb U k ≠ 0 := by
      have := (div_lt_iff₀ hk4).mp hEb4; linarith
    rw [charDet_def, coeffC_def, coeffD_def, coeffG_def, coeffH_def, hσ0,
      div_zero, div_zero, sub_zero, sub_zero, sub_zero, sub_zero] at hk
    have hQ1' : Real.exp (2 * k * (a - b)) < 1 := hQ1
    have hμ_pos := h.mu_pos
    have hμL_pos := h.muL_pos
    have hμR_pos := h.muR_pos
    have hpos :
        0 < (1 - Real.exp (2 * k * (a - b))) * (μL * μR + μ ^ 2) +
          (1 + Real.exp (2 * k * (a - b))) * μ * (μL + μR) := by positivity
    have hexp_eq : 2 * k * (a - b) = k * a * 2 - k * b * 2 := by ring
    have hid :
        Real.exp (2 * k * (a - b)) * (μL - μ) * (μR - μ) - (μR + μ) * (μL + μ) =
          -((1 - Real.exp (2 * k * (a - b))) * (μL * μR + μ ^ 2) +
            (1 + Real.exp (2 * k * (a - b))) * μ * (μL + μR)) := by
      rw [hexp_eq]; ring
    linarith
  refine ⟨hσ_ne, ?_⟩
  filter_upwards [hroot, eventually_gt_atTop (0 : ℝ), hσ_ne] with k hk hkp hσ0
  have hquad := (charDet_eq_zero_iff_dispQuad μL μ μR Ta Tb U a b k hσ0).mp hk
  have hk4 : k ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hkp)
  have hdiv :
      dispQuadA μL μ μR a b k + (dispQuadB μL μ μR Ta Tb U a b k / k ^ 4) * (k ^ 4 / σ k) +
        (dispQuadC μL μ μR Ta Tb U a b k / k ^ 8) * (k ^ 4 / σ k) ^ 2 = 0 := by
    have h8 : k ^ 8 = (k ^ 4) ^ 2 := by ring
    rw [h8]
    have hmul :
        (dispQuadA μL μ μR a b k + (dispQuadB μL μ μR Ta Tb U a b k / k ^ 4) * (k ^ 4 / σ k) +
          (dispQuadC μL μ μR Ta Tb U a b k / (k ^ 4) ^ 2) * (k ^ 4 / σ k) ^ 2) * σ k ^ 2 =
        dispQuadA μL μ μR a b k * σ k ^ 2 + dispQuadB μL μ μR Ta Tb U a b k * σ k +
          dispQuadC μL μ μR Ta Tb U a b k := by
      field_simp [hσ0, hk4]
    exact (mul_eq_zero.mp (hmul.trans hquad)).resolve_right (pow_ne_zero 2 hσ0)
  have h1 :
      (quadParamM μL μ + Ta / μ * (k ^ 4 / σ k)) *
        (quadParamN μ μR + Tb / μ * (k ^ 4 / σ k)) -
      ((dispQuadA μL μ μR a b k + quadParamM μL μ * quadParamN μ μR) +
        (dispQuadB μL μ μR Ta Tb U a b k / k ^ 4 +
          (quadParamM μL μ * Tb + quadParamN μ μR * Ta) / μ) * (k ^ 4 / σ k) +
        (dispQuadC μL μ μR Ta Tb U a b k / k ^ 8 + Ta * Tb / μ ^ 2) * (k ^ 4 / σ k) ^ 2) =
      -(dispQuadA μL μ μR a b k + (dispQuadB μL μ μR Ta Tb U a b k / k ^ 4) * (k ^ 4 / σ k) +
        (dispQuadC μL μ μR Ta Tb U a b k / k ^ 8) * (k ^ 4 / σ k) ^ 2) := by
    simp only [quadParamM, quadParamN]; ring
  linarith [h1, hdiv]

private theorem eventually_inv_root_bounded
    {μL μ μR Ta Tb U a b : ℝ} (h : AdmissibleLayerParams μL μ μR Ta Tb a b)
    {u : ℝ → ℝ}
    (hpoly : ∀ᶠ k in atTop,
      (quadParamM μL μ + Ta / μ * u k) * (quadParamN μ μR + Tb / μ * u k) =
      (dispQuadA μL μ μR a b k + quadParamM μL μ * quadParamN μ μR) +
        (dispQuadB μL μ μR Ta Tb U a b k / k ^ 4 +
          (quadParamM μL μ * Tb + quadParamN μ μR * Ta) / μ) * u k +
        (dispQuadC μL μ μR Ta Tb U a b k / k ^ 8 + Ta * Tb / μ ^ 2) * u k ^ 2) :
    ∀ᶠ k in atTop, |u k| ≤
      8 * (|quadParamM μL μ * Tb + quadParamN μ μR * Ta| / μ + 1) / (Ta * Tb / μ ^ 2) +
        2 * Real.sqrt (2 * (quadParamM μL μ * quadParamN μ μR + 1) / (Ta * Tb / μ ^ 2)) + 1 := by
  have hμ := h.mu_ne_zero
  have hμ_pos := h.mu_pos
  have hab := h.a_lt_b
  have hTa := h.Ta_pos
  have hTb := h.Tb_pos
  set m := quadParamM μL μ
  set n := quadParamN μ μR
  have hm_pos : 0 < m := by dsimp [m, quadParamM]; linarith [h.muL_pos, hμ_pos]
  have hn_pos : 0 < n := by dsimp [n, quadParamN]; linarith [h.muR_pos, hμ_pos]
  obtain ⟨hA_lim, hB_lim, hC_lim⟩ := tendsto_dispQuad_coeffs (Ta := Ta) (Tb := Tb) (U := U) hμ hab
  let e1 : ℝ → ℝ := fun k ↦ dispQuadA μL μ μR a b k + m * n
  let e2 : ℝ → ℝ := fun k ↦ dispQuadB μL μ μR Ta Tb U a b k / k ^ 4 + (m * Tb + n * Ta) / μ
  let e3 : ℝ → ℝ := fun k ↦ dispQuadC μL μ μR Ta Tb U a b k / k ^ 8 + Ta * Tb / μ ^ 2
  have he1 : Tendsto e1 atTop (nhds 0) := by
    convert hA_lim.add_const (m * n) using 2; ring
  have he2 : Tendsto e2 atTop (nhds 0) := by
    convert hB_lim.add_const ((m * Tb + n * Ta) / μ) using 2; simp only [m, n]; ring
  have he3 : Tendsto e3 atTop (nhds 0) := by
    convert hC_lim.add_const (Ta * Tb / μ ^ 2) using 2; ring
  set c0 := Ta * Tb / μ ^ 2
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have he1_ev : ∀ᶠ k in atTop, |e1 k| ≤ 1 :=
    he1.eventually (Metric.ball_mem_nhds 0 zero_lt_one) |>.mono fun k hk ↦ by
      simpa [Real.dist_eq] using le_of_lt hk
  have he2_ev : ∀ᶠ k in atTop, |e2 k| ≤ 1 :=
    he2.eventually (Metric.ball_mem_nhds 0 zero_lt_one) |>.mono fun k hk ↦ by
      simpa [Real.dist_eq] using le_of_lt hk
  have he3_ev : ∀ᶠ k in atTop, |e3 k| ≤ c0 / 2 :=
    he3.eventually (Metric.ball_mem_nhds 0 (half_pos hc0)) |>.mono fun k hk ↦ by
      simpa [Real.dist_eq] using le_of_lt hk
  filter_upwards [hpoly, he1_ev, he2_ev, he3_ev] with k hpk he1k he2k he3k
  by_contra hgt
  push Not at hgt
  have hub_pos : 0 < |u k| := by
    have : 0 ≤ 8 * (|m * Tb + n * Ta| / μ + 1) / c0 +
        2 * Real.sqrt (2 * (m * n + 1) / c0) + 1 := by positivity
    linarith
  have hb1 : 8 * (|m * Tb + n * Ta| / μ + 1) / c0 < |u k| := by
    have : 0 ≤ 2 * Real.sqrt (2 * (m * n + 1) / c0) + 1 := by positivity
    linarith
  have hb2 : 2 * Real.sqrt (2 * (m * n + 1) / c0) < |u k| := by
    have : 0 ≤ 8 * (|m * Tb + n * Ta| / μ + 1) / c0 := by positivity
    linarith
  have hq1 : (|m * Tb + n * Ta| / μ + 1) * |u k| < (c0 / 8) * |u k| ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hb1 hc0
    rw [mul_div_cancel₀ _ (ne_of_gt hc0)] at hmul
    nlinarith
  have hq2 : m * n + 1 < (c0 / 8) * |u k| ^ 2 := by
    have hnn : 0 ≤ 2 * Real.sqrt (2 * (m * n + 1) / c0) := by positivity
    have hsq : (2 * Real.sqrt (2 * (m * n + 1) / c0)) ^ 2 < |u k| ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hmul := mul_lt_mul_of_pos_left hsq hc0
    rw [← mul_assoc, mul_comm c0 (2 ^ 2), mul_assoc, mul_div_cancel₀ _ (ne_of_gt hc0)] at hmul
    linarith
  have hprod_ge : (3 * c0 / 4) * |u k| ^ 2 < |(m + Ta / μ * u k) * (n + Tb / μ * u k)| := by
    have hexp : (m + Ta / μ * u k) * (n + Tb / μ * u k) =
        c0 * u k ^ 2 + (m * Tb + n * Ta) / μ * u k + m * n := by
      dsimp [c0]; ring
    rw [hexp]
    have htri : c0 * |u k| ^ 2 ≤
        |c0 * u k ^ 2 + (m * Tb + n * Ta) / μ * u k + m * n| +
          |((m * Tb + n * Ta) / μ) * u k| + |m * n| := by
      have h1 := abs_sub_abs_le_abs_sub (c0 * u k ^ 2) (-((m * Tb + n * Ta) / μ * u k + m * n))
      have h2 := abs_add_le ((m * Tb + n * Ta) / μ * u k) (m * n)
      rw [abs_mul, abs_of_pos hc0, abs_pow, abs_neg, sub_neg_eq_add, ← add_assoc] at h1
      linarith
    rw [abs_mul m n, abs_of_pos hm_pos, abs_of_pos hn_pos] at htri
    have hlin_le : |m * Tb + n * Ta| / μ * |u k| ≤ (|m * Tb + n * Ta| / μ + 1) * |u k| := by
      nlinarith
    have hdiv_abs : |(m * Tb + n * Ta) / μ| = |m * Tb + n * Ta| / μ := by
      rw [abs_div, abs_of_pos hμ_pos]
    rw [abs_mul ((m * Tb + n * Ta) / μ) (u k), hdiv_abs] at htri
    linarith
  have hprod_le : |(m + Ta / μ * u k) * (n + Tb / μ * u k)| ≤ (3 * c0 / 4) * |u k| ^ 2 := by
    rw [hpk]
    change |e1 k + e2 k * u k + e3 k * u k ^ 2| ≤ (3 * c0 / 4) * |u k| ^ 2
    have h1 := abs_add_le (e1 k + e2 k * u k) (e3 k * u k ^ 2)
    have h2 := abs_add_le (e1 k) (e2 k * u k)
    rw [abs_mul, abs_pow] at h1
    rw [abs_mul] at h2
    have h1' : |e1 k| ≤ 1 := he1k
    have h2' : |e2 k| * |u k| ≤ 1 * |u k| := mul_le_mul_of_nonneg_right he2k (abs_nonneg _)
    have h3' : |e3 k| * |u k| ^ 2 ≤ (c0 / 2) * |u k| ^ 2 :=
      mul_le_mul_of_nonneg_right he3k (sq_nonneg _)
    have hsum_le : 1 + 1 * |u k| < (c0 / 4) * |u k| ^ 2 := by
      have hmn : 1 ≤ m * n + 1 := by linarith [mul_pos hm_pos hn_pos]
      have hlin : 1 * |u k| ≤ (|m * Tb + n * Ta| / μ + 1) * |u k| := by
        have : 0 ≤ |m * Tb + n * Ta| / μ := div_nonneg (abs_nonneg _) (le_of_lt hμ_pos)
        nlinarith
      linarith
    linarith
  linarith

/-- **Proposition 1 (pointwise high-wavenumber clustering, Eqs. (19)–(20))**:
for any dispersion-root sequence `σ(k)` solving Eq. (15) for all sufficiently large `k`, the
minimum distance from `(E_b(k)/σ(k), E_a(k)/σ(k))` to the two asymptotic targets `μ_R + μ` and
`μ_L + μ` tends to `0` as `k → +∞`. -/
theorem proposition1_asymptotic_min
    {μL μ μR Ta Tb U a b : ℝ} (h : AdmissibleLayerParams μL μ μR Ta Tb a b)
    {σ : ℝ → ℝ} (hroot : ∀ᶠ k in atTop, charDet μL μ μR Ta Tb U a b k (σ k) = 0) :
    Tendsto (fun k ↦ min |Eb μ μR Tb U k / σ k - (μR + μ)|
      |Ea μL μ Ta U k / σ k - (μL + μ)|) atTop (nhds 0) := by
  have hμ := h.mu_ne_zero
  have hab := h.a_lt_b
  set m := quadParamM μL μ
  set n := quadParamN μ μR
  obtain ⟨hA_lim, hB_lim, hC_lim⟩ := tendsto_dispQuad_coeffs (Ta := Ta) (Tb := Tb) (U := U) hμ hab
  have hEa_lim := tendsto_Ea_div_k4 μL μ Ta U hμ
  have hEb_lim := tendsto_Eb_div_k4 μ μR Tb U hμ
  let u : ℝ → ℝ := fun k ↦ k ^ 4 / σ k
  let e1 : ℝ → ℝ := fun k ↦ dispQuadA μL μ μR a b k + m * n
  let e2 : ℝ → ℝ := fun k ↦ dispQuadB μL μ μR Ta Tb U a b k / k ^ 4 + (m * Tb + n * Ta) / μ
  let e3 : ℝ → ℝ := fun k ↦ dispQuadC μL μ μR Ta Tb U a b k / k ^ 8 + Ta * Tb / μ ^ 2
  have he1 : Tendsto e1 atTop (nhds 0) := by
    convert hA_lim.add_const (m * n) using 2; ring
  have he2 : Tendsto e2 atTop (nhds 0) := by
    convert hB_lim.add_const ((m * Tb + n * Ta) / μ) using 2; simp only [m, n]; ring
  have he3 : Tendsto e3 atTop (nhds 0) := by
    convert hC_lim.add_const (Ta * Tb / μ ^ 2) using 2; ring
  obtain ⟨hσ_ne, hpoly⟩ := eventually_root_ne_zero_and_poly h hroot
  have hu_bdd := eventually_inv_root_bounded h hpoly
  set M := 8 * (|m * Tb + n * Ta| / μ + 1) / (Ta * Tb / μ ^ 2) +
    2 * Real.sqrt (2 * (m * n + 1) / (Ta * Tb / μ ^ 2)) + 1
  have hM_ev : ∀ᶠ k in atTop, |u k| ≤ M := hu_bdd
  have hM_nonneg : 0 ≤ M := by
    rcases Filter.Eventually.exists hM_ev with ⟨k, hk⟩
    exact le_trans (abs_nonneg _) hk
  have hprod_zero : Tendsto (fun k ↦ (m + Ta / μ * u k) * (n + Tb / μ * u k)) atTop (nhds 0) := by
    have hlim_rhs : Tendsto (fun k ↦ e1 k + e2 k * u k + e3 k * u k ^ 2) atTop (nhds 0) := by
      rw [Metric.tendsto_nhds] at he1 he2 he3 ⊢
      intro ε hε
      let δ := min (ε / 3) (min (ε / (3 * (M + 1))) (ε / (3 * (M ^ 2 + 1))))
      have hδ : 0 < δ := by dsimp [δ]; positivity
      filter_upwards [he1 δ hδ, he2 δ hδ, he3 δ hδ, hM_ev] with k h1 h2 h3 hkM
      rw [Real.dist_eq, sub_zero] at h1 h2 h3 ⊢
      have hd1 : |e1 k| < ε / 3 := lt_of_lt_of_le h1 (min_le_left _ _)
      have hd2 : |e2 k| < ε / (3 * (M + 1)) :=
        lt_of_lt_of_le h2 (le_trans (min_le_right _ _) (min_le_left _ _))
      have hd3 : |e3 k| < ε / (3 * (M ^ 2 + 1)) :=
        lt_of_lt_of_le h3 (le_trans (min_le_right _ _) (min_le_right _ _))
      have hterm2 : |e2 k * u k| < ε / 3 := by
        rw [abs_mul]
        have hpos : 0 < ε / (3 * (M + 1)) := by positivity
        calc
          |e2 k| * |u k| ≤ |e2 k| * M := mul_le_mul_of_nonneg_left hkM (abs_nonneg _)
          _ < (ε / (3 * (M + 1))) * (M + 1) := by nlinarith
          _ = ε / 3 := by field_simp [show M + 1 ≠ 0 by linarith]
      have hterm3 : |e3 k * u k ^ 2| < ε / 3 := by
        rw [abs_mul, abs_pow]
        have hsqM : |u k| ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg (u k)]
        have hpos : 0 < ε / (3 * (M ^ 2 + 1)) := by positivity
        calc
          |e3 k| * |u k| ^ 2 ≤ |e3 k| * M ^ 2 := mul_le_mul_of_nonneg_left hsqM (abs_nonneg _)
          _ < (ε / (3 * (M ^ 2 + 1))) * (M ^ 2 + 1) := by nlinarith
          _ = ε / 3 := by field_simp [show M ^ 2 + 1 ≠ 0 by positivity]
      calc
        |e1 k + e2 k * u k + e3 k * u k ^ 2|
          ≤ |e1 k + e2 k * u k| + |e3 k * u k ^ 2| := abs_add_le _ _
        _ ≤ |e1 k| + |e2 k * u k| + |e3 k * u k ^ 2| := by linarith [abs_add_le (e1 k) (e2 k * u k)]
        _ < ε / 3 + ε / 3 + ε / 3 := by linarith
        _ = ε := by ring
    exact Tendsto.congr' (hpoly.mono fun k hk ↦ hk.symm) hlim_rhs
  have hmin_zero : Tendsto (fun k ↦ min |m + Ta / μ * u k| |n + Tb / μ * u k|) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds] at hprod_zero ⊢
    intro ε hε
    filter_upwards [hprod_zero (ε ^ 2) (sq_pos_of_pos hε)] with k hk
    rw [Real.dist_eq, sub_zero, abs_mul] at hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min (abs_nonneg _) (abs_nonneg _)),
      min_lt_iff]
    by_contra hnot
    push Not at hnot
    nlinarith [abs_nonneg (m + Ta / μ * u k), abs_nonneg (n + Tb / μ * u k)]
  have hrel1 : ∀ᶠ k in atTop,
      Eb μ μR Tb U k / σ k - (μR + μ) =
        (Eb μ μR Tb U k / k ^ 4 - (-Tb / μ)) * u k - (n + Tb / μ * u k) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hσ_ne] with k hkp hσ0
    have hk4 : k ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hkp)
    dsimp [u, n, quadParamN]
    field_simp [hσ0, hk4]
    ring
  have hrel2 : ∀ᶠ k in atTop,
      Ea μL μ Ta U k / σ k - (μL + μ) =
        (Ea μL μ Ta U k / k ^ 4 - (-Ta / μ)) * u k - (m + Ta / μ * u k) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hσ_ne] with k hkp hσ0
    have hk4 : k ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hkp)
    dsimp [u, m, quadParamM]
    field_simp [hσ0, hk4]
    ring
  rw [Metric.tendsto_nhds] at hEb_lim hEa_lim hmin_zero ⊢
  intro ε hε
  let δ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hEb_lim δ hδ, hEa_lim δ hδ, hmin_zero (ε / 2) (half_pos hε),
    hrel1, hrel2, hM_ev] with k hEb_k hEa_k hmin_k hr1 hr2 hkM
  rw [Real.dist_eq] at hEb_k hEa_k
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min (abs_nonneg _) (abs_nonneg _)),
    min_lt_iff] at hmin_k
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min (abs_nonneg _) (abs_nonneg _)),
    min_lt_iff]
  have herr1 : |(Eb μ μR Tb U k / k ^ 4 - (-Tb / μ)) * u k| < ε / 2 := by
    rw [abs_mul]
    calc
      |Eb μ μR Tb U k / k ^ 4 - (-Tb / μ)| * |u k|
        ≤ |Eb μ μR Tb U k / k ^ 4 - (-Tb / μ)| * M :=
          mul_le_mul_of_nonneg_left hkM (abs_nonneg _)
      _ < δ * (M + 1) := by nlinarith
      _ = ε / 2 := by dsimp [δ]; field_simp [show M + 1 ≠ 0 by linarith]
  have herr2 : |(Ea μL μ Ta U k / k ^ 4 - (-Ta / μ)) * u k| < ε / 2 := by
    rw [abs_mul]
    calc
      |Ea μL μ Ta U k / k ^ 4 - (-Ta / μ)| * |u k|
        ≤ |Ea μL μ Ta U k / k ^ 4 - (-Ta / μ)| * M :=
          mul_le_mul_of_nonneg_left hkM (abs_nonneg _)
      _ < δ * (M + 1) := by nlinarith
      _ = ε / 2 := by dsimp [δ]; field_simp [show M + 1 ≠ 0 by linarith]
  rcases hmin_k with hleft | hright
  · right
    rw [hr2]
    have htri := abs_sub ((Ea μL μ Ta U k / k ^ 4 - (-Ta / μ)) * u k) (m + Ta / μ * u k)
    linarith
  · left
    rw [hr1]
    have htri := abs_sub ((Eb μ μR Tb U k / k ^ 4 - (-Tb / μ)) * u k) (n + Tb / μ * u k)
    linarith

/-- **Proposition 1 (branch dichotomy, Eqs. (19) and (20))**:
for any continuous growth-rate branch `σ : ℝ → ℝ` solving the dispersion determinant Eq. (15)
for all sufficiently large `k`, either Eq. (19) holds (`E_b/σ → μ_R + μ`, `g → 0`, `h → -2 μ`)
or Eq. (20) holds (`E_a/σ → μ_L + μ`, `d → 0`, `c → -2 μ`). -/
theorem proposition1_asymptotic_dichotomy
    {μL μ μR Ta Tb U a b : ℝ} (h : AdmissibleLayerParams μL μ μR Ta Tb a b)
    {σ : ℝ → ℝ} (hcont : Continuous σ)
    (hroot : ∀ᶠ k in atTop, charDet μL μ μR Ta Tb U a b k (σ k) = 0) :
    (Tendsto (fun k ↦ Eb μ μR Tb U k / σ k) atTop (nhds (μR + μ)) ∧
      Tendsto (fun k ↦ coeffG μ μR Tb U k (σ k)) atTop (nhds 0) ∧
      Tendsto (fun k ↦ coeffH μ μR Tb U k (σ k)) atTop (nhds (-2 * μ))) ∨
    (Tendsto (fun k ↦ Ea μL μ Ta U k / σ k) atTop (nhds (μL + μ)) ∧
      Tendsto (fun k ↦ coeffD μL μ Ta U k (σ k)) atTop (nhds 0) ∧
      Tendsto (fun k ↦ coeffC μL μ Ta U k (σ k)) atTop (nhds (-2 * μ))) := by
  have hmin := proposition1_asymptotic_min h hroot
  have hratio := tendsto_Eb_div_Ea μL μ μR Ta Tb U h.mu_ne_zero h.Ta_pos
  have hTa := h.Ta_pos
  have hTb := h.Tb_pos
  have hμ := h.mu_pos
  have hμL := h.muL_pos
  have hμR := h.muR_pos
  have hconcl_R4 :
      Tendsto (fun k ↦ Eb μ μR Tb U k / σ k) atTop (nhds (μR + μ)) →
      Tendsto (fun k ↦ Eb μ μR Tb U k / σ k) atTop (nhds (μR + μ)) ∧
        Tendsto (fun k ↦ coeffG μ μR Tb U k (σ k)) atTop (nhds 0) ∧
        Tendsto (fun k ↦ coeffH μ μR Tb U k (σ k)) atTop (nhds (-2 * μ)) := by
    intro hEb
    refine ⟨hEb, ?_, ?_⟩
    · have heq : (fun k ↦ coeffG μ μR Tb U k (σ k)) =
          fun k ↦ (μR + μ) - Eb μ μR Tb U k / σ k := by
        ext k; rw [coeffG_def]
      rw [heq]
      simpa using (tendsto_const_nhds (x := μR + μ)).sub hEb
    · have heq : (fun k ↦ coeffH μ μR Tb U k (σ k)) =
          fun k ↦ (μR - μ) - Eb μ μR Tb U k / σ k := by
        ext k; rw [coeffH_def]
      rw [heq]
      convert (tendsto_const_nhds (x := μR - μ)).sub hEb using 2
      ring
  have hconcl_R5 :
      Tendsto (fun k ↦ Ea μL μ Ta U k / σ k) atTop (nhds (μL + μ)) →
      Tendsto (fun k ↦ Ea μL μ Ta U k / σ k) atTop (nhds (μL + μ)) ∧
        Tendsto (fun k ↦ coeffD μL μ Ta U k (σ k)) atTop (nhds 0) ∧
        Tendsto (fun k ↦ coeffC μL μ Ta U k (σ k)) atTop (nhds (-2 * μ)) := by
    intro hEa
    refine ⟨hEa, ?_, ?_⟩
    · have heq : (fun k ↦ coeffD μL μ Ta U k (σ k)) =
          fun k ↦ (μL + μ) - Ea μL μ Ta U k / σ k := by
        ext k; rw [coeffD_def]
      rw [heq]
      simpa using (tendsto_const_nhds (x := μL + μ)).sub hEa
    · have heq : (fun k ↦ coeffC μL μ Ta U k (σ k)) =
          fun k ↦ (μL - μ) - Ea μL μ Ta U k / σ k := by
        ext k; rw [coeffC_def]
      rw [heq]
      convert (tendsto_const_nhds (x := μL - μ)).sub hEa using 2
      ring
  by_cases htune : (μL + μ) * Tb = (μR + μ) * Ta
  · left
    apply hconcl_R4
    have hEa_lim := tendsto_Ea_div_k4 μL μ Ta U h.mu_ne_zero
    have hEa_neg : ∀ᶠ k in atTop, Ea μL μ Ta U k / k ^ 4 < 0 :=
      hEa_lim.eventually (gt_mem_nhds (div_neg_of_neg_of_pos (neg_lt_zero.mpr hTa) hμ))
    rw [Metric.tendsto_nhds] at hmin hratio ⊢
    intro ε hε
    let r := min (ε / 2) (ε * Ta / (4 * (Tb + Ta)))
    have hr : 0 < r := by dsimp [r]; positivity
    let tol := ε / (2 * (μL + μ + r + 1))
    have htol : 0 < tol := by dsimp [tol]; positivity
    filter_upwards [hmin r hr, hratio tol htol, eventually_gt_atTop (0 : ℝ), hEa_neg] with
      k hk_min hk_rat hkp hEa4
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min (abs_nonneg _) (abs_nonneg _)),
      min_lt_iff] at hk_min
    rw [Real.dist_eq] at hk_rat
    rw [Real.dist_eq]
    rcases hk_min with hb | ha
    · have : r ≤ ε / 2 := min_le_left _ _
      linarith
    · have hEa_ne : Ea μL μ Ta U k ≠ 0 := by
        have := (div_lt_iff₀ (pow_pos hkp 4)).mp hEa4; linarith
      have hprod : Eb μ μR Tb U k / σ k =
          (Eb μ μR Tb U k / Ea μL μ Ta U k) * (Ea μL μ Ta U k / σ k) := by
        field_simp [hEa_ne]
      have htarget : μR + μ = (Tb / Ta) * (μL + μ) := by
        field_simp [ne_of_gt hTa]
        linarith
      have hEa_ub : |Ea μL μ Ta U k / σ k| ≤ μL + μ + r := by
        have := abs_sub_abs_le_abs_sub (Ea μL μ Ta U k / σ k) (μL + μ)
        rw [abs_of_pos (show 0 < μL + μ by linarith)] at this
        linarith
      have hid :
          Eb μ μR Tb U k / σ k - (μR + μ) =
            (Tb / Ta) * (Ea μL μ Ta U k / σ k - (μL + μ)) +
              (Eb μ μR Tb U k / Ea μL μ Ta U k - Tb / Ta) * (Ea μL μ Ta U k / σ k) := by
        rw [hprod, htarget]; ring
      rw [hid]
      have htri := abs_add_le
        ((Tb / Ta) * (Ea μL μ Ta U k / σ k - (μL + μ)))
        ((Eb μ μR Tb U k / Ea μL μ Ta U k - Tb / Ta) * (Ea μL μ Ta U k / σ k))
      rw [abs_mul, abs_mul, abs_of_pos (div_pos hTb hTa)] at htri
      have ht1 : (Tb / Ta) * |Ea μL μ Ta U k / σ k - (μL + μ)| < ε / 2 := by
        have hr_le : r ≤ ε * Ta / (4 * (Tb + Ta)) := min_le_right _ _
        calc
          (Tb / Ta) * |Ea μL μ Ta U k / σ k - (μL + μ)|
            ≤ (Tb / Ta) * r := mul_le_mul_of_nonneg_left (le_of_lt ha) (by positivity)
          _ ≤ (Tb / Ta) * (ε * Ta / (4 * (Tb + Ta))) :=
            mul_le_mul_of_nonneg_left hr_le (by positivity)
          _ < ε / 2 := by
            have heq_mul : (Tb / Ta) * (ε * Ta / (4 * (Tb + Ta))) = ε * Tb / (4 * (Tb + Ta)) := by
              field_simp [ne_of_gt hTa]
            rw [heq_mul, div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      have ht2 : |Eb μ μR Tb U k / Ea μL μ Ta U k - Tb / Ta| * |Ea μL μ Ta U k / σ k| < ε / 2 := by
        calc
          |Eb μ μR Tb U k / Ea μL μ Ta U k - Tb / Ta| * |Ea μL μ Ta U k / σ k|
            ≤ |Eb μ μR Tb U k / Ea μL μ Ta U k - Tb / Ta| * (μL + μ + r) :=
              mul_le_mul_of_nonneg_left hEa_ub (abs_nonneg _)
          _ < tol * (μL + μ + r + 1) := by nlinarith
          _ = ε / 2 := by dsimp [tol]; field_simp [show μL + μ + r + 1 ≠ 0 by positivity]
      linarith
  · let c0 := (Tb / Ta) * (μL + μ) - (μR + μ)
    have hc0 : c0 ≠ 0 := by
      intro h0
      apply htune
      dsimp [c0] at h0
      field_simp [ne_of_gt hTa] at h0
      linarith
    have hc0_pos : 0 < |c0| := abs_pos.mpr hc0
    let r := min (|c0| / (4 * (Tb / Ta + 1))) (min ((μL + μ) / 2) ((μR + μ) / 2))
    have hr : 0 < r := by
      have : 0 < μL + μ := by linarith
      have : 0 < μR + μ := by linarith
      dsimp [r]; positivity
    let tol := |c0| / (4 * (μL + μ + r + 1))
    have htol : 0 < tol := by dsimp [tol]; positivity
    let f : ℝ → ℝ := fun k ↦ Ea μL μ Ta U k / σ k - (μL + μ)
    let g : ℝ → ℝ := fun k ↦ Eb μ μR Tb U k / σ k - (μR + μ)
    have hEa_lim := tendsto_Ea_div_k4 μL μ Ta U h.mu_ne_zero
    have hEa_neg : ∀ᶠ k in atTop, Ea μL μ Ta U k / k ^ 4 < 0 :=
      hEa_lim.eventually (gt_mem_nhds (div_neg_of_neg_of_pos (neg_lt_zero.mpr hTa) hμ))
    have hcond : ∀ᶠ k in atTop,
        0 < k ∧ Ea μL μ Ta U k ≠ 0 ∧ σ k ≠ 0 ∧
        |Eb μ μR Tb U k / Ea μL μ Ta U k - Tb / Ta| < tol ∧
        min |g k| |f k| < r := by
      have hmin_r := (Metric.tendsto_nhds.mp hmin) r hr
      have hrat_t := (Metric.tendsto_nhds.mp hratio) tol htol
      filter_upwards [eventually_gt_atTop (0 : ℝ), hEa_neg, hmin_r, hrat_t] with
        k hkp hEa4 hm_k hr_k
      have hk4 : 0 < k ^ 4 := pow_pos hkp 4
      have hEa0 : Ea μL μ Ta U k ≠ 0 := by
        have := (div_lt_iff₀ hk4).mp hEa4; linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min (abs_nonneg _) (abs_nonneg _))] at hm_k
      rw [Real.dist_eq] at hr_k
      have hσ0 : σ k ≠ 0 := by
        intro hσ_zero
        have hg0 : |g k| = μR + μ := by
          dsimp [g]; rw [hσ_zero, div_zero, zero_sub, abs_neg, abs_of_pos (by linarith)]
        have hf0 : |f k| = μL + μ := by
          dsimp [f]; rw [hσ_zero, div_zero, zero_sub, abs_neg, abs_of_pos (by linarith)]
        rw [hg0, hf0, min_lt_iff] at hm_k
        have hr_lt_L : r < μL + μ := by
          have : r ≤ (μL + μ) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
          linarith
        have hr_lt_R : r < μR + μ := by
          have : r ≤ (μR + μ) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
          linarith
        rcases hm_k with h1 | h2 <;> linarith
      exact ⟨hkp, hEa0, hσ0, hr_k, hm_k⟩
    rw [eventually_atTop] at hcond
    rcases hcond with ⟨K₀, hK₀⟩
    have hsep : ∀ k ≥ K₀, |f k| ≤ r → r < |g k| := by
      intro k hk hfk
      rcases hK₀ k hk with ⟨_, hEa0, _, hr_k, _⟩
      have hprod : Eb μ μR Tb U k / σ k =
          (Eb μ μR Tb U k / Ea μL μ Ta U k) * (Ea μL μ Ta U k / σ k) := by
        field_simp [hEa0]
      have hEa_ub : |Ea μL μ Ta U k / σ k| ≤ μL + μ + r := by
        have := abs_sub_abs_le_abs_sub (Ea μL μ Ta U k / σ k) (μL + μ)
        rw [abs_of_pos (show 0 < μL + μ by linarith)] at this
        dsimp [f] at hfk
        linarith
      have hdiff : g k - c0 =
          (Eb μ μR Tb U k / Ea μL μ Ta U k - Tb / Ta) * (Ea μL μ Ta U k / σ k) +
            (Tb / Ta) * f k := by
        dsimp [g, f, c0]
        rw [hprod]
        ring
      have hdiff_lt : |g k - c0| < |c0| / 2 := by
        rw [hdiff]
        have htri := abs_add_le
          ((Eb μ μR Tb U k / Ea μL μ Ta U k - Tb / Ta) * (Ea μL μ Ta U k / σ k))
          ((Tb / Ta) * f k)
        rw [abs_mul, abs_mul, abs_of_pos (div_pos hTb hTa)] at htri
        have ht1 : |Eb μ μR Tb U k / Ea μL μ Ta U k - Tb / Ta| * |Ea μL μ Ta U k / σ k| <
            |c0| / 4 := by
          calc
            |Eb μ μR Tb U k / Ea μL μ Ta U k - Tb / Ta| * |Ea μL μ Ta U k / σ k|
              ≤ |Eb μ μR Tb U k / Ea μL μ Ta U k - Tb / Ta| * (μL + μ + r) :=
                mul_le_mul_of_nonneg_left hEa_ub (abs_nonneg _)
            _ < tol * (μL + μ + r + 1) := by nlinarith
            _ = |c0| / 4 := by dsimp [tol]; field_simp [show μL + μ + r + 1 ≠ 0 by positivity]
        have ht2 : (Tb / Ta) * |f k| < |c0| / 4 := by
          have hr_le : r ≤ |c0| / (4 * (Tb / Ta + 1)) := min_le_left _ _
          calc
            (Tb / Ta) * |f k| ≤ (Tb / Ta) * r :=
              mul_le_mul_of_nonneg_left hfk (by positivity)
            _ ≤ (Tb / Ta) * (|c0| / (4 * (Tb / Ta + 1))) :=
              mul_le_mul_of_nonneg_left hr_le (by positivity)
            _ < |c0| / 4 := by
              rw [mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
              nlinarith [div_pos hTb hTa]
        linarith
      have hg_gt : |c0| / 2 < |g k| := by
        have htri := abs_sub_abs_le_abs_sub c0 (g k)
        rw [abs_sub_comm c0 (g k)] at htri
        linarith
      have hr_lt_half : r < |c0| / 2 := by
        calc
          r ≤ |c0| / (4 * (Tb / Ta + 1)) := min_le_left _ _
          _ < |c0| / 2 := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith [div_pos hTb hTa]
      linarith
    have hne_r : ∀ k ≥ K₀, |f k| ≠ r := by
      intro k hk heq
      have hg_gt := hsep k hk (le_of_eq heq)
      have hm_lt := (hK₀ k hk).2.2.2.2
      rw [min_lt_iff] at hm_lt
      rcases hm_lt with h1 | h2 <;> linarith
    have hcontOn : ContinuousOn (fun k ↦ |f k|) (Set.Ici K₀) := by
      have hEa_cont : Continuous (Ea μL μ Ta U) := by
        have heq : Ea μL μ Ta U = fun k ↦ ((μ - μL) * U * k ^ 2 - Ta * k ^ 4) / μ := by
          ext k; rw [Ea_def]
        rw [heq]; fun_prop
      exact ((hEa_cont.continuousOn.div hcont.continuousOn (fun k hk ↦ (hK₀ k hk).2.2.1)).sub
        continuousOn_const).abs
    by_cases hbase : |f K₀| < r
    · right
      apply hconcl_R5
      have hall_lt : ∀ k ≥ K₀, |f k| < r := by
        intro k hk
        by_contra hge
        push Not at hge
        have hgt : r < |f k| := lt_of_le_of_ne hge (hne_r k hk).symm
        have hivt := intermediate_value_Icc hk (hcontOn.mono (Set.Icc_subset_Ici_self))
          ⟨le_of_lt hbase, le_of_lt hgt⟩
        rcases hivt with ⟨c, hc, hfc⟩
        exact hne_r c hc.1 hfc
      have hmin_eq : ∀ᶠ k in atTop, min |g k| |f k| = |f k| := by
        filter_upwards [eventually_ge_atTop K₀] with k hk
        have hlt := hall_lt k hk
        exact min_eq_right (le_of_lt (lt_trans hlt (hsep k hk (le_of_lt hlt))))
      have hf_zero : Tendsto (fun k ↦ |f k|) atTop (nhds 0) :=
        Tendsto.congr' hmin_eq hmin
      have hf_zero' : Tendsto f atTop (nhds 0) := (tendsto_zero_iff_abs_tendsto_zero f).mpr hf_zero
      simpa [f] using hf_zero'.add_const (μL + μ)
    · left
      apply hconcl_R4
      push Not at hbase
      have hbase_gt : r < |f K₀| := lt_of_le_of_ne hbase (hne_r K₀ le_rfl).symm
      have hall_gt : ∀ k ≥ K₀, r < |f k| := by
        intro k hk
        by_contra hle
        push Not at hle
        have hlt : |f k| < r := lt_of_le_of_ne hle (hne_r k hk)
        have hivt := intermediate_value_Icc' hk (hcontOn.mono (Set.Icc_subset_Ici_self))
          ⟨le_of_lt hlt, le_of_lt hbase_gt⟩
        rcases hivt with ⟨c, hc, hfc⟩
        exact hne_r c hc.1 hfc
      have hmin_eq : ∀ᶠ k in atTop, min |g k| |f k| = |g k| := by
        filter_upwards [eventually_ge_atTop K₀] with k hk
        have hm := (hK₀ k hk).2.2.2.2
        have hgt := hall_gt k hk
        rw [min_lt_iff] at hm
        have hglt : |g k| < r := hm.resolve_right (not_lt.mpr (le_of_lt hgt))
        exact min_eq_left (le_of_lt (lt_trans hglt hgt))
      have hg_zero : Tendsto (fun k ↦ |g k|) atTop (nhds 0) :=
        Tendsto.congr' hmin_eq hmin
      have hg_zero' : Tendsto g atTop (nhds 0) := (tendsto_zero_iff_abs_tendsto_zero g).mpr hg_zero
      simpa [g] using hg_zero'.add_const (μR + μ)

private theorem dispDiscr_eq_sq_add (μL μ μR Ta Tb U a b k : ℝ) :
    dispDiscr μL μ μR Ta Tb U a b k =
      ((quadParamM μL μ * Eb μ μR Tb U k - quadParamN μ μR * Ea μL μ Ta U k) -
        quadParamQ a b k *
          (quadParamI μL μ * Eb μ μR Tb U k - quadParamJ μ μR * Ea μL μ Ta U k)) ^ 2 +
        16 * μ ^ 2 * quadParamQ a b k * Ea μL μ Ta U k * Eb μ μR Tb U k := by
  rw [← dispDiscr_eq]
  dsimp [dispQuadA, dispQuadB, dispQuadC, quadParamI, quadParamJ, quadParamM, quadParamN]
  ring

/-- **Proposition 1 (existence of both quadratic root branches, Eqs. (18)–(20))**:
there unconditionally exist two distinct growth-rate branches `σ₁, σ₂` solving the dispersion
determinant Eq. (15) for all sufficiently large `k` such that `σ₁` realizes Eq. (19)
(`E_b/σ₁ → μ_R + μ`) and `σ₂` realizes Eq. (20) (`E_a/σ₂ → μ_L + μ`). -/
theorem proposition1_exists_both_branches
    {μL μ μR Ta Tb U a b : ℝ} (h : AdmissibleLayerParams μL μ μR Ta Tb a b) :
    ∃ σ₁ σ₂ : ℝ → ℝ,
      (∀ᶠ k in atTop, σ₁ k ≠ 0 ∧ charDet μL μ μR Ta Tb U a b k (σ₁ k) = 0) ∧
      (∀ᶠ k in atTop, σ₂ k ≠ 0 ∧ charDet μL μ μR Ta Tb U a b k (σ₂ k) = 0) ∧
      (∀ᶠ k in atTop, σ₁ k ≠ σ₂ k) ∧
      Tendsto (fun k ↦ Eb μ μR Tb U k / σ₁ k) atTop (nhds (μR + μ)) ∧
      Tendsto (fun k ↦ Ea μL μ Ta U k / σ₂ k) atTop (nhds (μL + μ)) := by
  have hμ := h.mu_ne_zero
  have hab := h.a_lt_b
  have hTa := h.Ta_pos
  have hTb := h.Tb_pos
  set m := quadParamM μL μ
  set n := quadParamN μ μR
  have hm_pos : 0 < m := by dsimp [m, quadParamM]; linarith [h.muL_pos, h.mu_pos]
  have hn_pos : 0 < n := by dsimp [n, quadParamN]; linarith [h.muR_pos, h.mu_pos]
  obtain ⟨hA_lim, hB_lim, hC_lim⟩ := tendsto_dispQuad_coeffs (Ta := Ta) (Tb := Tb) (U := U) hμ hab
  have hEa_lim := tendsto_Ea_div_k4 μL μ Ta U hμ
  have hEb_lim := tendsto_Eb_div_k4 μ μR Tb U hμ
  have hΔ_lim : Tendsto (fun k ↦ dispDiscr μL μ μR Ta Tb U a b k / k ^ 8) atTop
      (nhds ((m * Tb - n * Ta) ^ 2 / μ ^ 2)) := by
    have heq : (fun k ↦ dispDiscr μL μ μR Ta Tb U a b k / k ^ 8) =
        fun k ↦ (dispQuadB μL μ μR Ta Tb U a b k / k ^ 4) ^ 2 -
          4 * dispQuadA μL μ μR a b k * (dispQuadC μL μ μR Ta Tb U a b k / k ^ 8) := by
      ext k
      rw [← dispDiscr_eq]
      ring
    rw [heq]
    have hlim := (hB_lim.pow 2).sub ((hA_lim.const_mul 4).mul hC_lim)
    convert hlim using 2
    simp only [m, n]
    field_simp [hμ]
    ring
  have hsqrt_lim : Tendsto (fun k ↦ Real.sqrt (dispDiscr μL μ μR Ta Tb U a b k) / k ^ 4) atTop
      (nhds (|m * Tb - n * Ta| / μ)) := by
    have hev : (fun k ↦ Real.sqrt (dispDiscr μL μ μR Ta Tb U a b k) / k ^ 4) =ᶠ[atTop]
        fun k ↦ Real.sqrt (dispDiscr μL μ μR Ta Tb U a b k / k ^ 8) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hkp
      have hk4 : 0 < k ^ 4 := pow_pos hkp 4
      have hk8 : k ^ 8 = (k ^ 4) ^ 2 := by ring
      rw [hk8, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (le_of_lt hk4)]
    refine Tendsto.congr' hev.symm ?_
    have hcomp := (Real.continuous_sqrt.tendsto _).comp hΔ_lim
    have hlim_eq : Real.sqrt ((m * Tb - n * Ta) ^ 2 / μ ^ 2) = |m * Tb - n * Ta| / μ := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt h.mu_pos)]
    rwa [hlim_eq] at hcomp
  let sgn : ℝ := if 0 < m * Tb - n * Ta then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by
    dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_ne : sgn ≠ 0 := by
    dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_mul : sgn * |m * Tb - n * Ta| = m * Tb - n * Ta := by
    dsimp [sgn]
    split_ifs with hp
    · rw [one_mul, abs_of_pos hp]
    · push Not at hp
      rw [abs_of_nonpos hp]; ring
  let σ₁ : ℝ → ℝ := fun k ↦
    (-dispQuadB μL μ μR Ta Tb U a b k + sgn * Real.sqrt (dispDiscr μL μ μR Ta Tb U a b k)) /
      (2 * dispQuadA μL μ μR a b k)
  let σ₂ : ℝ → ℝ := fun k ↦
    (-dispQuadB μL μ μR Ta Tb U a b k - sgn * Real.sqrt (dispDiscr μL μ μR Ta Tb U a b k)) /
      (2 * dispQuadA μL μ μR a b k)
  have hA_neg : ∀ᶠ k in atTop, dispQuadA μL μ μR a b k < 0 :=
    hA_lim.eventually (gt_mem_nhds (neg_lt_zero.mpr (mul_pos hm_pos hn_pos)))
  have hEa_neg : ∀ᶠ k in atTop, Ea μL μ Ta U k < 0 := by
    have hneg : ∀ᶠ k in atTop, Ea μL μ Ta U k / k ^ 4 < 0 :=
      hEa_lim.eventually (gt_mem_nhds (div_neg_of_neg_of_pos (neg_lt_zero.mpr hTa) h.mu_pos))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hneg] with k hkp hk4
    simpa using (div_lt_iff₀ (pow_pos hkp 4)).mp hk4
  have hEb_neg : ∀ᶠ k in atTop, Eb μ μR Tb U k < 0 := by
    have hneg : ∀ᶠ k in atTop, Eb μ μR Tb U k / k ^ 4 < 0 :=
      hEb_lim.eventually (gt_mem_nhds (div_neg_of_neg_of_pos (neg_lt_zero.mpr hTb) h.mu_pos))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hneg] with k hkp hk4
    simpa using (div_lt_iff₀ (pow_pos hkp 4)).mp hk4
  have hΔ_pos : ∀ᶠ k in atTop, 0 < dispDiscr μL μ μR Ta Tb U a b k := by
    filter_upwards [hEa_neg, hEb_neg] with k hEak hEbk
    rw [dispDiscr_eq_sq_add]
    have hsq_nonneg : 0 ≤ ((quadParamM μL μ * Eb μ μR Tb U k - quadParamN μ μR * Ea μL μ Ta U k) -
        quadParamQ a b k *
          (quadParamI μL μ * Eb μ μR Tb U k - quadParamJ μ μR * Ea μL μ Ta U k)) ^ 2 :=
      sq_nonneg _
    have hQ_pos : 0 < quadParamQ a b k := Real.exp_pos _
    have hprod_pos : 0 < 16 * μ ^ 2 * quadParamQ a b k * Ea μL μ Ta U k * Eb μ μR Tb U k := by
      have h16 : 0 < 16 * μ ^ 2 * quadParamQ a b k := by positivity
      have hEE : 0 < Ea μL μ Ta U k * Eb μ μR Tb U k := mul_pos_of_neg_of_neg hEak hEbk
      nlinarith
    linarith
  have hσ₁_k4 : Tendsto (fun k ↦ σ₁ k / k ^ 4) atTop (nhds ((-Tb / μ) / n)) := by
    have hev : (fun k ↦ σ₁ k / k ^ 4) =ᶠ[atTop]
        fun k ↦ (-(dispQuadB μL μ μR Ta Tb U a b k / k ^ 4) +
          sgn * (Real.sqrt (dispDiscr μL μ μR Ta Tb U a b k) / k ^ 4)) /
          (2 * dispQuadA μL μ μR a b k) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hkp
      have hk4 : k ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hkp)
      dsimp [σ₁]
      field_simp [hk4]
    refine Tendsto.congr' hev.symm ?_
    have hden_ne : 2 * -(m * n) ≠ 0 := by nlinarith
    have hlim := (hB_lim.neg.add (hsqrt_lim.const_mul sgn)).div
      (hA_lim.const_mul 2) hden_ne
    convert hlim using 2
    have hnum : -(-(m * Tb + n * Ta) / μ) + sgn * (|m * Tb - n * Ta| / μ) =
        2 * m * Tb / μ := by
      calc
        -(-(m * Tb + n * Ta) / μ) + sgn * (|m * Tb - n * Ta| / μ)
          = (m * Tb + n * Ta + sgn * |m * Tb - n * Ta|) / μ := by ring
        _ = (m * Tb + n * Ta + (m * Tb - n * Ta)) / μ := by rw [hsgn_mul]
        _ = 2 * m * Tb / μ := by ring
    rw [hnum, div_div, div_div]
    change -Tb / (μ * n) = 2 * m * Tb / (μ * (2 * -(m * n)))
    rw [div_eq_div_iff (mul_ne_zero hμ (ne_of_gt hn_pos))
      (mul_ne_zero hμ (mul_ne_zero two_ne_zero
        (neg_ne_zero.mpr (mul_ne_zero (ne_of_gt hm_pos) (ne_of_gt hn_pos)))))]
    ring
  have hσ₂_k4 : Tendsto (fun k ↦ σ₂ k / k ^ 4) atTop (nhds ((-Ta / μ) / m)) := by
    have hev : (fun k ↦ σ₂ k / k ^ 4) =ᶠ[atTop]
        fun k ↦ (-(dispQuadB μL μ μR Ta Tb U a b k / k ^ 4) -
          sgn * (Real.sqrt (dispDiscr μL μ μR Ta Tb U a b k) / k ^ 4)) /
          (2 * dispQuadA μL μ μR a b k) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hkp
      have hk4 : k ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hkp)
      dsimp [σ₂]
      field_simp [hk4]
    refine Tendsto.congr' hev.symm ?_
    have hden_ne : 2 * -(m * n) ≠ 0 := by nlinarith
    have hlim := (hB_lim.neg.sub (hsqrt_lim.const_mul sgn)).div
      (hA_lim.const_mul 2) hden_ne
    convert hlim using 2
    have hnum : -(-(m * Tb + n * Ta) / μ) - sgn * (|m * Tb - n * Ta| / μ) =
        2 * n * Ta / μ := by
      calc
        -(-(m * Tb + n * Ta) / μ) - sgn * (|m * Tb - n * Ta| / μ)
          = (m * Tb + n * Ta - sgn * |m * Tb - n * Ta|) / μ := by ring
        _ = (m * Tb + n * Ta - (m * Tb - n * Ta)) / μ := by rw [hsgn_mul]
        _ = 2 * n * Ta / μ := by ring
    rw [hnum, div_div, div_div]
    change -Ta / (μ * m) = 2 * n * Ta / (μ * (2 * -(m * n)))
    rw [div_eq_div_iff (mul_ne_zero hμ (ne_of_gt hm_pos))
      (mul_ne_zero hμ (mul_ne_zero two_ne_zero
        (neg_ne_zero.mpr (mul_ne_zero (ne_of_gt hm_pos) (ne_of_gt hn_pos)))))]
    ring
  refine ⟨σ₁, σ₂, ?_, ?_, ?_, ?_, ?_⟩
  · have hσ₁_neg : ∀ᶠ k in atTop, σ₁ k / k ^ 4 < 0 :=
      hσ₁_k4.eventually (gt_mem_nhds (div_neg_of_neg_of_pos
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr hTb) h.mu_pos) hn_pos))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hA_neg, hΔ_pos, hσ₁_neg] with
      k hkp hAk hΔk hσ1k
    have hk4 : 0 < k ^ 4 := pow_pos hkp 4
    have hσ1_ne : σ₁ k ≠ 0 := by
      have := (div_lt_iff₀ hk4).mp hσ1k; linarith
    have hΔ_nonneg : 0 ≤ dispDiscr μL μ μR Ta Tb U a b k := le_of_lt hΔk
    refine ⟨hσ1_ne, (charDet_eq_zero_iff_dispQuad μL μ μR Ta Tb U a b k hσ1_ne).mpr ?_⟩
    dsimp [σ₁]
    have hsq : (sgn * Real.sqrt (dispDiscr μL μ μR Ta Tb U a b k)) ^ 2 =
        dispQuadB μL μ μR Ta Tb U a b k ^ 2 -
          4 * dispQuadA μL μ μR a b k * dispQuadC μL μ μR Ta Tb U a b k := by
      rw [mul_pow, hsgn_sq, one_mul, Real.sq_sqrt hΔ_nonneg, dispDiscr_eq]
    field_simp [ne_of_lt hAk]
    linear_combination hsq
  · have hσ₂_neg : ∀ᶠ k in atTop, σ₂ k / k ^ 4 < 0 :=
      hσ₂_k4.eventually (gt_mem_nhds (div_neg_of_neg_of_pos
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr hTa) h.mu_pos) hm_pos))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hA_neg, hΔ_pos, hσ₂_neg] with
      k hkp hAk hΔk hσ2k
    have hk4 : 0 < k ^ 4 := pow_pos hkp 4
    have hσ2_ne : σ₂ k ≠ 0 := by
      have := (div_lt_iff₀ hk4).mp hσ2k; linarith
    have hΔ_nonneg : 0 ≤ dispDiscr μL μ μR Ta Tb U a b k := le_of_lt hΔk
    refine ⟨hσ2_ne, (charDet_eq_zero_iff_dispQuad μL μ μR Ta Tb U a b k hσ2_ne).mpr ?_⟩
    dsimp [σ₂]
    have hsq : (sgn * Real.sqrt (dispDiscr μL μ μR Ta Tb U a b k)) ^ 2 =
        dispQuadB μL μ μR Ta Tb U a b k ^ 2 -
          4 * dispQuadA μL μ μR a b k * dispQuadC μL μ μR Ta Tb U a b k := by
      rw [mul_pow, hsgn_sq, one_mul, Real.sq_sqrt hΔ_nonneg, dispDiscr_eq]
    field_simp [ne_of_lt hAk]
    linear_combination hsq
  · filter_upwards [hA_neg, hΔ_pos] with k hAk hΔk
    have hsqrt_pos : 0 < Real.sqrt (dispDiscr μL μ μR Ta Tb U a b k) := Real.sqrt_pos.mpr hΔk
    intro heq
    have hdiff : σ₁ k - σ₂ k = 0 := sub_eq_zero.mpr heq
    dsimp [σ₁, σ₂] at hdiff
    have hnum_zero : 2 * sgn * Real.sqrt (dispDiscr μL μ μR Ta Tb U a b k) = 0 := by
      have hA_ne : 2 * dispQuadA μL μ μR a b k ≠ 0 := by linarith
      have : (2 * sgn * Real.sqrt (dispDiscr μL μ μR Ta Tb U a b k)) /
          (2 * dispQuadA μL μ μR a b k) = 0 := by
        linear_combination hdiff
      exact (div_eq_zero_iff.mp this).resolve_right hA_ne
    have hprod_ne : 2 * sgn * Real.sqrt (dispDiscr μL μ μR Ta Tb U a b k) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hsgn_ne) (ne_of_gt hsqrt_pos)
    exact hprod_ne hnum_zero
  · have hden_ne : (-Tb / μ) / n ≠ 0 :=
      div_ne_zero (div_ne_zero (neg_ne_zero.mpr (ne_of_gt hTb)) hμ) (ne_of_gt hn_pos)
    have hev : (fun k ↦ Eb μ μR Tb U k / σ₁ k) =ᶠ[atTop]
        fun k ↦ (Eb μ μR Tb U k / k ^ 4) / (σ₁ k / k ^ 4) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hkp
      rw [div_div_div_cancel_right₀ (pow_ne_zero 4 (ne_of_gt hkp))]
    refine Tendsto.congr' hev.symm ?_
    have hlim := hEb_lim.div hσ₁_k4 hden_ne
    convert hlim using 1
    dsimp [n, quadParamN]
    field_simp [hμ, ne_of_gt hTb, ne_of_gt hn_pos]
  · have hden_ne : (-Ta / μ) / m ≠ 0 :=
      div_ne_zero (div_ne_zero (neg_ne_zero.mpr (ne_of_gt hTa)) hμ) (ne_of_gt hm_pos)
    have hev : (fun k ↦ Ea μL μ Ta U k / σ₂ k) =ᶠ[atTop]
        fun k ↦ (Ea μL μ Ta U k / k ^ 4) / (σ₂ k / k ^ 4) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hkp
      rw [div_div_div_cancel_right₀ (pow_ne_zero 4 (ne_of_gt hkp))]
    refine Tendsto.congr' hev.symm ?_
    have hlim := hEa_lim.div hσ₂_k4 hden_ne
    convert hlim using 1
    dsimp [m, quadParamM]
    field_simp [hμ, ne_of_gt hTa, ne_of_gt hm_pos]

end Papers.arxiv_2203_11150
