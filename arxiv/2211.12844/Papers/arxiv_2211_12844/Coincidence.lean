module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Himmel, "A Class of Fractions adding
   how Pupils wish", arXiv:2211.12844 (v1), https://arxiv.org/abs/2211.12844. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2211_12844.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Coincidence Conditions Between Classical and Dual Fraction Operations

Formalizes Section 2 (`\subsection{Addition}` and `\subsection{Multiplication}`) of Martin Himmel,
*A Class of Fractions adding how Pupils wish* (`arXiv:2211.12844v1`), characterizing when
classical fraction addition and multiplication agree with pupil addition (`⊙`), dual addition of
the first kind (`⊕`), and dual addition of the second kind (`⊞`).

## Main declarations

- `Papers.arxiv_2211_12844.pupilAdd_eq_fracAdd_iff`: `(a / b) ⊙ (α / β) = (a / b) + (α / β)` iff
  `α * b ^ 2 + a * β ^ 2 = 0` (Section 2.1, Proposition 1).
- `Papers.arxiv_2211_12844.pupilAdd_eq_fracAdd_complex_line`: complex slope characterization
  `a = (I * (b / β)) ^ 2 * α` (Section 2.1, Remark 1).
- `Papers.arxiv_2211_12844.fracAdd_eq_fracMul_iff`: `(a / b) + (α / β) = (a / b) * (α / β)` iff
  `α ≠ β ∧ a / b = α / (α - β)` (Section 2.1, Proposition 2).
- `Papers.arxiv_2211_12844.tsum_inv_pow_eq_div_sub_one`: geometric series identity
  `∑' k : ℕ, 1 / x ^ k = x / (x - 1)` for `1 < ‖x‖` in `ℂ` (Section 2.1 remark).
- `Papers.arxiv_2211_12844.fracAdd_eq_dualAddSecond_iff`: polynomial characterization of
  `(a / b) + (α / β) = (a / b) ⊞ (α / β)` (Section 2.1, Proposition 3).
- `Papers.arxiv_2211_12844.fracMul_eq_pupilAdd_iff`: `(a / b) * (α / β) = (a / b) ⊙ (α / β)` iff
  `a * b * (α - β) = α * β * (b - a)` (Section 2.2, Proposition 4).
- `Papers.arxiv_2211_12844.fracMul_eq_dualAddSecond_iff`: repaired characterization of
  `(a / b) * (α / β) = (a / b) ⊞ (α / β)` (Section 2.2, Proposition 5).
- `Papers.arxiv_2211_12844.fracMul_eq_dualAddFirst_iff`: repaired characterization of
  `(a / b) * (α / β) = (a / b) ⊕ (α / β)` (Section 2.2, Proposition 6).

## Source correspondence

- `Fractions.tex`, Section 2.1 (Propositions 1, 2, 3 and accompanying remarks) and Section 2.2
  (Propositions 4, 5, 6).
- For Section 2.2, Propositions 5 and 6 (lines 386–405), `fracMul_eq_dualAddSecond_iff` and
  `fracMul_eq_dualAddFirst_iff` prove the exact repaired equivalences (agreeing with the `λ = 1`
  specialization of Section 4, Theorem 2, item 6 for Proposition 6); see
  `Papers/arxiv_2211_12844/README.md` (`## Formalization Notes`, items 3–4) for details and
  counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2211_12844

section FieldCoincidences

variable {K : Type*} [Field K]

/-- **Section 2.1, Proposition 1** (`Fractions.tex`, lines 183–193): for denominators `b ≠ 0`,
`β ≠ 0`, and `b + β ≠ 0`, pupil addition agrees with classical fraction addition if and only if
`α * b ^ 2 + a * β ^ 2 = 0`. -/
theorem pupilAdd_eq_fracAdd_iff {a b α β : K} (hb : b ≠ 0) (hβ : β ≠ 0) (hbβ : b + β ≠ 0) :
    pupilAdd a b α β = fracAdd a b α β ↔ α * b ^ 2 + a * β ^ 2 = 0 := by
  have hbβ_mul : b * β ≠ 0 := mul_ne_zero hb hβ
  simp only [pupilAdd_def, fracAdd_def]
  rw [div_eq_div_iff hbβ hbβ_mul]
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- Real specialization of Section 2.1, Proposition 1 written directly with real division
`a / b + α / β`. -/
theorem pupilAdd_eq_fracAdd_iff_real {a b α β : ℝ} (hbβ_mul : b * β ≠ 0) (hbβ_add : b + β ≠ 0) :
    pupilAdd a b α β = a / b + α / β ↔ α * b ^ 2 + a * β ^ 2 = 0 := by
  have hb : b ≠ 0 := left_ne_zero_of_mul hbβ_mul
  have hβ : β ≠ 0 := right_ne_zero_of_mul hbβ_mul
  rw [← fracAdd_eq_div_add_div hb hβ]
  exact pupilAdd_eq_fracAdd_iff hb hβ hbβ_add

/-- **Section 2.1, Remark 1** (`Fractions.tex`, lines 239–242): over `ℂ`, pupil addition agrees
with classical fraction addition if and only if `a = (Complex.I * (b / β)) ^ 2 * α`. -/
theorem pupilAdd_eq_fracAdd_complex_line {a b α β : ℂ} (hb : b ≠ 0) (hβ : β ≠ 0)
    (hbβ : b + β ≠ 0) :
    pupilAdd a b α β = a / b + α / β ↔ a = (Complex.I * (b / β)) ^ 2 * α := by
  rw [← fracAdd_eq_div_add_div hb hβ, pupilAdd_eq_fracAdd_iff hb hβ hbβ]
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  have hI : (Complex.I * (b / β)) ^ 2 * α = -((b ^ 2 * α) / β ^ 2) := by
    calc
      (Complex.I * (b / β)) ^ 2 * α = Complex.I ^ 2 * (b / β) ^ 2 * α := by ring
      _ = (-1) * (b / β) ^ 2 * α := by rw [Complex.I_sq]
      _ = -((b ^ 2 * α) / β ^ 2) := by rw [div_pow]; ring
  rw [hI]
  constructor
  · intro h
    rw [eq_neg_iff_add_eq_zero]
    field_simp [hβ2]
    linear_combination h
  · intro h
    have h' : a + (b ^ 2 * α) / β ^ 2 = 0 := eq_neg_iff_add_eq_zero.mp h
    have hmul := congrArg (· * β ^ 2) h'
    simp only [zero_mul] at hmul
    field_simp [hβ2] at hmul
    linear_combination hmul

/-- **Section 2.1, Proposition 2** (`Fractions.tex`, lines 245–255): if `b ≠ 0`, `β ≠ 0`, and
`fracAdd a b α β = fracMul a b α β`, then necessarily `α ≠ β`. -/
theorem fracAdd_eq_fracMul_ne {a b α β : K} (hb : b ≠ 0) (hβ : β ≠ 0)
    (h : fracAdd a b α β = fracMul a b α β) : α ≠ β := by
  intro hαβ
  have hbβ : b * β ≠ 0 := mul_ne_zero hb hβ
  simp only [fracAdd_def, fracMul_def] at h
  rw [div_eq_div_iff hbβ hbβ] at h
  have h1 : b * α = 0 := by
    subst hαβ
    have hc := mul_right_cancel₀ hbβ h
    linear_combination hc
  exact hbβ (by simpa [hαβ] using h1)

/-- **Section 2.1, Proposition 2** (`Fractions.tex`, lines 245–255): for `b ≠ 0` and `β ≠ 0`,
classical fraction addition equals classical fraction multiplication if and only if `α ≠ β` and
`a / b = α / (α - β)`. -/
theorem fracAdd_eq_fracMul_iff {a b α β : K} (hb : b ≠ 0) (hβ : β ≠ 0) :
    fracAdd a b α β = fracMul a b α β ↔ α ≠ β ∧ a / b = α / (α - β) := by
  have hbβ : b * β ≠ 0 := mul_ne_zero hb hβ
  constructor
  · intro h
    have hαβ : α ≠ β := fracAdd_eq_fracMul_ne hb hβ h
    have hsub : α - β ≠ 0 := sub_ne_zero.mpr hαβ
    refine ⟨hαβ, ?_⟩
    simp only [fracAdd_def, fracMul_def] at h
    rw [div_eq_div_iff hbβ hbβ] at h
    have hc := mul_right_cancel₀ hbβ h
    rw [div_eq_div_iff hb hsub]
    linear_combination -hc
  · rintro ⟨hαβ, heq⟩
    have hsub : α - β ≠ 0 := sub_ne_zero.mpr hαβ
    rw [div_eq_div_iff hb hsub] at heq
    simp only [fracAdd_def, fracMul_def]
    rw [div_eq_div_iff hbβ hbβ]
    have hc : a * β + α * b = a * α := by linear_combination -heq
    rw [hc]

/-- Real specialization of Section 2.1, Proposition 2 written directly with real division. -/
theorem fracAdd_eq_fracMul_iff_real {a b α β : ℝ} (hbβ : b * β ≠ 0) :
    a / b + α / β = (a / b) * (α / β) ↔ α ≠ β ∧ a / b = α / (α - β) := by
  have hb : b ≠ 0 := left_ne_zero_of_mul hbβ
  have hβ : β ≠ 0 := right_ne_zero_of_mul hbβ
  rw [← fracAdd_eq_div_add_div hb hβ, ← fracMul_eq_div_mul_div]
  exact fracAdd_eq_fracMul_iff hb hβ

/-- **Section 2.1 remark on general `x + y = x * y`** (`Fractions.tex`, lines 297–300):
in any field `K`, `x + y = x * y` if and only if `x ≠ 1` and `y = x / (x - 1)`. -/
theorem add_eq_mul_iff (x y : K) :
    x + y = x * y ↔ x ≠ 1 ∧ y = x / (x - 1) := by
  constructor
  · intro h
    have hx1 : x ≠ 1 := by
      intro h1
      subst h1
      have h0 : (1 : K) = 0 := by linear_combination h
      exact one_ne_zero h0
    have hxsub : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    refine ⟨hx1, ?_⟩
    rw [eq_div_iff hxsub]
    linear_combination -h
  · rintro ⟨hx1, hy⟩
    have hxsub : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    rw [hy]
    field_simp [hxsub]
    ring

/-- **Section 2.1 remark on geometric series outside the unit circle** (`Fractions.tex`,
line 300): for `x : ℂ` with `1 < ‖x‖`, `∑' k : ℕ, 1 / x ^ k = x / (x - 1)`. -/
theorem tsum_inv_pow_eq_div_sub_one {x : ℂ} (hx : 1 < ‖x‖) :
    (∑' k : ℕ, 1 / x ^ k) = x / (x - 1) := by
  have hx0 : x ≠ 0 := by
    intro h0
    simp [h0] at hx
    linarith
  have hsub : x - 1 ≠ 0 := by
    intro h1
    have : x = 1 := sub_eq_zero.mp h1
    simp [this] at hx
  have hnorm : ‖x⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hx
  have hsum : (∑' k : ℕ, (x⁻¹) ^ k) = (1 - x⁻¹)⁻¹ :=
    tsum_geometric_of_norm_lt_one hnorm
  have hterm : (fun k : ℕ ↦ 1 / x ^ k) = fun k : ℕ ↦ (x⁻¹) ^ k := by
    ext k
    rw [one_div, inv_pow]
  rw [hterm, hsum]
  field_simp [hx0, hsub]

/-- **Section 2.1, Proposition 3** (`Fractions.tex`, lines 303–311): for `b ≠ 0`, `β ≠ 0`,
`b + β ≠ 0`, and `2 ≠ 0` in `K`, classical fraction addition equals dual addition of the second
kind `⊞` if and only if
`b ^ 2 * (a * β - α + (1 / 2) * β ^ 2) + β ^ 2 * (α * b - a + (1 / 2) * b ^ 2) +
  a * b * β * (α - 1) - α * β * b = 0`. -/
theorem fracAdd_eq_dualAddSecond_iff [NeZero (2 : K)] {a b α β : K} (hb : b ≠ 0) (hβ : β ≠ 0)
    (hbβ : b + β ≠ 0) :
    fracAdd a b α β = dualAddSecond a b α β ↔
      b ^ 2 * (a * β - α + (1 / 2 : K) * β ^ 2) +
        β ^ 2 * (α * b - a + (1 / 2 : K) * b ^ 2) +
        a * b * β * (α - 1) - α * β * b = 0 := by
  have hbβ_mul : b * β ≠ 0 := mul_ne_zero hb hβ
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have hhalf : (1 / 2 : K) + (1 / 2 : K) = 1 := by field_simp [h2]; ring
  have hid :
      b ^ 2 * (a * β - α + (1 / 2 : K) * β ^ 2) +
        β ^ 2 * (α * b - a + (1 / 2 : K) * b ^ 2) +
        a * b * β * (α - 1) - α * β * b =
      ((a + β) * (α + b)) * (b * β) - (a * β + α * b) * (b + β) := by
    calc
      b ^ 2 * (a * β - α + (1 / 2 : K) * β ^ 2) +
          β ^ 2 * (α * b - a + (1 / 2 : K) * b ^ 2) +
          a * b * β * (α - 1) - α * β * b
        = ((1 / 2 : K) + (1 / 2 : K)) * b ^ 2 * β ^ 2 +
            (a * b ^ 2 * β + α * b * β ^ 2 + a * α * b * β -
              a * b * β - a * β ^ 2 - α * b ^ 2 - α * b * β) := by ring
      _ = 1 * b ^ 2 * β ^ 2 +
            (a * b ^ 2 * β + α * b * β ^ 2 + a * α * b * β -
              a * b * β - a * β ^ 2 - α * b ^ 2 - α * b * β) := by rw [hhalf]
      _ = ((a + β) * (α + b)) * (b * β) - (a * β + α * b) * (b + β) := by ring
  simp only [fracAdd_def, dualAddSecond_def]
  rw [div_eq_div_iff hbβ_mul hbβ, hid, sub_eq_zero, eq_comm]

/-- **Section 2.2, Proposition 4** (`Fractions.tex`, lines 338–344): for `b ≠ 0`, `β ≠ 0`, and
`b + β ≠ 0`, classical fraction multiplication equals dual multiplication (pupil addition) if and
only if `a * b * (α - β) = α * β * (b - a)`. -/
theorem fracMul_eq_pupilAdd_iff {a b α β : K} (hb : b ≠ 0) (hβ : β ≠ 0) (hbβ : b + β ≠ 0) :
    fracMul a b α β = pupilAdd a b α β ↔ a * b * (α - β) = α * β * (b - a) := by
  have hbβ_mul : b * β ≠ 0 := mul_ne_zero hb hβ
  simp only [fracMul_def, pupilAdd_def]
  rw [div_eq_div_iff hbβ_mul hbβ]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- **Section 2.2, Proposition 4 corollary** (`Fractions.tex`, lines 361–363): if
`a * b * (α - β) = α * β * (b - a)` and `α = β` with `β ≠ 0`, then `a = b`, so both fractions
equal `1`. -/
theorem fracMul_eq_pupilAdd_eq_one_of_eq_den {a b α β : K} (hβ : β ≠ 0)
    (h : a * b * (α - β) = α * β * (b - a)) (hαβ : α = β) : a = b := by
  subst hαβ
  have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  have h1 : α ^ 2 * (b - a) = 0 := by
    linear_combination -h
  have hba : b - a = 0 := (mul_eq_zero.mp h1).resolve_left hα2
  exact (sub_eq_zero.mp hba).symm

/-- **Section 2.2, Proposition 4 parametrization** (`Fractions.tex`, lines 366–380): when
`a * b * (α - β) = α * β * (b - a)` with `b ≠ a` and `α ≠ β`, the common invariant
`c = (a * b) / (b - a) = (α * β) / (α - β)` satisfies `b + c ≠ 0` and `a = c / (b + c) * b`. -/
theorem fracMul_eq_pupilAdd_param {a b α β : K} (hb : b ≠ 0) (hba : b ≠ a) (hαβ : α ≠ β)
    (h : a * b * (α - β) = α * β * (b - a)) :
    let c := (a * b) / (b - a)
    c = (α * β) / (α - β) ∧ b + c ≠ 0 ∧ a = c / (b + c) * b := by
  intro c
  have hba' : b - a ≠ 0 := sub_ne_zero.mpr hba
  have hαβ' : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hc : c = (α * β) / (α - β) := by
    dsimp [c]
    rw [div_eq_div_iff hba' hαβ']
    linear_combination h
  have hbc : b + c ≠ 0 := by
    dsimp [c]
    intro h0
    have hmul := congrArg (· * (b - a)) h0
    simp only [zero_mul] at hmul
    field_simp [hba'] at hmul
    have hb2 : b * b = 0 := by linear_combination hmul
    exact hb (mul_self_eq_zero.mp hb2)
  refine ⟨hc, hbc, ?_⟩
  dsimp [c]
  field_simp [hba', hbc]
  rw [sub_add_cancel, mul_div_cancel_right₀ _ hb]

/-- **Section 2.2, Proposition 5 (repaired)** (`Fractions.tex`, lines 386–392): for `b ≠ 0`,
`β ≠ 0`, and `b + β ≠ 0`, classical fraction multiplication equals dual addition of the second
kind `⊞` if and only if
`b ^ 2 * β * (a + β) + b * β ^ 2 * α + a * α * (b * β - b - β) = 0`. -/
theorem fracMul_eq_dualAddSecond_iff {a b α β : K} (hb : b ≠ 0) (hβ : β ≠ 0) (hbβ : b + β ≠ 0) :
    fracMul a b α β = dualAddSecond a b α β ↔
      b ^ 2 * β * (a + β) + b * β ^ 2 * α + a * α * (b * β - b - β) = 0 := by
  have hbβ_mul : b * β ≠ 0 := mul_ne_zero hb hβ
  simp only [fracMul_def, dualAddSecond_def]
  rw [div_eq_div_iff hbβ_mul hbβ]
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- **Section 2.2, Proposition 6 (repaired)** (`Fractions.tex`, lines 396–405): for `b ≠ 0`,
`β ≠ 0`, and `b + β ≠ 0`, classical fraction multiplication equals dual addition of the first
kind `⊕` if and only if `a * b * (α - β) + α * β * (a - b * β) = b ^ 2 * β`. -/
theorem fracMul_eq_dualAddFirst_iff {a b α β : K} (hb : b ≠ 0) (hβ : β ≠ 0) (hbβ : b + β ≠ 0) :
    fracMul a b α β = dualAddFirst a b α β ↔
      a * b * (α - β) + α * β * (a - b * β) = b ^ 2 * β := by
  have hbβ_mul : b * β ≠ 0 := mul_ne_zero hb hβ
  simp only [fracMul_def, dualAddFirst_def]
  rw [div_eq_div_iff hbβ_mul hbβ]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

end FieldCoincidences

end Papers.arxiv_2211_12844
