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
public import Papers.arxiv_2211_12844.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneity, Well-Definedness, and Source Discrepancy Counterexamples

Formalizes Section 5 (`\section{Homogeneity}`) and Section 6
(`\section{Well-Definedness of the Fraction Operations}`) of Martin Himmel,
*A Class of Fractions adding how Pupils wish* (`arXiv:2211.12844v1`), together with compiling
counterexamples verifying every source discrepancy recorded in `README.md#formalization-notes`.

## Main declarations

- Section 5 (Homogeneity under numerator scaling):
  - `Papers.arxiv_2211_12844.fracAdd_scale`, `Papers.arxiv_2211_12844.fracAdd_diag_scale`
  - `Papers.arxiv_2211_12844.fracMul_scale`, `Papers.arxiv_2211_12844.fracMul_diag_scale`
  - `Papers.arxiv_2211_12844.pupilAdd_scale`, `Papers.arxiv_2211_12844.pupilAdd_diag_scale`
  - `Papers.arxiv_2211_12844.dualAddFirst_scale`,
    `Papers.arxiv_2211_12844.dualAddFirst_not_homogeneous`
  - `Papers.arxiv_2211_12844.dualAddSecond_scale`,
    `Papers.arxiv_2211_12844.dualAddSecond_not_homogeneous`
- Section 6 (Well-definedness under representation scaling `(a, b) ↦ (s a, s b)`):
  - `Papers.arxiv_2211_12844.fracAdd_wellDefined` (Section 6.1)
  - `Papers.arxiv_2211_12844.fracMul_wellDefined` (Section 6.2)
  - `Papers.arxiv_2211_12844.dualAddFirst_scale_invariant_iff` and
    `Papers.arxiv_2211_12844.dualAddFirst_wellDefined_forall_iff` (Section 6.3, repaired)
  - `Papers.arxiv_2211_12844.dualAddSecond_scale_invariant_iff` (Section 6.4, repaired)
  - `Papers.arxiv_2211_12844.pupilAdd_scale_invariant_iff`,
    `Papers.arxiv_2211_12844.pupilAdd_diag_wellDefined`, and
    `Papers.arxiv_2211_12844.pupilAdd_wellDefined_forall_iff` (Section 6.5)
- Compiling counterexamples for `README.md#formalization-notes`:
  - `Papers.arxiv_2211_12844.erratum_sec1_commutativity_counterexample`
  - `Papers.arxiv_2211_12844.erratum_sec1_harmonic_mean_counterexample`
  - `Papers.arxiv_2211_12844.erratum_sec2_prop5_counterexample`
  - `Papers.arxiv_2211_12844.erratum_sec2_prop6_counterexample`
  - `Papers.arxiv_2211_12844.erratum_sec4_thm1_item3_counterexample`
  - `Papers.arxiv_2211_12844.erratum_sec6_3_dualAddFirst_wd_counterexample`
  - `Papers.arxiv_2211_12844.erratum_sec6_4_dualAddSecond_wd_counterexample`

## Source correspondence

- `Fractions.tex`, Section 5 (equations (5.1), (5.2), and scaling laws for `⊙`, `⊕`, `⊞`,
  lines 456–500) and Section 6 (Subsections 6.1–6.5, lines 503–685).

## Formalization Notes

- Section 5 (lines 493–498) pulls a factor `1 / s` (resp. `1 / t`) from both factors of
  `(s a + β)(t α + b)` while writing `s` (resp. `t`) instead of `s^2` (resp. `t^2`) in front;
  `dualAddSecond_scale` and `dualAddSecond_diag_scale` prove the exact `s^2` and `t^2` identities.
- Section 6.3 (lines 563–572) states `dualAddFirst (s a) (s b) (t α) (t β) = dualAddFirst a b α β`
  iff `s (α b (1 + β) - a (b + β) + b^2) + t (b (β - α) + α β^2) = t^2 α β (1 + β)` (and
  deduces `β = -1, b = α / (α + 1), a = -α^2 / (α + 1)` on lines 584–619); the exact polynomial
  condition is `s * β * (α * b - a - b) + t * (β * (a + b) + α * β ^ 2) = t ^ 2 * α * β * (b + β)`,
  which holds for all `s, t ≠ 0` iff `α = 0` and `a = -b`.
- Section 6.4 (lines 637–646) misprints `a b β` for `α b β` in the `s`-coefficient and `α b^2` for
  `α β^2` in the `t`-coefficient; `dualAddSecond_scale_invariant_iff` proves the exact identity.
-/

@[expose] public section

namespace Papers.arxiv_2211_12844

open NumericalAnalysis.DiscontinuousGalerkin

section Homogeneity

variable {K : Type*} [Field K]

/-- **Section 5, equation (5.1)** (`Fractions.tex`, lines 461–464): scaling numerators by `(s, t)`
with `s ≠ 0` yields `fracAdd (s * a) b (t * α) β = s * ((a * β + (t / s) * α * b) / (b * β))`. -/
theorem fracAdd_scale {s : K} (hs : s ≠ 0) (t a b α β : K) :
    fracAdd (s * a) b (t * α) β = s * ((a * β + (t / s) * α * b) / (b * β)) := by
  simp only [fracAdd_def]
  field_simp [hs]

/-- **Section 5, 1-homogeneity of `+`** (`Fractions.tex`, lines 465–467):
`fracAdd (t * a) b (t * α) β = t * fracAdd a b α β`. -/
theorem fracAdd_diag_scale (t a b α β : K) :
    fracAdd (t * a) b (t * α) β = t * fracAdd a b α β := by
  simp only [fracAdd_def]
  ring

/-- **Section 5, equation (5.2)** (`Fractions.tex`, lines 470–472):
`fracMul (s * a) b (t * α) β = s * t * fracMul a b α β`. -/
theorem fracMul_scale (s t a b α β : K) :
    fracMul (s * a) b (t * α) β = s * t * fracMul a b α β := by
  simp only [fracMul_def]
  ring

/-- **Section 5, 2-homogeneity of `·`** (`Fractions.tex`, lines 473–474):
`fracMul (t * a) b (t * α) β = t ^ 2 * fracMul a b α β`. -/
theorem fracMul_diag_scale (t a b α β : K) :
    fracMul (t * a) b (t * α) β = t ^ 2 * fracMul a b α β := by
  simp only [fracMul_def]
  ring

/-- **Section 5, scaling of `⊙`** (`Fractions.tex`, lines 477–480): for `s ≠ 0`,
`pupilAdd (s * a) b (t * α) β = s * ((a + (t / s) * α) / (b + β))`. -/
theorem pupilAdd_scale {s : K} (hs : s ≠ 0) (t a b α β : K) :
    pupilAdd (s * a) b (t * α) β = s * ((a + (t / s) * α) / (b + β)) := by
  simp only [pupilAdd_def]
  field_simp [hs]

/-- **Section 5, 1-homogeneity of `⊙`** (`Fractions.tex`, lines 481–482):
`pupilAdd (t * a) b (t * α) β = t * pupilAdd a b α β`. -/
theorem pupilAdd_diag_scale (t a b α β : K) :
    pupilAdd (t * a) b (t * α) β = t * pupilAdd a b α β := by
  simp only [pupilAdd_def]
  ring

/-- **Section 5, scaling of `⊕`** (`Fractions.tex`, lines 485–488): for `s ≠ 0`,
`dualAddFirst (s * a) b (t * α) β = s * ((a + β * (t / s) * α + (1 / s) * b) / (b + β))`. -/
theorem dualAddFirst_scale {s : K} (hs : s ≠ 0) (t a b α β : K) :
    dualAddFirst (s * a) b (t * α) β =
      s * ((a + β * (t / s) * α + (1 / s) * b) / (b + β)) := by
  simp only [dualAddFirst_def]
  field_simp [hs]

/-- **Section 5, diagonal scaling of `⊕`** (`Fractions.tex`, line 489): for `t ≠ 0`,
`dualAddFirst (t * a) b (t * α) β = t * ((a + β * α + (1 / t) * b) / (b + β))`. -/
theorem dualAddFirst_diag_scale {t : K} (ht : t ≠ 0) (a b α β : K) :
    dualAddFirst (t * a) b (t * α) β =
      t * ((a + β * α + (1 / t) * b) / (b + β)) := by
  simpa [div_self ht] using dualAddFirst_scale ht t a b α β

/-- **Section 5, non-homogeneity of `⊕`** (`Fractions.tex`, line 490): over `ℝ`,
`dualAddFirst (2 * 0) 1 (2 * 0) 1 ≠ 2 * dualAddFirst 0 1 0 1`. -/
theorem dualAddFirst_not_homogeneous :
    dualAddFirst ((2 : ℝ) * 0) 1 (2 * 0) 1 ≠ 2 * dualAddFirst 0 1 0 1 := by
  simp only [dualAddFirst_def]
  norm_num

/-- **Section 5, scaling of `⊞`** (`Fractions.tex`, lines 493–496): for `s ≠ 0`,
`dualAddSecond (s * a) b (t * α) β =
  s ^ 2 * (((a + (1 / s) * β) * ((t / s) * α + (1 / s) * b)) / (b + β))`. -/
theorem dualAddSecond_scale {s : K} (hs : s ≠ 0) (t a b α β : K) :
    dualAddSecond (s * a) b (t * α) β =
      s ^ 2 * (((a + (1 / s) * β) * ((t / s) * α + (1 / s) * b)) / (b + β)) := by
  simp only [dualAddSecond_def]
  field_simp [hs]

/-- **Section 5, diagonal scaling of `⊞`** (`Fractions.tex`, lines 497–498): for `t ≠ 0`,
`dualAddSecond (t * a) b (t * α) β =
  t ^ 2 * (((a + (1 / t) * β) * (α + (1 / t) * b)) / (b + β))`. -/
theorem dualAddSecond_diag_scale {t : K} (ht : t ≠ 0) (a b α β : K) :
    dualAddSecond (t * a) b (t * α) β =
      t ^ 2 * (((a + (1 / t) * β) * (α + (1 / t) * b)) / (b + β)) := by
  simpa [div_self ht] using dualAddSecond_scale ht t a b α β

/-- **Section 5, non-homogeneity of `⊞`** (`Fractions.tex`, line 499): over `ℝ`,
`dualAddSecond (2 * 0) 1 (2 * 0) 1 ≠ 2 * dualAddSecond 0 1 0 1`. -/
theorem dualAddSecond_not_homogeneous :
    dualAddSecond ((2 : ℝ) * 0) 1 (2 * 0) 1 ≠ 2 * dualAddSecond 0 1 0 1 := by
  simp only [dualAddSecond_def]
  norm_num

end Homogeneity

section WellDefinedness

variable {K : Type*} [Field K]

/-- **Section 6.1, Remark** (`Fractions.tex`, lines 518–528): classical fraction addition is
well-defined under independent nonzero scalings `(a, b) ↦ (s a, s b)` and `(α, β) ↦ (t α, t β)`. -/
theorem fracAdd_wellDefined {s t : K} (hs : s ≠ 0) (ht : t ≠ 0) (a b α β : K) :
    fracAdd (s * a) (s * b) (t * α) (t * β) = fracAdd a b α β := by
  simp only [fracAdd_def]
  have hnum : (s * a) * (t * β) + (t * α) * (s * b) = (s * t) * (a * β + α * b) := by ring
  have hden : (s * b) * (t * β) = (s * t) * (b * β) := by ring
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (mul_ne_zero hs ht)

/-- **Section 6.2, Remark** (`Fractions.tex`, lines 533–541): classical fraction multiplication is
well-defined under independent nonzero scalings `(a, b) ↦ (s a, s b)` and `(α, β) ↦ (t α, t β)`. -/
theorem fracMul_wellDefined {s t : K} (hs : s ≠ 0) (ht : t ≠ 0) (a b α β : K) :
    fracMul (s * a) (s * b) (t * α) (t * β) = fracMul a b α β := by
  simp only [fracMul_def]
  have hnum : (s * a) * (t * α) = (s * t) * (a * α) := by ring
  have hden : (s * b) * (t * β) = (s * t) * (b * β) := by ring
  rw [hnum, hden]
  exact mul_div_mul_left _ _ (mul_ne_zero hs ht)

/-- **Section 6.3, sign-convention example** (`Fractions.tex`, lines 550–555): over `ℝ`,
`dualAddFirst 1 2 (-1) 2 = 1 / 4`, whereas replacing `-1 / 2` by `1 / (-2)` gives denominator
`2 + (-2) = 0`. -/
theorem dualAddFirst_sign_example :
    dualAddFirst (1 : ℝ) 2 (-1) 2 = 1 / 4 ∧ (2 : ℝ) + (-2) = 0 := by
  constructor
  · simp only [dualAddFirst_def]
    norm_num
  · norm_num

/-- **Section 6.3, Remark (repaired)** (`Fractions.tex`, lines 563–572): for `b + β ≠ 0` and
`s * b + t * β ≠ 0`, `dualAddFirst (s * a) (s * b) (t * α) (t * β) = dualAddFirst a b α β` if and
only if `s * β * (α * b - a - b) + t * (β * (a + b) + α * β ^ 2) = t ^ 2 * α * β * (b + β)`. -/
theorem dualAddFirst_scale_invariant_iff {a b α β s t : K} (hbβ : b + β ≠ 0)
    (hst : s * b + t * β ≠ 0) :
    dualAddFirst (s * a) (s * b) (t * α) (t * β) = dualAddFirst a b α β ↔
      s * β * (α * b - a - b) + t * (β * (a + b) + α * β ^ 2) =
        t ^ 2 * α * β * (b + β) := by
  simp only [dualAddFirst_def]
  rw [div_eq_div_iff hst hbβ]
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- **Section 6.3, universal scaling invariance characterization (repaired)** (`Fractions.tex`,
lines 584–619): over `ℝ`, for `β ≠ 0` and `b + β ≠ 0`,
`dualAddFirst (s * a) (s * b) (t * α) (t * β) = dualAddFirst a b α β` holds for all `s, t ≠ 0`
with `s * b + t * β ≠ 0` if and only if `α = 0` and `a = -b`. -/
theorem dualAddFirst_wellDefined_forall_iff {a b α β : ℝ} (hβ : β ≠ 0) (hbβ : b + β ≠ 0) :
    (∀ s t : ℝ, s ≠ 0 → t ≠ 0 → s * b + t * β ≠ 0 →
      dualAddFirst (s * a) (s * b) (t * α) (t * β) = dualAddFirst a b α β) ↔
    α = 0 ∧ a = -b := by
  constructor
  · intro h
    have hex : ∃ t₁ t₂ : ℝ, t₁ ≠ 0 ∧ t₂ ≠ 0 ∧ t₁ ≠ t₂ ∧
        1 * b + t₁ * β ≠ 0 ∧ 1 * b + t₂ * β ≠ 0 := by
      by_cases h2 : b + 2 * β = 0
      · refine ⟨1, 3, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
        · simpa using hbβ
        · intro h3
          have : β = 0 := by linarith
          exact hβ this
      · refine ⟨1, 2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
        · simpa using hbβ
        · simpa using h2
    rcases hex with ⟨t₁, t₂, ht₁0, ht₂0, ht₁₂, hst₁, hst₂⟩
    have eq₁ := (dualAddFirst_scale_invariant_iff hbβ hst₁).mp
      (h 1 t₁ one_ne_zero ht₁0 hst₁)
    have eq₂ := (dualAddFirst_scale_invariant_iff hbβ hst₂).mp
      (h 1 t₂ one_ne_zero ht₂0 hst₂)
    have hdiff :
        (t₁ - t₂) * ((β * (a + b) + α * β ^ 2) - (t₁ + t₂) * α * β * (b + β)) = 0 := by
      linear_combination eq₁ - eq₂
    have ht₁₂' : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr ht₁₂
    have hlin : (β * (a + b) + α * β ^ 2) - (t₁ + t₂) * α * β * (b + β) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left ht₁₂'
    have hex₃ : ∃ t₃ : ℝ, t₃ ≠ 0 ∧ t₃ ≠ t₁ ∧ t₃ ≠ t₂ ∧ 1 * b + t₃ * β ≠ 0 := by
      obtain ⟨t₃, ht₃⟩ := Infinite.exists_notMem_finset ({0, t₁, t₂, -b / β} : Finset ℝ)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht₃
      refine ⟨t₃, ht₃.1, ht₃.2.1, ht₃.2.2.1, ?_⟩
      intro h0
      apply ht₃.2.2.2
      field_simp [hβ]
      linarith
    rcases hex₃ with ⟨t₃, ht₃0, ht₁₃, _, hst₃⟩
    have eq₃ := (dualAddFirst_scale_invariant_iff hbβ hst₃).mp
      (h 1 t₃ one_ne_zero ht₃0 hst₃)
    have hdiff₃ :
        (t₁ - t₃) * ((β * (a + b) + α * β ^ 2) - (t₁ + t₃) * α * β * (b + β)) = 0 := by
      linear_combination eq₁ - eq₃
    have hlin₃ : (β * (a + b) + α * β ^ 2) - (t₁ + t₃) * α * β * (b + β) = 0 :=
      (mul_eq_zero.mp hdiff₃).resolve_left (sub_ne_zero.mpr (Ne.symm ht₁₃))
    have ht₂₃ : ∃ t₄ : ℝ, t₄ ≠ 0 ∧ t₄ ≠ t₁ ∧ t₄ ≠ t₂ ∧ t₄ ≠ t₃ ∧ 1 * b + t₄ * β ≠ 0 := by
      obtain ⟨t₄, ht₄⟩ := Infinite.exists_notMem_finset ({0, t₁, t₂, t₃, -b / β} : Finset ℝ)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht₄
      refine ⟨t₄, ht₄.1, ht₄.2.1, ht₄.2.2.1, ht₄.2.2.2.1, ?_⟩
      intro h0
      apply ht₄.2.2.2.2
      field_simp [hβ]
      linarith
    rcases ht₂₃ with ⟨t₄, ht₄0, ht₁₄, _, ht₃₄, hst₄⟩
    have eq₄ := (dualAddFirst_scale_invariant_iff hbβ hst₄).mp
      (h 1 t₄ one_ne_zero ht₄0 hst₄)
    have hdiff₄ :
        (t₁ - t₄) * ((β * (a + b) + α * β ^ 2) - (t₁ + t₄) * α * β * (b + β)) = 0 := by
      linear_combination eq₁ - eq₄
    have hlin₄ : (β * (a + b) + α * β ^ 2) - (t₁ + t₄) * α * β * (b + β) = 0 :=
      (mul_eq_zero.mp hdiff₄).resolve_left (sub_ne_zero.mpr (Ne.symm ht₁₄))
    have hquad' : (t₃ - t₄) * (α * β * (b + β)) = 0 := by
      linear_combination -hlin₃ + hlin₄
    have hαβb : α * β * (b + β) = 0 :=
      (mul_eq_zero.mp hquad').resolve_left (sub_ne_zero.mpr (Ne.symm ht₃₄))
    have hα : α = 0 := by
      have := (mul_eq_zero.mp hαβb).resolve_right hbβ
      exact (mul_eq_zero.mp this).resolve_right hβ
    have hab0 : β * (a + b) = 0 := by
      rw [hα] at hlin
      linear_combination hlin
    have ha : a = -b := by
      have := (mul_eq_zero.mp hab0).resolve_left hβ
      exact eq_neg_iff_add_eq_zero.mpr this
    exact ⟨hα, ha⟩
  · rintro ⟨rfl, rfl⟩ s t _ _ hst
    rw [dualAddFirst_scale_invariant_iff hbβ hst]
    ring

/-- **Section 6.4, Remark (repaired)** (`Fractions.tex`, lines 637–646): for `b + β ≠ 0` and
`s * b + t * β ≠ 0`, `dualAddSecond (s * a) (s * b) (t * α) (t * β) = dualAddSecond a b α β` if
and only if
`s * (a * α * b + a * b ^ 2 + α * b * β + b ^ 2 * β) +
  t * (a * α * β + a * b * β + α * β ^ 2 + b * β ^ 2) =
  s * t * (a * α * (b + β) + b ^ 2 * β + b * β ^ 2) +
    s ^ 2 * a * b * (b + β) + t ^ 2 * α * β * (b + β)`. -/
theorem dualAddSecond_scale_invariant_iff {a b α β s t : K} (hbβ : b + β ≠ 0)
    (hst : s * b + t * β ≠ 0) :
    dualAddSecond (s * a) (s * b) (t * α) (t * β) = dualAddSecond a b α β ↔
      s * (a * α * b + a * b ^ 2 + α * b * β + b ^ 2 * β) +
        t * (a * α * β + a * b * β + α * β ^ 2 + b * β ^ 2) =
      s * t * (a * α * (b + β) + b ^ 2 * β + b * β ^ 2) +
        s ^ 2 * a * b * (b + β) + t ^ 2 * α * β * (b + β) := by
  simp only [dualAddSecond_def]
  rw [div_eq_div_iff hst hbβ]
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

/-- **Section 6.5, Remark** (`Fractions.tex`, lines 656–665): for `b + β ≠ 0` and
`s * b + t * β ≠ 0`, `pupilAdd (s * a) (s * b) (t * α) (t * β) = pupilAdd a b α β` if and only if
`(s - t) * (a * β - α * b) = 0`. -/
theorem pupilAdd_scale_invariant_iff {a b α β s t : K} (hbβ : b + β ≠ 0)
    (hst : s * b + t * β ≠ 0) :
    pupilAdd (s * a) (s * b) (t * α) (t * β) = pupilAdd a b α β ↔
      (s - t) * (a * β - α * b) = 0 := by
  simp only [pupilAdd_def]
  rw [div_eq_div_iff hst hbβ]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- **Section 6.5, diagonal well-definedness of `⊙`** (`Fractions.tex`, line 680): scaling both
fraction representations by the same nonzero scalar `t` preserves `pupilAdd`. -/
theorem pupilAdd_diag_wellDefined {t : K} (ht : t ≠ 0) (a b α β : K) :
    pupilAdd (t * a) (t * b) (t * α) (t * β) = pupilAdd a b α β := by
  simp only [pupilAdd_def]
  have hnum : t * a + t * α = t * (a + α) := by ring
  have hden : t * b + t * β = t * (b + β) := by ring
  rw [hnum, hden]
  exact mul_div_mul_left _ _ ht

/-- **Section 6.5, universal well-definedness of `⊙` on equal fractions** (`Fractions.tex`,
lines 652–654 and 681–684): over `ℝ`, for `b ≠ 0`, `β ≠ 0`, and `b + β ≠ 0`,
`pupilAdd (s * a) (s * b) (t * α) (t * β) = pupilAdd a b α β` holds for all `s, t ≠ 0` with
`s * b + t * β ≠ 0` if and only if `a / b = α / β`. -/
theorem pupilAdd_wellDefined_forall_iff {a b α β : ℝ} (hb : b ≠ 0) (hβ : β ≠ 0)
    (hbβ : b + β ≠ 0) :
    (∀ s t : ℝ, s ≠ 0 → t ≠ 0 → s * b + t * β ≠ 0 →
      pupilAdd (s * a) (s * b) (t * α) (t * β) = pupilAdd a b α β) ↔
    a / b = α / β := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1, -b / β} : Finset ℝ)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    have hst : 1 * b + t * β ≠ 0 := by
      intro h0
      apply ht.2.2
      field_simp [hβ]
      linarith
    have hinv := (pupilAdd_scale_invariant_iff hbβ hst).mp (h 1 t one_ne_zero ht.1 hst)
    have h1t : (1 : ℝ) - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht.2.1)
    have hcross : a * β - α * b = 0 := (mul_eq_zero.mp hinv).resolve_left h1t
    rw [div_eq_div_iff hb hβ]
    linarith
  · intro heq s t _ _ hst
    rw [pupilAdd_scale_invariant_iff hbβ hst]
    rw [div_eq_div_iff hb hβ] at heq
    rw [sub_eq_zero.mpr heq, mul_zero]

end WellDefinedness

section ErrataCounterexamples

/-- **Erratum 1 (`Fractions.tex`, Section 1, lines 134–145)**:
`dualAddSecond` commutes unconditionally (even when `b = β = 1` and `a ≠ α`, where
`a(b - 1) - b = α(β - 1) - β` holds identically), whereas the source's condition
`α + β(α - 1) = a + b(a - 1)` for `⊕` fails at `(0, 1, 1, 1)` despite
`dualAddFirst 0 1 1 1 = dualAddFirst 1 1 0 1`, and `⊕` commutes at `a = α = 1`
for `b = 1 ≠ 2 = β`. -/
theorem erratum_sec1_commutativity_counterexample :
    dualAddSecond (0 : ℝ) 1 1 1 = dualAddSecond 1 1 0 1 ∧
      (0 : ℝ) * (1 - 1) - 1 = 1 * (1 - 1) - 1 ∧
      dualAddFirst (0 : ℝ) 1 1 1 = dualAddFirst 1 1 0 1 ∧
      (1 : ℝ) + 1 * (1 - 1) ≠ 0 + 1 * (0 - 1) ∧
      dualAddFirst (1 : ℝ) 1 1 2 = dualAddFirst 1 2 1 1 := by
  simp only [dualAddSecond_def, dualAddFirst_def]
  norm_num

/-- **Erratum 2 (`Fractions.tex`, Section 1, lines 147–152)**:
at `(b, β) = (1, 1)`, `(0 / 1) ⊞ (0 / 1) = 1 / 2 ≠ 1 = harmonicMean 1 1`. -/
theorem erratum_sec1_harmonic_mean_counterexample :
    dualAddSecond (0 : ℝ) 1 0 1 ≠ harmonicMean 1 1 := by
  rw [dualAddSecond_def, harmonicMean_def]
  norm_num

/-- **Erratum 3 (`Fractions.tex`, Section 2.2, Proposition 5, lines 386–392)**:
at `(a, b, α, β) = (1, 1, -2, 1)` (with `b * β ≠ 0` and `b + β ≠ 0`), the source polynomial
`b^2 (a + β) + β^2 (b + α) + α β b + a b β` vanishes, whereas
`fracMul 1 1 (-2) 1 = -2 ≠ -1 = dualAddSecond 1 1 (-2) 1`. -/
theorem erratum_sec2_prop5_counterexample :
    (1 : ℝ) ^ 2 * (1 + 1) + 1 ^ 2 * (1 + (-2)) + (-2) * 1 * 1 + 1 * 1 * 1 = 0 ∧
      fracMul (1 : ℝ) 1 (-2) 1 ≠ dualAddSecond 1 1 (-2) 1 := by
  simp only [fracMul_def, dualAddSecond_def]
  norm_num

/-- **Erratum 4 (`Fractions.tex`, Section 2.2, Proposition 6, lines 396–405)**:
at `(a, b, α, β) = (2, 1, 3, 2)` (with `b * β ≠ 0` and `b + β ≠ 0`),
`fracMul 2 1 3 2 = 3 = dualAddFirst 2 1 3 2`, whereas
`a b (α - β) + α β (a - b) = 8 ≠ 4 = (β b)^2`. -/
theorem erratum_sec2_prop6_counterexample :
    fracMul (2 : ℝ) 1 3 2 = dualAddFirst 2 1 3 2 ∧
      (2 : ℝ) * 1 * (3 - 2) + 3 * 2 * (2 - 1) ≠ (2 * 1) ^ 2 := by
  simp only [fracMul_def, dualAddFirst_def]
  norm_num

/-- **Erratum 5 (`Fractions.tex`, Section 4, Theorem `\label{linDependence}`, item 3, line 445)**:
at `(a, b, α, β, lam) = (0, 1, 2, 1, 2) : ℂ` (with `lam ∉ {0, 1}` and `b, β, b + β ≠ 0`),
the source polynomial `a b β (1 - lam) + a β^2 + α β b (1 - β) + b^2 (α - lam β)` vanishes,
whereas `fracAdd 0 1 2 1 = 2 ≠ 3 = 2 * dualAddSecond 0 1 2 1`. -/
theorem erratum_sec4_thm1_item3_counterexample :
    (0 : ℂ) * 1 * 1 * (1 - 2) + 0 * 1 ^ 2 + 2 * 1 * 1 * (1 - 1) + 1 ^ 2 * (2 - 2 * 1) = 0 ∧
      fracAdd (0 : ℂ) 1 2 1 ≠ 2 * dualAddSecond 0 1 2 1 := by
  simp only [fracAdd_def, dualAddSecond_def]
  norm_num

/-- **Erratum 6 (`Fractions.tex`, Section 5, lines 493–498)**:
at `(a, b, α, β, s, t) = (0, 1, 0, 1, 2, 2) : ℝ`,
`dualAddSecond (2 * 0) 1 (2 * 0) 1 = 1 / 2 ≠ 1 / 4 =
  2 * (((0 + (1 / 2) * 1) * (0 + (1 / 2) * 1)) / (1 + 1))`. -/
theorem erratum_sec5_dualAddSecond_scale_counterexample :
    dualAddSecond ((2 : ℝ) * 0) 1 (2 * 0) 1 ≠
      2 * (((0 + (1 / 2 : ℝ) * 1) * (0 + (1 / 2 : ℝ) * 1)) / (1 + 1)) := by
  simp only [dualAddSecond_def]
  norm_num

/-- **Erratum 7 (`Fractions.tex`, Section 6.3, Remark, lines 563–572)**:
at `(a, b, α, β, s, t) = (0, 2, 0, 1, 1, 1) : ℝ` (with `b, β, b + β, s, t, s b + t β ≠ 0`),
`dualAddFirst (1 * 0) (1 * 2) (1 * 0) (1 * 1) = dualAddFirst 0 2 0 1`, whereas the source
equation `s (α b (1 + β) - a (b + β) + b^2) + t (b (β - α) + α β^2) = t^2 α β (1 + β)` fails
(`6 ≠ 0`). -/
theorem erratum_sec6_3_dualAddFirst_wd_counterexample :
    dualAddFirst ((1 : ℝ) * 0) (1 * 2) (1 * 0) (1 * 1) = dualAddFirst 0 2 0 1 ∧
      (1 : ℝ) * (0 * 2 * (1 + 1) - 0 * (2 + 1) + 2 ^ 2) + 1 * (2 * (1 - 0) + 0 * 1 ^ 2) ≠
        1 ^ 2 * 0 * 1 * (1 + 1) := by
  simp only [dualAddFirst_def]
  norm_num

/-- **Erratum 8 (`Fractions.tex`, Section 6.4, Remark, lines 637–646)**:
at `(a, b, α, β, s, t) = (0, 2, 1, 1, 1, 1) : ℝ` (with `b, β, b + β, s, t, s b + t β ≠ 0`),
`dualAddSecond (1 * 0) (1 * 2) (1 * 1) (1 * 1) = dualAddSecond 0 2 1 1`, whereas the source
equation fails (`10 ≠ 12`). -/
theorem erratum_sec6_4_dualAddSecond_wd_counterexample :
    dualAddSecond ((1 : ℝ) * 0) (1 * 2) (1 * 1) (1 * 1) = dualAddSecond 0 2 1 1 ∧
      (1 : ℝ) * (0 * 1 * 2 + 0 * 2 * 1 + 0 * 2 ^ 2 + 1 * 2 ^ 2) +
          1 * (0 * 1 * 1 + 0 * 2 * 1 + 1 * 2 ^ 2 + 2 * 1 ^ 2) ≠
        1 * 1 * (0 * 1 * (2 + 1) + 2 ^ 2 * 1 + 2 * 1 ^ 2) +
          1 ^ 2 * 0 * 2 * (2 + 1) + 1 ^ 2 * 1 * 1 * (2 + 1) := by
  simp only [dualAddSecond_def]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2211_12844
