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
import Mathlib.Tactic.Ring

/-!
# Kernel (`λ = 0`) and Linear Dependence (`λ ∉ {0, 1}`) Relations

Formalizes Section 3 (`\section{The case \lambda=0}`) and Section 4
(`\section{Linear dependence - \lambda \notin \{0,1\}}`) of Martin Himmel,
*A Class of Fractions adding how Pupils wish* (`arXiv:2211.12844v1`).

## Main declarations

- Section 3 (`λ = 0` theorem):
  - `Papers.arxiv_2211_12844.fracAdd_eq_zero_iff` (item (i))
  - `Papers.arxiv_2211_12844.fracMul_eq_zero_iff` (item (ii))
  - `Papers.arxiv_2211_12844.dualAddFirst_eq_zero_iff` and
    `Papers.arxiv_2211_12844.dualAddFirst_eq_zero_line_iff` (item (iii))
  - `Papers.arxiv_2211_12844.dualAddSecond_eq_zero_iff` (item (iv))
- Section 4 (Theorem 2, for `λ ∉ {0, 1}`):
  - `Papers.arxiv_2211_12844.fracAdd_eq_smul_pupilAdd_iff` (item 1)
  - `Papers.arxiv_2211_12844.fracAdd_eq_smul_fracMul_iff` (item 2)
  - `Papers.arxiv_2211_12844.fracAdd_eq_smul_dualAddSecond_iff` (item 3, repaired)
  - `Papers.arxiv_2211_12844.fracMul_eq_smul_pupilAdd_iff` (item 4)
  - `Papers.arxiv_2211_12844.fracMul_eq_smul_dualAddSecond_iff` (item 5)
  - `Papers.arxiv_2211_12844.fracMul_eq_smul_dualAddFirst_iff` (item 6)
  - `Papers.arxiv_2211_12844.linDependence_complex`: bundled `ℂ` specialization for
    `λ ∈ ℂ \ {0, 1}`.

## Source correspondence

- `Fractions.tex`, Section 3 (Theorem 1 on `λ = 0`, lines 410–422) and Section 4 (Theorem 2,
  lines 436–454).
- For Section 4, Theorem 2, item 3 (line 445), `fracAdd_eq_smul_dualAddSecond_iff` proves the
  exact repaired equivalence
  `a * b * β + a * β ^ 2 + α * b ^ 2 + α * b * β = λ * b * β * (a + β) * (α + b)`; see
  `Papers/arxiv_2211_12844/README.md` (`## Formalization Notes`, item 5) for details and a
  counterexample.
-/

@[expose] public section

namespace Papers.arxiv_2211_12844

section KernelAndLinearDependence

variable {K : Type*} [Field K]

/-- **Section 3, Theorem (i)** (`Fractions.tex`, line 414): for `b ≠ 0` and `β ≠ 0`,
`fracAdd a b α β = 0` if and only if `α / β = -(a / b)`. -/
theorem fracAdd_eq_zero_iff {a b α β : K} (hb : b ≠ 0) (hβ : β ≠ 0) :
    fracAdd a b α β = 0 ↔ α / β = -(a / b) := by
  rw [fracAdd_eq_div_add_div hb hβ, add_eq_zero_iff_eq_neg']

/-- **Section 3, Theorem (ii)** (`Fractions.tex`, line 416): for `b ≠ 0` and `β ≠ 0`,
`fracMul a b α β = 0` if and only if `a / b = 0` or `α / β = 0`. -/
theorem fracMul_eq_zero_iff (a b α β : K) :
    fracMul a b α β = 0 ↔ a / b = 0 ∨ α / β = 0 := by
  rw [fracMul_eq_div_mul_div, mul_eq_zero]

/-- **Section 3, Theorem (iii), numerator form** (`Fractions.tex`, line 418): for `b + β ≠ 0`,
`dualAddFirst a b α β = 0` if and only if `a + β * α + b = 0`. -/
theorem dualAddFirst_eq_zero_iff {a b α β : K} (hbβ : b + β ≠ 0) :
    dualAddFirst a b α β = 0 ↔ a + β * α + b = 0 := by
  simp only [dualAddFirst_def, div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right hbβ, fun h ↦ Or.inl h⟩

/-- **Section 3, Theorem (iii), affine-line form** (`Fractions.tex`, line 418): for `b ≠ 0`,
`β ≠ 0`, and `b + β ≠ 0`, `dualAddFirst a b α β = 0` if and only if
`α / β = -(b / β ^ 2) * (a / b) - b / β ^ 2`. -/
theorem dualAddFirst_eq_zero_line_iff {a b α β : K} (hb : b ≠ 0) (hβ : β ≠ 0) (hbβ : b + β ≠ 0) :
    dualAddFirst a b α β = 0 ↔ α / β = -(b / β ^ 2) * (a / b) - b / β ^ 2 := by
  rw [dualAddFirst_eq_zero_iff hbβ]
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  constructor
  · intro h
    field_simp [hb, hβ, hβ2]
    linear_combination h
  · intro h
    have hmul := congrArg (· * (b * β ^ 2)) h
    field_simp [hb, hβ, hβ2] at hmul
    linear_combination hmul

/-- **Section 3, Theorem (iv)** (`Fractions.tex`, line 420): for `b + β ≠ 0`,
`dualAddSecond a b α β = 0` if and only if `a = -β` or `α = -b`. -/
theorem dualAddSecond_eq_zero_iff {a b α β : K} (hbβ : b + β ≠ 0) :
    dualAddSecond a b α β = 0 ↔ a = -β ∨ α = -b := by
  simp only [dualAddSecond_def, div_eq_zero_iff, mul_eq_zero]
  rw [or_iff_left hbβ, add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg]

/-- **Section 4, Theorem 2, item 1** (`Fractions.tex`, line 441):
for `b ≠ 0`, `β ≠ 0`, and `b + β ≠ 0`, `fracAdd a b α β = λ * pupilAdd a b α β` if and only if
`(a * b * β + α * β * b) * (1 - λ) + a * β ^ 2 + α * b ^ 2 = 0`. -/
theorem fracAdd_eq_smul_pupilAdd_iff {a b α β : K} (hb : b ≠ 0) (hβ : β ≠ 0) (hbβ : b + β ≠ 0)
    (lam : K) :
    fracAdd a b α β = lam * pupilAdd a b α β ↔
      (a * b * β + α * β * b) * (1 - lam) + a * β ^ 2 + α * b ^ 2 = 0 := by
  have hbβ_mul : b * β ≠ 0 := mul_ne_zero hb hβ
  simp only [fracAdd_def, pupilAdd_def, mul_div_assoc']
  rw [div_eq_div_iff hbβ_mul hbβ]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- **Section 4, Theorem 2, item 2** (`Fractions.tex`, line 443):
for `b ≠ 0`, `β ≠ 0`, and `lam ≠ 0`, `fracAdd a b α β = lam * fracMul a b α β` if and only if
`a / b ≠ 1 / lam` and `α / β = (a / b) / (lam * (a / b) - 1)`. -/
theorem fracAdd_eq_smul_fracMul_iff {a b α β lam : K} (hb : b ≠ 0) (hβ : β ≠ 0)
    (hlam : lam ≠ 0) :
    fracAdd a b α β = lam * fracMul a b α β ↔
      a / b ≠ 1 / lam ∧ α / β = (a / b) / (lam * (a / b) - 1) := by
  rw [fracAdd_eq_div_add_div hb hβ, fracMul_eq_div_mul_div]
  set x := a / b
  set y := α / β
  constructor
  · intro h
    have hx : x ≠ 1 / lam := by
      intro hx1
      have hlamx : lam * x = 1 := by
        rw [hx1]
        exact mul_one_div_cancel hlam
      have h1 : x = 0 := by
        linear_combination h + y * hlamx
      rw [hx1] at h1
      exact one_div_ne_zero hlam h1
    have hden : lam * x - 1 ≠ 0 := by
      intro h0
      apply hx
      rw [eq_div_iff hlam]
      linear_combination h0
    refine ⟨hx, ?_⟩
    rw [eq_div_iff hden]
    linear_combination -h
  · rintro ⟨hx, hy⟩
    have hden : lam * x - 1 ≠ 0 := by
      intro h0
      apply hx
      rw [eq_div_iff hlam]
      linear_combination h0
    rw [eq_div_iff hden] at hy
    linear_combination -hy

/-- **Section 4, Theorem 2, item 3 (repaired)** (`Fractions.tex`,
line 445): for `b ≠ 0`, `β ≠ 0`, and `b + β ≠ 0`, `fracAdd a b α β = lam * dualAddSecond a b α β`
if and only if `a * b * β + a * β ^ 2 + α * b ^ 2 + α * b * β = lam * b * β * (a + β) * (α + b)`. -/
theorem fracAdd_eq_smul_dualAddSecond_iff {a b α β : K} (hb : b ≠ 0) (hβ : β ≠ 0)
    (hbβ : b + β ≠ 0) (lam : K) :
    fracAdd a b α β = lam * dualAddSecond a b α β ↔
      a * b * β + a * β ^ 2 + α * b ^ 2 + α * b * β =
        lam * b * β * (a + β) * (α + b) := by
  have hbβ_mul : b * β ≠ 0 := mul_ne_zero hb hβ
  simp only [fracAdd_def, dualAddSecond_def, mul_div_assoc']
  rw [div_eq_div_iff hbβ_mul hbβ]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- **Section 4, Theorem 2, item 4** (`Fractions.tex`, line 448):
for `b ≠ 0`, `β ≠ 0`, and `b + β ≠ 0`, `fracMul a b α β = lam * pupilAdd a b α β` if and only if
`a * b * (α - lam * β) + α * β * (a - lam * b) = 0`. -/
theorem fracMul_eq_smul_pupilAdd_iff {a b α β : K} (hb : b ≠ 0) (hβ : β ≠ 0) (hbβ : b + β ≠ 0)
    (lam : K) :
    fracMul a b α β = lam * pupilAdd a b α β ↔
      a * b * (α - lam * β) + α * β * (a - lam * b) = 0 := by
  have hbβ_mul : b * β ≠ 0 := mul_ne_zero hb hβ
  simp only [fracMul_def, pupilAdd_def, mul_div_assoc']
  rw [div_eq_div_iff hbβ_mul hbβ]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- **Section 4, Theorem 2, item 5 (polynomial form)** (`Fractions.tex`,
line 450): for `b ≠ 0`, `β ≠ 0`, and `b + β ≠ 0`, `fracMul a b α β = lam * dualAddSecond a b α β`
if and only if `a * α * (b + β) = lam * b * β * (a + β) * (α + b)`. -/
theorem fracMul_eq_smul_dualAddSecond_poly_iff {a b α β : K} (hb : b ≠ 0) (hβ : β ≠ 0)
    (hbβ : b + β ≠ 0) (lam : K) :
    fracMul a b α β = lam * dualAddSecond a b α β ↔
      a * α * (b + β) = lam * b * β * (a + β) * (α + b) := by
  have hbβ_mul : b * β ≠ 0 := mul_ne_zero hb hβ
  simp only [fracMul_def, dualAddSecond_def, mul_div_assoc']
  rw [div_eq_div_iff hbβ_mul hbβ]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- **Section 4, Theorem 2, item 5 (rational form)** (`Fractions.tex`,
line 450): when `a ≠ 0`, `b ≠ 0`, `β ≠ 0`, and `b + β ≠ 0`,
`fracMul a b α β = lam * dualAddSecond a b α β` if and only if
`a * α * (b * (1 - lam * β) + β * (1 - lam * (b * β / a))) -
  lam * (a * b ^ 2 * β + (b * β) ^ 2) = 0`. -/
theorem fracMul_eq_smul_dualAddSecond_iff {a b α β : K} (ha : a ≠ 0) (hb : b ≠ 0) (hβ : β ≠ 0)
    (hbβ : b + β ≠ 0) (lam : K) :
    fracMul a b α β = lam * dualAddSecond a b α β ↔
      a * α * (b * (1 - lam * β) + β * (1 - lam * (b * β / a))) -
        lam * (a * b ^ 2 * β + (b * β) ^ 2) = 0 := by
  rw [fracMul_eq_smul_dualAddSecond_poly_iff hb hβ hbβ lam]
  have hid :
      a * α * (b * (1 - lam * β) + β * (1 - lam * (b * β / a))) -
        lam * (a * b ^ 2 * β + (b * β) ^ 2) =
      a * α * (b + β) - lam * b * β * (a + β) * (α + b) := by
    have hcancel : a * α * (β * (lam * (b * β / a))) = α * β ^ 2 * b * lam := by
      calc
        a * α * (β * (lam * (b * β / a))) = (a * (b * β / a)) * (α * β * lam) := by ring
        _ = (b * β) * (α * β * lam) := by rw [mul_div_cancel₀ _ ha]
        _ = α * β ^ 2 * b * lam := by ring
    calc
      a * α * (b * (1 - lam * β) + β * (1 - lam * (b * β / a))) -
          lam * (a * b ^ 2 * β + (b * β) ^ 2)
        = a * α * (b + β) - a * α * b * lam * β - a * α * (β * (lam * (b * β / a))) -
            lam * (a * b ^ 2 * β + (b * β) ^ 2) := by ring
      _ = a * α * (b + β) - a * α * b * lam * β - α * β ^ 2 * b * lam -
            lam * (a * b ^ 2 * β + (b * β) ^ 2) := by rw [hcancel]
      _ = a * α * (b + β) - lam * b * β * (a + β) * (α + b) := by ring
  rw [hid, sub_eq_zero]

/-- **Section 4, Theorem 2, item 6** (`Fractions.tex`, line 452):
for `b ≠ 0`, `β ≠ 0`, and `b + β ≠ 0`, `fracMul a b α β = lam * dualAddFirst a b α β` if and only if
`a * b * (α - lam * β) + α * β * (a - lam * b * β) = lam * b ^ 2 * β`. -/
theorem fracMul_eq_smul_dualAddFirst_iff {a b α β : K} (hb : b ≠ 0) (hβ : β ≠ 0) (hbβ : b + β ≠ 0)
    (lam : K) :
    fracMul a b α β = lam * dualAddFirst a b α β ↔
      a * b * (α - lam * β) + α * β * (a - lam * b * β) = lam * b ^ 2 * β := by
  have hbβ_mul : b * β ≠ 0 := mul_ne_zero hb hβ
  simp only [fracMul_def, dualAddFirst_def, mul_div_assoc']
  rw [div_eq_div_iff hbβ_mul hbβ]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- **Section 4, Theorem 2** (`Fractions.tex`, lines 436–454):
complete 6-part linear-dependence characterization over `ℂ` for `lam ∈ ℂ \ {0, 1}` (assuming
nonzero denominators `b, β, b + β` and `a ≠ 0` in part 5). -/
theorem linDependence_complex {a b α β lam : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hβ : β ≠ 0)
    (hbβ : b + β ≠ 0) (hlam : lam ∈ (Set.univ \ ({0, 1} : Set ℂ))) :
    (fracAdd a b α β = lam * pupilAdd a b α β ↔
      (a * b * β + α * β * b) * (1 - lam) + a * β ^ 2 + α * b ^ 2 = 0) ∧
    (fracAdd a b α β = lam * fracMul a b α β ↔
      a / b ≠ 1 / lam ∧ α / β = (a / b) / (lam * (a / b) - 1)) ∧
    (fracAdd a b α β = lam * dualAddSecond a b α β ↔
      a * b * β + a * β ^ 2 + α * b ^ 2 + α * b * β =
        lam * b * β * (a + β) * (α + b)) ∧
    (fracMul a b α β = lam * pupilAdd a b α β ↔
      a * b * (α - lam * β) + α * β * (a - lam * b) = 0) ∧
    (fracMul a b α β = lam * dualAddSecond a b α β ↔
      a * α * (b * (1 - lam * β) + β * (1 - lam * (b * β / a))) -
        lam * (a * b ^ 2 * β + (b * β) ^ 2) = 0) ∧
    (fracMul a b α β = lam * dualAddFirst a b α β ↔
      a * b * (α - lam * β) + α * β * (a - lam * b * β) = lam * b ^ 2 * β) := by
  have hlam0 : lam ≠ 0 := by
    intro h0
    apply hlam.2
    simp [h0]
  exact ⟨fracAdd_eq_smul_pupilAdd_iff hb hβ hbβ lam,
    fracAdd_eq_smul_fracMul_iff hb hβ hlam0,
    fracAdd_eq_smul_dualAddSecond_iff hb hβ hbβ lam,
    fracMul_eq_smul_pupilAdd_iff hb hβ hbβ lam,
    fracMul_eq_smul_dualAddSecond_iff ha hb hβ hbβ lam,
    fracMul_eq_smul_dualAddFirst_iff hb hβ hbβ lam⟩

end KernelAndLinearDependence

end Papers.arxiv_2211_12844
