module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinícius S. Borges, Marcio Eisencraft, "A
   filtered Hénon map", arXiv:2211.16964, https://arxiv.org/abs/2211.16964, DOI:
   https://doi.org/10.1016/j.chaos.2022.112865. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16964.MapsAndFilter

/-!
# Fixed Points of the Filtered Hénon Map

Formalization of Section 3.1 (`lines 136–154`, `\subsection{Fixed Points}`) of Vinícius S.
Borges and Marcio Eisencraft, *A filtered Hénon map*
(`CSF-Vinicius-Marcio-Final.tex`, `arXiv:2211.16964`):

1. **Fixed-point characterization**: `mem_fixedPoints_filteredHenonMap_iff` and
   `planeDiag_mem_fixedPoints_iff` reduce fixed points of `filteredHenonMap` to diagonal points
   `(p, p)` satisfying `(c₀ + c₁) ^ 2 * p ^ 2 + (1 - β) * p - α = 0`, yielding invariance under
   transformations preserving `(c₀ + c₁) ^ 2`.
2. **Closed-form coordinates and Vieta identities**: `fixedPointDisc`, `fixedPoint1Coord`
   (`\eqref{eq::pontofixop1}`), `fixedPoint2Coord` (`\eqref{eq::pontofixop2}`), `fixedPoint1`,
   `fixedPoint2`, `degFixedPointCoord`, and `degFixedPoint`, with sign, strict ordering, and Vieta
   identities for `c₀ + c₁ ≠ 0`.
3. **Complete fixed-point classification**: exhaustive classification of
   `Function.fixedPoints (filteredHenonMap α β c₀ c₁)` across `ℝ × ℝ × ℝ × ℝ`, and the sharp
   dichotomy `fixedPoints_filteredHenonMap_paper_iff` at `(paperAlpha, paperBeta)`.
4. **Line 153 discrepancy**: `erratum_line153_single_fixedPoint_nonzero_coeffs` verifies that
   `(c₀, c₁) = (1, -1) ≠ (0, 0)` yields a unique fixed point `planeDiag 2` at
   `(paperAlpha, paperBeta)`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2211_16964`:

* `mem_fixedPoints_filteredHenonMap_iff`, `planeDiag_mem_fixedPoints_iff`,
  `fixedPoints_filteredHenonMap_eq_of_add_sq_eq`.
* `fixedPointDisc`, `fixedPoint1Coord`, `fixedPoint2Coord`, `fixedPoint1`, `fixedPoint2`,
  `degFixedPointCoord`, `degFixedPoint`.
* `fixedPointDisc_neg_neg`, `fixedPoint1Coord_neg_neg`, `fixedPoint2Coord_neg_neg`,
  `fixedPointDisc_eq_of_add_sq_eq`, `fixedPoint1Coord_eq_of_add_sq_eq`,
  `fixedPoint2Coord_eq_of_add_sq_eq`.
* `fixedPointDisc_pos_of_pos`, `fixedPoint1Coord_neg_of_pos`, `fixedPoint2Coord_pos_of_pos`,
  `fixedPoint1Coord_lt_fixedPoint2Coord`, `fixedPoint1Coord_add_fixedPoint2Coord`,
  `fixedPoint1Coord_mul_fixedPoint2Coord`, `two_mul_sq_mul_fixedPoint1Coord_add`,
  `two_mul_sq_mul_fixedPoint2Coord_add`, `fixedPoint1_mem_fixedPoints`,
  `fixedPoint2_mem_fixedPoints`.
* `fixedPoints_filteredHenonMap_eq_pair`, `fixedPoints_filteredHenonMap_eq_empty`,
  `fixedPoints_filteredHenonMap_eq_singleton_of_sum_eq_zero`, `degFixedPoint_paper`,
  `fixedPoints_filteredHenonMap_paper_iff`, `erratum_line153_single_fixedPoint_nonzero_coeffs`.

## Source correspondence

* `CSF-Vinicius-Marcio-Final.tex`, Section 3.1 (`lines 136–154`):
  - Fixed-point quadratic (`lines 138–141`): `mem_fixedPoints_filteredHenonMap_iff`,
    `planeDiag_mem_fixedPoints_iff`.
  - `\eqref{eq::pontofixop1}` (`lines 144–147`): `fixedPoint1Coord`, `fixedPoint1`,
    `fixedPoint1Coord_neg_of_pos`.
  - `\eqref{eq::pontofixop2}` (`lines 149–152`): `fixedPoint2Coord`, `fixedPoint2`,
    `fixedPoint2Coord_pos_of_pos`.
  - Line 153: `fixedPoints_filteredHenonMap_eq_of_add_sq_eq`,
    `fixedPoints_filteredHenonMap_eq_singleton_of_sum_eq_zero`,
    `fixedPoints_filteredHenonMap_paper_iff`, `erratum_line153_single_fixedPoint_nonzero_coeffs`.

## Formalization notes

* Section 3.1 (`line 153`, `arXiv:2211.16964`): the text states that, except for `c₀ = c₁ = 0`,
  there are two fixed points depending only on `(c₀ + c₁)²`, and for `c₀ = c₁ = 0` there is a
  single fixed point `(α / (1 - β), α / (1 - β))`. Since `(c₀ + c₁)²` vanishes along the whole
  line `c₀ + c₁ = 0`, `(c₀, c₁) = (1, -1) ≠ (0, 0)` at `(paperAlpha, paperBeta)` still yields
  only the single fixed point `planeDiag 2` (`erratum_line153_single_fixedPoint_nonzero_coeffs`),
  with the sharp dichotomy proved in `fixedPoints_filteredHenonMap_paper_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2211_16964

/-! ### 1. Fixed-Point Characterization -/

section FixedPointEq

/-- A point `x` is a fixed point of `filteredHenonMap α β c₀ c₁` if and only if it lies on
the diagonal `x 1 = x 0` and `x 0` solves `(c₀ + c₁) ^ 2 * p ^ 2 + (1 - β) * p - α = 0`. -/
theorem mem_fixedPoints_filteredHenonMap_iff {α β c₀ c₁ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ Function.fixedPoints (filteredHenonMap α β c₀ c₁) ↔
      x 1 = x 0 ∧ (c₀ + c₁) ^ 2 * (x 0) ^ 2 + (1 - β) * x 0 - α = 0 := by
  rw [Function.mem_fixedPoints_iff, planeVec_ext, filteredHenonMap_zero, filteredHenonMap_one]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h1.symm, ?_⟩
    rw [← h1] at h0
    have hsq : (c₀ * x 0 + c₁ * x 0) ^ 2 = (c₀ + c₁) ^ 2 * (x 0) ^ 2 := by ring
    linarith
  · rintro ⟨h1, hq⟩
    refine ⟨?_, h1.symm⟩
    rw [h1]
    have hsq : (c₀ * x 0 + c₁ * x 0) ^ 2 = (c₀ + c₁) ^ 2 * (x 0) ^ 2 := by ring
    linarith

/-- A diagonal point `planeDiag p` is a fixed point of `filteredHenonMap α β c₀ c₁` if and only
if `p` satisfies `(c₀ + c₁) ^ 2 * p ^ 2 + (1 - β) * p - α = 0`. -/
theorem planeDiag_mem_fixedPoints_iff {α β c₀ c₁ p : ℝ} :
    planeDiag p ∈ Function.fixedPoints (filteredHenonMap α β c₀ c₁) ↔
      (c₀ + c₁) ^ 2 * p ^ 2 + (1 - β) * p - α = 0 := by
  rw [mem_fixedPoints_filteredHenonMap_iff, planeDiag_zero, planeDiag_one]
  simp

/-- The fixed-point set of `filteredHenonMap α β c₀ c₁` depends on `(c₀, c₁)` only through
`(c₀ + c₁) ^ 2`. -/
theorem fixedPoints_filteredHenonMap_eq_of_add_sq_eq {α β c₀ c₁ c₀' c₁' : ℝ}
    (h : (c₀' + c₁') ^ 2 = (c₀ + c₁) ^ 2) :
    Function.fixedPoints (filteredHenonMap α β c₀' c₁') =
      Function.fixedPoints (filteredHenonMap α β c₀ c₁) := by
  ext x
  simp only [mem_fixedPoints_filteredHenonMap_iff, h]

/-- Negating both filter coefficients preserves the fixed-point set of `filteredHenonMap`. -/
@[simp] theorem fixedPoints_filteredHenonMap_neg_neg (α β c₀ c₁ : ℝ) :
    Function.fixedPoints (filteredHenonMap α β (-c₀) (-c₁)) =
      Function.fixedPoints (filteredHenonMap α β c₀ c₁) := by
  rw [filteredHenonMap_neg]

/-- Swapping `c₀` and `c₁` preserves the fixed-point set of `filteredHenonMap`. -/
theorem fixedPoints_filteredHenonMap_comm (α β c₀ c₁ : ℝ) :
    Function.fixedPoints (filteredHenonMap α β c₁ c₀) =
      Function.fixedPoints (filteredHenonMap α β c₀ c₁) :=
  fixedPoints_filteredHenonMap_eq_of_add_sq_eq (by ring)

end FixedPointEq

/-! ### 2. Closed-Form Coordinates and Coefficient-Sum Invariance -/

section ClosedForms

/-- Discriminant `(1 - β) ^ 2 + 4 * α * (c₀ + c₁) ^ 2` of the filtered Hénon fixed-point
quadratic `(c₀ + c₁) ^ 2 * p ^ 2 + (1 - β) * p - α = 0`. -/
def fixedPointDisc (α β c₀ c₁ : ℝ) : ℝ :=
  (1 - β) ^ 2 + 4 * α * (c₀ + c₁) ^ 2

/-- Definitional unfolding of `fixedPointDisc`. -/
lemma fixedPointDisc_def (α β c₀ c₁ : ℝ) :
    fixedPointDisc α β c₀ c₁ = (1 - β) ^ 2 + 4 * α * (c₀ + c₁) ^ 2 := rfl

lemma fixedPointDisc_eq_discrim (α β c₀ c₁ : ℝ) :
    fixedPointDisc α β c₀ c₁ = discrim ((c₀ + c₁) ^ 2) (1 - β) (-α) := by
  rw [fixedPointDisc_def, discrim]; ring

/-- First fixed-point coordinate `p₁` (`\eqref{eq::pontofixop1}`). Guard with `c₀ + c₁ ≠ 0`
to avoid `ℝ` division by zero. -/
noncomputable def fixedPoint1Coord (α β c₀ c₁ : ℝ) : ℝ :=
  (-(1 - β) - Real.sqrt (fixedPointDisc α β c₀ c₁)) / (2 * (c₀ + c₁) ^ 2)

/-- Definitional unfolding of `fixedPoint1Coord`. -/
lemma fixedPoint1Coord_def (α β c₀ c₁ : ℝ) :
    fixedPoint1Coord α β c₀ c₁ =
      (-(1 - β) - Real.sqrt (fixedPointDisc α β c₀ c₁)) / (2 * (c₀ + c₁) ^ 2) := rfl

/-- Second fixed-point coordinate `p₂` (`\eqref{eq::pontofixop2}`). Guard with `c₀ + c₁ ≠ 0`
to avoid `ℝ` division by zero. -/
noncomputable def fixedPoint2Coord (α β c₀ c₁ : ℝ) : ℝ :=
  (-(1 - β) + Real.sqrt (fixedPointDisc α β c₀ c₁)) / (2 * (c₀ + c₁) ^ 2)

/-- Definitional unfolding of `fixedPoint2Coord`. -/
lemma fixedPoint2Coord_def (α β c₀ c₁ : ℝ) :
    fixedPoint2Coord α β c₀ c₁ =
      (-(1 - β) + Real.sqrt (fixedPointDisc α β c₀ c₁)) / (2 * (c₀ + c₁) ^ 2) := rfl

/-- First diagonal fixed point `P₁ = (p₁, p₁)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fixedPoint1 (α β c₀ c₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeDiag (fixedPoint1Coord α β c₀ c₁)

/-- Definitional unfolding of `fixedPoint1`. -/
lemma fixedPoint1_def (α β c₀ c₁ : ℝ) :
    fixedPoint1 α β c₀ c₁ = planeDiag (fixedPoint1Coord α β c₀ c₁) := rfl

@[simp, grind =] lemma fixedPoint1_zero (α β c₀ c₁ : ℝ) :
    fixedPoint1 α β c₀ c₁ 0 = fixedPoint1Coord α β c₀ c₁ := by rw [fixedPoint1_def, planeDiag_zero]

@[simp, grind =] lemma fixedPoint1_one (α β c₀ c₁ : ℝ) :
    fixedPoint1 α β c₀ c₁ 1 = fixedPoint1Coord α β c₀ c₁ := by rw [fixedPoint1_def, planeDiag_one]

/-- Second diagonal fixed point `P₂ = (p₂, p₂)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def fixedPoint2 (α β c₀ c₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeDiag (fixedPoint2Coord α β c₀ c₁)

/-- Definitional unfolding of `fixedPoint2`. -/
lemma fixedPoint2_def (α β c₀ c₁ : ℝ) :
    fixedPoint2 α β c₀ c₁ = planeDiag (fixedPoint2Coord α β c₀ c₁) := rfl

@[simp, grind =] lemma fixedPoint2_zero (α β c₀ c₁ : ℝ) :
    fixedPoint2 α β c₀ c₁ 0 = fixedPoint2Coord α β c₀ c₁ := by rw [fixedPoint2_def, planeDiag_zero]

@[simp, grind =] lemma fixedPoint2_one (α β c₀ c₁ : ℝ) :
    fixedPoint2 α β c₀ c₁ 1 = fixedPoint2Coord α β c₀ c₁ := by rw [fixedPoint2_def, planeDiag_one]

/-- Degenerate fixed-point coordinate `α / (1 - β)` when `c₀ + c₁ = 0`. Guard with `β ≠ 1`
to avoid `ℝ` division by zero. -/
noncomputable def degFixedPointCoord (α β : ℝ) : ℝ :=
  α / (1 - β)

/-- Definitional unfolding of `degFixedPointCoord`. -/
lemma degFixedPointCoord_def (α β : ℝ) :
    degFixedPointCoord α β = α / (1 - β) := rfl

/-- Degenerate diagonal fixed point `(α / (1 - β), α / (1 - β))` when `c₀ + c₁ = 0`. -/
noncomputable def degFixedPoint (α β : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeDiag (degFixedPointCoord α β)

/-- Definitional unfolding of `degFixedPoint`. -/
lemma degFixedPoint_def (α β : ℝ) :
    degFixedPoint α β = planeDiag (degFixedPointCoord α β) := rfl

@[simp, grind =] lemma degFixedPoint_zero (α β : ℝ) :
    degFixedPoint α β 0 = degFixedPointCoord α β := by rw [degFixedPoint_def, planeDiag_zero]

@[simp, grind =] lemma degFixedPoint_one (α β : ℝ) :
    degFixedPoint α β 1 = degFixedPointCoord α β := by rw [degFixedPoint_def, planeDiag_one]

/-- `fixedPointDisc` depends on `(c₀, c₁)` only through `(c₀ + c₁) ^ 2`. -/
lemma fixedPointDisc_eq_of_add_sq_eq {α β c₀ c₁ c₀' c₁' : ℝ}
    (h : (c₀' + c₁') ^ 2 = (c₀ + c₁) ^ 2) :
    fixedPointDisc α β c₀' c₁' = fixedPointDisc α β c₀ c₁ := by
  simp only [fixedPointDisc_def, h]

/-- `fixedPoint1Coord` depends on `(c₀, c₁)` only through `(c₀ + c₁) ^ 2`. -/
lemma fixedPoint1Coord_eq_of_add_sq_eq {α β c₀ c₁ c₀' c₁' : ℝ}
    (h : (c₀' + c₁') ^ 2 = (c₀ + c₁) ^ 2) :
    fixedPoint1Coord α β c₀' c₁' = fixedPoint1Coord α β c₀ c₁ := by
  simp only [fixedPoint1Coord_def, fixedPointDisc_eq_of_add_sq_eq h, h]

/-- `fixedPoint2Coord` depends on `(c₀, c₁)` only through `(c₀ + c₁) ^ 2`. -/
lemma fixedPoint2Coord_eq_of_add_sq_eq {α β c₀ c₁ c₀' c₁' : ℝ}
    (h : (c₀' + c₁') ^ 2 = (c₀ + c₁) ^ 2) :
    fixedPoint2Coord α β c₀' c₁' = fixedPoint2Coord α β c₀ c₁ := by
  simp only [fixedPoint2Coord_def, fixedPointDisc_eq_of_add_sq_eq h, h]

/-- `fixedPoint1` depends on `(c₀, c₁)` only through `(c₀ + c₁) ^ 2`. -/
lemma fixedPoint1_eq_of_add_sq_eq {α β c₀ c₁ c₀' c₁' : ℝ}
    (h : (c₀' + c₁') ^ 2 = (c₀ + c₁) ^ 2) :
    fixedPoint1 α β c₀' c₁' = fixedPoint1 α β c₀ c₁ := by
  rw [fixedPoint1_def, fixedPoint1_def, fixedPoint1Coord_eq_of_add_sq_eq h]

/-- `fixedPoint2` depends on `(c₀, c₁)` only through `(c₀ + c₁) ^ 2`. -/
lemma fixedPoint2_eq_of_add_sq_eq {α β c₀ c₁ c₀' c₁' : ℝ}
    (h : (c₀' + c₁') ^ 2 = (c₀ + c₁) ^ 2) :
    fixedPoint2 α β c₀' c₁' = fixedPoint2 α β c₀ c₁ := by
  rw [fixedPoint2_def, fixedPoint2_def, fixedPoint2Coord_eq_of_add_sq_eq h]

@[simp] lemma fixedPointDisc_neg_neg (α β c₀ c₁ : ℝ) :
    fixedPointDisc α β (-c₀) (-c₁) = fixedPointDisc α β c₀ c₁ :=
  fixedPointDisc_eq_of_add_sq_eq (by ring)

@[simp] lemma fixedPoint1Coord_neg_neg (α β c₀ c₁ : ℝ) :
    fixedPoint1Coord α β (-c₀) (-c₁) = fixedPoint1Coord α β c₀ c₁ :=
  fixedPoint1Coord_eq_of_add_sq_eq (by ring)

@[simp] lemma fixedPoint2Coord_neg_neg (α β c₀ c₁ : ℝ) :
    fixedPoint2Coord α β (-c₀) (-c₁) = fixedPoint2Coord α β c₀ c₁ :=
  fixedPoint2Coord_eq_of_add_sq_eq (by ring)

@[simp] lemma fixedPoint1_neg_neg (α β c₀ c₁ : ℝ) :
    fixedPoint1 α β (-c₀) (-c₁) = fixedPoint1 α β c₀ c₁ :=
  fixedPoint1_eq_of_add_sq_eq (by ring)

@[simp] lemma fixedPoint2_neg_neg (α β c₀ c₁ : ℝ) :
    fixedPoint2 α β (-c₀) (-c₁) = fixedPoint2 α β c₀ c₁ :=
  fixedPoint2_eq_of_add_sq_eq (by ring)

lemma fixedPointDisc_comm (α β c₀ c₁ : ℝ) :
    fixedPointDisc α β c₁ c₀ = fixedPointDisc α β c₀ c₁ :=
  fixedPointDisc_eq_of_add_sq_eq (by ring)

lemma fixedPoint1Coord_comm (α β c₀ c₁ : ℝ) :
    fixedPoint1Coord α β c₁ c₀ = fixedPoint1Coord α β c₀ c₁ :=
  fixedPoint1Coord_eq_of_add_sq_eq (by ring)

lemma fixedPoint2Coord_comm (α β c₀ c₁ : ℝ) :
    fixedPoint2Coord α β c₁ c₀ = fixedPoint2Coord α β c₀ c₁ :=
  fixedPoint2Coord_eq_of_add_sq_eq (by ring)

lemma fixedPointDisc_of_add_eq_zero {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ = 0) :
    fixedPointDisc α β c₀ c₁ = (1 - β) ^ 2 := by
  simp [fixedPointDisc_def, hc]

end ClosedForms

/-! ### 3. Discriminant Positivity, Signs, Ordering, and Quadratic Identities -/

section IdentitiesAndSigns

/-- Whenever `0 ≤ α`, the discriminant `fixedPointDisc α β c₀ c₁` is nonnegative. -/
theorem fixedPointDisc_nonneg_of_nonneg {α β c₀ c₁ : ℝ} (hα : 0 ≤ α) :
    0 ≤ fixedPointDisc α β c₀ c₁ := by
  rw [fixedPointDisc_def]
  positivity

/-- For `0 < α` and `c₀ + c₁ ≠ 0`, `fixedPointDisc α β c₀ c₁` is strictly positive. -/
theorem fixedPointDisc_pos_of_pos {α β c₀ c₁ : ℝ} (hα : 0 < α) (hc : c₀ + c₁ ≠ 0) :
    0 < fixedPointDisc α β c₀ c₁ := by
  rw [fixedPointDisc_def]
  have hsq : 0 < (c₀ + c₁) ^ 2 := sq_pos_of_ne_zero hc
  have hterm : 0 < 4 * α * (c₀ + c₁) ^ 2 := by positivity
  linarith [sq_nonneg (1 - β)]

/-- For `0 ≤ α` and `β ≠ 1`, `fixedPointDisc α β c₀ c₁` is strictly positive. -/
theorem fixedPointDisc_pos_of_nonneg_of_ne_one {α β c₀ c₁ : ℝ} (hα : 0 ≤ α) (hβ : β ≠ 1) :
    0 < fixedPointDisc α β c₀ c₁ := by
  rw [fixedPointDisc_def]
  have h1 : 0 < (1 - β) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hβ.symm)
  have h2 : 0 ≤ 4 * α * (c₀ + c₁) ^ 2 := by positivity
  linarith

/-- A strictly negative discriminant forces `c₀ + c₁ ≠ 0`. -/
lemma add_ne_zero_of_fixedPointDisc_neg {α β c₀ c₁ : ℝ}
    (hd : fixedPointDisc α β c₀ c₁ < 0) : c₀ + c₁ ≠ 0 := by
  intro hc
  have hnonneg : 0 ≤ fixedPointDisc α β c₀ c₁ := by
    rw [fixedPointDisc_of_add_eq_zero hc]
    exact sq_nonneg (1 - β)
  linarith

private lemma abs_one_sub_lt_sqrt_disc (α β c₀ c₁ : ℝ) (hα : 0 < α) (hc : c₀ + c₁ ≠ 0) :
    |1 - β| < Real.sqrt (fixedPointDisc α β c₀ c₁) := by
  refine Real.lt_sqrt_of_sq_lt ?_
  have hsq : 0 < (c₀ + c₁) ^ 2 := sq_pos_of_ne_zero hc
  have hterm : 0 < 4 * α * (c₀ + c₁) ^ 2 := by positivity
  rw [fixedPointDisc_def, sq_abs]
  linarith

/-- For `0 < α` and `c₀ + c₁ ≠ 0`, `fixedPoint1Coord α β c₀ c₁ < 0` (`\eqref{eq::pontofixop1}`). -/
theorem fixedPoint1Coord_neg_of_pos {α β c₀ c₁ : ℝ} (hα : 0 < α) (hc : c₀ + c₁ ≠ 0) :
    fixedPoint1Coord α β c₀ c₁ < 0 := by
  rw [fixedPoint1Coord_def]
  have hden : 0 < 2 * (c₀ + c₁) ^ 2 := by positivity
  have habs := abs_one_sub_lt_sqrt_disc α β c₀ c₁ hα hc
  have hnum : -(1 - β) - Real.sqrt (fixedPointDisc α β c₀ c₁) < 0 := by
    linarith [(abs_lt.mp habs).1]
  exact div_neg_of_neg_of_pos hnum hden

/-- For `0 < α` and `c₀ + c₁ ≠ 0`, `0 < fixedPoint2Coord α β c₀ c₁` (`\eqref{eq::pontofixop2}`). -/
theorem fixedPoint2Coord_pos_of_pos {α β c₀ c₁ : ℝ} (hα : 0 < α) (hc : c₀ + c₁ ≠ 0) :
    0 < fixedPoint2Coord α β c₀ c₁ := by
  rw [fixedPoint2Coord_def]
  have hden : 0 < 2 * (c₀ + c₁) ^ 2 := by positivity
  have habs := abs_one_sub_lt_sqrt_disc α β c₀ c₁ hα hc
  have hnum : 0 < -(1 - β) + Real.sqrt (fixedPointDisc α β c₀ c₁) := by
    linarith [(abs_lt.mp habs).2]
  exact div_pos hnum hden

/-- When `c₀ + c₁ ≠ 0` and `0 < fixedPointDisc α β c₀ c₁`, `p₁ < p₂`. -/
theorem fixedPoint1Coord_lt_fixedPoint2Coord {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0)
    (hd : 0 < fixedPointDisc α β c₀ c₁) :
    fixedPoint1Coord α β c₀ c₁ < fixedPoint2Coord α β c₀ c₁ := by
  rw [fixedPoint1Coord_def, fixedPoint2Coord_def]
  have hden : 0 < 2 * (c₀ + c₁) ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (fixedPointDisc α β c₀ c₁) := Real.sqrt_pos.mpr hd
  exact div_lt_div_of_pos_right (by linarith) hden

/-- When `c₀ + c₁ ≠ 0` and `0 < fixedPointDisc α β c₀ c₁`, `fixedPoint1 ≠ fixedPoint2`. -/
theorem fixedPoint1_ne_fixedPoint2 {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0)
    (hd : 0 < fixedPointDisc α β c₀ c₁) :
    fixedPoint1 α β c₀ c₁ ≠ fixedPoint2 α β c₀ c₁ := by
  intro heq
  have h0 : fixedPoint1Coord α β c₀ c₁ = fixedPoint2Coord α β c₀ c₁ := by
    simpa [planeVec_ext, fixedPoint1_zero, fixedPoint2_zero] using ((planeVec_ext _ _).1 heq).1
  exact (fixedPoint1Coord_lt_fixedPoint2Coord hc hd).ne h0

/-- When `c₀ + c₁ ≠ 0` and `fixedPointDisc α β c₀ c₁ = 0`, the two roots coincide. -/
lemma fixedPoint1Coord_eq_fixedPoint2Coord_of_disc_eq_zero {α β c₀ c₁ : ℝ}
    (hc : c₀ + c₁ ≠ 0) (hd : fixedPointDisc α β c₀ c₁ = 0) :
    fixedPoint1Coord α β c₀ c₁ = fixedPoint2Coord α β c₀ c₁ := by
  have hden : 2 * (c₀ + c₁) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)
  rw [fixedPoint1Coord_def, fixedPoint2Coord_def, hd, div_left_inj₀ hden]
  simp

/-- Vieta sum identity for the fixed-point coordinates when `c₀ + c₁ ≠ 0`. -/
theorem fixedPoint1Coord_add_fixedPoint2Coord {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0) :
    fixedPoint1Coord α β c₀ c₁ + fixedPoint2Coord α β c₀ c₁ = -(1 - β) / (c₀ + c₁) ^ 2 := by
  rw [fixedPoint1Coord_def, fixedPoint2Coord_def]
  have hden : (c₀ + c₁) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp
  ring

/-- Vieta product identity for the fixed-point coordinates when `c₀ + c₁ ≠ 0` and
`0 ≤ fixedPointDisc α β c₀ c₁`. -/
theorem fixedPoint1Coord_mul_fixedPoint2Coord {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0)
    (hd : 0 ≤ fixedPointDisc α β c₀ c₁) :
    fixedPoint1Coord α β c₀ c₁ * fixedPoint2Coord α β c₀ c₁ = -α / (c₀ + c₁) ^ 2 := by
  rw [fixedPoint1Coord_def, fixedPoint2Coord_def]
  have hden : (c₀ + c₁) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hsq : Real.sqrt (fixedPointDisc α β c₀ c₁) ^ 2 = fixedPointDisc α β c₀ c₁ :=
    Real.sq_sqrt hd
  field_simp
  calc
    (-(1 - β) - Real.sqrt (fixedPointDisc α β c₀ c₁)) *
        (-(1 - β) + Real.sqrt (fixedPointDisc α β c₀ c₁))
      = (1 - β) ^ 2 - Real.sqrt (fixedPointDisc α β c₀ c₁) ^ 2 := by ring
    _ = (1 - β) ^ 2 - fixedPointDisc α β c₀ c₁ := by rw [hsq]
    _ = -(2 ^ 2 * (c₀ + c₁) ^ 2 * α) := by rw [fixedPointDisc_def]; ring

/-- Linearized derivative term at `fixedPoint1Coord` when `c₀ + c₁ ≠ 0`. -/
theorem two_mul_sq_mul_fixedPoint1Coord_add {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0) :
    2 * (c₀ + c₁) ^ 2 * fixedPoint1Coord α β c₀ c₁ + (1 - β) =
      -Real.sqrt (fixedPointDisc α β c₀ c₁) := by
  rw [fixedPoint1Coord_def]
  have hden : 2 * (c₀ + c₁) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Linearized derivative term at `fixedPoint2Coord` when `c₀ + c₁ ≠ 0`. -/
theorem two_mul_sq_mul_fixedPoint2Coord_add {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0) :
    2 * (c₀ + c₁) ^ 2 * fixedPoint2Coord α β c₀ c₁ + (1 - β) =
      Real.sqrt (fixedPointDisc α β c₀ c₁) := by
  rw [fixedPoint2Coord_def]
  have hden : 2 * (c₀ + c₁) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- When `c₀ + c₁ ≠ 0` and `0 ≤ fixedPointDisc α β c₀ c₁`, the scalar fixed-point quadratic
holds at `p` if and only if `p = fixedPoint1Coord α β c₀ c₁` or `p = fixedPoint2Coord α β c₀ c₁`. -/
theorem fixedPoint_quad_eq_zero_iff {α β c₀ c₁ p : ℝ} (hc : c₀ + c₁ ≠ 0)
    (hd : 0 ≤ fixedPointDisc α β c₀ c₁) :
    (c₀ + c₁) ^ 2 * p ^ 2 + (1 - β) * p - α = 0 ↔
      p = fixedPoint1Coord α β c₀ c₁ ∨ p = fixedPoint2Coord α β c₀ c₁ := by
  have hdisc : discrim ((c₀ + c₁) ^ 2) (1 - β) (-α) =
      Real.sqrt (fixedPointDisc α β c₀ c₁) * Real.sqrt (fixedPointDisc α β c₀ c₁) := by
    rw [← fixedPointDisc_eq_discrim, Real.mul_self_sqrt hd]
  have ha : (c₀ + c₁) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hq := quadratic_eq_zero_iff ha hdisc p
  have hrewrite : (c₀ + c₁) ^ 2 * (p * p) + (1 - β) * p + -α =
      (c₀ + c₁) ^ 2 * p ^ 2 + (1 - β) * p - α := by ring
  rw [hrewrite, or_comm] at hq
  simpa only [fixedPoint1Coord_def, fixedPoint2Coord_def] using hq

/-- `fixedPoint1Coord` solves the fixed-point quadratic when `c₀ + c₁ ≠ 0` and `0 ≤ Δ`. -/
theorem sq_mul_fixedPoint1Coord_eq {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0)
    (hd : 0 ≤ fixedPointDisc α β c₀ c₁) :
    (c₀ + c₁) ^ 2 * fixedPoint1Coord α β c₀ c₁ ^ 2 +
      (1 - β) * fixedPoint1Coord α β c₀ c₁ - α = 0 :=
  (fixedPoint_quad_eq_zero_iff hc hd).2 (Or.inl rfl)

/-- `fixedPoint2Coord` solves the fixed-point quadratic when `c₀ + c₁ ≠ 0` and `0 ≤ Δ`. -/
theorem sq_mul_fixedPoint2Coord_eq {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0)
    (hd : 0 ≤ fixedPointDisc α β c₀ c₁) :
    (c₀ + c₁) ^ 2 * fixedPoint2Coord α β c₀ c₁ ^ 2 +
      (1 - β) * fixedPoint2Coord α β c₀ c₁ - α = 0 :=
  (fixedPoint_quad_eq_zero_iff hc hd).2 (Or.inr rfl)

/-- `fixedPoint1` is a fixed point of `filteredHenonMap α β c₀ c₁` when `c₀ + c₁ ≠ 0` and
`0 ≤ fixedPointDisc α β c₀ c₁`. -/
theorem fixedPoint1_mem_fixedPoints {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0)
    (hd : 0 ≤ fixedPointDisc α β c₀ c₁) :
    fixedPoint1 α β c₀ c₁ ∈ Function.fixedPoints (filteredHenonMap α β c₀ c₁) := by
  rw [fixedPoint1_def, planeDiag_mem_fixedPoints_iff]
  exact sq_mul_fixedPoint1Coord_eq hc hd

/-- `fixedPoint2` is a fixed point of `filteredHenonMap α β c₀ c₁` when `c₀ + c₁ ≠ 0` and
`0 ≤ fixedPointDisc α β c₀ c₁`. -/
theorem fixedPoint2_mem_fixedPoints {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0)
    (hd : 0 ≤ fixedPointDisc α β c₀ c₁) :
    fixedPoint2 α β c₀ c₁ ∈ Function.fixedPoints (filteredHenonMap α β c₀ c₁) := by
  rw [fixedPoint2_def, planeDiag_mem_fixedPoints_iff]
  exact sq_mul_fixedPoint2Coord_eq hc hd

/-- `degFixedPoint α β` is a fixed point of `filteredHenonMap α β c₀ c₁` whenever `c₀ + c₁ = 0`
and `β ≠ 1`. -/
theorem degFixedPoint_mem_fixedPoints {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ = 0) (hβ : β ≠ 1) :
    degFixedPoint α β ∈ Function.fixedPoints (filteredHenonMap α β c₀ c₁) := by
  rw [degFixedPoint_def, planeDiag_mem_fixedPoints_iff, degFixedPointCoord_def, hc]
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  field_simp
  ring

end IdentitiesAndSigns

/-! ### 4. Complete Classification of Fixed Points -/

section Classification

/-- When `c₀ + c₁ ≠ 0` and `0 ≤ fixedPointDisc α β c₀ c₁`, the fixed-point set of
`filteredHenonMap α β c₀ c₁` is `{fixedPoint1 α β c₀ c₁, fixedPoint2 α β c₀ c₁}`. -/
theorem fixedPoints_filteredHenonMap_eq_pair {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0)
    (hd : 0 ≤ fixedPointDisc α β c₀ c₁) :
    Function.fixedPoints (filteredHenonMap α β c₀ c₁) =
      {fixedPoint1 α β c₀ c₁, fixedPoint2 α β c₀ c₁} := by
  ext x
  rw [mem_fixedPoints_filteredHenonMap_iff, fixedPoint_quad_eq_zero_iff hc hd]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, planeVec_ext, fixedPoint1_zero,
    fixedPoint1_one, fixedPoint2_zero, fixedPoint2_one]
  constructor
  · rintro ⟨h1, h0 | h0⟩
    · exact Or.inl ⟨h0, h1.trans h0⟩
    · exact Or.inr ⟨h0, h1.trans h0⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨h1.trans h0.symm, Or.inl h0⟩
    · exact ⟨h1.trans h0.symm, Or.inr h0⟩

/-- When `c₀ + c₁ ≠ 0` and `0 < fixedPointDisc α β c₀ c₁`, `filteredHenonMap α β c₀ c₁` has
exactly two distinct fixed points. -/
theorem ncard_fixedPoints_filteredHenonMap_eq_two {α β c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0)
    (hd : 0 < fixedPointDisc α β c₀ c₁) :
    (Function.fixedPoints (filteredHenonMap α β c₀ c₁)).ncard = 2 := by
  rw [fixedPoints_filteredHenonMap_eq_pair hc hd.le]
  exact Set.ncard_pair (fixedPoint1_ne_fixedPoint2 hc hd)

/-- For `0 < α` and `c₀ + c₁ ≠ 0`, `filteredHenonMap α β c₀ c₁` has the two distinct fixed points
`fixedPoint1 α β c₀ c₁` and `fixedPoint2 α β c₀ c₁`. -/
theorem fixedPoints_filteredHenonMap_eq_pair_of_pos {α β c₀ c₁ : ℝ} (hα : 0 < α)
    (hc : c₀ + c₁ ≠ 0) :
    Function.fixedPoints (filteredHenonMap α β c₀ c₁) =
        {fixedPoint1 α β c₀ c₁, fixedPoint2 α β c₀ c₁} ∧
      fixedPoint1 α β c₀ c₁ ≠ fixedPoint2 α β c₀ c₁ := by
  have hd : 0 < fixedPointDisc α β c₀ c₁ := fixedPointDisc_pos_of_pos hα hc
  exact ⟨fixedPoints_filteredHenonMap_eq_pair hc hd.le, fixedPoint1_ne_fixedPoint2 hc hd⟩

/-- When `fixedPointDisc α β c₀ c₁ < 0` (which automatically implies `c₀ + c₁ ≠ 0`),
`filteredHenonMap α β c₀ c₁` has no fixed points. -/
theorem fixedPoints_filteredHenonMap_eq_empty {α β c₀ c₁ : ℝ}
    (hd : fixedPointDisc α β c₀ c₁ < 0) :
    Function.fixedPoints (filteredHenonMap α β c₀ c₁) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  rw [mem_fixedPoints_filteredHenonMap_iff] at hx
  have hq : (c₀ + c₁) ^ 2 * (x 0 * x 0) + (1 - β) * x 0 + (-α) = 0 := by linarith [hx.2]
  have hne : ∀ s : ℝ, discrim ((c₀ + c₁) ^ 2) (1 - β) (-α) ≠ s ^ 2 := by
    intro s
    rw [← fixedPointDisc_eq_discrim]
    linarith [sq_nonneg s]
  exact quadratic_ne_zero_of_discrim_ne_sq hne (x 0) hq

/-- When `c₀ + c₁ = 0` and `β ≠ 1`, `filteredHenonMap α β c₀ c₁` has the unique fixed point
`degFixedPoint α β`. -/
theorem fixedPoints_filteredHenonMap_eq_singleton_of_sum_eq_zero {α β c₀ c₁ : ℝ}
    (hc : c₀ + c₁ = 0) (hβ : β ≠ 1) :
    Function.fixedPoints (filteredHenonMap α β c₀ c₁) = {degFixedPoint α β} := by
  ext x
  rw [mem_fixedPoints_filteredHenonMap_iff, Set.mem_singleton_iff, planeVec_ext,
    degFixedPoint_zero, degFixedPoint_one, hc]
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  constructor
  · rintro ⟨h1, hq⟩
    have hx0 : x 0 = degFixedPointCoord α β := by
      rw [degFixedPointCoord_def]
      field_simp
      linarith
    exact ⟨hx0, h1.trans hx0⟩
  · rintro ⟨h0, h1⟩
    refine ⟨h1.trans h0.symm, ?_⟩
    rw [h0, degFixedPointCoord_def]
    field_simp
    ring

/-- Degenerate case `c₀ + c₁ = 0`, `β = 1`, `α ≠ 0`: `filteredHenonMap` has no fixed points. -/
theorem fixedPoints_filteredHenonMap_eq_empty_of_sum_eq_zero_of_ne_zero {α β c₀ c₁ : ℝ}
    (hc : c₀ + c₁ = 0) (hβ : β = 1) (hα : α ≠ 0) :
    Function.fixedPoints (filteredHenonMap α β c₀ c₁) = ∅ := by
  ext x
  simp only [mem_fixedPoints_filteredHenonMap_iff, hc, hβ, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hq⟩
  apply hα
  linarith

/-- Degenerate case `c₀ + c₁ = 0`, `β = 1`, `α = 0`: every diagonal point is fixed. -/
theorem fixedPoints_filteredHenonMap_eq_range_planeDiag {α β c₀ c₁ : ℝ}
    (hc : c₀ + c₁ = 0) (hβ : β = 1) (hα : α = 0) :
    Function.fixedPoints (filteredHenonMap α β c₀ c₁) = Set.range planeDiag := by
  ext x
  rw [mem_fixedPoints_filteredHenonMap_iff, hc, hβ, hα]
  constructor
  · rintro ⟨h1, _⟩
    refine ⟨x 0, ?_⟩
    rw [planeVec_ext, planeDiag_zero, planeDiag_one]
    exact ⟨rfl, h1.symm⟩
  · rintro ⟨p, rfl⟩
    rw [planeDiag_zero, planeDiag_one]
    exact ⟨rfl, by ring⟩

end Classification

/-! ### 5. Paper Parameters and Line 153 Erratum -/

section PaperParameters

/-- At `paperAlpha = 7 / 5` and `paperBeta = 3 / 10`, the degenerate fixed-point coordinate is
`2`. -/
lemma degFixedPointCoord_paper : degFixedPointCoord paperAlpha paperBeta = 2 := by
  rw [degFixedPointCoord_def, paperAlpha_def, paperBeta_def]; norm_num

/-- At `paperAlpha = 7 / 5` and `paperBeta = 3 / 10`, the degenerate fixed point is
`planeDiag 2 = (2, 2)`. -/
theorem degFixedPoint_paper : degFixedPoint paperAlpha paperBeta = planeDiag 2 := by
  rw [degFixedPoint_def, degFixedPointCoord_paper]

private lemma paperAlpha_pos : 0 < paperAlpha := by rw [paperAlpha_def]; norm_num

private lemma paperBeta_ne_one : paperBeta ≠ 1 := by rw [paperBeta_def]; norm_num

/-- At `(paperAlpha, paperBeta)`, the discriminant is strictly positive for all `(c₀, c₁)`. -/
theorem fixedPointDisc_paper_pos (c₀ c₁ : ℝ) :
    0 < fixedPointDisc paperAlpha paperBeta c₀ c₁ :=
  fixedPointDisc_pos_of_nonneg_of_ne_one paperAlpha_pos.le paperBeta_ne_one

/-- At `(paperAlpha, paperBeta)` and `c₀ + c₁ ≠ 0`, `fixedPoint1Coord < 0`. -/
theorem fixedPoint1Coord_paper_neg {c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0) :
    fixedPoint1Coord paperAlpha paperBeta c₀ c₁ < 0 :=
  fixedPoint1Coord_neg_of_pos paperAlpha_pos hc

/-- At `(paperAlpha, paperBeta)` and `c₀ + c₁ ≠ 0`, `0 < fixedPoint2Coord`. -/
theorem fixedPoint2Coord_paper_pos {c₀ c₁ : ℝ} (hc : c₀ + c₁ ≠ 0) :
    0 < fixedPoint2Coord paperAlpha paperBeta c₀ c₁ :=
  fixedPoint2Coord_pos_of_pos paperAlpha_pos hc

/-- At `(paperAlpha, paperBeta)`, the fixed-point set equals the distinct pair
`{fixedPoint1, fixedPoint2}` if and only if `c₀ + c₁ ≠ 0`. -/
theorem fixedPoints_filteredHenonMap_paper_eq_pair_iff (c₀ c₁ : ℝ) :
    (Function.fixedPoints (filteredHenonMap paperAlpha paperBeta c₀ c₁) =
        {fixedPoint1 paperAlpha paperBeta c₀ c₁,
          fixedPoint2 paperAlpha paperBeta c₀ c₁} ∧
      fixedPoint1 paperAlpha paperBeta c₀ c₁ ≠
        fixedPoint2 paperAlpha paperBeta c₀ c₁) ↔ c₀ + c₁ ≠ 0 := by
  constructor
  · rintro ⟨hset, hne⟩ hc
    have hcard := Set.ncard_pair hne
    rw [← hset, fixedPoints_filteredHenonMap_eq_singleton_of_sum_eq_zero hc paperBeta_ne_one,
      Set.ncard_singleton] at hcard
    omega
  · exact fun hc ↦ fixedPoints_filteredHenonMap_eq_pair_of_pos paperAlpha_pos hc

/-- At `(paperAlpha, paperBeta)`, `filteredHenonMap` has cardinality `2` fixed points if and only
if `c₀ + c₁ ≠ 0`. -/
theorem ncard_fixedPoints_filteredHenonMap_paper_eq_two_iff (c₀ c₁ : ℝ) :
    (Function.fixedPoints (filteredHenonMap paperAlpha paperBeta c₀ c₁)).ncard = 2 ↔
      c₀ + c₁ ≠ 0 := by
  by_cases hc : c₀ + c₁ = 0
  · rw [fixedPoints_filteredHenonMap_eq_singleton_of_sum_eq_zero hc paperBeta_ne_one,
      Set.ncard_singleton]
    simp [hc]
  · simp [hc, ncard_fixedPoints_filteredHenonMap_eq_two hc (fixedPointDisc_paper_pos c₀ c₁)]

/-- At `(paperAlpha, paperBeta)`, the fixed-point set equals `{planeDiag 2}` if and only if
`c₀ + c₁ = 0`. -/
theorem fixedPoints_filteredHenonMap_paper_eq_singleton_iff (c₀ c₁ : ℝ) :
    Function.fixedPoints (filteredHenonMap paperAlpha paperBeta c₀ c₁) = {planeDiag 2} ↔
      c₀ + c₁ = 0 := by
  constructor
  · intro h
    by_contra hc
    have h2 := (ncard_fixedPoints_filteredHenonMap_paper_eq_two_iff c₀ c₁).mpr hc
    rw [h, Set.ncard_singleton] at h2
    omega
  · intro hc
    rw [fixedPoints_filteredHenonMap_eq_singleton_of_sum_eq_zero hc paperBeta_ne_one,
      degFixedPoint_paper]

/-- Sharp fixed-point classification for `(paperAlpha, paperBeta)`: `filteredHenonMap` has two
distinct fixed points `{fixedPoint1, fixedPoint2}` (`ncard = 2`) if and only if `c₀ + c₁ ≠ 0`,
and equals `{planeDiag 2}` if and only if `c₀ + c₁ = 0`. -/
theorem fixedPoints_filteredHenonMap_paper_iff (c₀ c₁ : ℝ) :
    ((Function.fixedPoints (filteredHenonMap paperAlpha paperBeta c₀ c₁)).ncard = 2 ↔
        c₀ + c₁ ≠ 0) ∧
      ((Function.fixedPoints (filteredHenonMap paperAlpha paperBeta c₀ c₁) =
          {fixedPoint1 paperAlpha paperBeta c₀ c₁,
            fixedPoint2 paperAlpha paperBeta c₀ c₁} ∧
        fixedPoint1 paperAlpha paperBeta c₀ c₁ ≠
          fixedPoint2 paperAlpha paperBeta c₀ c₁) ↔ c₀ + c₁ ≠ 0) ∧
      (Function.fixedPoints (filteredHenonMap paperAlpha paperBeta c₀ c₁) =
        {planeDiag 2} ↔ c₀ + c₁ = 0) :=
  ⟨ncard_fixedPoints_filteredHenonMap_paper_eq_two_iff c₀ c₁,
    fixedPoints_filteredHenonMap_paper_eq_pair_iff c₀ c₁,
    fixedPoints_filteredHenonMap_paper_eq_singleton_iff c₀ c₁⟩

/-- Counterexample to Section 3.1, line 153 (`arXiv:2211.16964`): at `(paperAlpha, paperBeta)`
and `(c₀, c₁) = (1, -1) ≠ (0, 0)`, `filteredHenonMap` has only the single fixed point
`planeDiag 2` rather than two fixed points. -/
theorem erratum_line153_single_fixedPoint_nonzero_coeffs :
    ((1 : ℝ), (-1 : ℝ)) ≠ (0, 0) ∧
      Function.fixedPoints (filteredHenonMap paperAlpha paperBeta 1 (-1)) = {planeDiag 2} ∧
      (∀ x ∈ Function.fixedPoints (filteredHenonMap paperAlpha paperBeta 1 (-1)),
        ∀ y ∈ Function.fixedPoints (filteredHenonMap paperAlpha paperBeta 1 (-1)), x = y) := by
  have hc : (1 : ℝ) + (-1 : ℝ) = 0 := by norm_num
  have hfp := (fixedPoints_filteredHenonMap_paper_eq_singleton_iff 1 (-1)).2 hc
  refine ⟨by norm_num, hfp, ?_⟩
  intro x hx y hy
  rw [hfp, Set.mem_singleton_iff] at hx hy
  exact hx.trans hy.symm

end PaperParameters

end Papers.arxiv_2211_16964
