module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, Allan Stauffer, "A Double
   Chebyshev Series: Derivation And Evaluation", arXiv:2210.15485 (v1),
   https://arxiv.org/abs/2210.15485. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15485.Defs

/-!
# Section 4: Partial Fractions and Incomplete Gamma Representations

Formalization of Section 4 (`eq:rhs1`–`eq:rhs12`, `main.tex:188-319`) of `arXiv:2210.15485v1`
(*A Double Chebyshev Series: Derivation And Evaluation*, by Robert Reynolds and Allan Stauffer),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2210.15485».rhsPartialFraction1` .. `rhsPartialFraction12` &
  `rhsPartialFraction_sum_eq` — 12-term rational partial fraction decomposition
  (`eq:rhs1`–`eq:rhs12`).
* `Papers.«arxiv-2210.15485».rhsIGFTerm1` .. `rhsIGFTerm12` &
  `rhsIGFTerm_sum_eq_chebyClosedForm` — incomplete gamma representations (`eq:rhs1`–`eq:rhs12`)
  summing to `((a π)^k / Γ(k)) * chebyClosedForm a k α β`.

## Source correspondence

* Section 4 (`main.tex:188-319`): `rhsPartialFraction1`..`12`, `rhsPartialFraction_sum_eq`,
  `rhsIGFTerm1`..`12`, `rhsIGFTerm_sum_eq_chebyClosedForm` (`eq:rhs1`–`eq:rhs12`).

## Formalization notes

* Equations `(4.2)` and `(4.8)` (`eq:rhs2`, `eq:rhs8`, `main.tex:200,203,268,271`) contain a
  typographical symbol `t` in place of `α + β` (which appears in the surrounding text at
  `main.tex:197,265`); we formalize `rhsPartialFraction2`, `rhsPartialFraction8`, `rhsIGFTerm2`,
  and `rhsIGFTerm8` with `α + β`. See README.md (Formalization Notes).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_15485

private lemma cpow_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [sq, ← Complex.cpow_add _ _ hz]; norm_num

private lemma two_root_setup (α : ℂ) :
    let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
    let u₁ : ℂ := α + Complex.I * sa
    let u₂ : ℂ := α - Complex.I * sa
    u₁ + u₂ = 2 * α ∧ u₁ * u₂ = 1 := by
  intro sa u₁ u₂
  have hsa2 : sa ^ 2 = 1 - α ^ 2 := cpow_half_sq (1 - α ^ 2)
  refine ⟨by dsimp [u₁, u₂]; ring, ?_⟩
  calc
    u₁ * u₂ = α ^ 2 - Complex.I ^ 2 * sa ^ 2 := by dsimp [u₁, u₂]; ring
    _ = 1 := by rw [Complex.I_sq, hsa2]; ring

private lemma four_root_setup {α β : ℂ} (hα1 : α ^ 2 ≠ 1) (hβ1 : β ^ 2 ≠ 1) :
    let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
    let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
    let w1 : ℂ := α + Complex.I * sa
    let w2 : ℂ := α - Complex.I * sa
    let w3 : ℂ := β + Complex.I * sb
    let w4 : ℂ := β - Complex.I * sb
    sa ^ 2 = 1 - α ^ 2 ∧ sb ^ 2 = 1 - β ^ 2 ∧ sa ≠ 0 ∧ sb ≠ 0 ∧
    w1 * w2 = 1 ∧ w3 * w4 = 1 ∧ w1 ≠ 0 ∧ w2 ≠ 0 ∧ w3 ≠ 0 ∧ w4 ≠ 0 := by
  intro sa sb w1 w2 w3 w4
  have hsa2 : sa ^ 2 = 1 - α ^ 2 := cpow_half_sq (1 - α ^ 2)
  have hsb2 : sb ^ 2 = 1 - β ^ 2 := cpow_half_sq (1 - β ^ 2)
  have hsa : sa ≠ 0 := fun h0 ↦
    hα1 (by
      have h1 : 1 - α ^ 2 = 0 := by rw [← hsa2, h0]; ring
      linear_combination -h1)
  have hsb : sb ≠ 0 := fun h0 ↦
    hβ1 (by
      have h1 : 1 - β ^ 2 = 0 := by rw [← hsb2, h0]; ring
      linear_combination -h1)
  obtain ⟨_, hw12⟩ := two_root_setup α
  obtain ⟨_, hw34⟩ := two_root_setup β
  exact ⟨hsa2, hsb2, hsa, hsb, hw12, hw34,
    left_ne_zero_of_mul_eq_one hw12, right_ne_zero_of_mul_eq_one hw12,
    left_ne_zero_of_mul_eq_one hw34, right_ne_zero_of_mul_eq_one hw34⟩

private lemma four_root_exist {α β : ℂ} (hα1 : α ^ 2 ≠ 1) (hβ1 : β ^ 2 ≠ 1) :
    ∃ sa sb w1 w2 w3 w4 : ℂ,
      (1 - α ^ 2) ^ ((1 : ℂ) / 2) = sa ∧
      (1 - β ^ 2) ^ ((1 : ℂ) / 2) = sb ∧
      α + Complex.I * sa = w1 ∧ α - Complex.I * sa = w2 ∧
      β + Complex.I * sb = w3 ∧ β - Complex.I * sb = w4 ∧
      sa ^ 2 = 1 - α ^ 2 ∧ sb ^ 2 = 1 - β ^ 2 ∧ sa ≠ 0 ∧ sb ≠ 0 ∧
      w1 * w2 = 1 ∧ w3 * w4 = 1 ∧ w1 ≠ 0 ∧ w2 ≠ 0 ∧ w3 ≠ 0 ∧ w4 ≠ 0 := by
  refine ⟨(1 - α ^ 2) ^ ((1 : ℂ) / 2), (1 - β ^ 2) ^ ((1 : ℂ) / 2), _, _, _, _,
    rfl, rfl, rfl, rfl, rfl, rfl, four_root_setup hα1 hβ1⟩

/-! ### Rational Partial Fraction Terms (`eq:rhs1`–`eq:rhs12`) -/

/-- First rational partial fraction term (`eq:rhs1`, `main.tex:192`). -/
def rhsPartialFraction1 (k α β w : ℂ) : ℂ :=
  let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  (Complex.I * w ^ (-k - 2)) / (4 * sa * (α - β) * (w - (α + Complex.I * sa)))

/-- Defining formula for `rhsPartialFraction1`. -/
theorem rhsPartialFraction1_def (k α β w : ℂ) :
    rhsPartialFraction1 k α β w =
      let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
      (Complex.I * w ^ (-k - 2)) / (4 * sa * (α - β) * (w - (α + Complex.I * sa))) := by
  rfl

/-- Second rational partial fraction term (`eq:rhs2`, `main.tex:203`, with `t = α + β`). -/
def rhsPartialFraction2 (k α β w : ℂ) : ℂ :=
  let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  (Complex.I * (α + β) * w ^ (-k - 1)) / (4 * sa * (α - β) * (w - (α + Complex.I * sa)))

/-- Defining formula for `rhsPartialFraction2`. -/
theorem rhsPartialFraction2_def (k α β w : ℂ) :
    rhsPartialFraction2 k α β w =
      let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
      (Complex.I * (α + β) * w ^ (-k - 1)) /
        (4 * sa * (α - β) * (w - (α + Complex.I * sa))) := by
  rfl

/-- Third rational partial fraction term (`eq:rhs3`, `main.tex:213`). -/
def rhsPartialFraction3 (k α β w : ℂ) : ℂ :=
  let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  (Complex.I * w ^ (-k - 2)) / (4 * sa * (α - β) * (w - (α - Complex.I * sa)))

/-- Defining formula for `rhsPartialFraction3`. -/
theorem rhsPartialFraction3_def (k α β w : ℂ) :
    rhsPartialFraction3 k α β w =
      let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
      (Complex.I * w ^ (-k - 2)) / (4 * sa * (α - β) * (w - (α - Complex.I * sa))) := by
  rfl

/-- Fourth rational partial fraction term (`eq:rhs4`, `main.tex:224`). -/
def rhsPartialFraction4 (k α β w : ℂ) : ℂ :=
  let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  (Complex.I * (α + β) * w ^ (-k - 1)) / (4 * sa * (α - β) * (w - (α - Complex.I * sa)))

/-- Defining formula for `rhsPartialFraction4`. -/
theorem rhsPartialFraction4_def (k α β w : ℂ) :
    rhsPartialFraction4 k α β w =
      let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
      (Complex.I * (α + β) * w ^ (-k - 1)) /
        (4 * sa * (α - β) * (w - (α - Complex.I * sa))) := by
  rfl

/-- Fifth rational partial fraction term (`eq:rhs5`, `main.tex:236`). -/
def rhsPartialFraction5 (k α β w : ℂ) : ℂ :=
  let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  (Complex.I * α * β * w ^ (-k)) / (4 * sa * (α - β) * (w - (α + Complex.I * sa)))

/-- Defining formula for `rhsPartialFraction5`. -/
theorem rhsPartialFraction5_def (k α β w : ℂ) :
    rhsPartialFraction5 k α β w =
      let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
      (Complex.I * α * β * w ^ (-k)) / (4 * sa * (α - β) * (w - (α + Complex.I * sa))) := by
  rfl

/-- Sixth rational partial fraction term (`eq:rhs6`, `main.tex:248`). -/
def rhsPartialFraction6 (k α β w : ℂ) : ℂ :=
  let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  (Complex.I * α * β * w ^ (-k)) / (4 * sa * (α - β) * (w - (α - Complex.I * sa)))

/-- Defining formula for `rhsPartialFraction6`. -/
theorem rhsPartialFraction6_def (k α β w : ℂ) :
    rhsPartialFraction6 k α β w =
      let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
      (Complex.I * α * β * w ^ (-k)) / (4 * sa * (α - β) * (w - (α - Complex.I * sa))) := by
  rfl

/-- Seventh rational partial fraction term (`eq:rhs7`, `main.tex:260`). -/
def rhsPartialFraction7 (k α β w : ℂ) : ℂ :=
  let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  (Complex.I * w ^ (-k - 2)) / (4 * sb * (α - β) * (w - (β + Complex.I * sb)))

/-- Defining formula for `rhsPartialFraction7`. -/
theorem rhsPartialFraction7_def (k α β w : ℂ) :
    rhsPartialFraction7 k α β w =
      let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
      (Complex.I * w ^ (-k - 2)) / (4 * sb * (α - β) * (w - (β + Complex.I * sb))) := by
  rfl

/-- Eighth rational partial fraction term (`eq:rhs8`, `main.tex:271`, with `t = α + β`). -/
def rhsPartialFraction8 (k α β w : ℂ) : ℂ :=
  let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  (Complex.I * (α + β) * w ^ (-k - 1)) / (4 * sb * (α - β) * (w - (β + Complex.I * sb)))

/-- Defining formula for `rhsPartialFraction8`. -/
theorem rhsPartialFraction8_def (k α β w : ℂ) :
    rhsPartialFraction8 k α β w =
      let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
      (Complex.I * (α + β) * w ^ (-k - 1)) /
        (4 * sb * (α - β) * (w - (β + Complex.I * sb))) := by
  rfl

/-- Ninth rational partial fraction term (`eq:rhs9`, `main.tex:282`). -/
def rhsPartialFraction9 (k α β w : ℂ) : ℂ :=
  let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  (Complex.I * α * β * w ^ (-k)) / (4 * sb * (α - β) * (w - (β + Complex.I * sb)))

/-- Defining formula for `rhsPartialFraction9`. -/
theorem rhsPartialFraction9_def (k α β w : ℂ) :
    rhsPartialFraction9 k α β w =
      let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
      (Complex.I * α * β * w ^ (-k)) / (4 * sb * (α - β) * (w - (β + Complex.I * sb))) := by
  rfl

/-- Tenth rational partial fraction term (`eq:rhs10`, `main.tex:294`). -/
def rhsPartialFraction10 (k α β w : ℂ) : ℂ :=
  let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  (Complex.I * w ^ (-k - 2)) / (4 * sb * (α - β) * (w - (β - Complex.I * sb)))

/-- Defining formula for `rhsPartialFraction10`. -/
theorem rhsPartialFraction10_def (k α β w : ℂ) :
    rhsPartialFraction10 k α β w =
      let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
      (Complex.I * w ^ (-k - 2)) / (4 * sb * (α - β) * (w - (β - Complex.I * sb))) := by
  rfl

/-- Eleventh rational partial fraction term (`eq:rhs11`, `main.tex:305`). -/
def rhsPartialFraction11 (k α β w : ℂ) : ℂ :=
  let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  (Complex.I * (α + β) * w ^ (-k - 1)) / (4 * sb * (α - β) * (w - (β - Complex.I * sb)))

/-- Defining formula for `rhsPartialFraction11`. -/
theorem rhsPartialFraction11_def (k α β w : ℂ) :
    rhsPartialFraction11 k α β w =
      let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
      (Complex.I * (α + β) * w ^ (-k - 1)) /
        (4 * sb * (α - β) * (w - (β - Complex.I * sb))) := by
  rfl

/-- Twelfth rational partial fraction term (`eq:rhs12`, `main.tex:317`). -/
def rhsPartialFraction12 (k α β w : ℂ) : ℂ :=
  let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  (Complex.I * α * β * w ^ (-k)) / (4 * sb * (α - β) * (w - (β - Complex.I * sb)))

/-- Defining formula for `rhsPartialFraction12`. -/
theorem rhsPartialFraction12_def (k α β w : ℂ) :
    rhsPartialFraction12 k α β w =
      let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
      (Complex.I * α * β * w ^ (-k)) / (4 * sb * (α - β) * (w - (β - Complex.I * sb))) := by
  rfl

/-- Partial fraction identity (`eq:rhs1`–`eq:rhs12` in `arXiv:2210.15485v1`): the signed sum of
`rhsPartialFraction1` .. `rhsPartialFraction12` equals the rational generating integrand. -/
theorem rhsPartialFraction_sum_eq {k α β w : ℂ}
    (hw : w ≠ 0) (hαβ : α ≠ β) (hα1 : α ^ 2 ≠ 1) (hβ1 : β ^ 2 ≠ 1)
    (hw1 : w ≠ α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2))
    (hw2 : w ≠ α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2))
    (hw3 : w ≠ β + Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2))
    (hw4 : w ≠ β - Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)) :
    -rhsPartialFraction1 k α β w + rhsPartialFraction2 k α β w +
      rhsPartialFraction3 k α β w - rhsPartialFraction4 k α β w -
      rhsPartialFraction5 k α β w + rhsPartialFraction6 k α β w +
      rhsPartialFraction7 k α β w - rhsPartialFraction8 k α β w +
      rhsPartialFraction9 k α β w - rhsPartialFraction10 k α β w +
      rhsPartialFraction11 k α β w - rhsPartialFraction12 k α β w =
    (w ^ (-k - 1) * (1 - α * w) * (1 - β * w)) /
      ((w ^ 2 - 2 * α * w + 1) * (w ^ 2 - 2 * β * w + 1)) := by
  rw [rhsPartialFraction1_def, rhsPartialFraction2_def, rhsPartialFraction3_def,
    rhsPartialFraction4_def, rhsPartialFraction5_def, rhsPartialFraction6_def,
    rhsPartialFraction7_def, rhsPartialFraction8_def, rhsPartialFraction9_def,
    rhsPartialFraction10_def, rhsPartialFraction11_def, rhsPartialFraction12_def]
  dsimp only
  obtain ⟨sa, sb, w1, w2, w3, w4, hsa_eq, hsb_eq, hw1_eq, hw2_eq, hw3_eq, hw4_eq,
    hsa2, hsb2, hsa, hsb, _, _, _, _, _, _⟩ := four_root_exist hα1 hβ1
  simp only [hsa_eq, hsb_eq, hw1_eq, hw2_eq, hw3_eq, hw4_eq] at hw1 hw2 hw3 hw4 ⊢
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hsub1 : w - w1 ≠ 0 := sub_ne_zero.mpr hw1
  have hsub2 : w - w2 ≠ 0 := sub_ne_zero.mpr hw2
  have hsub3 : w - w3 ≠ 0 := sub_ne_zero.mpr hw3
  have hsub4 : w - w4 ≠ 0 := sub_ne_zero.mpr hw4
  have hfac_a : (w - w1) * (w - w2) = w ^ 2 - 2 * α * w + 1 := by
    calc (w - w1) * (w - w2) = (w - α) ^ 2 - Complex.I ^ 2 * sa ^ 2 := by
          rw [← hw1_eq, ← hw2_eq]; ring
      _ = w ^ 2 - 2 * α * w + 1 := by rw [Complex.I_sq, hsa2]; ring
  have hfac_b : (w - w3) * (w - w4) = w ^ 2 - 2 * β * w + 1 := by
    calc (w - w3) * (w - w4) = (w - β) ^ 2 - Complex.I ^ 2 * sb ^ 2 := by
          rw [← hw3_eq, ← hw4_eq]; ring
      _ = w ^ 2 - 2 * β * w + 1 := by rw [Complex.I_sq, hsb2]; ring
  have hwk2 : w ^ (-k - 2) = w ^ (-k - 1) * w⁻¹ := by
    have hs : -k - 2 = (-k - 1) - (1 : ℂ) := by ring
    rw [hs, Complex.cpow_sub _ _ hw, Complex.cpow_one, div_eq_mul_inv]
  have hwk0 : w ^ (-k) = w ^ (-k - 1) * w := by
    have hs : -k = (-k - 1) + (1 : ℂ) := by ring
    conv_lhs => rw [hs]
    rw [Complex.cpow_add _ _ hw, Complex.cpow_one]
  rw [hwk2, hwk0, ← hfac_a, ← hfac_b]
  field_simp [hw, hsa, hsb, hab, hsub1, hsub2, hsub3, hsub4]
  calc
    _ = (-Complex.I) * (1 - α * w) * (1 - β * w) *
          ((w1 - w2) * sb * ((w - w3) * (w - w4)) -
            (w3 - w4) * sa * ((w - w1) * (w - w2))) := by ring
    _ = _ := by
          have hw12 : w1 - w2 = 2 * Complex.I * sa := by rw [← hw1_eq, ← hw2_eq]; ring
          have hw34 : w3 - w4 = 2 * Complex.I * sb := by rw [← hw3_eq, ← hw4_eq]; ring
          rw [hw12, hw34, hfac_a, hfac_b]
          calc
            (-Complex.I) * (1 - α * w) * (1 - β * w) *
                (2 * Complex.I * sa * sb * (w ^ 2 - 2 * β * w + 1) -
                  2 * Complex.I * sb * sa * (w ^ 2 - 2 * α * w + 1))
                = 4 * (-Complex.I ^ 2) * (1 - α * w) * (1 - β * w) * sa * (α - β) * sb * w := by
                    ring
            _ = _ := by rw [Complex.I_sq]; ring

/-! ### Incomplete Gamma Terms (`eq:rhs1`–`eq:rhs12`) -/

/-- First incomplete-gamma LHS term (`eq:rhs1`, `main.tex:189-190`). -/
def rhsIGFTerm1 (a k α β : ℂ) : ℂ :=
  let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  let w1 : ℂ := α + Complex.I * sa
  (Complex.I * a ^ w1 * w1 ^ (-k - 2) *
      Complex.incompleteGamma (k + 2) (-((-w1) * Complex.log a))) /
    (4 * sa * Complex.Gamma (k + 2) * (α - β))

/-- Defining formula for `rhsIGFTerm1`. -/
theorem rhsIGFTerm1_def (a k α β : ℂ) :
    rhsIGFTerm1 a k α β =
      let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
      let w1 : ℂ := α + Complex.I * sa
      (Complex.I * a ^ w1 * w1 ^ (-k - 2) *
        Complex.incompleteGamma (k + 2) (-((-w1) * Complex.log a))) /
        (4 * sa * Complex.Gamma (k + 2) * (α - β)) := by
  rfl

/-- Second incomplete-gamma LHS term (`eq:rhs2`, `main.tex:200-201`, with `t = α + β`). -/
def rhsIGFTerm2 (a k α β : ℂ) : ℂ :=
  let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  let w1 : ℂ := α + Complex.I * sa
  (-Complex.I * (α + β) * a ^ w1 * w1 ^ (-k - 1) *
    Complex.incompleteGamma (k + 1) (-((-w1) * Complex.log a))) /
    (4 * sa * Complex.Gamma (k + 1) * (α - β))

/-- Defining formula for `rhsIGFTerm2`. -/
theorem rhsIGFTerm2_def (a k α β : ℂ) :
    rhsIGFTerm2 a k α β =
      let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
      let w1 : ℂ := α + Complex.I * sa
      (-Complex.I * (α + β) * a ^ w1 * w1 ^ (-k - 1) *
        Complex.incompleteGamma (k + 1) (-((-w1) * Complex.log a))) /
        (4 * sa * Complex.Gamma (k + 1) * (α - β)) := by
  rfl

/-- Third incomplete-gamma LHS term (`eq:rhs3`, `main.tex:211-212`). -/
def rhsIGFTerm3 (a k α β : ℂ) : ℂ :=
  let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  let w2 : ℂ := α - Complex.I * sa
  (-Complex.I * a ^ w2 * w2 ^ (-k - 2) *
      Complex.incompleteGamma (k + 2) (-((-w2) * Complex.log a))) /
    (4 * sa * Complex.Gamma (k + 2) * (α - β))

/-- Defining formula for `rhsIGFTerm3`. -/
theorem rhsIGFTerm3_def (a k α β : ℂ) :
    rhsIGFTerm3 a k α β =
      let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
      let w2 : ℂ := α - Complex.I * sa
      (-Complex.I * a ^ w2 * w2 ^ (-k - 2) *
        Complex.incompleteGamma (k + 2) (-((-w2) * Complex.log a))) /
        (4 * sa * Complex.Gamma (k + 2) * (α - β)) := by
  rfl

/-- Fourth incomplete-gamma LHS term (`eq:rhs4`, `main.tex:221-222`). -/
def rhsIGFTerm4 (a k α β : ℂ) : ℂ :=
  let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  let w2 : ℂ := α - Complex.I * sa
  (Complex.I * a ^ w2 * (α + β) * w2 ^ (-k - 1) *
    Complex.incompleteGamma (k + 1) (-((-w2) * Complex.log a))) /
    (4 * sa * Complex.Gamma (k + 1) * (α - β))

/-- Defining formula for `rhsIGFTerm4`. -/
theorem rhsIGFTerm4_def (a k α β : ℂ) :
    rhsIGFTerm4 a k α β =
      let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
      let w2 : ℂ := α - Complex.I * sa
      (Complex.I * a ^ w2 * (α + β) * w2 ^ (-k - 1) *
        Complex.incompleteGamma (k + 1) (-((-w2) * Complex.log a))) /
        (4 * sa * Complex.Gamma (k + 1) * (α - β)) := by
  rfl

/-- Fifth incomplete-gamma LHS term (`eq:rhs5`, `main.tex:233-234`). -/
def rhsIGFTerm5 (a k α β : ℂ) : ℂ :=
  let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  let w1 : ℂ := α + Complex.I * sa
  (Complex.I * α * β * a ^ w1 * w1 ^ (-k) *
      Complex.incompleteGamma k (-((-w1) * Complex.log a))) /
    (4 * sa * Complex.Gamma k * (α - β))

/-- Defining formula for `rhsIGFTerm5`. -/
theorem rhsIGFTerm5_def (a k α β : ℂ) :
    rhsIGFTerm5 a k α β =
      let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
      let w1 : ℂ := α + Complex.I * sa
      (Complex.I * α * β * a ^ w1 * w1 ^ (-k) *
        Complex.incompleteGamma k (-((-w1) * Complex.log a))) /
        (4 * sa * Complex.Gamma k * (α - β)) := by
  rfl

/-- Sixth incomplete-gamma LHS term (`eq:rhs6`, `main.tex:245-246`). -/
def rhsIGFTerm6 (a k α β : ℂ) : ℂ :=
  let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  let w2 : ℂ := α - Complex.I * sa
  (-Complex.I * α * β * a ^ w2 * w2 ^ (-k) *
      Complex.incompleteGamma k (-((-w2) * Complex.log a))) /
    (4 * sa * Complex.Gamma k * (α - β))

/-- Defining formula for `rhsIGFTerm6`. -/
theorem rhsIGFTerm6_def (a k α β : ℂ) :
    rhsIGFTerm6 a k α β =
      let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
      let w2 : ℂ := α - Complex.I * sa
      (-Complex.I * α * β * a ^ w2 * w2 ^ (-k) *
        Complex.incompleteGamma k (-((-w2) * Complex.log a))) /
        (4 * sa * Complex.Gamma k * (α - β)) := by
  rfl

/-- Seventh incomplete-gamma LHS term (`eq:rhs7`, `main.tex:257-258`). -/
def rhsIGFTerm7 (a k α β : ℂ) : ℂ :=
  let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  let w3 : ℂ := β + Complex.I * sb
  (-Complex.I * a ^ w3 * w3 ^ (-k - 2) *
      Complex.incompleteGamma (k + 2) (-((-w3) * Complex.log a))) /
    (4 * sb * Complex.Gamma (k + 2) * (α - β))

/-- Defining formula for `rhsIGFTerm7`. -/
theorem rhsIGFTerm7_def (a k α β : ℂ) :
    rhsIGFTerm7 a k α β =
      let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
      let w3 : ℂ := β + Complex.I * sb
      (-Complex.I * a ^ w3 * w3 ^ (-k - 2) *
        Complex.incompleteGamma (k + 2) (-((-w3) * Complex.log a))) /
        (4 * sb * Complex.Gamma (k + 2) * (α - β)) := by
  rfl

/-- Eighth incomplete-gamma LHS term (`eq:rhs8`, `main.tex:268-269`, with `t = α + β`). -/
def rhsIGFTerm8 (a k α β : ℂ) : ℂ :=
  let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  let w3 : ℂ := β + Complex.I * sb
  (Complex.I * (α + β) * a ^ w3 * w3 ^ (-k - 1) *
    Complex.incompleteGamma (k + 1) (-((-w3) * Complex.log a))) /
    (4 * sb * Complex.Gamma (k + 1) * (α - β))

/-- Defining formula for `rhsIGFTerm8`. -/
theorem rhsIGFTerm8_def (a k α β : ℂ) :
    rhsIGFTerm8 a k α β =
      let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
      let w3 : ℂ := β + Complex.I * sb
      (Complex.I * (α + β) * a ^ w3 * w3 ^ (-k - 1) *
        Complex.incompleteGamma (k + 1) (-((-w3) * Complex.log a))) /
        (4 * sb * Complex.Gamma (k + 1) * (α - β)) := by
  rfl

/-- Ninth incomplete-gamma LHS term (`eq:rhs9`, `main.tex:279-280`). -/
def rhsIGFTerm9 (a k α β : ℂ) : ℂ :=
  let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  let w3 : ℂ := β + Complex.I * sb
  (-Complex.I * α * β * a ^ w3 * w3 ^ (-k) *
      Complex.incompleteGamma k (-((-w3) * Complex.log a))) /
    (4 * sb * Complex.Gamma k * (α - β))

/-- Defining formula for `rhsIGFTerm9`. -/
theorem rhsIGFTerm9_def (a k α β : ℂ) :
    rhsIGFTerm9 a k α β =
      let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
      let w3 : ℂ := β + Complex.I * sb
      (-Complex.I * α * β * a ^ w3 * w3 ^ (-k) *
        Complex.incompleteGamma k (-((-w3) * Complex.log a))) /
        (4 * sb * Complex.Gamma k * (α - β)) := by
  rfl

/-- Tenth incomplete-gamma LHS term (`eq:rhs10`, `main.tex:291-292`). -/
def rhsIGFTerm10 (a k α β : ℂ) : ℂ :=
  let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  let w4 : ℂ := β - Complex.I * sb
  (Complex.I * a ^ w4 * w4 ^ (-k - 2) *
      Complex.incompleteGamma (k + 2) (-((-w4) * Complex.log a))) /
    (4 * sb * Complex.Gamma (k + 2) * (α - β))

/-- Defining formula for `rhsIGFTerm10`. -/
theorem rhsIGFTerm10_def (a k α β : ℂ) :
    rhsIGFTerm10 a k α β =
      let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
      let w4 : ℂ := β - Complex.I * sb
      (Complex.I * a ^ w4 * w4 ^ (-k - 2) *
        Complex.incompleteGamma (k + 2) (-((-w4) * Complex.log a))) /
        (4 * sb * Complex.Gamma (k + 2) * (α - β)) := by
  rfl

/-- Eleventh incomplete-gamma LHS term (`eq:rhs11`, `main.tex:302-303`). -/
def rhsIGFTerm11 (a k α β : ℂ) : ℂ :=
  let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  let w4 : ℂ := β - Complex.I * sb
  (-Complex.I * a ^ w4 * (α + β) * w4 ^ (-k - 1) *
    Complex.incompleteGamma (k + 1) (-((-w4) * Complex.log a))) /
    (4 * sb * Complex.Gamma (k + 1) * (α - β))

/-- Defining formula for `rhsIGFTerm11`. -/
theorem rhsIGFTerm11_def (a k α β : ℂ) :
    rhsIGFTerm11 a k α β =
      let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
      let w4 : ℂ := β - Complex.I * sb
      (-Complex.I * a ^ w4 * (α + β) * w4 ^ (-k - 1) *
        Complex.incompleteGamma (k + 1) (-((-w4) * Complex.log a))) /
        (4 * sb * Complex.Gamma (k + 1) * (α - β)) := by
  rfl

/-- Twelfth incomplete-gamma LHS term (`eq:rhs12`, `main.tex:314-315`). -/
def rhsIGFTerm12 (a k α β : ℂ) : ℂ :=
  let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  let w4 : ℂ := β - Complex.I * sb
  (Complex.I * α * β * a ^ w4 * w4 ^ (-k) *
      Complex.incompleteGamma k (-((-w4) * Complex.log a))) /
    (4 * sb * Complex.Gamma k * (α - β))

/-- Defining formula for `rhsIGFTerm12`. -/
theorem rhsIGFTerm12_def (a k α β : ℂ) :
    rhsIGFTerm12 a k α β =
      let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
      let w4 : ℂ := β - Complex.I * sb
      (Complex.I * α * β * a ^ w4 * w4 ^ (-k) *
        Complex.incompleteGamma k (-((-w4) * Complex.log a))) /
        (4 * sb * Complex.Gamma k * (α - β)) := by
  rfl

/-- Equivalence of the 12 incomplete-gamma LHS terms (`eq:rhs1`–`eq:rhs12`) at `a ↦ exp(a π)`
with `((a π)^k / Γ(k)) * chebyClosedForm a k α β`. -/
theorem rhsIGFTerm_sum_eq_chebyClosedForm {a k α β : ℂ}
    (hlog : Complex.log (Complex.exp (a * (Real.pi : ℂ))) = a * (Real.pi : ℂ))
    (ha : a ≠ 0) (hk0 : k ≠ 0) (hk1 : k + 1 ≠ 0) (hGk : Complex.Gamma k ≠ 0)
    (hαβ : α ≠ β) (hα1 : α ^ 2 ≠ 1) (hβ1 : β ^ 2 ≠ 1) :
    rhsIGFTerm1 (Complex.exp (a * (Real.pi : ℂ))) k α β +
      rhsIGFTerm2 (Complex.exp (a * (Real.pi : ℂ))) k α β +
      rhsIGFTerm3 (Complex.exp (a * (Real.pi : ℂ))) k α β +
      rhsIGFTerm4 (Complex.exp (a * (Real.pi : ℂ))) k α β +
      rhsIGFTerm5 (Complex.exp (a * (Real.pi : ℂ))) k α β +
      rhsIGFTerm6 (Complex.exp (a * (Real.pi : ℂ))) k α β +
      rhsIGFTerm7 (Complex.exp (a * (Real.pi : ℂ))) k α β +
      rhsIGFTerm8 (Complex.exp (a * (Real.pi : ℂ))) k α β +
      rhsIGFTerm9 (Complex.exp (a * (Real.pi : ℂ))) k α β +
      rhsIGFTerm10 (Complex.exp (a * (Real.pi : ℂ))) k α β +
      rhsIGFTerm11 (Complex.exp (a * (Real.pi : ℂ))) k α β +
      rhsIGFTerm12 (Complex.exp (a * (Real.pi : ℂ))) k α β =
    ((a * (Real.pi : ℂ)) ^ k / Complex.Gamma k) * chebyClosedForm a k α β := by
  rw [rhsIGFTerm1_def, rhsIGFTerm2_def, rhsIGFTerm3_def, rhsIGFTerm4_def, rhsIGFTerm5_def,
    rhsIGFTerm6_def, rhsIGFTerm7_def, rhsIGFTerm8_def, rhsIGFTerm9_def, rhsIGFTerm10_def,
    rhsIGFTerm11_def, rhsIGFTerm12_def, chebyClosedForm_def]
  dsimp only
  obtain ⟨sa, sb, w1, w2, w3, w4, hsa_eq, hsb_eq, hw1_eq, hw2_eq, hw3_eq, hw4_eq,
    _, _, hsa, hsb, _, _, _, _, _, _⟩ := four_root_exist hα1 hβ1
  rw [hsa_eq, hsb_eq, hw1_eq, hw2_eq, hw3_eq, hw4_eq]
  set ap : ℂ := a * (Real.pi : ℂ)
  have hcpow_exp : ∀ w : ℂ, (Complex.exp ap) ^ w = Complex.exp (ap * w) := fun w ↦ by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero ap), hlog]
  have harg_exp : ∀ w : ℂ, -((-w) * Complex.log (Complex.exp ap)) = ap * w := fun w ↦ by
    rw [hlog]; ring
  simp only [hcpow_exp, harg_exp]
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hap : ap ≠ 0 := mul_ne_zero ha (by exact_mod_cast Real.pi_ne_zero)
  have hapk : ap ^ k ≠ 0 := by rw [Complex.cpow_def_of_ne_zero hap]; exact Complex.exp_ne_zero _
  have hGk1 : Complex.Gamma (k + 1) = k * Complex.Gamma k := Complex.Gamma_add_one k hk0
  have hGk2 : Complex.Gamma (k + 2) = (k + 1) * (k * Complex.Gamma k) := by
    have hk2 : k + 2 = (k + 1) + 1 := by ring
    rw [hk2, Complex.Gamma_add_one (k + 1) hk1, hGk1]
  rw [hGk2, hGk1]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI, hk0, hk1, hGk, hapk, hsa, hsb, hab]
  rw [Complex.I_sq]
  ring

end Papers.arxiv_2210_15485

end

end
