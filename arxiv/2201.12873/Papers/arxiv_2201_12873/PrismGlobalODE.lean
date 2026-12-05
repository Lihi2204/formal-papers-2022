module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Piunovskiy and Bakhti Vasiev,
"Modelling Ethnogenesis", arXiv:2201.12873 (v1), https://arxiv.org/abs/2201.12873.
Original paper copyright (c) 2022 Alexey Piunovskiy and Bakhti Vasiev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of the
license; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.ODE.PicardLindelof
public import Papers.arxiv_2201_12873.Defs
public import Papers.arxiv_2201_12873.ThreeVarEquilibria

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Invariant Log-Prisms, Truncated Vector Field, and Global ODE Well-Posedness

Formalization of the Appendix invariance and global well-posedness results of Piunovskiy and
Vasiev, *"Modelling Ethnogenesis"* (`arXiv:2201.12873v1`, `Gumilev9.tex` lines 370–485), under
standard Lean axioms:

1. **Closed log-prism and admissible prism parameters**: `logPrism a b c`, `IsValidPrismBounds`,
   and existence `exists_validPrismBounds` of admissible prism bounds `(a, b, c)` under the
   standing parameter regime `ThreeVarParams.IsStandard` and positive initial data (`Gumilev9.tex`,
   lines 370–397).
2. **Inward-pointing boundary drift (Appendix Remark 7.1)**:
   `threeVarBracket_{zero,two,one}_neg_of_eq`, `threeVarField_{zero,two,one}_neg_of_eq`, and
   `logThreeVarField_{zero,two,one}_neg_of_eq_log` showing strict negativity on each prism
   face—for all `y > 0` (`v₂ ∈ ℝ`) on the `x = a` and `z = c` faces, and for `x ≤ a, z ≤ c` on
   the `y = b` face (`Gumilev9.tex`, Remark `rst1`, lines 399–406).
3. **Radial prism projection and truncated log-field**: `prismGauge`, `radialPrismProj`, and
   `truncatedLogThreeVarField`, proving prism invariance, boundary attainment, global Lipschitz
   regularity of `v ↦ expVec (radialPrismProj a b c v)` and `truncatedLogThreeVarField p a b c`,
   and uniform boundedness `norm_truncatedLogThreeVarField_le` (`Gumilev9.tex`, lines 408–429).
4. **Expanding sequence of prisms (Appendix Condition 7.1)**: `IsPrismSequence`, explicit
   recursive construction `prismSeq`, existence `exists_isPrismSequence`, and exhaustion
   `iUnion_logPrism_eq_univ` (`Gumilev9.tex`, Condition `con1`, lines 440–478).
5. **Global forward well-posedness on `[0, ∞)` (Appendix Remark 7.2)**: global existence,
   uniqueness, prism invariance, strict positivity, and uniform boundedness on `[0, ∞)` for the
   logarithmic system (9) (`existsUnique_global_logThreeVarField`) and the original three-variable
   ethnogenesis system (7) (`existsUnique_global_threeVarField`) (`Gumilev9.tex`, Remark `rode`,
   lines 431–436).

## Main declarations

* `Papers.arxiv_2201_12873.logPrism`, `Papers.arxiv_2201_12873.IsValidPrismBounds`,
  `Papers.arxiv_2201_12873.exists_validPrismBounds`: closed log-prism `Π` and existence of
  admissible bounds `(a, b, c)`.
* `Papers.arxiv_2201_12873.threeVarBracket_zero_neg_of_eq`,
  `Papers.arxiv_2201_12873.threeVarField_zero_neg_of_eq`,
  `Papers.arxiv_2201_12873.logThreeVarField_zero_neg_of_eq_log`,
  `Papers.arxiv_2201_12873.threeVarBracket_two_neg_of_eq`,
  `Papers.arxiv_2201_12873.threeVarField_two_neg_of_eq`,
  `Papers.arxiv_2201_12873.logThreeVarField_two_neg_of_eq_log`,
  `Papers.arxiv_2201_12873.threeVarBracket_one_neg_of_eq`,
  `Papers.arxiv_2201_12873.threeVarField_one_neg_of_eq`,
  `Papers.arxiv_2201_12873.logThreeVarField_one_neg_of_eq_log`: inward-pointing drift on the
  three faces for (7) and (8)–(9) (`Gumilev9.tex`, Remark `rst1`).
* `Papers.arxiv_2201_12873.prismGauge`, `Papers.arxiv_2201_12873.radialPrismProj`,
  `Papers.arxiv_2201_12873.truncatedLogThreeVarField`,
  `Papers.arxiv_2201_12873.lipschitzWith_truncatedLogThreeVarField`,
  `Papers.arxiv_2201_12873.norm_truncatedLogThreeVarField_le`: radial projection onto `Π` and
  globally bounded Lipschitz truncated vector field.
* `Papers.arxiv_2201_12873.IsPrismSequence`, `Papers.arxiv_2201_12873.prismSeq`,
  `Papers.arxiv_2201_12873.exists_isPrismSequence`,
  `Papers.arxiv_2201_12873.iUnion_logPrism_eq_univ`: expanding sequence of prisms (`Gumilev9.tex`,
  Condition `con1`).
* `Papers.arxiv_2201_12873.existsUnique_global_logThreeVarField`,
  `Papers.arxiv_2201_12873.existsUnique_global_threeVarField`: global forward existence,
  uniqueness, strict positivity, and boundedness on `[0, ∞)` (`Gumilev9.tex`, Remark `rode`).

## Source correspondence

* `Gumilev9.tex` (`arXiv:2201.12873v1`):
  * Prism `Π` and inequalities `(e8pr)` (lines 370–397): `logPrism`, `IsValidPrismBounds`,
    `exists_validPrismBounds`.
  * Remark `rst1` (lines 399–406): `threeVarBracket_{zero,two,one}_neg_of_eq`,
    `threeVarField_{zero,two,one}_neg_of_eq`, `logThreeVarField_{zero,two,one}_neg_of_eq_log`.
  * Radial truncation outside `Π` (lines 408–429): `prismGauge`, `radialPrismProj`,
    `truncatedLogThreeVarField`, `lipschitzWith_truncatedLogThreeVarField`,
    `norm_truncatedLogThreeVarField_le`.
  * Remark `rode` (lines 431–436): `existsUnique_global_logThreeVarField`,
    `existsUnique_global_threeVarField`.
  * Condition `con1` and sequence construction (lines 440–478): `IsPrismSequence`, `prismSeq`,
    `exists_isPrismSequence`, `iUnion_logPrism_eq_univ`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2201_12873

/-! ### 1. Closed log-prism and valid prism parameters (`Gumilev9.tex`, lines 370–397) -/

section PrismBounds

/-- The closed logarithmic prism
`Π = {(v₁, v₂, v₃) ∈ ℝ³ | v₁ ≤ ln a, v₂ ≤ ln b, v₃ ≤ ln c}` (`Gumilev9.tex`, line 392). -/
@[expose] def logPrism (a b c : ℝ) : Set (Fin 3 → ℝ) :=
  {v | v 0 ≤ Real.log a ∧ v 1 ≤ Real.log b ∧ v 2 ≤ Real.log c}

/-- Definitional unfolding of `logPrism`. -/
theorem logPrism_def (a b c : ℝ) :
    logPrism a b c = {v | v 0 ≤ Real.log a ∧ v 1 ≤ Real.log b ∧ v 2 ≤ Real.log c} := rfl

/-- Membership characterization for `logPrism a b c`. -/
@[grind =]
theorem mem_logPrism_iff {a b c : ℝ} {v : Fin 3 → ℝ} :
    v ∈ logPrism a b c ↔ v 0 ≤ Real.log a ∧ v 1 ≤ Real.log b ∧ v 2 ≤ Real.log c := by rfl

/-- Monotonicity of `logPrism a b c` with respect to positive bounds `(a, b, c)`. -/
theorem logPrism_mono {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (hc₁ : 0 < c₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) :
    logPrism a₁ b₁ c₁ ⊆ logPrism a₂ b₂ c₂ := by
  intro v hv
  exact ⟨hv.1.trans (Real.log_le_log ha₁ ha),
    hv.2.1.trans (Real.log_le_log hb₁ hb),
    hv.2.2.trans (Real.log_le_log hc₁ hc)⟩

/-- Admissibility condition on prism bounds `(a, b, c)` for parameters `p` and initial state `u₀`
(`Gumilev9.tex`, lines 371–397, including equation `(e8pr)`). -/
@[expose] def IsValidPrismBounds (p : ThreeVarParams) (u₀ : Fin 3 → ℝ) (a b c : ℝ) : Prop :=
  (1 < a ∧ 1 < b ∧ 1 < c) ∧
  (u₀ 0 < a ∧ u₀ 1 < b ∧ u₀ 2 < c) ∧
  (∀ z ≤ c, (1 - a) * (a - p.α₁) - p.β₁₂ * p.y₀ + p.β₁₃ * (z - p.z₀) < 0) ∧
  (∀ x ≤ a, (p.z₀ - c) * (c - p.α₂) + p.β₃₁ * x - p.β₃₂ * p.y₀ < 0) ∧
  p.y₀ + p.β₂₁ * a + p.β₂₃ * (c - p.z₀) < b

/-- Definitional unfolding of `IsValidPrismBounds`. -/
theorem isValidPrismBounds_def (p : ThreeVarParams) (u₀ : Fin 3 → ℝ) (a b c : ℝ) :
    IsValidPrismBounds p u₀ a b c =
      ((1 < a ∧ 1 < b ∧ 1 < c) ∧
      (u₀ 0 < a ∧ u₀ 1 < b ∧ u₀ 2 < c) ∧
      (∀ z ≤ c, (1 - a) * (a - p.α₁) - p.β₁₂ * p.y₀ + p.β₁₃ * (z - p.z₀) < 0) ∧
      (∀ x ≤ a, (p.z₀ - c) * (c - p.α₂) + p.β₃₁ * x - p.β₃₂ * p.y₀ < 0) ∧
      p.y₀ + p.β₂₁ * a + p.β₂₃ * (c - p.z₀) < b) := rfl

/-- Equational characterization of `IsValidPrismBounds`. -/
@[grind =]
theorem isValidPrismBounds_iff {p : ThreeVarParams} {u₀ : Fin 3 → ℝ} {a b c : ℝ} :
    IsValidPrismBounds p u₀ a b c ↔
      (1 < a ∧ 1 < b ∧ 1 < c) ∧
      (u₀ 0 < a ∧ u₀ 1 < b ∧ u₀ 2 < c) ∧
      (∀ z ≤ c, (1 - a) * (a - p.α₁) - p.β₁₂ * p.y₀ + p.β₁₃ * (z - p.z₀) < 0) ∧
      (∀ x ≤ a, (p.z₀ - c) * (c - p.α₂) + p.β₃₁ * x - p.β₃₂ * p.y₀ < 0) ∧
      p.y₀ + p.β₂₁ * a + p.β₂₃ * (c - p.z₀) < b := by rfl

private lemma neg_sq_add_linear_lt_zero {B C x : ℝ} (hx : |B| + |C| + 2 ≤ x) :
    -x ^ 2 + B * x + C < 0 := by
  have hx1 : 1 ≤ x := by
    have hB : 0 ≤ |B| := abs_nonneg B
    have hC : 0 ≤ |C| := abs_nonneg C
    linarith
  have hBx : B * x ≤ |B| * x :=
    mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
  have hCx : C ≤ |C| * x := by
    calc
      C ≤ |C| := le_abs_self C
      _ = |C| * 1 := (mul_one _).symm
      _ ≤ |C| * x := mul_le_mul_of_nonneg_left hx1 (abs_nonneg C)
  have hxpos : 0 < x := by linarith
  have hxx : (|B| + |C| + 2) * x ≤ x * x :=
    mul_le_mul_of_nonneg_right hx (le_of_lt hxpos)
  nlinarith

/-- Under the standing parameter regime `p.IsStandard` and arbitrary initial data `u₀`, there
always exist admissible prism bounds `(a, b, c)` satisfying `IsValidPrismBounds p u₀ a b c`
(`Gumilev9.tex`, lines 370–397). -/
theorem exists_validPrismBounds {p : ThreeVarParams} (hp : p.IsStandard) (u₀ : Fin 3 → ℝ) :
    ∃ a b c : ℝ, IsValidPrismBounds p u₀ a b c := by
  obtain ⟨_, _, _, _, _, hβ₁₃, _, _, hβ₃₁, _, _, _, _⟩ := hp
  set B₁ : ℝ := 1 + p.α₁ + p.β₁₃
  set C₁ : ℝ := -(p.α₁ + p.β₁₂ * p.y₀ + p.β₁₃ * p.z₀)
  set B₃ : ℝ := p.z₀ + p.α₂ + p.β₃₁
  set C₃ : ℝ := -(p.z₀ * p.α₂ + p.β₃₂ * p.y₀)
  set a : ℝ :=
    max (max 2 (max (u₀ 0 + 1) (u₀ 2 + 1))) (max (|B₁| + |C₁| + 2) (|B₃| + |C₃| + 2))
  set b : ℝ := max 2 (max (u₀ 1 + 1) (p.y₀ + p.β₂₁ * a + p.β₂₃ * (a - p.z₀) + 1))
  refine ⟨a, b, a, ?_, ?_, ?_, ?_, ?_⟩
  · have ha2 : 2 ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
    have hb2 : 2 ≤ b := le_max_left _ _
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hu0 : u₀ 0 + 1 ≤ a :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    have hu1 : u₀ 1 + 1 ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
    have hu2 : u₀ 2 + 1 ≤ a :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro z hz
    have haB : |B₁| + |C₁| + 2 ≤ a :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hquad : -a ^ 2 + B₁ * a + C₁ < 0 := neg_sq_add_linear_lt_zero haB
    have hzle : p.β₁₃ * (z - p.z₀) ≤ p.β₁₃ * (a - p.z₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hβ₁₃)
    have _hid : (1 - a) * (a - p.α₁) - p.β₁₂ * p.y₀ + p.β₁₃ * (a - p.z₀) =
        -a ^ 2 + B₁ * a + C₁ := by
      simp only [B₁, C₁]
      ring
    linarith
  · intro x hx
    have haB : |B₃| + |C₃| + 2 ≤ a :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hquad : -a ^ 2 + B₃ * a + C₃ < 0 := neg_sq_add_linear_lt_zero haB
    have hxle : p.β₃₁ * x ≤ p.β₃₁ * a :=
      mul_le_mul_of_nonneg_left hx (le_of_lt hβ₃₁)
    have _hid : (p.z₀ - a) * (a - p.α₂) + p.β₃₁ * a - p.β₃₂ * p.y₀ =
        -a ^ 2 + B₃ * a + C₃ := by
      simp only [B₃, C₃]
      ring
    linarith
  · have hb_rhs : p.y₀ + p.β₂₁ * a + p.β₂₃ * (a - p.z₀) + 1 ≤ b :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith

end PrismBounds

/-! ### 2. Inward-pointing boundary inequalities (Remark 7.1, `Gumilev9.tex`, lines 399–406) -/

section BoundaryInequalities

/-- Appendix Remark 7.1 (`rst1`, item 1) for the first square bracket in (7): when `u 0 = a`,
`0 < u 1`, and `u 2 ≤ c`, `threeVarBracket p u 0 < 0` for all `u 1 > 0`. -/
theorem threeVarBracket_zero_neg_of_eq {p : ThreeVarParams} (hp : p.IsStandard) {a c : ℝ}
    (hface1 : ∀ z ≤ c, (1 - a) * (a - p.α₁) - p.β₁₂ * p.y₀ + p.β₁₃ * (z - p.z₀) < 0)
    {u : Fin 3 → ℝ} (hu0 : u 0 = a) (hu1 : 0 < u 1) (hu2 : u 2 ≤ c) :
    threeVarBracket p u 0 < 0 := by
  obtain ⟨_, _, _, _, hβ₁₂, _, _, _, _, _, _, _, _⟩ := hp
  have hβ12_term : p.β₁₂ * (u 1 - p.y₀) ≤ -p.β₁₂ * p.y₀ := by
    have hnonpos : p.β₁₂ * u 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβ₁₂ (le_of_lt hu1)
    linarith
  simp only [threeVarBracket_zero, hu0]
  linarith [hface1 (u 2) hu2]

/-- Appendix Remark 7.1 (`rst1`, item 1) for the first component of (7): when `0 < a`, `u 0 = a`,
`0 < u 1`, and `u 2 ≤ c`, `threeVarField p u 0 < 0` for all `u 1 > 0`. -/
theorem threeVarField_zero_neg_of_eq {p : ThreeVarParams} (hp : p.IsStandard) {a c : ℝ}
    (ha : 0 < a)
    (hface1 : ∀ z ≤ c, (1 - a) * (a - p.α₁) - p.β₁₂ * p.y₀ + p.β₁₃ * (z - p.z₀) < 0)
    {u : Fin 3 → ℝ} (hu0 : u 0 = a) (hu1 : 0 < u 1) (hu2 : u 2 ≤ c) :
    threeVarField p u 0 < 0 := by
  have hbr := threeVarBracket_zero_neg_of_eq hp hface1 hu0 hu1 hu2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hγ₁, _, _⟩ := hp
  simp only [threeVarField_apply, threeVarRate_zero, hu0]
  exact mul_neg_of_pos_of_neg (mul_pos hγ₁ ha) hbr

/-- Appendix Remark 7.1 (`rst1`, item 1) for (8)–(9): when `v 0 = Real.log a` and
`v 2 ≤ Real.log c`, `logThreeVarField p v 0 < 0` for all `v 1 : ℝ`. -/
theorem logThreeVarField_zero_neg_of_eq_log {p : ThreeVarParams} (hp : p.IsStandard) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (hface1 : ∀ z ≤ c, (1 - a) * (a - p.α₁) - p.β₁₂ * p.y₀ + p.β₁₃ * (z - p.z₀) < 0)
    {v : Fin 3 → ℝ} (hv0 : v 0 = Real.log a) (hv2 : v 2 ≤ Real.log c) :
    logThreeVarField p v 0 < 0 := by
  have hexp0 : expVec v 0 = a := by simp [expVec_apply, hv0, Real.exp_log ha]
  have hexp2 : expVec v 2 ≤ c := (Real.exp_le_exp.mpr hv2).trans_eq (Real.exp_log hc)
  have hbr := threeVarBracket_zero_neg_of_eq hp hface1 hexp0 (Real.exp_pos (v 1)) hexp2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hγ₁, _, _⟩ := hp
  simp only [logThreeVarField_apply, threeVarRate_zero]
  exact mul_neg_of_pos_of_neg hγ₁ hbr

/-- Appendix Remark 7.1 (`rst1`, item 2) for the third square bracket in (7): when `u 0 ≤ a`,
`0 < u 1`, and `u 2 = c`, `threeVarBracket p u 2 < 0` for all `u 1 > 0`. -/
theorem threeVarBracket_two_neg_of_eq {p : ThreeVarParams} (hp : p.IsStandard) {a c : ℝ}
    (hface3 : ∀ x ≤ a, (p.z₀ - c) * (c - p.α₂) + p.β₃₁ * x - p.β₃₂ * p.y₀ < 0)
    {u : Fin 3 → ℝ} (hu0 : u 0 ≤ a) (hu1 : 0 < u 1) (hu2 : u 2 = c) :
    threeVarBracket p u 2 < 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hβ₃₂, _, _, _⟩ := hp
  have hβ32_term : p.β₃₂ * (u 1 - p.y₀) ≤ -p.β₃₂ * p.y₀ := by
    have hnonpos : p.β₃₂ * u 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβ₃₂ (le_of_lt hu1)
    linarith
  simp only [threeVarBracket_two, hu2]
  linarith [hface3 (u 0) hu0]

/-- Appendix Remark 7.1 (`rst1`, item 2) for the third component of (7): when `0 < c`, `u 0 ≤ a`,
`0 < u 1`, and `u 2 = c`, `threeVarField p u 2 < 0` for all `u 1 > 0`. -/
theorem threeVarField_two_neg_of_eq {p : ThreeVarParams} (hp : p.IsStandard) {a c : ℝ}
    (hc : 0 < c)
    (hface3 : ∀ x ≤ a, (p.z₀ - c) * (c - p.α₂) + p.β₃₁ * x - p.β₃₂ * p.y₀ < 0)
    {u : Fin 3 → ℝ} (hu0 : u 0 ≤ a) (hu1 : 0 < u 1) (hu2 : u 2 = c) :
    threeVarField p u 2 < 0 := by
  have hbr := threeVarBracket_two_neg_of_eq hp hface3 hu0 hu1 hu2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hγ₃⟩ := hp
  simp only [threeVarField_apply, threeVarRate_two, hu2]
  exact mul_neg_of_pos_of_neg (mul_pos hγ₃ hc) hbr

/-- Appendix Remark 7.1 (`rst1`, item 2) for (8)–(9): when `v 0 ≤ Real.log a` and
`v 2 = Real.log c`, `logThreeVarField p v 2 < 0` for all `v 1 : ℝ`. -/
theorem logThreeVarField_two_neg_of_eq_log {p : ThreeVarParams} (hp : p.IsStandard) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (hface3 : ∀ x ≤ a, (p.z₀ - c) * (c - p.α₂) + p.β₃₁ * x - p.β₃₂ * p.y₀ < 0)
    {v : Fin 3 → ℝ} (hv0 : v 0 ≤ Real.log a) (hv2 : v 2 = Real.log c) :
    logThreeVarField p v 2 < 0 := by
  have hexp0 : expVec v 0 ≤ a := (Real.exp_le_exp.mpr hv0).trans_eq (Real.exp_log ha)
  have hexp2 : expVec v 2 = c := by simp [expVec_apply, hv2, Real.exp_log hc]
  have hbr := threeVarBracket_two_neg_of_eq hp hface3 hexp0 (Real.exp_pos (v 1)) hexp2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hγ₃⟩ := hp
  simp only [logThreeVarField_apply, threeVarRate_two]
  exact mul_neg_of_pos_of_neg hγ₃ hbr

/-- Appendix Remark 7.1 (`rst1`, item 3) for the second square bracket in (7): when `u 0 ≤ a`,
`u 1 = b`, and `u 2 ≤ c`, `threeVarBracket p u 1 < 0`. -/
theorem threeVarBracket_one_neg_of_eq {p : ThreeVarParams} (hp : p.IsStandard) {a b c : ℝ}
    (hface2 : p.y₀ + p.β₂₁ * a + p.β₂₃ * (c - p.z₀) < b)
    {u : Fin 3 → ℝ} (hu0 : u 0 ≤ a) (hu1 : u 1 = b) (hu2 : u 2 ≤ c) :
    threeVarBracket p u 1 < 0 := by
  obtain ⟨_, _, _, _, _, _, hβ₂₁, hβ₂₃, _, _, _, _, _⟩ := hp
  have hβ21_term : p.β₂₁ * u 0 ≤ p.β₂₁ * a := mul_le_mul_of_nonneg_left hu0 (le_of_lt hβ₂₁)
  have hβ23_term : p.β₂₃ * (u 2 - p.z₀) ≤ p.β₂₃ * (c - p.z₀) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hβ₂₃)
  simp only [threeVarBracket_one, hu1]
  linarith

/-- Appendix Remark 7.1 (`rst1`, item 3) for the second component of (7): when `0 < b`, `u 0 ≤ a`,
`u 1 = b`, and `u 2 ≤ c`, `threeVarField p u 1 < 0`. -/
theorem threeVarField_one_neg_of_eq {p : ThreeVarParams} (hp : p.IsStandard) {a b c : ℝ}
    (hb : 0 < b) (hface2 : p.y₀ + p.β₂₁ * a + p.β₂₃ * (c - p.z₀) < b)
    {u : Fin 3 → ℝ} (hu0 : u 0 ≤ a) (hu1 : u 1 = b) (hu2 : u 2 ≤ c) :
    threeVarField p u 1 < 0 := by
  have hbr := threeVarBracket_one_neg_of_eq hp hface2 hu0 hu1 hu2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hγ₂, _⟩ := hp
  simp only [threeVarField_apply, threeVarRate_one, hu1]
  exact mul_neg_of_pos_of_neg (mul_pos hγ₂ hb) hbr

/-- Appendix Remark 7.1 (`rst1`, item 3) for (8)–(9): when `v 0 ≤ Real.log a`, `v 1 = Real.log b`,
and `v 2 ≤ Real.log c`, `logThreeVarField p v 1 < 0`. -/
theorem logThreeVarField_one_neg_of_eq_log {p : ThreeVarParams} (hp : p.IsStandard) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hface2 : p.y₀ + p.β₂₁ * a + p.β₂₃ * (c - p.z₀) < b)
    {v : Fin 3 → ℝ} (hv0 : v 0 ≤ Real.log a) (hv1 : v 1 = Real.log b)
    (hv2 : v 2 ≤ Real.log c) :
    logThreeVarField p v 1 < 0 := by
  have hexp0 : expVec v 0 ≤ a := (Real.exp_le_exp.mpr hv0).trans_eq (Real.exp_log ha)
  have hexp1 : expVec v 1 = b := by simp [expVec_apply, hv1, Real.exp_log hb]
  have hexp2 : expVec v 2 ≤ c := (Real.exp_le_exp.mpr hv2).trans_eq (Real.exp_log hc)
  have hbr := threeVarBracket_one_neg_of_eq hp hface2 hexp0 hexp1 hexp2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hγ₂, _⟩ := hp
  simp only [logThreeVarField_apply, threeVarRate_one]
  exact mul_neg_of_pos_of_neg hγ₂ hbr

end BoundaryInequalities

/-! ### 3. Radial prism projection and truncated vector field (`Gumilev9.tex`, lines 408–429) -/

section RadialTruncation

/-- Radial gauge `m(v) = max(1, v₁ / ln a, v₂ / ln b, v₃ / ln c)` used to radially retract points
outside `logPrism a b c` onto its boundary (`Gumilev9.tex`, line 408). -/
@[expose] def prismGauge (a b c : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  max 1 (max (v 0 / Real.log a) (max (v 1 / Real.log b) (v 2 / Real.log c)))

/-- Definitional unfolding of `prismGauge`. -/
theorem prismGauge_def (a b c : ℝ) (v : Fin 3 → ℝ) :
    prismGauge a b c v =
      max 1 (max (v 0 / Real.log a) (max (v 1 / Real.log b) (v 2 / Real.log c))) := rfl

/-- Evaluation lemma for `prismGauge`. -/
theorem prismGauge_apply (a b c : ℝ) (v : Fin 3 → ℝ) :
    prismGauge a b c v =
      max 1 (max (v 0 / Real.log a) (max (v 1 / Real.log b) (v 2 / Real.log c))) := rfl

/-- The radial gauge always satisfies `1 ≤ prismGauge a b c v`. -/
theorem one_le_prismGauge (a b c : ℝ) (v : Fin 3 → ℝ) : 1 ≤ prismGauge a b c v :=
  le_max_left _ _

/-- Radial projection `v ↦ v / prismGauge a b c v` mapping `ℝ³` onto `logPrism a b c` while
fixing `logPrism a b c` pointwise (`Gumilev9.tex`, line 408). -/
@[expose] def radialPrismProj (a b c : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ v i / prismGauge a b c v

/-- Definitional unfolding of `radialPrismProj`. -/
theorem radialPrismProj_def (a b c : ℝ) (v : Fin 3 → ℝ) :
    radialPrismProj a b c v = fun i ↦ v i / prismGauge a b c v := rfl

/-- Coordinatewise evaluation of `radialPrismProj`. -/
theorem radialPrismProj_apply (a b c : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    radialPrismProj a b c v i = v i / prismGauge a b c v := rfl

/-- For `1 < a, 1 < b, 1 < c`, `radialPrismProj a b c v` always belongs to `logPrism a b c`. -/
theorem radialPrismProj_mem_logPrism {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (v : Fin 3 → ℝ) :
    radialPrismProj a b c v ∈ logPrism a b c := by
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlb : 0 < Real.log b := Real.log_pos hb
  have hlc : 0 < Real.log c := Real.log_pos hc
  have hm : 0 < prismGauge a b c v := lt_of_lt_of_le zero_lt_one (one_le_prismGauge a b c v)
  refine ⟨?_, ?_, ?_⟩
  · rw [radialPrismProj_apply, div_le_iff₀ hm]
    have h0 : v 0 / Real.log a ≤ prismGauge a b c v :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h0' : v 0 ≤ prismGauge a b c v * Real.log a := (div_le_iff₀ hla).mp h0
    linarith [mul_comm (prismGauge a b c v) (Real.log a)]
  · rw [radialPrismProj_apply, div_le_iff₀ hm]
    have h1 : v 1 / Real.log b ≤ prismGauge a b c v :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    have h1' : v 1 ≤ prismGauge a b c v * Real.log b := (div_le_iff₀ hlb).mp h1
    linarith [mul_comm (prismGauge a b c v) (Real.log b)]
  · rw [radialPrismProj_apply, div_le_iff₀ hm]
    have h2 : v 2 / Real.log c ≤ prismGauge a b c v :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    have h2' : v 2 ≤ prismGauge a b c v * Real.log c := (div_le_iff₀ hlc).mp h2
    linarith [mul_comm (prismGauge a b c v) (Real.log c)]

/-- `radialPrismProj a b c` restricts to the identity on `logPrism a b c`. -/
theorem radialPrismProj_eq_self_of_mem {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    {v : Fin 3 → ℝ} (hv : v ∈ logPrism a b c) :
    radialPrismProj a b c v = v := by
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlb : 0 < Real.log b := Real.log_pos hb
  have hlc : 0 < Real.log c := Real.log_pos hc
  have hm : prismGauge a b c v = 1 := by
    apply le_antisymm _ (one_le_prismGauge a b c v)
    simp only [prismGauge_apply, max_le_iff]
    exact ⟨le_rfl, (div_le_one hla).mpr hv.1, (div_le_one hlb).mpr hv.2.1,
      (div_le_one hlc).mpr hv.2.2⟩
  ext i
  rw [radialPrismProj_apply, hm, div_one]

/-- When `v 0 > Real.log a` and `v 0 / Real.log a` dominates the other two ratios, the `0`-th
coordinate of `radialPrismProj a b c v` equals `Real.log a`. -/
theorem radialPrismProj_eq_log_of_gt_zero {a b c : ℝ} (ha : 1 < a) {v : Fin 3 → ℝ}
    (hv0 : Real.log a < v 0) (h01 : v 1 / Real.log b ≤ v 0 / Real.log a)
    (h02 : v 2 / Real.log c ≤ v 0 / Real.log a) :
    radialPrismProj a b c v 0 = Real.log a := by
  have hla : 0 < Real.log a := Real.log_pos ha
  have h1 : 1 < v 0 / Real.log a := (one_lt_div hla).mpr hv0
  have hm : prismGauge a b c v = v 0 / Real.log a := by
    simp only [prismGauge_apply]
    rw [max_eq_left (max_le h01 h02), max_eq_right (le_of_lt h1)]
  rw [radialPrismProj_apply, hm, div_div_eq_mul_div, mul_comm,
    mul_div_cancel_right₀ _ (by linarith : v 0 ≠ 0)]

/-- When `v 1 > Real.log b` and `v 1 / Real.log b` dominates the other two ratios, the `1`-st
coordinate of `radialPrismProj a b c v` equals `Real.log b`. -/
theorem radialPrismProj_eq_log_of_gt_one {a b c : ℝ} (hb : 1 < b) {v : Fin 3 → ℝ}
    (hv1 : Real.log b < v 1) (h10 : v 0 / Real.log a ≤ v 1 / Real.log b)
    (h12 : v 2 / Real.log c ≤ v 1 / Real.log b) :
    radialPrismProj a b c v 1 = Real.log b := by
  have hlb : 0 < Real.log b := Real.log_pos hb
  have h1 : 1 < v 1 / Real.log b := (one_lt_div hlb).mpr hv1
  have hm : prismGauge a b c v = v 1 / Real.log b := by
    simp only [prismGauge_apply]
    have hmax12 : max (v 1 / Real.log b) (v 2 / Real.log c) = v 1 / Real.log b := max_eq_left h12
    rw [hmax12, max_eq_right h10, max_eq_right (le_of_lt h1)]
  rw [radialPrismProj_apply, hm, div_div_eq_mul_div, mul_comm,
    mul_div_cancel_right₀ _ (by linarith : v 1 ≠ 0)]

/-- When `v 2 > Real.log c` and `v 2 / Real.log c` dominates the other two ratios, the `2`-nd
coordinate of `radialPrismProj a b c v` equals `Real.log c`. -/
theorem radialPrismProj_eq_log_of_gt_two {a b c : ℝ} (hc : 1 < c) {v : Fin 3 → ℝ}
    (hv2 : Real.log c < v 2) (h20 : v 0 / Real.log a ≤ v 2 / Real.log c)
    (h21 : v 1 / Real.log b ≤ v 2 / Real.log c) :
    radialPrismProj a b c v 2 = Real.log c := by
  have hlc : 0 < Real.log c := Real.log_pos hc
  have h1 : 1 < v 2 / Real.log c := (one_lt_div hlc).mpr hv2
  have hm : prismGauge a b c v = v 2 / Real.log c := by
    simp only [prismGauge_apply]
    have hmax12 : max (v 1 / Real.log b) (v 2 / Real.log c) = v 2 / Real.log c := max_eq_right h21
    rw [hmax12, max_eq_right h20, max_eq_right (le_of_lt h1)]
  rw [radialPrismProj_apply, hm, div_div_eq_mul_div, mul_comm,
    mul_div_cancel_right₀ _ (by linarith : v 2 ≠ 0)]

private lemma abs_max_sub_max_le (x₁ y₁ x₂ y₂ : ℝ) :
    |max x₁ y₁ - max x₂ y₂| ≤ max |x₁ - x₂| |y₁ - y₂| := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    exact max_le
      (by linarith [le_abs_self (x₁ - x₂), le_max_left x₂ y₂, le_max_left |x₁ - x₂| |y₁ - y₂|])
      (by linarith [le_abs_self (y₁ - y₂), le_max_right x₂ y₂, le_max_right |x₁ - x₂| |y₁ - y₂|])
  · rw [sub_le_iff_le_add]
    exact max_le
      (by linarith [neg_le_abs (x₁ - x₂), le_max_left x₁ y₁, le_max_left |x₁ - x₂| |y₁ - y₂|])
      (by linarith [neg_le_abs (y₁ - y₂), le_max_right x₁ y₁, le_max_right |x₁ - x₂| |y₁ - y₂|])

private lemma abs_prismGauge_sub_le {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (v w : Fin 3 → ℝ) :
    |prismGauge a b c v - prismGauge a b c w| ≤
      max (1 / Real.log a) (max (1 / Real.log b) (1 / Real.log c)) * ‖v - w‖ := by
  have hla : 0 < Real.log a := Real.log_pos ha
  have hlb : 0 < Real.log b := Real.log_pos hb
  have hlc : 0 < Real.log c := Real.log_pos hc
  set κ := max (1 / Real.log a) (max (1 / Real.log b) (1 / Real.log c))
  have h0 : |v 0 / Real.log a - w 0 / Real.log a| ≤ κ * ‖v - w‖ := by
    rw [← sub_div, abs_div, abs_of_pos hla, div_eq_mul_inv]
    calc
      |v 0 - w 0| * (Real.log a)⁻¹ = (1 / Real.log a) * |v 0 - w 0| := by ring
      _ ≤ κ * ‖v - w‖ := by
        gcongr
        · exact le_max_left _ _
        · simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - w) 0
  have h1 : |v 1 / Real.log b - w 1 / Real.log b| ≤ κ * ‖v - w‖ := by
    rw [← sub_div, abs_div, abs_of_pos hlb, div_eq_mul_inv]
    calc
      |v 1 - w 1| * (Real.log b)⁻¹ = (1 / Real.log b) * |v 1 - w 1| := by ring
      _ ≤ κ * ‖v - w‖ := by
        gcongr
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - w) 1
  have h2 : |v 2 / Real.log c - w 2 / Real.log c| ≤ κ * ‖v - w‖ := by
    rw [← sub_div, abs_div, abs_of_pos hlc, div_eq_mul_inv]
    calc
      |v 2 - w 2| * (Real.log c)⁻¹ = (1 / Real.log c) * |v 2 - w 2| := by ring
      _ ≤ κ * ‖v - w‖ := by
        gcongr
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
        · simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - w) 2
  have h12 := (abs_max_sub_max_le (v 1 / Real.log b) (v 2 / Real.log c)
    (w 1 / Real.log b) (w 2 / Real.log c)).trans (max_le h1 h2)
  have h012 := (abs_max_sub_max_le (v 0 / Real.log a)
    (max (v 1 / Real.log b) (v 2 / Real.log c)) (w 0 / Real.log a)
    (max (w 1 / Real.log b) (w 2 / Real.log c))).trans (max_le h0 h12)
  have hκ0 : 0 ≤ κ * ‖v - w‖ := by
    have : 0 ≤ 1 / Real.log a := by positivity
    exact mul_nonneg (le_trans this (le_max_left _ _)) (norm_nonneg _)
  calc
    |prismGauge a b c v - prismGauge a b c w|
      ≤ max |1 - 1| |max (v 0 / Real.log a) (max (v 1 / Real.log b) (v 2 / Real.log c)) -
          max (w 0 / Real.log a) (max (w 1 / Real.log b) (w 2 / Real.log c))| :=
        abs_max_sub_max_le _ _ _ _
    _ ≤ κ * ‖v - w‖ := by
        rw [sub_self, abs_zero]
        exact max_le hκ0 h012

private lemma exp_sub_exp_le_mul {x y : ℝ} :
    Real.exp y - Real.exp x ≤ Real.exp y * (y - x) := by
  have h1 : 1 + (x - y) ≤ Real.exp (x - y) := by linarith [Real.add_one_le_exp (x - y)]
  have hexp : Real.exp x = Real.exp y * Real.exp (x - y) := by
    rw [← Real.exp_add]
    ring_nf
  have hmul : Real.exp y * (1 + (x - y)) ≤ Real.exp y * Real.exp (x - y) :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos y))
  linarith

private lemma abs_exp_radial_coord_sub_le {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (i : Fin 3) (v w : Fin 3 → ℝ) :
    |Real.exp (radialPrismProj a b c v i) - Real.exp (radialPrismProj a b c w i)| ≤
      (max a (max b c) * (1 + max (Real.log a) (max (Real.log b) (Real.log c)) *
        max (1 / Real.log a) (max (1 / Real.log b) (1 / Real.log c))) + 1 +
        max (1 / Real.log a) (max (1 / Real.log b) (1 / Real.log c))) * ‖v - w‖ := by
  have hla : 0 < Real.log a := Real.log_pos ha
  set B := max a (max b c)
  set L := max (Real.log a) (max (Real.log b) (Real.log c))
  set κ := max (1 / Real.log a) (max (1 / Real.log b) (1 / Real.log c))
  have hB1 : 1 ≤ B := by linarith [le_max_left a (max b c)]
  have hL0 : 0 ≤ L := le_trans (le_of_lt hla) (le_max_left _ _)
  have hκ0 : 0 ≤ κ := le_trans (by positivity) (le_max_left _ _)
  have hbound : ∀ u : Fin 3 → ℝ, radialPrismProj a b c u i ≤ L ∧
      Real.exp (radialPrismProj a b c u i) ≤ B := by
    intro u
    have hmem := radialPrismProj_mem_logPrism ha hb hc u
    fin_cases i
    · refine ⟨le_trans hmem.1 (le_max_left _ _), ?_⟩
      exact (Real.exp_le_exp.mpr hmem.1).trans
        ((Real.exp_log (by linarith)).le.trans (le_max_left _ _))
    · refine ⟨le_trans hmem.2.1 (le_trans (le_max_left _ _) (le_max_right _ _)), ?_⟩
      exact (Real.exp_le_exp.mpr hmem.2.1).trans
        ((Real.exp_log (by linarith)).le.trans
          (le_trans (le_max_left _ _) (le_max_right _ _)))
    · refine ⟨le_trans hmem.2.2 (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
      exact (Real.exp_le_exp.mpr hmem.2.2).trans
        ((Real.exp_log (by linarith)).le.trans
          (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hstep : ∀ u₁ u₂ : Fin 3 → ℝ, radialPrismProj a b c u₁ i ≤ radialPrismProj a b c u₂ i →
      Real.exp (radialPrismProj a b c u₂ i) - Real.exp (radialPrismProj a b c u₁ i) ≤
        (B * (1 + L * κ) + 1 + κ) * ‖u₁ - u₂‖ := by
    intro u₁ u₂ hle
    set m₁ := prismGauge a b c u₁
    set m₂ := prismGauge a b c u₂
    have hm₁ : 1 ≤ m₁ := one_le_prismGauge a b c u₁
    have hm₂ : 1 ≤ m₂ := one_le_prismGauge a b c u₂
    have hm₁_pos : 0 < m₁ := by linarith
    have hm₂_pos : 0 < m₂ := by linarith
    have hdiff : radialPrismProj a b c u₂ i - radialPrismProj a b c u₁ i =
        (u₂ i - u₁ i) / m₁ + (u₂ i / m₂) * ((m₁ - m₂) / m₁) := by
      simp only [radialPrismProj_apply, div_eq_mul_inv]
      have hm1_inv : m₁ * m₁⁻¹ = 1 := mul_inv_cancel₀ hm₁_pos.ne'
      have hm2_inv : m₂ * m₂⁻¹ = 1 := mul_inv_cancel₀ hm₂_pos.ne'
      linear_combination
        (u₂ i * m₁⁻¹) * hm2_inv - (u₂ i * m₂⁻¹) * hm1_inv
    have hu_diff : |u₂ i - u₁ i| ≤ ‖u₁ - u₂‖ := by
      rw [abs_sub_comm]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (u₁ - u₂) i
    have hm_diff : |m₁ - m₂| ≤ κ * ‖u₁ - u₂‖ := abs_prismGauge_sub_le ha hb hc u₁ u₂
    have hexp_le : Real.exp (radialPrismProj a b c u₂ i) ≤ B := (hbound u₂).2
    have hdiff_nonneg : 0 ≤ radialPrismProj a b c u₂ i - radialPrismProj a b c u₁ i :=
      sub_nonneg.mpr hle
    have h1 : Real.exp (radialPrismProj a b c u₂ i) - Real.exp (radialPrismProj a b c u₁ i) ≤
        Real.exp (radialPrismProj a b c u₂ i) *
          (radialPrismProj a b c u₂ i - radialPrismProj a b c u₁ i) := exp_sub_exp_le_mul
    rcases le_or_gt 0 (u₂ i / m₂) with hy_nonneg | hy_neg
    · have hy_le_L : u₂ i / m₂ ≤ L := (hbound u₂).1
      have hterm1 : (u₂ i - u₁ i) / m₁ ≤ ‖u₁ - u₂‖ := by
        calc
          (u₂ i - u₁ i) / m₁ ≤ |u₂ i - u₁ i| / m₁ :=
            div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt hm₁_pos)
          _ ≤ |u₂ i - u₁ i| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hm₁
          _ = |u₂ i - u₁ i| := div_one _
          _ ≤ ‖u₁ - u₂‖ := hu_diff
      have hm_div : |(m₁ - m₂) / m₁| ≤ κ * ‖u₁ - u₂‖ := by
        rw [abs_div, abs_of_pos hm₁_pos]
        calc
          |m₁ - m₂| / m₁ ≤ |m₁ - m₂| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hm₁
          _ = |m₁ - m₂| := div_one _
          _ ≤ κ * ‖u₁ - u₂‖ := hm_diff
      have hterm2 : (u₂ i / m₂) * ((m₁ - m₂) / m₁) ≤ L * (κ * ‖u₁ - u₂‖) := by
        calc
          (u₂ i / m₂) * ((m₁ - m₂) / m₁)
            ≤ (u₂ i / m₂) * |(m₁ - m₂) / m₁| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hy_nonneg
          _ ≤ L * (κ * ‖u₁ - u₂‖) :=
              mul_le_mul hy_le_L hm_div (abs_nonneg _) hL0
      have hsum : radialPrismProj a b c u₂ i - radialPrismProj a b c u₁ i ≤
          (1 + L * κ) * ‖u₁ - u₂‖ := by
        linarith
      have hmul : Real.exp (radialPrismProj a b c u₂ i) *
          (radialPrismProj a b c u₂ i - radialPrismProj a b c u₁ i) ≤
          B * ((1 + L * κ) * ‖u₁ - u₂‖) :=
        mul_le_mul hexp_le hsum hdiff_nonneg (by linarith)
      have hnonneg_extra : 0 ≤ (1 + κ) * ‖u₁ - u₂‖ :=
        mul_nonneg (by linarith) (norm_nonneg _)
      linarith
    · set y := u₂ i / m₂
      have hy_eq : radialPrismProj a b c u₂ i = y := rfl
      have hy_pos : 0 < -y := neg_pos.mpr hy_neg
      have hexp_le1 : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr (le_of_lt hy_neg)
      have hy_exp_le1 : (-y) * Real.exp y ≤ 1 := by
        have hadd : 1 + (-y) ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
        have hmul := mul_le_mul_of_nonneg_right (by linarith : -y ≤ Real.exp (-y))
          (le_of_lt (Real.exp_pos y))
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
        exact hmul
      have hterm1 : Real.exp y * ((u₂ i - u₁ i) / m₁) ≤ ‖u₁ - u₂‖ := by
        have hdiv : (u₂ i - u₁ i) / m₁ ≤ ‖u₁ - u₂‖ := by
          calc
            (u₂ i - u₁ i) / m₁ ≤ |u₂ i - u₁ i| / m₁ :=
              div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt hm₁_pos)
            _ ≤ |u₂ i - u₁ i| / 1 :=
              div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hm₁
            _ = |u₂ i - u₁ i| := div_one _
            _ ≤ ‖u₁ - u₂‖ := hu_diff
        calc
          Real.exp y * ((u₂ i - u₁ i) / m₁) ≤ Real.exp y * ‖u₁ - u₂‖ :=
            mul_le_mul_of_nonneg_left hdiv (le_of_lt (Real.exp_pos y))
          _ ≤ 1 * ‖u₁ - u₂‖ := mul_le_mul_of_nonneg_right hexp_le1 (norm_nonneg _)
          _ = ‖u₁ - u₂‖ := one_mul _
      have hterm2 : Real.exp y * (y * ((m₁ - m₂) / m₁)) ≤ κ * ‖u₁ - u₂‖ := by
        have hm_div : -(m₁ - m₂) / m₁ ≤ κ * ‖u₁ - u₂‖ := by
          calc
            -(m₁ - m₂) / m₁ ≤ |m₁ - m₂| / m₁ :=
              div_le_div_of_nonneg_right (neg_le_abs _) (le_of_lt hm₁_pos)
            _ ≤ |m₁ - m₂| / 1 :=
              div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hm₁
            _ = |m₁ - m₂| := div_one _
            _ ≤ κ * ‖u₁ - u₂‖ := hm_diff
        have hrew : Real.exp y * (y * ((m₁ - m₂) / m₁)) =
            ((-y) * Real.exp y) * (-(m₁ - m₂) / m₁) := by ring
        rw [hrew]
        calc
          ((-y) * Real.exp y) * (-(m₁ - m₂) / m₁)
            ≤ ((-y) * Real.exp y) * (κ * ‖u₁ - u₂‖) :=
              mul_le_mul_of_nonneg_left hm_div (mul_nonneg (le_of_lt hy_pos)
                (le_of_lt (Real.exp_pos y)))
          _ ≤ 1 * (κ * ‖u₁ - u₂‖) :=
              mul_le_mul_of_nonneg_right hy_exp_le1 (mul_nonneg hκ0 (norm_nonneg _))
          _ = κ * ‖u₁ - u₂‖ := one_mul _
      have hexpand : Real.exp y * (radialPrismProj a b c u₂ i - radialPrismProj a b c u₁ i) =
          Real.exp y * ((u₂ i - u₁ i) / m₁) + Real.exp y * (y * ((m₁ - m₂) / m₁)) := by
        rw [hdiff]
        ring
      have hnonneg_extra : 0 ≤ B * (1 + L * κ) * ‖u₁ - u₂‖ :=
        mul_nonneg (mul_nonneg (by linarith) (by positivity)) (norm_nonneg _)
      have hlin : (B * (1 + L * κ) + 1 + κ) * ‖u₁ - u₂‖ =
          B * (1 + L * κ) * ‖u₁ - u₂‖ + ‖u₁ - u₂‖ + κ * ‖u₁ - u₂‖ := by ring
      rw [hy_eq] at h1 hexpand ⊢
      linarith
  rcases le_total (radialPrismProj a b c v i) (radialPrismProj a b c w i) with hvw | hwv
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvw))]
    exact hstep v w hvw
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hwv))]
    simpa [norm_sub_rev] using hstep w v hwv

/-- The composed map `v ↦ expVec (radialPrismProj a b c v)` is globally Lipschitz on `Fin 3 → ℝ`
whenever `1 < a`, `1 < b`, and `1 < c`. -/
theorem lipschitzWith_expVec_radialPrismProj {a b c : ℝ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    ∃ K : ℝ≥0, LipschitzWith K (fun v ↦ expVec (radialPrismProj a b c v)) := by
  let C : ℝ := max a (max b c) * (1 + max (Real.log a) (max (Real.log b) (Real.log c)) *
    max (1 / Real.log a) (max (1 / Real.log b) (1 / Real.log c))) + 1 +
    max (1 / Real.log a) (max (1 / Real.log b) (1 / Real.log c))
  have hC0 : 0 ≤ C := by
    have ha0 : 0 ≤ a := by linarith
    have hla0 : 0 ≤ Real.log a := le_of_lt (Real.log_pos ha)
    have hκ0 : 0 ≤ 1 / Real.log a := by positivity
    have _h1 : 0 ≤ max a (max b c) := le_trans ha0 (le_max_left _ _)
    have _h2 : 0 ≤ max (Real.log a) (max (Real.log b) (Real.log c)) :=
      le_trans hla0 (le_max_left _ _)
    have _h3 : 0 ≤ max (1 / Real.log a) (max (1 / Real.log b) (1 / Real.log c)) :=
      le_trans hκ0 (le_max_left _ _)
    dsimp [C]
    positivity
  refine ⟨Real.toNNReal C, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [Real.coe_toNNReal C hC0, dist_pi_le_iff (mul_nonneg hC0 dist_nonneg)]
  intro i
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_exp_radial_coord_sub_le ha hb hc i v w

/-- Radially truncated logarithmic vector field `logThreeVarField p (radialPrismProj a b c v)`
agreeing with `logThreeVarField p` on `logPrism a b c` (`Gumilev9.tex`, lines 408–417). -/
@[expose] def truncatedLogThreeVarField (p : ThreeVarParams) (a b c : ℝ) (v : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  logThreeVarField p (radialPrismProj a b c v)

/-- Definitional unfolding of `truncatedLogThreeVarField`. -/
theorem truncatedLogThreeVarField_def (p : ThreeVarParams) (a b c : ℝ) (v : Fin 3 → ℝ) :
    truncatedLogThreeVarField p a b c v = logThreeVarField p (radialPrismProj a b c v) := rfl

/-- Evaluation lemma for `truncatedLogThreeVarField`. -/
theorem truncatedLogThreeVarField_apply (p : ThreeVarParams) (a b c : ℝ) (v : Fin 3 → ℝ) :
    truncatedLogThreeVarField p a b c v = logThreeVarField p (radialPrismProj a b c v) := rfl

/-- On `logPrism a b c`, `truncatedLogThreeVarField p a b c` coincides with `logThreeVarField p`. -/
theorem truncatedLogThreeVarField_eq_of_mem_logPrism (p : ThreeVarParams) {a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) {v : Fin 3 → ℝ} (hv : v ∈ logPrism a b c) :
    truncatedLogThreeVarField p a b c v = logThreeVarField p v := by
  rw [truncatedLogThreeVarField_apply, radialPrismProj_eq_self_of_mem ha hb hc hv]

private lemma expVec_radialPrismProj_mem_closedBall {a b c : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hc : 1 < c) (v : Fin 3 → ℝ) :
    expVec (radialPrismProj a b c v) ∈ closedBall (0 : Fin 3 → ℝ) (max a (max b c)) := by
  have hmem := radialPrismProj_mem_logPrism ha hb hc v
  rw [mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (by linarith [le_max_left a (max b c)])]
  intro i
  rw [Real.norm_eq_abs, abs_of_pos (expVec_pos _ i)]
  fin_cases i
  · exact (Real.exp_le_exp.mpr hmem.1).trans
      ((Real.exp_log (by linarith)).le.trans (le_max_left _ _))
  · exact (Real.exp_le_exp.mpr hmem.2.1).trans
      ((Real.exp_log (by linarith)).le.trans (le_trans (le_max_left _ _) (le_max_right _ _)))
  · exact (Real.exp_le_exp.mpr hmem.2.2).trans
      ((Real.exp_log (by linarith)).le.trans (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- The truncated logarithmic vector field `truncatedLogThreeVarField p a b c` is globally
Lipschitz on `Fin 3 → ℝ` (`Gumilev9.tex`, line 429). -/
theorem lipschitzWith_truncatedLogThreeVarField (p : ThreeVarParams) {a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    ∃ K : ℝ≥0, LipschitzWith K (truncatedLogThreeVarField p a b c) := by
  set R : ℝ := max a (max b c)
  have hcont_outer : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ fun i ↦
      threeVarRate p i * threeVarBracket p u i) := by
    refine contDiff_pi' fun i ↦ ?_
    exact contDiff_const.mul ((contDiff_pi.mp (threeVarBracket_contDiff p)) i)
  have hloc : LocallyLipschitz (fun u : Fin 3 → ℝ ↦ fun i ↦
      threeVarRate p i * threeVarBracket p u i) :=
    (hcont_outer.of_le le_top).locallyLipschitz
  obtain ⟨K₁, hK₁⟩ :=
    hloc.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : Fin 3 → ℝ) R)
  obtain ⟨K₂, hK₂⟩ := lipschitzWith_expVec_radialPrismProj ha hb hc
  refine ⟨K₁ * K₂, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  have h1 := hK₁.dist_le_mul _ (expVec_radialPrismProj_mem_closedBall ha hb hc v)
    _ (expVec_radialPrismProj_mem_closedBall ha hb hc w)
  have h2 := hK₂.dist_le_mul v w
  simp only [truncatedLogThreeVarField_apply, NNReal.coe_mul]
  calc
    dist (logThreeVarField p (radialPrismProj a b c v))
        (logThreeVarField p (radialPrismProj a b c w))
      ≤ (K₁ : ℝ) * dist (expVec (radialPrismProj a b c v)) (expVec (radialPrismProj a b c w)) := h1
    _ ≤ (K₁ : ℝ) * ((K₂ : ℝ) * dist v w) := mul_le_mul_of_nonneg_left h2 K₁.coe_nonneg
    _ = (K₁ : ℝ) * (K₂ : ℝ) * dist v w := by ring

/-- The truncated logarithmic vector field `truncatedLogThreeVarField p a b c` is uniformly bounded
on `Fin 3 → ℝ` (`Gumilev9.tex`, line 429). -/
theorem norm_truncatedLogThreeVarField_le (p : ThreeVarParams) {a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    ∃ M : ℝ≥0, ∀ v : Fin 3 → ℝ, ‖truncatedLogThreeVarField p a b c v‖ ≤ M := by
  set R : ℝ := max a (max b c)
  have hcont : Continuous (fun u : Fin 3 → ℝ ↦ fun i ↦
      threeVarRate p i * threeVarBracket p u i) := by
    refine continuous_pi fun i ↦ ?_
    exact continuous_const.mul ((continuous_apply i).comp (threeVarBracket_contDiff p).continuous)
  have hcomp : IsCompact ((fun u : Fin 3 → ℝ ↦ fun i ↦
      threeVarRate p i * threeVarBracket p u i) '' closedBall (0 : Fin 3 → ℝ) R) :=
    (isCompact_closedBall (0 : Fin 3 → ℝ) R).image hcont
  obtain ⟨B, hB⟩ := hcomp.isBounded.subset_closedBall 0
  refine ⟨⟨max B 0, le_max_right _ _⟩, fun v ↦ ?_⟩
  have hmem := hB (mem_image_of_mem _ (expVec_radialPrismProj_mem_closedBall ha hb hc v))
  rw [mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left _ _)

end RadialTruncation

/-! ### 4. Expanding sequence of prisms (Condition 7.1, `Gumilev9.tex`, lines 440–478) -/

section PrismSequence

/-- Appendix Condition 7.1 (, `Gumilev9.tex`, lines 440–450): an increasing
sequence of prisms `logPrism (a i) (b i) (c i)` with step `k > 0` such that on each annular
collar between consecutive prisms, the corresponding bracket component of `threeVarBracket p` is
strictly negative. -/
@[expose] def IsPrismSequence (p : ThreeVarParams) (u₀ : Fin 3 → ℝ) (k : ℝ)
    (a b c : ℕ → ℝ) : Prop :=
  (1 < a 0 ∧ 1 < b 0 ∧ 1 < c 0) ∧
  (u₀ 0 < a 0 ∧ u₀ 1 < b 0 ∧ u₀ 2 < c 0) ∧
  (∀ i : ℕ, a i * Real.exp k ≤ a (i + 1) ∧ b i * Real.exp k ≤ b (i + 1) ∧
    c i * Real.exp k ≤ c (i + 1)) ∧
  (∀ i : ℕ, Real.log (a i) + k ≤ Real.log (a (i + 1)) ∧
    Real.log (b i) + k ≤ Real.log (b (i + 1)) ∧
    Real.log (c i) + k ≤ Real.log (c (i + 1))) ∧
  (∀ i : ℕ, ∀ x y z : ℝ,
    a i ≤ x → x ≤ a (i + 1) → 0 < y → y ≤ b (i + 1) → 0 < z → z ≤ c (i + 1) →
      threeVarBracket p ![x, y, z] 0 < 0) ∧
  (∀ i : ℕ, ∀ x y z : ℝ,
    0 < x → x ≤ a (i + 1) → b i ≤ y → y ≤ b (i + 1) → 0 < z → z ≤ c (i + 1) →
      threeVarBracket p ![x, y, z] 1 < 0) ∧
  (∀ i : ℕ, ∀ x y z : ℝ,
    0 < x → x ≤ a (i + 1) → 0 < y → y ≤ b (i + 1) → c i ≤ z → z ≤ c (i + 1) →
      threeVarBracket p ![x, y, z] 2 < 0)

/-- Definitional unfolding of `IsPrismSequence`. -/
theorem isPrismSequence_def (p : ThreeVarParams) (u₀ : Fin 3 → ℝ) (k : ℝ) (a b c : ℕ → ℝ) :
    IsPrismSequence p u₀ k a b c =
      ((1 < a 0 ∧ 1 < b 0 ∧ 1 < c 0) ∧
      (u₀ 0 < a 0 ∧ u₀ 1 < b 0 ∧ u₀ 2 < c 0) ∧
      (∀ i : ℕ, a i * Real.exp k ≤ a (i + 1) ∧ b i * Real.exp k ≤ b (i + 1) ∧
        c i * Real.exp k ≤ c (i + 1)) ∧
      (∀ i : ℕ, Real.log (a i) + k ≤ Real.log (a (i + 1)) ∧
        Real.log (b i) + k ≤ Real.log (b (i + 1)) ∧
        Real.log (c i) + k ≤ Real.log (c (i + 1))) ∧
      (∀ i : ℕ, ∀ x y z : ℝ,
        a i ≤ x → x ≤ a (i + 1) → 0 < y → y ≤ b (i + 1) → 0 < z → z ≤ c (i + 1) →
          threeVarBracket p ![x, y, z] 0 < 0) ∧
      (∀ i : ℕ, ∀ x y z : ℝ,
        0 < x → x ≤ a (i + 1) → b i ≤ y → y ≤ b (i + 1) → 0 < z → z ≤ c (i + 1) →
          threeVarBracket p ![x, y, z] 1 < 0) ∧
      (∀ i : ℕ, ∀ x y z : ℝ,
        0 < x → x ≤ a (i + 1) → 0 < y → y ≤ b (i + 1) → c i ≤ z → z ≤ c (i + 1) →
          threeVarBracket p ![x, y, z] 2 < 0)) := rfl

/-- Equational characterization of `IsPrismSequence`. -/
@[grind =]
theorem isPrismSequence_iff {p : ThreeVarParams} {u₀ : Fin 3 → ℝ} {k : ℝ} {a b c : ℕ → ℝ} :
    IsPrismSequence p u₀ k a b c ↔
      (1 < a 0 ∧ 1 < b 0 ∧ 1 < c 0) ∧
      (u₀ 0 < a 0 ∧ u₀ 1 < b 0 ∧ u₀ 2 < c 0) ∧
      (∀ i : ℕ, a i * Real.exp k ≤ a (i + 1) ∧ b i * Real.exp k ≤ b (i + 1) ∧
        c i * Real.exp k ≤ c (i + 1)) ∧
      (∀ i : ℕ, Real.log (a i) + k ≤ Real.log (a (i + 1)) ∧
        Real.log (b i) + k ≤ Real.log (b (i + 1)) ∧
        Real.log (c i) + k ≤ Real.log (c (i + 1))) ∧
      (∀ i : ℕ, ∀ x y z : ℝ,
        a i ≤ x → x ≤ a (i + 1) → 0 < y → y ≤ b (i + 1) → 0 < z → z ≤ c (i + 1) →
          threeVarBracket p ![x, y, z] 0 < 0) ∧
      (∀ i : ℕ, ∀ x y z : ℝ,
        0 < x → x ≤ a (i + 1) → b i ≤ y → y ≤ b (i + 1) → 0 < z → z ≤ c (i + 1) →
          threeVarBracket p ![x, y, z] 1 < 0) ∧
      (∀ i : ℕ, ∀ x y z : ℝ,
        0 < x → x ≤ a (i + 1) → 0 < y → y ≤ b (i + 1) → c i ≤ z → z ≤ c (i + 1) →
          threeVarBracket p ![x, y, z] 2 < 0) := by rfl

/-- Every level `i : ℕ` of an `IsPrismSequence` with `0 ≤ k` satisfies `1 < a i`, `1 < b i`,
and `1 < c i`. -/
theorem IsPrismSequence.one_lt {p : ThreeVarParams} {u₀ : Fin 3 → ℝ} {k : ℝ} {a b c : ℕ → ℝ}
    (hseq : IsPrismSequence p u₀ k a b c) (hk : 0 ≤ k) (i : ℕ) :
    1 < a i ∧ 1 < b i ∧ 1 < c i := by
  have hexp1 : 1 ≤ Real.exp k := Real.one_le_exp hk
  induction i with
  | zero => exact hseq.1
  | succ i ih =>
    obtain ⟨hai, hbi, hci⟩ := ih
    obtain ⟨ha_step, hb_step, hc_step⟩ := hseq.2.2.1 i
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Monotonicity of `a`, `b`, and `c` in an `IsPrismSequence` with `0 ≤ k`. -/
theorem IsPrismSequence.mono {p : ThreeVarParams} {u₀ : Fin 3 → ℝ} {k : ℝ} {a b c : ℕ → ℝ}
    (hseq : IsPrismSequence p u₀ k a b c) (hk : 0 ≤ k) :
    Monotone a ∧ Monotone b ∧ Monotone c := by
  have hexp1 : 1 ≤ Real.exp k := Real.one_le_exp hk
  refine ⟨monotone_nat_of_le_succ fun i ↦ ?_, monotone_nat_of_le_succ fun i ↦ ?_,
    monotone_nat_of_le_succ fun i ↦ ?_⟩
  · have ha0 : 0 < a i := lt_trans zero_lt_one (hseq.one_lt hk i).1
    nlinarith [(hseq.2.2.1 i).1]
  · have hb0 : 0 < b i := lt_trans zero_lt_one (hseq.one_lt hk i).2.1
    nlinarith [(hseq.2.2.1 i).2.1]
  · have hc0 : 0 < c i := lt_trans zero_lt_one (hseq.one_lt hk i).2.2
    nlinarith [(hseq.2.2.1 i).2.2]

/-- Logarithmic separation `Real.log (a 0) + i * k ≤ Real.log (a i)` (and likewise for `b` and `c`)
along an `IsPrismSequence` (`Gumilev9.tex`, line 454). -/
theorem IsPrismSequence.log_linear_lower {p : ThreeVarParams} {u₀ : Fin 3 → ℝ} {k : ℝ}
    {a b c : ℕ → ℝ} (hseq : IsPrismSequence p u₀ k a b c) (i : ℕ) :
    Real.log (a 0) + (i : ℝ) * k ≤ Real.log (a i) ∧
    Real.log (b 0) + (i : ℝ) * k ≤ Real.log (b i) ∧
    Real.log (c 0) + (i : ℝ) * k ≤ Real.log (c i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨iha, ihb, ihc⟩ := ih
    obtain ⟨ha, hb, hc⟩ := hseq.2.2.2.1 i
    push_cast
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Explicit recursive prism sequence `(aᵢ, bᵢ, cᵢ)` for step `k > 0` (`Gumilev9.tex`, lines
459–477):
`a₀ = c₀` chosen beyond the expanded parabolic regions, `b₀` chosen above
`y₀ + β₂₁ a₁ + β₂₃ (c₁ - z₀)` and `u₀ 1`, and for `i ≥ 0`,
`a_{i+1} = a_i e^k`, `c_{i+1} = c_i e^k`, and
`b_{i+1} = max (y₀ + β₂₁ a_{i+2} + β₂₃ (c_{i+2} - z₀) + 1) (b_i e^k)`. -/
def prismSeq (p : ThreeVarParams) (u₀ : Fin 3 → ℝ) (k : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 =>
    let B₁ := 1 + p.α₁ + p.β₁₃ * Real.exp k
    let C₁ := -(p.α₁ + p.β₁₂ * p.y₀ + p.β₁₃ * p.z₀)
    let B₃ := p.z₀ + p.α₂ + p.β₃₁ * Real.exp k
    let C₃ := -(p.z₀ * p.α₂ + p.β₃₂ * p.y₀)
    let a₀ :=
      max (max 2 (max (u₀ 0 + 1) (u₀ 2 + 1))) (max (|B₁| + |C₁| + 2) (|B₃| + |C₃| + 2))
    let b₀ := max (max 2 (u₀ 1 + 1))
      (p.y₀ + p.β₂₁ * (a₀ * Real.exp k) + p.β₂₃ * (a₀ * Real.exp k - p.z₀) + 1)
    (a₀, b₀, a₀)
  | i + 1 =>
    let prev := prismSeq p u₀ k i
    let ai := prev.1
    let bi := prev.2.1
    let ci := prev.2.2
    let aNext := ai * Real.exp k
    let cNext := ci * Real.exp k
    let bNext := max
      (p.y₀ + p.β₂₁ * (aNext * Real.exp k) + p.β₂₃ * (cNext * Real.exp k - p.z₀) + 1)
      (bi * Real.exp k)
    (aNext, bNext, cNext)

private lemma prismSeq_fst_eq_snd (p : ThreeVarParams) (u₀ : Fin 3 → ℝ) (k : ℝ) (i : ℕ) :
    (prismSeq p u₀ k i).1 = (prismSeq p u₀ k i).2.2 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [prismSeq, ih]

private lemma prismSeq_base_le (p : ThreeVarParams) (u₀ : Fin 3 → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (i : ℕ) :
    (prismSeq p u₀ k 0).1 ≤ (prismSeq p u₀ k i).1 := by
  have hexp1 : 1 ≤ Real.exp k := Real.one_le_exp hk
  have ha0 : 0 < (prismSeq p u₀ k 0).1 := by
    have : 2 ≤ (prismSeq p u₀ k 0).1 := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have hstep : (prismSeq p u₀ k (i + 1)).1 = (prismSeq p u₀ k i).1 * Real.exp k := rfl
    rw [hstep]
    nlinarith

/-- Existence of an expanding prism sequence satisfying Appendix Condition 7.1 (`Gumilev9.tex`,
Condition `con1`, lines 440–478) for every `p.IsStandard`, initial data `u₀`, and step `k > 0`. -/
theorem exists_isPrismSequence {p : ThreeVarParams} (hp : p.IsStandard) (u₀ : Fin 3 → ℝ)
    {k : ℝ} (hk : 0 < k) :
    ∃ a b c : ℕ → ℝ, IsPrismSequence p u₀ k a b c := by
  obtain ⟨_, _, _, _, hβ₁₂, hβ₁₃, hβ₂₁, hβ₂₃, hβ₃₁, hβ₃₂, _, _, _⟩ := hp
  let a : ℕ → ℝ := fun i ↦ (prismSeq p u₀ k i).1
  let b : ℕ → ℝ := fun i ↦ (prismSeq p u₀ k i).2.1
  let c : ℕ → ℝ := fun i ↦ (prismSeq p u₀ k i).2.2
  have ha2 : 2 ≤ a 0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb2 : 2 ≤ b 0 := by
    dsimp [b, prismSeq]
    exact le_trans (le_max_left (2 : ℝ) _) (le_max_left _ _)
  have hc2 : 2 ≤ c 0 := by
    dsimp [c]
    exact ha2
  have h1 : 1 < a 0 ∧ 1 < b 0 ∧ 1 < c 0 := ⟨by linarith, by linarith, by linarith⟩
  have hu0 : u₀ 0 < a 0 ∧ u₀ 1 < b 0 ∧ u₀ 2 < c 0 := by
    have h0 : u₀ 0 + 1 ≤ a 0 :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    have h1' : u₀ 1 + 1 ≤ b 0 := by
      dsimp [b, prismSeq]
      exact le_trans (le_max_right (2 : ℝ) _) (le_max_left _ _)
    have h2 : u₀ 2 + 1 ≤ c 0 := by
      dsimp [c]
      exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hstep : ∀ i : ℕ, a i * Real.exp k ≤ a (i + 1) ∧ b i * Real.exp k ≤ b (i + 1) ∧
      c i * Real.exp k ≤ c (i + 1) := by
    intro i
    exact ⟨le_rfl, le_max_right _ _, le_rfl⟩
  have hpos : ∀ i : ℕ, 0 < a i ∧ 0 < b i ∧ 0 < c i := by
    have hexp1 : 1 ≤ Real.exp k := Real.one_le_exp (le_of_lt hk)
    intro i
    induction i with
    | zero => exact ⟨by linarith, by linarith, by linarith⟩
    | succ i ih =>
      obtain ⟨hai, hbi, hci⟩ := ih
      obtain ⟨ha_s, hb_s, hc_s⟩ := hstep i
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hlog_step : ∀ i : ℕ, Real.log (a i) + k ≤ Real.log (a (i + 1)) ∧
      Real.log (b i) + k ≤ Real.log (b (i + 1)) ∧
      Real.log (c i) + k ≤ Real.log (c (i + 1)) := by
    intro i
    obtain ⟨hai, hbi, hci⟩ := hpos i
    obtain ⟨ha_s, hb_s, hc_s⟩ := hstep i
    have hexp_pos : 0 < Real.exp k := Real.exp_pos k
    refine ⟨?_, ?_, ?_⟩
    · calc
        Real.log (a i) + k = Real.log (a i) + Real.log (Real.exp k) := by rw [Real.log_exp]
        _ = Real.log (a i * Real.exp k) := (Real.log_mul hai.ne' hexp_pos.ne').symm
        _ ≤ Real.log (a (i + 1)) := Real.log_le_log (mul_pos hai hexp_pos) ha_s
    · calc
        Real.log (b i) + k = Real.log (b i) + Real.log (Real.exp k) := by rw [Real.log_exp]
        _ = Real.log (b i * Real.exp k) := (Real.log_mul hbi.ne' hexp_pos.ne').symm
        _ ≤ Real.log (b (i + 1)) := Real.log_le_log (mul_pos hbi hexp_pos) hb_s
    · calc
        Real.log (c i) + k = Real.log (c i) + Real.log (Real.exp k) := by rw [Real.log_exp]
        _ = Real.log (c i * Real.exp k) := (Real.log_mul hci.ne' hexp_pos.ne').symm
        _ ≤ Real.log (c (i + 1)) := Real.log_le_log (mul_pos hci hexp_pos) hc_s
  refine ⟨a, b, c, h1, hu0, hstep, hlog_step, ?_, ?_, ?_⟩
  · intro i x y z hxa _hxa' hy0 _hyb _hz0 hzc
    have ha0_le_x : a 0 ≤ x := (prismSeq_base_le p u₀ k (le_of_lt hk) i).trans hxa
    have haB : |1 + p.α₁ + p.β₁₃ * Real.exp k| +
        |-(p.α₁ + p.β₁₂ * p.y₀ + p.β₁₃ * p.z₀)| + 2 ≤ x :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans ha0_le_x
    have hquad := neg_sq_add_linear_lt_zero haB
    have hca : c i = a i := (prismSeq_fst_eq_snd p u₀ k i).symm
    have hzc' : z ≤ x * Real.exp k := by
      calc
        z ≤ c (i + 1) := hzc
        _ = c i * Real.exp k := rfl
        _ = a i * Real.exp k := by rw [hca]
        _ ≤ x * Real.exp k := mul_le_mul_of_nonneg_right hxa (le_of_lt (Real.exp_pos k))
    have hβ12_term : p.β₁₂ * (y - p.y₀) ≤ -p.β₁₂ * p.y₀ := by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hβ₁₂ (le_of_lt hy0)]
    have hβ13_term : p.β₁₃ * (z - p.z₀) ≤ p.β₁₃ * Real.exp k * x - p.β₁₃ * p.z₀ := by
      have hmul := mul_le_mul_of_nonneg_left hzc' (le_of_lt hβ₁₃)
      linarith [show p.β₁₃ * (x * Real.exp k) = p.β₁₃ * Real.exp k * x by ring]
    simp only [threeVarBracket_zero, Matrix.cons_val]
    have _hid : (1 - x) * (x - p.α₁) - p.β₁₂ * p.y₀ + p.β₁₃ * Real.exp k * x - p.β₁₃ * p.z₀ =
        -x ^ 2 + (1 + p.α₁ + p.β₁₃ * Real.exp k) * x +
          -(p.α₁ + p.β₁₂ * p.y₀ + p.β₁₃ * p.z₀) := by ring
    linarith
  · intro i x y z _hx0 hxa hyb _hyb' _hz0 hzc
    have hb_ineq : p.y₀ + p.β₂₁ * a (i + 1) + p.β₂₃ * (c (i + 1) - p.z₀) + 1 ≤ b i := by
      cases i with
      | zero => exact le_max_right _ _
      | succ j => exact le_max_left _ _
    have hβ21_term : p.β₂₁ * x ≤ p.β₂₁ * a (i + 1) :=
      mul_le_mul_of_nonneg_left hxa (le_of_lt hβ₂₁)
    have hβ23_term : p.β₂₃ * (z - p.z₀) ≤ p.β₂₃ * (c (i + 1) - p.z₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hβ₂₃)
    simp only [threeVarBracket_one, Matrix.cons_val]
    linarith
  · intro i x y z _hx0 hxa hy0 _hyb hzc _hzc'
    have hac : a i = c i := prismSeq_fst_eq_snd p u₀ k i
    have hc0_le_z : a 0 ≤ z := by
      rw [← hac] at hzc
      exact (prismSeq_base_le p u₀ k (le_of_lt hk) i).trans hzc
    have haB : |p.z₀ + p.α₂ + p.β₃₁ * Real.exp k| +
        |-(p.z₀ * p.α₂ + p.β₃₂ * p.y₀)| + 2 ≤ z :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hc0_le_z
    have hquad := neg_sq_add_linear_lt_zero haB
    have hxa' : x ≤ z * Real.exp k := by
      calc
        x ≤ a (i + 1) := hxa
        _ = a i * Real.exp k := rfl
        _ = c i * Real.exp k := by rw [hac]
        _ ≤ z * Real.exp k := mul_le_mul_of_nonneg_right hzc (le_of_lt (Real.exp_pos k))
    have hβ31_term : p.β₃₁ * x ≤ p.β₃₁ * Real.exp k * z := by
      have hmul := mul_le_mul_of_nonneg_left hxa' (le_of_lt hβ₃₁)
      linarith [show p.β₃₁ * (z * Real.exp k) = p.β₃₁ * Real.exp k * z by ring]
    have hβ32_term : p.β₃₂ * (y - p.y₀) ≤ -p.β₃₂ * p.y₀ := by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hβ₃₂ (le_of_lt hy0)]
    simp only [threeVarBracket_two, Matrix.cons_val]
    have _hid : (p.z₀ - z) * (z - p.α₂) + p.β₃₁ * Real.exp k * z - p.β₃₂ * p.y₀ =
        -z ^ 2 + (p.z₀ + p.α₂ + p.β₃₁ * Real.exp k) * z +
          -(p.z₀ * p.α₂ + p.β₃₂ * p.y₀) := by ring
    linarith

/-- The expanding sequence of closed prisms `logPrism (a i) (b i) (c i)` covers all of `ℝ³`
whenever `IsPrismSequence p u₀ k a b c` holds with `0 < k`. -/
theorem iUnion_logPrism_eq_univ {p : ThreeVarParams} {u₀ : Fin 3 → ℝ} {k : ℝ} {a b c : ℕ → ℝ}
    (hseq : IsPrismSequence p u₀ k a b c) (hk : 0 < k) :
    (⋃ i : ℕ, logPrism (a i) (b i) (c i)) = Set.univ := by
  ext v
  simp only [mem_iUnion, mem_logPrism_iff, mem_univ, iff_true]
  have htend : ∀ r : ℝ, Tendsto (fun i : ℕ ↦ r + (i : ℝ) * k) atTop atTop := fun r ↦
    tendsto_atTop_add_const_left atTop r
      (Tendsto.atTop_mul_const hk tendsto_natCast_atTop_atTop)
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp ((htend (Real.log (a 0))).eventually_ge_atTop (v 0))
  obtain ⟨i₁, hi₁⟩ := eventually_atTop.mp ((htend (Real.log (b 0))).eventually_ge_atTop (v 1))
  obtain ⟨i₂, hi₂⟩ := eventually_atTop.mp ((htend (Real.log (c 0))).eventually_ge_atTop (v 2))
  let i := max i₀ (max i₁ i₂)
  obtain ⟨ha_mono, hb_mono, hc_mono⟩ := hseq.mono (le_of_lt hk)
  have ha0 : 0 < a i₀ := lt_trans zero_lt_one (hseq.one_lt (le_of_lt hk) i₀).1
  have hb0 : 0 < b i₁ := lt_trans zero_lt_one (hseq.one_lt (le_of_lt hk) i₁).2.1
  have hc0 : 0 < c i₂ := lt_trans zero_lt_one (hseq.one_lt (le_of_lt hk) i₂).2.2
  refine ⟨i, ?_, ?_, ?_⟩
  · exact (hi₀ i₀ le_rfl).trans ((hseq.log_linear_lower i₀).1.trans
      (Real.log_le_log ha0 (ha_mono (le_max_left _ _))))
  · exact (hi₁ i₁ le_rfl).trans ((hseq.log_linear_lower i₁).2.1.trans
      (Real.log_le_log hb0 (hb_mono (le_trans (le_max_left _ _) (le_max_right _ _)))))
  · exact (hi₂ i₂ le_rfl).trans ((hseq.log_linear_lower i₂).2.2.trans
      (Real.log_le_log hc0 (hc_mono (le_trans (le_max_right _ _) (le_max_right _ _)))))

end PrismSequence

/-! ### 5. Global forward well-posedness on `[0, ∞)` (Remark 7.2, `Gumilev9.tex`, lines 431–436) -/

section GlobalODE

private lemma hasDerivWithinAt_Ici_self_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {T t : ℝ} (ht : t ∈ Ico 0 T)
    (hd : HasDerivWithinAt f f' (Icc 0 T) t) :
    HasDerivWithinAt f f' (Ici t) t := by
  refine hd.mono_of_mem_nhdsWithin ?_
  have hmem : Ici 0 ∩ Iic T ∈ 𝓝[Ici t] t :=
    inter_mem (Filter.mem_of_superset self_mem_nhdsWithin (Ici_subset_Ici.mpr ht.1))
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht.2))
  simpa only [Ici_inter_Iic] using hmem

/-- Global forward existence on `[0, ∞)` for the globally Lipschitz and bounded truncated vector
field `truncatedLogThreeVarField p a b c` from any initial state `v₀ : Fin 3 → ℝ`. -/
theorem truncatedLogThreeVarField_exists_global_solution (p : ThreeVarParams) {a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (v₀ : Fin 3 → ℝ) :
    ∃ v : ℝ → Fin 3 → ℝ, IsForwardSolution (truncatedLogThreeVarField p a b c) v₀ v := by
  obtain ⟨K, hK⟩ := lipschitzWith_truncatedLogThreeVarField p ha hb hc
  obtain ⟨L, hL⟩ := norm_truncatedLogThreeVarField_le p ha hb hc
  let g := truncatedLogThreeVarField p a b c
  have hex_n : ∀ n : ℕ, ∃ vₙ : ℝ → Fin 3 → ℝ,
      vₙ 0 = v₀ ∧ ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) + 1),
        HasDerivWithinAt vₙ (g (vₙ t)) (Icc 0 ((n : ℝ) + 1)) t := by
    intro n
    have hT : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let t₀ : Icc (0 : ℝ) ((n : ℝ) + 1) := ⟨0, ⟨le_rfl, le_of_lt hT⟩⟩
    let rad : ℝ≥0 := L * Real.toNNReal ((n : ℝ) + 1)
    have hpl : IsPicardLindelof (fun _ ↦ g) t₀ v₀ rad 0 L K :=
      { lipschitzOnWith := fun _ _ ↦ hK.lipschitzOnWith
        continuousOn := fun _ _ ↦ continuousOn_const
        norm_le := fun _ _ x _ ↦ hL x
        mul_max_le := by
          dsimp only [rad, t₀]
          rw [NNReal.coe_mul, Real.coe_toNNReal _ (le_of_lt hT), NNReal.coe_zero, sub_zero]
          simp [max_eq_left (le_of_lt hT)] }
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose sol hsol0 hsol_d using hex_n
  have hcompat : ∀ (n m : ℕ) {t : ℝ}, 0 ≤ t → t ≤ (n : ℝ) + 1 → t ≤ (m : ℝ) + 1 →
      sol n t = sol m t := by
    intro n m t ht0 htn htm
    set T := min ((n : ℝ) + 1) ((m : ℝ) + 1)
    have hT_le_n : T ≤ (n : ℝ) + 1 := min_le_left _ _
    have hT_le_m : T ≤ (m : ℝ) + 1 := min_le_right _ _
    have hcont_n : ContinuousOn (sol n) (Icc 0 T) := fun s hs ↦
      (hsol_d n s ⟨hs.1, hs.2.trans hT_le_n⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right hT_le_n)
    have hcont_m : ContinuousOn (sol m) (Icc 0 T) := fun s hs ↦
      (hsol_d m s ⟨hs.1, hs.2.trans hT_le_m⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right hT_le_m)
    refine ODE_solution_unique (fun _ ↦ hK) hcont_n
      (fun s hs ↦ hasDerivWithinAt_Ici_self_of_Icc ⟨hs.1, lt_of_lt_of_le hs.2 hT_le_n⟩
        (hsol_d n s ⟨hs.1, le_of_lt (lt_of_lt_of_le hs.2 hT_le_n)⟩))
      hcont_m
      (fun s hs ↦ hasDerivWithinAt_Ici_self_of_Icc ⟨hs.1, lt_of_lt_of_le hs.2 hT_le_m⟩
        (hsol_d m s ⟨hs.1, le_of_lt (lt_of_lt_of_le hs.2 hT_le_m)⟩))
      ((hsol0 n).trans (hsol0 m).symm) ⟨ht0, le_min htn htm⟩
  let v : ℝ → Fin 3 → ℝ := fun t ↦ sol (Nat.floor (max t 0)) t
  have hv_eq : ∀ (n : ℕ) {t : ℝ}, t ∈ Ico (0 : ℝ) ((n : ℝ) + 1) → v t = sol n t := by
    intro n t ht
    have hmax : max t 0 = t := max_eq_left ht.1
    have hlt : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
    dsimp [v]
    rw [hmax]
    exact hcompat _ n ht.1 (le_of_lt hlt) (le_of_lt ht.2)
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro ⟨t, ht⟩
    let n := Nat.floor t
    have hlt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    have hopen : IsOpen ((Subtype.val : Ici (0 : ℝ) → ℝ) ⁻¹' Iio ((n : ℝ) + 1)) :=
      isOpen_Iio.preimage continuous_subtype_val
    have hmem : (⟨t, ht⟩ : Ici (0 : ℝ)) ∈
        (Subtype.val : Ici (0 : ℝ) → ℝ) ⁻¹' Iio ((n : ℝ) + 1) := hlt
    have hcont_sub : ContinuousOn (fun x : Ici (0 : ℝ) ↦ sol n x.1)
        ((Subtype.val : Ici (0 : ℝ) → ℝ) ⁻¹' Iio ((n : ℝ) + 1)) := by
      intro x hx
      have hx_mem : x.1 ∈ Icc (0 : ℝ) ((n : ℝ) + 1) := ⟨x.2, le_of_lt hx⟩
      exact (hsol_d n x.1 hx_mem).continuousWithinAt.comp continuous_subtype_val.continuousWithinAt
        (fun y hy ↦ ⟨y.2, le_of_lt hy⟩)
    have heq_nhds : (fun x : Ici (0 : ℝ) ↦ v x.1) =ᶠ[𝓝 ⟨t, ht⟩]
        (fun x : Ici (0 : ℝ) ↦ sol n x.1) := by
      filter_upwards [hopen.mem_nhds hmem] with x hx
      exact hv_eq n ⟨x.2, hx⟩
    exact ((hcont_sub ⟨t, ht⟩ hmem).continuousAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq
      heq_nhds
  · have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) ((0 : ℕ) + 1) := by simp
    rw [hv_eq 0 h0, hsol0 0]
  · intro t ht
    let n := Nat.floor t
    have hlt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    have hnhds : Icc (0 : ℝ) ((n : ℝ) + 1) ∈ 𝓝[Ici (0 : ℝ)] t := by
      have hmem : Ici (0 : ℝ) ∩ Iic ((n : ℝ) + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hlt))
      simpa only [Ici_inter_Iic] using hmem
    have hd_n : HasDerivWithinAt (sol n) (g (sol n t)) (Ici 0) t :=
      (hsol_d n t ⟨ht, le_of_lt hlt⟩).mono_of_mem_nhdsWithin hnhds
    have hopen_nhds : Iio ((n : ℝ) + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
      mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hlt)
    have heq_nhds : v =ᶠ[𝓝[Ici (0 : ℝ)] t] sol n := by
      filter_upwards [self_mem_nhdsWithin, hopen_nhds] with s hs0 hsn
      exact hv_eq n ⟨hs0, hsn⟩
    have hd_v := hd_n.congr_of_eventuallyEq heq_nhds (hv_eq n ⟨ht, hlt⟩)
    rwa [← hv_eq n ⟨ht, hlt⟩] at hd_v

private lemma strictAntiOn_Icc_of_hasDerivAt_neg {f f' : ℝ → ℝ} {s u : ℝ}
    (hcont : ContinuousOn f (Icc s u))
    (hd : ∀ r ∈ Ioo s u, HasDerivAt f (f' r) r)
    (hneg : ∀ r ∈ Ioo s u, f' r < 0) :
    StrictAntiOn f (Icc s u) :=
  strictAntiOn_of_deriv_neg (convex_Icc s u) hcont fun r hr ↦ by
    rw [interior_Icc] at hr
    rw [(hd r hr).deriv]
    exact hneg r hr

/-- Any forward solution `v` of `truncatedLogThreeVarField p a b c` starting strictly inside the
open interior of `logPrism a b c` remains in `logPrism a b c` for all `t ∈ [0, ∞)` (`Gumilev9.tex`,
Remark `rode`, lines 432–434). -/
theorem truncatedLogThreeVarField_solution_mem_logPrism {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} {a b c : ℝ} (hvalid : IsValidPrismBounds p u₀ a b c)
    {v : ℝ → Fin 3 → ℝ} (hv : IsForwardSolution (truncatedLogThreeVarField p a b c) (logVec u₀) v)
    (hu₀ : ∀ i, 0 < u₀ i) :
    ∀ t ∈ Ici (0 : ℝ), v t ∈ logPrism a b c := by
  have ⟨⟨ha1, hb1, hc1⟩, ⟨hu0a, hu0b, hu0c⟩, _, _, _⟩ := hvalid
  have hla : 0 < Real.log a := Real.log_pos ha1
  have hlb : 0 < Real.log b := Real.log_pos hb1
  have hlc : 0 < Real.log c := Real.log_pos hc1
  let φ : (Fin 3 → ℝ) → ℝ := fun w ↦
    max (w 0 / Real.log a) (max (w 1 / Real.log b) (w 2 / Real.log c))
  have hφ_le_one : ∀ w : Fin 3 → ℝ, w ∈ logPrism a b c ↔ φ w ≤ 1 := by
    intro w
    simp only [mem_logPrism_iff, φ, max_le_iff, div_le_one hla, div_le_one hlb, div_le_one hlc]
  have hφ0 : φ (v 0) < 1 := by
    rw [hv.eval_zero]
    simp only [φ, logVec_apply, max_lt_iff, div_lt_one hla, div_lt_one hlb, div_lt_one hlc]
    exact ⟨Real.log_lt_log (hu₀ 0) hu0a, Real.log_lt_log (hu₀ 1) hu0b,
      Real.log_lt_log (hu₀ 2) hu0c⟩
  intro t ht
  by_contra hnot
  have hφt : 1 < φ (v t) := not_le.mp ((hφ_le_one (v t)).not.mp hnot)
  let S : Set ℝ := {r ∈ Icc 0 t | φ (v r) ≤ 1}
  have hcont_φ : ContinuousOn (fun r ↦ φ (v r)) (Icc 0 t) := by
    have hv_sub : ContinuousOn v (Icc 0 t) :=
      hv.continuousOn.mono (fun _ h ↦ h.1)
    have hc0 : ContinuousOn (fun r ↦ v r 0 / Real.log a) (Icc 0 t) :=
      ((continuous_apply 0).comp_continuousOn hv_sub).div_const _
    have hc1 : ContinuousOn (fun r ↦ v r 1 / Real.log b) (Icc 0 t) :=
      ((continuous_apply 1).comp_continuousOn hv_sub).div_const _
    have hc2 : ContinuousOn (fun r ↦ v r 2 / Real.log c) (Icc 0 t) :=
      ((continuous_apply 2).comp_continuousOn hv_sub).div_const _
    exact ContinuousOn.sup hc0 (ContinuousOn.sup hc1 hc2)
  have hS_compact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset
      (hcont_φ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) (fun _ h ↦ h.1)
  have hS_nonempty : S.Nonempty := ⟨0, ⟨le_rfl, ht⟩, le_of_lt hφ0⟩
  let s := sSup S
  have hs_mem : s ∈ S := hS_compact.sSup_mem hS_nonempty
  have hs_lt_t : s < t := by
    rcases eq_or_lt_of_le hs_mem.1.2 with hst | hst
    · rw [hst] at hs_mem
      linarith [hs_mem.2]
    · exact hst
  have hgt_after : ∀ r ∈ Ioc s t, 1 < φ (v r) := by
    intro r hr
    by_contra hr_le
    have hrS : r ∈ S := ⟨⟨hs_mem.1.1.trans (le_of_lt hr.1), hr.2⟩, not_lt.mp hr_le⟩
    exact not_le_of_gt hr.1 (le_csSup hS_compact.bddAbove hrS)
  have hneBot : (𝓝[Ioc s t] s).NeBot := nhdsWithin_Ioc_eq_nhdsGT hs_lt_t ▸ nhdsGT_neBot s
  have hφs : φ (v s) = 1 := by
    apply le_antisymm hs_mem.2
    have hnhds : Ioc s t ∈ 𝓝[Ioc s t] s := self_mem_nhdsWithin
    have hsub_ioc : Ioc s t ⊆ Icc 0 t :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs_mem.1.1)
    have hlim : Tendsto (fun r ↦ φ (v r)) (𝓝[Ioc s t] s) (𝓝 (φ (v s))) :=
      (hcont_φ s hs_mem.1).mono_left (nhdsWithin_mono s hsub_ioc)
    exact ge_of_tendsto hlim (eventually_of_mem hnhds fun r hr ↦ le_of_lt (hgt_after r hr))
  have hvs_mem : v s ∈ logPrism a b c := (hφ_le_one (v s)).mpr (le_of_eq hφs)
  have htrunc_s : truncatedLogThreeVarField p a b c (v s) = logThreeVarField p (v s) :=
    truncatedLogThreeVarField_eq_of_mem_logPrism p ha1 hb1 hc1 hvs_mem
  have hcont_field : Continuous (truncatedLogThreeVarField p a b c) :=
    (lipschitzWith_truncatedLogThreeVarField p ha1 hb1 hc1).choose_spec.continuous
  have hsub_ici : Ioc s t ⊆ Ici 0 := fun r hr ↦ hs_mem.1.1.trans (le_of_lt hr.1)
  have hcoord : ∀ (i : Fin 3) (bound : ℝ), v s i ≤ Real.log bound →
      (v s i = Real.log bound → truncatedLogThreeVarField p a b c (v s) i < 0) →
      ∀ᶠ r in 𝓝[Ioc s t] s, v r i < Real.log bound := by
    intro i bound hle hneg_eq
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hconti : ContinuousWithinAt (fun r ↦ v r i) (Ioc s t) s :=
        ContinuousWithinAt.mono
          (((continuous_apply i).comp_continuousOn hv.continuousOn) s hs_mem.1.1) hsub_ici
      exact hconti.eventually (Iio_mem_nhds hlt)
    · have hneg_s : truncatedLogThreeVarField p a b c (v s) i < 0 := hneg_eq heq
      have hcont_di : ContinuousWithinAt
          (fun r ↦ truncatedLogThreeVarField p a b c (v r) i) (Ioc s t) s :=
        ContinuousWithinAt.mono
          (((continuous_apply i).comp_continuousOn
            (hcont_field.comp_continuousOn hv.continuousOn)) s hs_mem.1.1) hsub_ici
      have hev_lt : ∀ᶠ r in 𝓝[Ioc s t] s,
          truncatedLogThreeVarField p a b c (v r) i < 0 :=
        hcont_di.eventually (Iio_mem_nhds hneg_s)
      obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.nhdsWithin_basis_ball).eventually_iff.mp hev_lt
      let u := min t (s + δ / 2)
      have hsu : s < u := lt_min hs_lt_t (by linarith)
      have hut : u ≤ t := min_le_left _ _
      have hu_sub : Icc s u ⊆ Ici 0 := fun r hr ↦ hs_mem.1.1.trans hr.1
      have hanti : StrictAntiOn (fun r ↦ v r i) (Icc s u) := by
        refine strictAntiOn_Icc_of_hasDerivAt_neg
          (f' := fun r ↦ truncatedLogThreeVarField p a b c (v r) i)
          (((continuous_apply i).comp_continuousOn hv.continuousOn).mono hu_sub)
          (fun r hr ↦ ?_) (fun r hr ↦ ?_)
        · have hd_ici : HasDerivWithinAt (fun x ↦ v x i)
              (truncatedLogThreeVarField p a b c (v r) i) (Ici 0) r :=
            (hasDerivWithinAt_pi.mp
              (hv.hasDerivWithinAt (hu_sub ⟨le_of_lt hr.1, le_of_lt hr.2⟩))) i
          have hr_pos : 0 < r := lt_of_le_of_lt hs_mem.1.1 hr.1
          exact hd_ici.hasDerivAt (Ici_mem_nhds hr_pos)
        · refine hδ ⟨?_, ⟨hr.1, (le_of_lt hr.2).trans hut⟩⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]
          linarith [hr.2, min_le_right t (s + δ / 2)]
      rw [nhdsWithin_Ioc_eq_nhdsGT hs_lt_t]
      filter_upwards [Ioc_mem_nhdsGT hsu] with r hr
      calc
        v r i < v s i := hanti ⟨le_rfl, le_of_lt hsu⟩ ⟨le_of_lt hr.1, hr.2⟩ hr.1
        _ = Real.log bound := heq
  have hcoord0 := hcoord 0 a hvs_mem.1 fun heq ↦ by
    rw [htrunc_s]
    exact logThreeVarField_zero_neg_of_eq_log hp (by linarith : 0 < a) (by linarith : 0 < c)
      hvalid.2.2.1 heq hvs_mem.2.2
  have hcoord1 := hcoord 1 b hvs_mem.2.1 fun heq ↦ by
    rw [htrunc_s]
    exact logThreeVarField_one_neg_of_eq_log hp (by linarith : 0 < a) (by linarith : 0 < b)
      (by linarith : 0 < c) hvalid.2.2.2.2 hvs_mem.1 heq hvs_mem.2.2
  have hcoord2 := hcoord 2 c hvs_mem.2.2 fun heq ↦ by
    rw [htrunc_s]
    exact logThreeVarField_two_neg_of_eq_log hp (by linarith : 0 < a) (by linarith : 0 < c)
      hvalid.2.2.2.1 hvs_mem.1 heq
  have hself : ∀ᶠ r in 𝓝[Ioc s t] s, r ∈ Ioc s t := self_mem_nhdsWithin
  obtain ⟨r, hr_mem, hr0, hr1, hr2⟩ :=
    (hself.and (hcoord0.and (hcoord1.and hcoord2))).exists
  have hφr : φ (v r) < 1 := by
    simp only [φ, max_lt_iff, div_lt_one hla, div_lt_one hlb, div_lt_one hlc]
    exact ⟨hr0, hr1, hr2⟩
  linarith [hgt_after r hr_mem]

/-- Forward uniqueness on `[0, ∞)` for solutions of `logThreeVarField p` sharing the same
initial state at `t = 0`. -/
theorem logThreeVarField_unique_on_Ici (p : ThreeVarParams) {v₀ : Fin 3 → ℝ}
    {v₁ v₂ : ℝ → Fin 3 → ℝ}
    (hv₁ : IsForwardSolution (logThreeVarField p) v₀ v₁)
    (hv₂ : IsForwardSolution (logThreeVarField p) v₀ v₂) :
    EqOn v₁ v₂ (Ici 0) := by
  intro t ht
  have hcomp1 : IsCompact (v₁ '' Icc 0 t) :=
    isCompact_Icc.image_of_continuousOn (hv₁.continuousOn.mono Icc_subset_Ici_self)
  have hcomp2 : IsCompact (v₂ '' Icc 0 t) :=
    isCompact_Icc.image_of_continuousOn (hv₂.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨R₁, hR₁⟩ := hcomp1.isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := hcomp2.isBounded.subset_closedBall 0
  set R := max R₁ R₂
  obtain ⟨K, hK⟩ :=
    (logThreeVarField_locallyLipschitz p).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : Fin 3 → ℝ) R)
  refine ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hK)
    (hv₁.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hv₁.hasDerivWithinAt hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs ↦ closedBall_subset_closedBall (le_max_left R₁ R₂)
      (hR₁ (mem_image_of_mem v₁ (Ico_subset_Icc_self hs))))
    (hv₂.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hv₂.hasDerivWithinAt hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs ↦ closedBall_subset_closedBall (le_max_right R₁ R₂)
      (hR₂ (mem_image_of_mem v₂ (Ico_subset_Icc_self hs))))
    (hv₁.eval_zero.trans hv₂.eval_zero.symm) ⟨ht, le_rfl⟩

/-- Appendix Remark 7.2 (, `Gumilev9.tex`, lines 431–435): under the standing
parameter regime `p.IsStandard` and strictly positive initial populations `u₀ > 0`, the
logarithmic ODE system (9) (`logThreeVarField p`) admits a unique forward solution `v` on
`[0, ∞)` starting at `logVec u₀`, and `v t` remains inside `logPrism a b c` for all `t ≥ 0`. -/
theorem existsUnique_global_logThreeVarField {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    ∃ (a b c : ℝ) (v : ℝ → Fin 3 → ℝ),
      IsValidPrismBounds p u₀ a b c ∧
      IsForwardSolution (logThreeVarField p) (logVec u₀) v ∧
      (∀ t ∈ Ici (0 : ℝ), v t ∈ logPrism a b c) ∧
      (∀ w : ℝ → Fin 3 → ℝ, IsForwardSolution (logThreeVarField p) (logVec u₀) w →
        EqOn w v (Ici 0)) := by
  obtain ⟨a, b, c, hvalid⟩ := exists_validPrismBounds hp u₀
  have ⟨⟨ha1, hb1, hc1⟩, _, _, _, _⟩ := hvalid
  obtain ⟨v, hv_trunc⟩ :=
    truncatedLogThreeVarField_exists_global_solution p ha1 hb1 hc1 (logVec u₀)
  have hv_mem : ∀ t ∈ Ici (0 : ℝ), v t ∈ logPrism a b c :=
    truncatedLogThreeVarField_solution_mem_logPrism hp hvalid hv_trunc hu₀
  have hv_sol : IsForwardSolution (logThreeVarField p) (logVec u₀) v := by
    refine ⟨hv_trunc.continuousOn, hv_trunc.eval_zero, fun t ht ↦ ?_⟩
    have hd := hv_trunc.hasDerivWithinAt ht
    rwa [truncatedLogThreeVarField_eq_of_mem_logPrism p ha1 hb1 hc1 (hv_mem t ht)] at hd
  exact ⟨a, b, c, v, hvalid, hv_sol, hv_mem,
    fun w hw ↦ logThreeVarField_unique_on_Ici p hw hv_sol⟩

/-- Appendix Remark 7.2 (, `Gumilev9.tex`, lines 431–436 and 241–242): under the
standing parameter regime `p.IsStandard` and strictly positive initial populations `u₀ > 0`, the
three-variable deterministic ethnogenesis system (7) (`threeVarField p`) admits a unique forward
solution `u` on `[0, ∞)` starting at `u₀`, and `u` is strictly positive and uniformly bounded on
`[0, ∞)`. -/
theorem existsUnique_global_threeVarField {p : ThreeVarParams} (hp : p.IsStandard)
    {u₀ : Fin 3 → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    ∃ u : ℝ → Fin 3 → ℝ,
      IsForwardSolution (threeVarField p) u₀ u ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ i, 0 < u t i) ∧
      (∃ M : ℝ, ∀ t ∈ Ici (0 : ℝ), ‖u t‖ ≤ M) ∧
      (∀ w : ℝ → Fin 3 → ℝ, IsForwardSolution (threeVarField p) u₀ w → EqOn w u (Ici 0)) := by
  obtain ⟨a, b, c, v, hvalid, hv_sol, hv_mem, _⟩ := existsUnique_global_logThreeVarField hp hu₀
  obtain ⟨⟨ha1, hb1, hc1⟩, _, _, _, _⟩ := hvalid
  let u : ℝ → Fin 3 → ℝ := fun t ↦ expVec (v t)
  have hu_sol : IsForwardSolution (threeVarField p) u₀ u := hv_sol.expVec_of_log hu₀
  have hu_pos : ∀ t ∈ Ici (0 : ℝ), ∀ i, 0 < u t i := fun t _ i ↦ expVec_pos (v t) i
  have hu_bdd : ∃ M : ℝ, ∀ t ∈ Ici (0 : ℝ), ‖u t‖ ≤ M := by
    refine ⟨max a (max b c), fun t ht ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (by linarith [le_max_left a (max b c)])]
    intro i
    rw [Real.norm_eq_abs, abs_of_pos (hu_pos t ht i)]
    have hmem := hv_mem t ht
    fin_cases i
    · exact (Real.exp_le_exp.mpr hmem.1).trans
        ((Real.exp_log (by linarith)).le.trans (le_max_left _ _))
    · exact (Real.exp_le_exp.mpr hmem.2.1).trans
        ((Real.exp_log (by linarith)).le.trans (le_trans (le_max_left _ _) (le_max_right _ _)))
    · exact (Real.exp_le_exp.mpr hmem.2.2).trans
        ((Real.exp_log (by linarith)).le.trans (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hu_uniq : ∀ w : ℝ → Fin 3 → ℝ, IsForwardSolution (threeVarField p) u₀ w →
      EqOn w u (Ici 0) := fun w hw t ht ↦
    (threeVarField_forward_pos_of_log_solution hu₀ hw hv_sol t ht).1
  exact ⟨u, hu_sol, hu_pos, hu_bdd, hu_uniq⟩

end GlobalODE

end Papers.arxiv_2201_12873

end
end
