module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kapur, Sung-Pil Hong, "The College
   Application Problem", arXiv:2205.01869, https://arxiv.org/abs/2205.01869. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.BinaryNat
public import Papers.arxiv_2205_01869.PortfolioValuation

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Decision Form Carrier, Injective Binary Encoding, and Extractors for Ellis's Problem

Formalizes the decision formulation  from Section 4.1 of Max Kapur
and Sung-Pil Hong, *The College Application Problem* (`arXiv:2205.01869`, 2022-05-03): rational
instance carrier `EllisDecisionInstance`, injective binary encoding `encodeEllis`, strict and
general languages `ellisDecisionLanguage` and `ellisStrictDecisionLanguage`, random-utility
equivalence `mem_ellisDecisionLanguage_iff_rv`, concrete strict yes/no non-vacuity witnesses,
polynomial-time field extractors, and bounded binary arithmetic combinators (`polyProd_binary`,
`polySum_binary`). All declarations live in `namespace Papers.arxiv_2205_01869`.

## Main declarations

* `EllisDecisionInstance`, `utilVec`, `probVec`, `costVec`: rational instance carrier and real
  parameter vectors.
* `ratFlat`, `schoolTripleFlat`, `ellisFlatList`, `encodeEllis`, `encodeEllis_injective`:
  injective, entry-delimited binary encoding via flattened natural-number lists.
* `IsStrictEllisMarket`, `ellisDecisionLanguage`, `ellisStrictDecisionLanguage`,
  `mem_ellisDecisionLanguage_iff_rv`: decision languages and random-utility bridge.
* `strictYesEllis`, `strictNoEllis`, `exists_mem_and_not_mem_ellisDecisionLanguage`: non-vacuity
  witnesses separating both languages from `∅` and `Set.univ`.
* `computableInPolyTime_ellisFlatList`, `computableInPolyTime_numSchools_ellis`,
  `computableInPolyTime_ellisField`, `computableInPolyTime_ellisSchoolField`, `polyProd_binary`,
  `polySum_binary`: polynomial-time field extractors and bounded binary product/sum combinators.

## Source correspondence

* Section 4.1, Problem  (lines 979–985): `EllisDecisionInstance`,
  `encodeEllis`, `ellisDecisionLanguage`, `ellisStrictDecisionLanguage`,
  `mem_ellisDecisionLanguage_iff_rv`.

## Formalization Notes

None in the decision problem formulation or encoding; see `NPCompleteness.lean` for Section 4.1's
Karp reduction.
-/

@[expose] public section

namespace Papers.arxiv_2205_01869

open Computability MeasureTheory ProbabilityTheory
open scoped unitInterval

/-! ### 1. Decision Form Carrier, Binary Encoding, and Languages -/

section CarrierAndEncoding

/-- Rational instance of the decision form of Ellis's problem:
a list of school triples `(t_j, f_j, g_j) : ℚ × ℚ × ℚ`, budget `H : ℚ`, and target valuation
`V : ℚ`. -/
@[ext]
structure EllisDecisionInstance where
  /-- School parameters `(utility, admissionProb, cost)`. -/
  schools : List (ℚ × ℚ × ℚ)
  /-- Total application budget `H`. -/
  budget : ℚ
  /-- Target portfolio valuation `V`. -/
  targetVal : ℚ
  deriving DecidableEq

/-- Real utility vector `t : Fin E.schools.length → ℝ`. -/
def EllisDecisionInstance.utilVec (E : EllisDecisionInstance) : Fin E.schools.length → ℝ :=
  fun j ↦ ((E.schools[j]).1 : ℝ)
/-- Definitional formula for `EllisDecisionInstance.utilVec`. -/
theorem EllisDecisionInstance.utilVec_def (E : EllisDecisionInstance)
    (j : Fin E.schools.length) : E.utilVec j = ((E.schools[j]).1 : ℝ) := rfl

/-- Real admission-probability vector `f : Fin E.schools.length → ℝ`. -/
def EllisDecisionInstance.probVec (E : EllisDecisionInstance) : Fin E.schools.length → ℝ :=
  fun j ↦ ((E.schools[j]).2.1 : ℝ)
/-- Definitional formula for `EllisDecisionInstance.probVec`. -/
theorem EllisDecisionInstance.probVec_def (E : EllisDecisionInstance)
    (j : Fin E.schools.length) : E.probVec j = ((E.schools[j]).2.1 : ℝ) := rfl

/-- Real application-cost vector `g : Fin E.schools.length → ℝ`. -/
def EllisDecisionInstance.costVec (E : EllisDecisionInstance) : Fin E.schools.length → ℝ :=
  fun j ↦ ((E.schools[j]).2.2 : ℝ)
/-- Definitional formula for `EllisDecisionInstance.costVec`. -/
theorem EllisDecisionInstance.costVec_def (E : EllisDecisionInstance)
    (j : Fin E.schools.length) : E.costVec j = ((E.schools[j]).2.2 : ℝ) := rfl

/-- Flattened natural-number triple `[sign, |num|, den]` representing `q : ℚ`. -/
def ratFlat (q : ℚ) : List ℕ := [if q.num < 0 then 1 else 0, q.num.natAbs, q.den]
/-- Definitional formula for `ratFlat`. -/
theorem ratFlat_def (q : ℚ) :
    ratFlat q = [if q.num < 0 then 1 else 0, q.num.natAbs, q.den] := rfl
@[simp, grind =] theorem length_ratFlat (q : ℚ) : (ratFlat q).length = 3 := rfl

private lemma ratFlat_injective : Function.Injective ratFlat := by
  intro q₁ q₂ h
  have h0 := congrArg (fun l : List ℕ ↦ l.getD 0 0) h
  have h1 := congrArg (fun l : List ℕ ↦ l.getD 1 0) h
  have h2 := congrArg (fun l : List ℕ ↦ l.getD 2 0) h
  rw [ratFlat_def, ratFlat_def] at h0 h1 h2
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
  have hnum : q₁.num = q₂.num := by
    by_cases hlt₁ : q₁.num < 0 <;> by_cases hlt₂ : q₂.num < 0
    · omega
    · simp only [hlt₁, hlt₂, ↓reduceIte] at h0; cases h0
    · simp only [hlt₁, hlt₂, ↓reduceIte] at h0; cases h0
    · omega
  exact Rat.ext hnum h2

/-- Flattened 9-element natural-number list encoding a rational school triple `(t, f, g)`. -/
def schoolTripleFlat (s : ℚ × ℚ × ℚ) : List ℕ :=
  ratFlat s.1 ++ ratFlat s.2.1 ++ ratFlat s.2.2
/-- Definitional formula for `schoolTripleFlat`. -/
theorem schoolTripleFlat_def (s : ℚ × ℚ × ℚ) :
    schoolTripleFlat s = ratFlat s.1 ++ ratFlat s.2.1 ++ ratFlat s.2.2 := rfl
@[simp, grind =] theorem length_schoolTripleFlat (s : ℚ × ℚ × ℚ) :
    (schoolTripleFlat s).length = 9 := by simp [schoolTripleFlat]

/-- Flattened `List ℕ` encoding `[budget, targetVal] ++ schools` for `E : EllisDecisionInstance`. -/
def ellisFlatList (E : EllisDecisionInstance) : List ℕ :=
  ratFlat E.budget ++ ratFlat E.targetVal ++ E.schools.flatMap schoolTripleFlat
/-- Definitional formula for `ellisFlatList`. -/
theorem ellisFlatList_def (E : EllisDecisionInstance) :
    ellisFlatList E = ratFlat E.budget ++ ratFlat E.targetVal ++
      E.schools.flatMap schoolTripleFlat := rfl

private lemma length_flatMap_schoolTriple (ss : List (ℚ × ℚ × ℚ)) :
    (ss.flatMap schoolTripleFlat).length = 9 * ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons, List.length_append, length_schoolTripleFlat, ih, List.length_cons]
    omega

/-- Length of `ellisFlatList E` is `6 + 9 * E.schools.length`. -/
@[simp, grind =] theorem length_ellisFlatList (E : EllisDecisionInstance) :
    (ellisFlatList E).length = 6 + 9 * E.schools.length := by
  rw [ellisFlatList_def, List.length_append, List.length_append, length_ratFlat, length_ratFlat,
    length_flatMap_schoolTriple]

private lemma flatMap_schoolTriple_getD (ss : List (ℚ × ℚ × ℚ)) {j k : ℕ}
    (hj : j < ss.length) (hk : k < 9) :
    (ss.flatMap schoolTripleFlat).getD (9 * j + k) 0 =
      (schoolTripleFlat (ss[j]'hj)).getD k 0 := by
  induction ss generalizing j with
  | nil => simp at hj
  | cons s ss ih =>
    cases j with
    | zero =>
      rw [List.flatMap_cons, List.getElem_cons_zero, mul_zero, zero_add,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [length_schoolTripleFlat]; exact hk)]
    | succ j' =>
      rw [List.flatMap_cons, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [length_schoolTripleFlat]; omega),
        length_schoolTripleFlat, show 9 * (j' + 1) + k - 9 = 9 * j' + k by omega]
      simpa [List.getD_eq_getElem?_getD] using ih (by simpa using hj)

/-- Reading `budget` field `k < 3` from `ellisFlatList E`. -/
theorem ellisFlatList_getD_budget (E : EllisDecisionInstance) {k : ℕ} (hk : k < 3) :
    (ellisFlatList E).getD k 0 = (ratFlat E.budget).getD k 0 := by
  rw [ellisFlatList_def, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa [length_ratFlat] using hk)]

/-- Reading `targetVal` field `3 + k` (`k < 3`) from `ellisFlatList E`. -/
theorem ellisFlatList_getD_targetVal (E : EllisDecisionInstance) {k : ℕ} (hk : k < 3) :
    (ellisFlatList E).getD (3 + k) 0 = (ratFlat E.targetVal).getD k 0 := by
  rw [ellisFlatList_def, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [length_ratFlat]; omega),
    List.getElem?_append_right (by rw [length_ratFlat]; omega), length_ratFlat,
    show 3 + k - 3 = k by omega, List.getD_eq_getElem?_getD]

/-- Reading school `j` field `6 + 9 * j + k` (`j < E.schools.length`, `k < 9`) from
`ellisFlatList E`. -/
theorem ellisFlatList_getD_school (E : EllisDecisionInstance) {j k : ℕ}
    (hj : j < E.schools.length) (hk : k < 9) :
    (ellisFlatList E).getD (6 + 9 * j + k) 0 =
      (schoolTripleFlat (E.schools[j]'hj)).getD k 0 := by
  rw [ellisFlatList_def, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp [length_ratFlat]; omega),
    List.length_append, length_ratFlat, length_ratFlat,
    show 6 + 9 * j + k - (3 + 3) = 9 * j + k by omega]
  simpa [List.getD_eq_getElem?_getD] using flatMap_schoolTriple_getD E.schools hj hk

/-- `ellisFlatList` is injective on `EllisDecisionInstance`. -/
theorem ellisFlatList_injective : Function.Injective ellisFlatList := by
  intro E₁ E₂ h
  have hlen : E₁.schools.length = E₂.schools.length := by
    have hl := congrArg List.length h
    simp only [length_ellisFlatList] at hl; omega
  have hB : ratFlat E₁.budget = ratFlat E₂.budget := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    have hk : k < 3 := by simpa [length_ratFlat] using hk₁
    have hg := congrArg (fun l : List ℕ ↦ l.getD k 0) h
    rw [ellisFlatList_getD_budget E₁ hk, ellisFlatList_getD_budget E₂ hk,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂,
      Option.getD_some, Option.getD_some] at hg
    exact hg
  have hV : ratFlat E₁.targetVal = ratFlat E₂.targetVal := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    have hk : k < 3 := by simpa [length_ratFlat] using hk₁
    have hg := congrArg (fun l : List ℕ ↦ l.getD (3 + k) 0) h
    rw [ellisFlatList_getD_targetVal E₁ hk, ellisFlatList_getD_targetVal E₂ hk,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂,
      Option.getD_some, Option.getD_some] at hg
    exact hg
  refine EllisDecisionInstance.ext ?_ (ratFlat_injective hB) (ratFlat_injective hV)
  refine List.ext_getElem hlen fun j hj₁ hj₂ ↦ ?_
  have htrip : schoolTripleFlat (E₁.schools[j]'hj₁) = schoolTripleFlat (E₂.schools[j]'hj₂) := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    have hk : k < 9 := by simpa [length_schoolTripleFlat] using hk₁
    have hg := congrArg (fun l : List ℕ ↦ l.getD (6 + 9 * j + k) 0) h
    rw [ellisFlatList_getD_school E₁ hj₁ hk, ellisFlatList_getD_school E₂ hj₂ hk,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂,
      Option.getD_some, Option.getD_some] at hg
    exact hg
  have extract3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℚ)
      (he : ratFlat a₁ ++ ratFlat b₁ ++ ratFlat c₁ = ratFlat a₂ ++ ratFlat b₂ ++ ratFlat c₂) :
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
    have h12 : ratFlat a₁ ++ ratFlat b₁ = ratFlat a₂ ++ ratFlat b₂ ∧ ratFlat c₁ = ratFlat c₂ :=
      List.append_inj he (by simp)
    have h1 : ratFlat a₁ = ratFlat a₂ ∧ ratFlat b₁ = ratFlat b₂ :=
      List.append_inj h12.1 (by simp)
    exact ⟨ratFlat_injective h1.1, ratFlat_injective h1.2, ratFlat_injective h12.2⟩
  obtain ⟨h1, h2, h3⟩ := extract3 _ _ _ _ _ _ htrip
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- Canonical injective, entry-delimited binary encoding of `E : EllisDecisionInstance`. -/
def encodeEllis (E : EllisDecisionInstance) : List Bool :=
  encodeBinaryNatList (ellisFlatList E)
/-- Definitional formula for `encodeEllis`. -/
theorem encodeEllis_def (E : EllisDecisionInstance) :
    encodeEllis E = encodeBinaryNatList (ellisFlatList E) := rfl

/-- `encodeEllis` is injective on `EllisDecisionInstance`. -/
theorem encodeEllis_injective : Function.Injective encodeEllis := fun _ _ h ↦
  ellisFlatList_injective (encodeBinaryNatList_injective h)

/-- Standing model assumptions for Ellis's decision problem: positive budget `H > 0`, positive
target `V > 0`, utilities `0 < t_j` sorted in nondecreasing order, admission probabilities
`f_j ∈ (0, 1]`, and costs `0 < g_j ≤ H` with `H < ∑ g_j`. -/
def IsStrictEllisMarket (E : EllisDecisionInstance) : Prop :=
  0 < E.budget ∧ 0 < E.targetVal ∧
    (∀ s ∈ E.schools, 0 < s.1 ∧ 0 < s.2.1 ∧ s.2.1 ≤ 1 ∧ 0 < s.2.2 ∧ s.2.2 ≤ E.budget) ∧
    E.budget < (E.schools.map (fun s ↦ s.2.2)).sum ∧
    (E.schools.map Prod.fst).Pairwise (· ≤ ·)
/-- Definitional formula for `IsStrictEllisMarket`. -/
theorem isStrictEllisMarket_def (E : EllisDecisionInstance) :
    IsStrictEllisMarket E = (0 < E.budget ∧ 0 < E.targetVal ∧
      (∀ s ∈ E.schools, 0 < s.1 ∧ 0 < s.2.1 ∧ s.2.1 ≤ 1 ∧ 0 < s.2.2 ∧ s.2.2 ≤ E.budget) ∧
      E.budget < (E.schools.map (fun s ↦ s.2.2)).sum ∧
      (E.schools.map Prod.fst).Pairwise (· ≤ ·)) := rfl
@[simp, grind =] theorem isStrictEllisMarket_iff (E : EllisDecisionInstance) :
    IsStrictEllisMarket E ↔ 0 < E.budget ∧ 0 < E.targetVal ∧
      (∀ s ∈ E.schools, 0 < s.1 ∧ 0 < s.2.1 ∧ s.2.1 ≤ 1 ∧ 0 < s.2.2 ∧ s.2.2 ≤ E.budget) ∧
      E.budget < (E.schools.map (fun s ↦ s.2.2)).sum ∧
      (E.schools.map Prod.fst).Pairwise (· ≤ ·) := Iff.rfl

/-- Decision language for Ellis's problem: nonnegative rational
market instances admitting a feasible portfolio `X` with `portfolioVal 0 t f X ≥ V`. -/
def ellisDecisionLanguage : Set EllisDecisionInstance :=
  {E | 0 ≤ E.budget ∧
    (∀ s ∈ E.schools, 0 ≤ s.1 ∧ 0 ≤ s.2.1 ∧ s.2.1 ≤ 1 ∧ 0 ≤ s.2.2) ∧
    ∃ X : Finset (Fin E.schools.length),
      IsFeasiblePortfolio E.costVec (E.budget : ℝ) X ∧
      (E.targetVal : ℝ) ≤ portfolioVal 0 E.utilVec E.probVec X}
/-- Definitional formula for `ellisDecisionLanguage`. -/
theorem ellisDecisionLanguage_def : ellisDecisionLanguage =
    {E : EllisDecisionInstance | 0 ≤ E.budget ∧
      (∀ s ∈ E.schools, 0 ≤ s.1 ∧ 0 ≤ s.2.1 ∧ s.2.1 ≤ 1 ∧ 0 ≤ s.2.2) ∧
      ∃ X : Finset (Fin E.schools.length),
        IsFeasiblePortfolio E.costVec (E.budget : ℝ) X ∧
        (E.targetVal : ℝ) ≤ portfolioVal 0 E.utilVec E.probVec X} := rfl
@[simp, grind =] theorem mem_ellisDecisionLanguage_iff (E : EllisDecisionInstance) :
    E ∈ ellisDecisionLanguage ↔ 0 ≤ E.budget ∧
      (∀ s ∈ E.schools, 0 ≤ s.1 ∧ 0 ≤ s.2.1 ∧ s.2.1 ≤ 1 ∧ 0 ≤ s.2.2) ∧
      ∃ X : Finset (Fin E.schools.length),
        IsFeasiblePortfolio E.costVec (E.budget : ℝ) X ∧
        (E.targetVal : ℝ) ≤ portfolioVal 0 E.utilVec E.probVec X := Iff.rfl

/-- Strict-assumption decision language for Ellis's problem (`IsStrictEllisMarket E` and
`E ∈ ellisDecisionLanguage`). -/
def ellisStrictDecisionLanguage : Set EllisDecisionInstance :=
  {E | IsStrictEllisMarket E ∧ E ∈ ellisDecisionLanguage}
/-- Definitional formula for `ellisStrictDecisionLanguage`. -/
theorem ellisStrictDecisionLanguage_def : ellisStrictDecisionLanguage =
    {E : EllisDecisionInstance | IsStrictEllisMarket E ∧ E ∈ ellisDecisionLanguage} := rfl
@[simp, grind =] theorem mem_ellisStrictDecisionLanguage_iff (E : EllisDecisionInstance) :
    E ∈ ellisStrictDecisionLanguage ↔ IsStrictEllisMarket E ∧ E ∈ ellisDecisionLanguage :=
  Iff.rfl

/-- Equivalence between `ellisDecisionLanguage` membership and the random-utility objective
`portfolioValRV` on the canonical product Bernoulli measure. -/
theorem mem_ellisDecisionLanguage_iff_rv (E : EllisDecisionInstance) :
    E ∈ ellisDecisionLanguage ↔ 0 ≤ E.budget ∧
      ∃ (hnon : ∀ s ∈ E.schools, 0 ≤ s.1 ∧ 0 ≤ s.2.1 ∧ s.2.1 ≤ 1 ∧ 0 ≤ s.2.2),
      let fI : Fin E.schools.length → I := fun j ↦
        ⟨E.probVec j,
          by rw [EllisDecisionInstance.probVec_def]
             exact_mod_cast (hnon _ (List.getElem_mem j.isLt)).2.1,
          by rw [EllisDecisionInstance.probVec_def]
             exact_mod_cast (hnon _ (List.getElem_mem j.isLt)).2.2.1⟩
      ∃ X : Finset (Fin E.schools.length),
        IsFeasiblePortfolio E.costVec (E.budget : ℝ) X ∧
        (E.targetVal : ℝ) ≤
          portfolioValRV (canonicalMarketMeasure fI) 0 E.utilVec (fun j ω ↦ ω j) X := by
  rw [mem_ellisDecisionLanguage_iff]; constructor
  · rintro ⟨h0, hnon, X, hX, hV⟩
    refine ⟨h0, hnon, X, hX, ?_⟩
    rw [portfolioValRV_eq_portfolioVal (iIndepFun_eval_canonicalMarketMeasure _)
      (hasLaw_eval_canonicalMarketMeasure _) le_rfl (fun j ↦ by
        rw [EllisDecisionInstance.utilVec_def]
        exact_mod_cast (hnon _ (List.getElem_mem j.isLt)).1)]
    exact hV
  · rintro ⟨h0, hnon, X, hX, hV⟩
    refine ⟨h0, hnon, X, hX, ?_⟩
    rwa [portfolioValRV_eq_portfolioVal (iIndepFun_eval_canonicalMarketMeasure _)
      (hasLaw_eval_canonicalMarketMeasure _) le_rfl (fun j ↦ by
        rw [EllisDecisionInstance.utilVec_def]
        exact_mod_cast (hnon _ (List.getElem_mem j.isLt)).1)] at hV

/-- Canonical strict yes-instance of Ellis's decision problem. -/
def strictYesEllis : EllisDecisionInstance :=
  { schools := [(1, 1 / 2, 1), (2, 1 / 2, 2)], budget := 2, targetVal := 1 / 2 }
/-- Canonical strict no-instance of Ellis's decision problem. -/
def strictNoEllis : EllisDecisionInstance :=
  { schools := [(1, 1 / 2, 2), (2, 1 / 2, 2)], budget := 2, targetVal := 3 / 2 }

/-- `strictYesEllis` satisfies `IsStrictEllisMarket` and belongs to
`ellisStrictDecisionLanguage`. -/
theorem strictYesEllis_mem : strictYesEllis ∈ ellisStrictDecisionLanguage := by
  have hs : IsStrictEllisMarket strictYesEllis := by
    rw [isStrictEllisMarket_iff]; refine ⟨by norm_num [strictYesEllis],
      by norm_num [strictYesEllis], fun s hs ↦ ?_, by norm_num [strictYesEllis],
      by simp [strictYesEllis]⟩
    simp only [strictYesEllis, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> norm_num [strictYesEllis]
  let j₁ : Fin strictYesEllis.schools.length := ⟨1, by decide⟩
  refine ⟨hs, by norm_num [strictYesEllis], fun s h ↦ by
    have hst := hs.2.2.1 s h; exact ⟨hst.1.le, hst.2.1.le, hst.2.2.1, hst.2.2.2.1.le⟩, {j₁}, ?_, ?_⟩
  · rw [isFeasiblePortfolio_iff, Finset.sum_singleton]
    norm_num [EllisDecisionInstance.costVec, strictYesEllis, j₁]
  · rw [portfolioVal_singleton]
    norm_num [EllisDecisionInstance.utilVec, EllisDecisionInstance.probVec, strictYesEllis, j₁]

/-- `strictNoEllis` satisfies `IsStrictEllisMarket`. -/
theorem strictNoEllis_isStrict : IsStrictEllisMarket strictNoEllis := by
  rw [isStrictEllisMarket_iff]; refine ⟨by norm_num [strictNoEllis],
    by norm_num [strictNoEllis], fun s hs ↦ ?_, by norm_num [strictNoEllis],
    by simp [strictNoEllis]⟩
  simp only [strictNoEllis, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> norm_num [strictNoEllis]

/-- `strictNoEllis` does not belong to `ellisDecisionLanguage`. -/
theorem strictNoEllis_not_mem : strictNoEllis ∉ ellisDecisionLanguage := by
  rintro ⟨_, _, X, hfeas, hval⟩
  rw [isFeasiblePortfolio_iff] at hfeas
  let j₀ : Fin strictNoEllis.schools.length := ⟨0, by decide⟩
  let j₁ : Fin strictNoEllis.schools.length := ⟨1, by decide⟩
  have hcases : X = ∅ ∨ X = {j₀} ∨ X = {j₁} := by
    by_cases h0 : j₀ ∈ X <;> by_cases h1 : j₁ ∈ X
    · have hsub : ({j₀, j₁} : Finset (Fin strictNoEllis.schools.length)) ⊆ X := fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact h0
        · rw [Finset.mem_singleton.mp hi]; exact h1
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := strictNoEllis.costVec) hsub
        fun i _ _ ↦ by
          rcases i with ⟨i, hi⟩
          dsimp only [strictNoEllis, List.length_cons, List.length_nil] at hi
          interval_cases i <;> norm_num [EllisDecisionInstance.costVec, strictNoEllis]
      rw [Finset.sum_pair (by simp [j₀, j₁, Fin.ext_iff])] at hsum
      norm_num [EllisDecisionInstance.costVec, strictNoEllis, j₀, j₁] at hsum hfeas; linarith
    · refine Or.inr (Or.inl (Finset.ext fun ⟨i, hi⟩ ↦ ?_))
      dsimp only [strictNoEllis, List.length_cons, List.length_nil] at hi
      interval_cases i <;> simp_all [j₀, j₁, Fin.ext_iff]
    · refine Or.inr (Or.inr (Finset.ext fun ⟨i, hi⟩ ↦ ?_))
      dsimp only [strictNoEllis, List.length_cons, List.length_nil] at hi
      interval_cases i <;> simp_all [j₀, j₁, Fin.ext_iff]
    · refine Or.inl (Finset.ext fun ⟨i, hi⟩ ↦ ?_)
      dsimp only [strictNoEllis, List.length_cons, List.length_nil] at hi
      interval_cases i <;> simp_all [j₀, j₁]
  rcases hcases with rfl | rfl | rfl
  · rw [portfolioVal_empty] at hval; norm_num [strictNoEllis] at hval
  · rw [portfolioVal_singleton, EllisDecisionInstance.utilVec_def,
      EllisDecisionInstance.probVec_def] at hval
    norm_num [strictNoEllis, j₀] at hval
  · rw [portfolioVal_singleton, EllisDecisionInstance.utilVec_def,
      EllisDecisionInstance.probVec_def] at hval
    norm_num [strictNoEllis, j₁] at hval

/-- Non-vacuity: `ellisStrictDecisionLanguage` (hence `ellisDecisionLanguage`) contains both a
strict yes-instance and a strict no-instance. -/
theorem exists_mem_and_not_mem_ellisDecisionLanguage :
    ∃ E₁ E₂ : EllisDecisionInstance,
      E₁ ∈ ellisStrictDecisionLanguage ∧
      IsStrictEllisMarket E₂ ∧ E₂ ∉ ellisDecisionLanguage :=
  ⟨strictYesEllis, strictNoEllis, strictYesEllis_mem, strictNoEllis_isStrict, strictNoEllis_not_mem⟩

end CarrierAndEncoding

/-! ### 2. Polynomial-Time Field Extractors and Binary Bounds -/

section EncodingPolyUtils

section PolyHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

end PolyHelpers

private lemma encBinPoly :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma natOfBitsPoly :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
  computableInPolyTime_stripTrailingFalse.reencode fun L ↦
    (stripTrailingFalse_eq_encodeBinaryNat L).symm

/-- Binary encoding length of `n < 2 ^ k` is at most `k`. -/
theorem encodeBinaryNat_len_le_of_lt :
    ∀ {k n : ℕ}, n < 2 ^ k → (encodeBinaryNat n).length ≤ k
  | 0, 0, _ => by simp
  | 0, _ + 1, h => by simp at h
  | k + 1, 0, _ => by simp
  | k + 1, n + 1, h => by
    have heq : encodeBinaryNat (n + 1) =
        decide ((n + 1) % 2 = 1) :: encodeBinaryNat ((n + 1) / 2) := by
      rw [encodeBinaryNat_def, encodeBinaryNat_def]; rcases Nat.even_or_odd' (n + 1) with ⟨m, hm⟩
      · rcases hm with hm | hm
        · rw [hm, show 2 * m / 2 = m by omega, show (2 * m) % 2 = 0 by omega,
            Nat.bit0_bits m (by omega)]; rfl
        · rw [hm, show (2 * m + 1) / 2 = m by omega, show (2 * m + 1) % 2 = 1 by omega,
            Nat.bit1_bits m]; rfl
    rw [heq, List.length_cons]
    exact Nat.succ_le_succ (encodeBinaryNat_len_le_of_lt (by rw [pow_succ'] at h; omega))

private lemma lt_two_pow_encodeBin (n : ℕ) : n < 2 ^ (encodeBinaryNat n).length := by
  simpa using natOfBits_lt_two_pow (encodeBinaryNat n)

/-- Bounded binary iterated product over `Finset.range (bound x)` in polynomial time. -/
theorem polyProd_binary {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {factor : α × ℕ → ℕ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hfactor : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat factor)
    (B : Polynomial ℕ)
    (hB : ∀ x k, k ≤ bound x →
      (encodeBinaryNat (∏ i ∈ Finset.range k, factor (x, i))).length ≤ B.eval (ea x).length) :
    ComputableInPolyTime ea encodeBinaryNat
      (fun x ↦ ∏ i ∈ Finset.range (bound x), factor (x, i)) := by
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦
    encodeBinaryNat (natOfBits q.2 * factor q.1)
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    (((psnd.comp natOfBitsPoly).prodMk (pfst.comp hfactor)).comp
      computableInPolyTime_mul_binary).comp encBinPoly
  have hinv : ∀ x k, iterUnary step (fun _ ↦ encodeBinaryNat 1) x k =
      encodeBinaryNat (∏ i ∈ Finset.range k, factor (x, i)) := fun x k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [step]
      rw [natOfBits_encodeBinaryNat, Finset.prod_range_succ]
  have hiter := hbound.iterate_unary (pconst (encodeBinaryNat 1)) hstep B fun x k hk ↦ by
    rw [hinv x k]; exact hB x k hk
  exact (hiter.comp natOfBitsPoly).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]; rw [hinv x (bound x), natOfBits_encodeBinaryNat]

/-- Bounded binary iterated sum over `Finset.range (bound x)` in polynomial time. -/
theorem polySum_binary {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {bound : α → ℕ} {term : α × ℕ → ℕ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hterm : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat term)
    (B : Polynomial ℕ)
    (hB : ∀ x k, k ≤ bound x →
      (encodeBinaryNat (∑ i ∈ Finset.range k, term (x, i))).length ≤ B.eval (ea x).length) :
    ComputableInPolyTime ea encodeBinaryNat
      (fun x ↦ ∑ i ∈ Finset.range (bound x), term (x, i)) := by
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦
    encodeBinaryNat (natOfBits q.2 + term q.1)
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    (((psnd.comp natOfBitsPoly).prodMk (pfst.comp hterm)).comp
      computableInPolyTime_add_binary).comp encBinPoly
  have hinv : ∀ x k, iterUnary step (fun _ ↦ []) x k =
      encodeBinaryNat (∑ i ∈ Finset.range k, term (x, i)) := fun x k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [step]
      rw [natOfBits_encodeBinaryNat, Finset.sum_range_succ]
  have hiter := hbound.iterate_unary (pconst []) hstep B fun x k hk ↦ by
    rw [hinv x k]; exact hB x k hk
  exact (hiter.comp natOfBitsPoly).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]; rw [hinv x (bound x), natOfBits_encodeBinaryNat]

private lemma list_prod_add_one_pos (l : List ℕ) : 1 ≤ (l.map (· + 1)).prod := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.prod_cons]; exact Nat.mul_pos (Nat.succ_pos x) ih

private lemma prod_add_one_le_two_pow_half_len (ds : List ℕ) :
    (ds.map (· + 1)).prod ≤ 2 ^ ((encodeBinaryNatList ds).length / 2) := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ihb => simp; omega
  have heven : ∀ l : List ℕ, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with
    | nil => simp
    | cons d ds ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hlen : (encodeBinaryNatList (d :: ds)).length / 2 =
        (encodeBinaryNat d).length + 1 + (encodeBinaryNatList ds).length / 2 := by
      have hdiv := heven ds
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
    rw [List.map_cons, List.prod_cons, hlen, pow_add, pow_add, pow_one]
    have hd : d + 1 ≤ 2 ^ (encodeBinaryNat d).length := lt_two_pow_encodeBin d
    have hp1 : 1 ≤ 2 ^ (encodeBinaryNat d).length := Nat.one_le_pow _ 2 (by decide)
    have hp2 : 1 ≤ 2 ^ ((encodeBinaryNatList ds).length / 2) := Nat.one_le_pow _ 2 (by decide)
    have h1 := Nat.mul_le_mul hd ih
    have h2 : 2 ^ (encodeBinaryNat d).length ≤ 2 ^ (encodeBinaryNat d).length * 2 :=
      Nat.le_mul_of_pos_right _ (by decide)
    exact h1.trans (Nat.mul_le_mul_right _ h2)

/-- Product of `(+ 1)` over `ellisFlatList E` lies strictly below `2 ^ (encodeEllis E).length`. -/
theorem ellisFlatProd_lt_two_pow (E : EllisDecisionInstance) :
    ((ellisFlatList E).map (· + 1)).prod < 2 ^ (encodeEllis E).length := by
  have h1 := prod_add_one_le_two_pow_half_len (ellisFlatList E)
  have hlen : 1 ≤ (encodeEllis E).length := by
    have hl := length_le_length_encodeBinaryNatList (ellisFlatList E)
    rw [length_ellisFlatList, ← encodeEllis_def] at hl; omega
  have hlt : (encodeEllis E).length / 2 < (encodeEllis E).length := by omega
  rw [← encodeEllis_def] at h1
  exact h1.trans_lt (Nat.pow_lt_pow_right (by decide) hlt)

/-- The flattened schools `(· + 1)` product bounds `ellisFlatList E`'s product from below. -/
theorem ellis_flatMap_prod_le (E : EllisDecisionInstance) :
    ((E.schools.flatMap schoolTripleFlat).map (· + 1)).prod ≤
      ((ellisFlatList E).map (· + 1)).prod := by
  rw [ellisFlatList_def, List.map_append, List.prod_append]
  exact Nat.le_mul_of_pos_left _ (list_prod_add_one_pos _)

/-- Product of per-school quantities bounded by `schoolTripleFlat` is bounded by the flattened
schools product. -/
theorem prod_finRange_school_le_ellisProd (E : EllisDecisionInstance)
    (w : Fin E.schools.length → ℕ)
    (hw : ∀ j, w j ≤ ((schoolTripleFlat (E.schools[j])).map (· + 1)).prod) (k : ℕ) :
    (∏ i ∈ Finset.range k,
      if hi : i < E.schools.length then w ⟨i, hi⟩ else 1) ≤
      ((E.schools.flatMap schoolTripleFlat).map (· + 1)).prod := by
  let g (ss : List (ℚ × ℚ × ℚ)) : ℕ := ((ss.flatMap schoolTripleFlat).map (· + 1)).prod
  have hsub : ∀ (ss : List (ℚ × ℚ × ℚ)) (k : ℕ) (u : Fin ss.length → ℕ),
      (∀ j, u j ≤ ((schoolTripleFlat (ss[j])).map (· + 1)).prod) →
      (∏ i ∈ Finset.range k, if hi : i < ss.length then u ⟨i, hi⟩ else 1) ≤ g ss := by
    intro ss; induction ss with
    | nil =>
      intro k _ _; simp only [List.length_nil, not_lt_zero, ↓reduceDIte, Finset.prod_const_one, g]
      exact list_prod_add_one_pos _
    | cons s ss ih =>
      intro k u hu; cases k with
      | zero => simpa only [Finset.range_zero, Finset.prod_empty] using list_prod_add_one_pos _
      | succ k' =>
        rw [Finset.prod_range_succ']
        have hhead : (if hi : 0 < (s :: ss).length then u ⟨0, hi⟩ else 1) ≤
            ((schoolTripleFlat s).map (· + 1)).prod := by simpa using hu ⟨0, by simp⟩
        have htail : (∏ i ∈ Finset.range k',
            if hi : i + 1 < (s :: ss).length then u ⟨i + 1, hi⟩ else 1) ≤ g ss := by
          have ihk := ih k' (fun j ↦ u ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩)
            (fun j ↦ hu ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩)
          refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans_le ihk
          by_cases hi : i < ss.length <;> simp [hi]
        dsimp only [g] at htail ⊢
        rw [List.flatMap_cons, List.map_append, List.prod_append]
        exact (Nat.mul_le_mul htail hhead).trans_eq (mul_comm _ _)
  exact hsub E.schools k w hw

/-- Binary length bound for a range product bounded termwise by school triple weights. -/
theorem ellis_range_prod_bin_len_le (E : EllisDecisionInstance) (f : ℕ → ℕ)
    (w : Fin E.schools.length → ℕ)
    (hw : ∀ j, w j ≤ ((schoolTripleFlat (E.schools[j])).map (· + 1)).prod)
    (hf : ∀ (i : ℕ) (hi : i < E.schools.length), f i ≤ w ⟨i, hi⟩)
    (k : ℕ) (hk : k ≤ E.schools.length) :
    (encodeBinaryNat (∏ i ∈ Finset.range k, f i)).length ≤ (encodeEllis E).length := by
  have hle : (∏ i ∈ Finset.range k, f i) ≤
      ∏ i ∈ Finset.range k, if hi : i < E.schools.length then w ⟨i, hi⟩ else 1 :=
    Finset.prod_le_prod fun i hi ↦ by
      have him := (Finset.mem_range.mp hi).trans_le hk
      simp only [him, ↓reduceDIte]; exact hf i him
  exact encodeBinaryNat_len_le_of_lt
    (((hle.trans (prod_finRange_school_le_ellisProd E w hw k)).trans
      (ellis_flatMap_prod_le E)).trans_lt (ellisFlatProd_lt_two_pow E))

/-- Reinterpreting an encoded `EllisDecisionInstance` as `ellisFlatList E` is computable in
polynomial time. -/
theorem computableInPolyTime_ellisFlatList :
    ComputableInPolyTime encodeEllis encodeBinaryNatList ellisFlatList := by
  rcases computableInPolyTime_iff.mp (computableInPolyTime_id encodeBinaryNatList) with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun E ↦ M.outputsFun (ellisFlatList E) }⟩

/-- Computing the number of schools `E.schools.length` in unary from `encodeEllis E` is computable
in polynomial time. -/
theorem computableInPolyTime_numSchools_ellis :
    ComputableInPolyTime encodeEllis unaryUnit (fun E ↦ E.schools.length) :=
  (pdiv (psub (computableInPolyTime_ellisFlatList.comp computableInPolyTime_length_binaryNatList)
    (pconst 6)) (pconst 9)).of_eq fun E ↦ by
      dsimp only [Function.comp_apply]; rw [length_ellisFlatList]; omega

/-- Reading entry `idx` of `ellisFlatList E` in binary is computable in polynomial time. -/
theorem computableInPolyTime_ellisField (idx : ℕ) :
    ComputableInPolyTime encodeEllis encodeBinaryNat (fun E ↦ (ellisFlatList E).getD idx 0) :=
  (computableInPolyTime_ellisFlatList.prodMk (pconst idx)).comp
    computableInPolyTime_getD_binaryNatList

/-- Reading field `6 + 9 * q.2 + offset` of `ellisFlatList q.1` in binary is computable in
polynomial time. -/
theorem computableInPolyTime_ellisSchoolField (offset : ℕ) :
    ComputableInPolyTime (encodeProdList encodeEllis unaryUnit) encodeBinaryNat
      (fun q : EllisDecisionInstance × ℕ ↦ (ellisFlatList q.1).getD (6 + 9 * q.2 + offset) 0) :=
  ((pfst.comp computableInPolyTime_ellisFlatList).prodMk
    (padd (padd (pconst 6) (pmul (pconst 9) psnd)) (pconst offset))).comp
    computableInPolyTime_getD_binaryNatList

/-- Nonnegativity of `q : ℚ` holds iff the sign entry of `ratFlat q` is `0`. -/
theorem rat_nonneg_iff_sign_zero (q : ℚ) : 0 ≤ q ↔ (ratFlat q).getD 0 0 = 0 := by
  rw [ratFlat_def]; simp only [List.getD_cons_zero]
  split_ifs with h
  · exact iff_of_false (not_le_of_gt (Rat.num_neg.mp h)) (by decide)
  · exact iff_of_true (Rat.num_nonneg.mp (not_lt.mp h)) rfl

/-- Positivity of `q : ℚ` holds iff the sign entry of `ratFlat q` is `0` and its numerator
magnitude entry is positive. -/
theorem rat_pos_iff_sign_zero_num_pos (q : ℚ) :
    0 < q ↔ (ratFlat q).getD 0 0 = 0 ∧ 0 < (ratFlat q).getD 1 0 := by
  rw [ratFlat_def]; simp only [List.getD_cons_zero, List.getD_cons_succ]
  split_ifs with h
  · exact iff_of_false (not_lt_of_gt (Rat.num_neg.mp h)) (by simp)
  · have hnn : 0 ≤ q.num := not_lt.mp h
    rw [← Rat.num_pos]; omega

/-- Elementary magnitude bounds relating the components of a rational school triple `s` to the
product of `(+ 1)` over `schoolTripleFlat s`. -/
theorem school_triple_bounds (s : ℚ × ℚ × ℚ) :
    s.1.den ≤ ((schoolTripleFlat s).map (· + 1)).prod ∧
    s.2.1.den ≤ ((schoolTripleFlat s).map (· + 1)).prod ∧
    s.2.2.den ≤ ((schoolTripleFlat s).map (· + 1)).prod ∧
    (s.1.num.natAbs + s.1.den) * s.2.1.den ≤ ((schoolTripleFlat s).map (· + 1)).prod ∧
    s.2.2.num.natAbs + s.2.2.den ≤ ((schoolTripleFlat s).map (· + 1)).prod := by
  have hle3 (q : ℚ) : q.num.natAbs + q.den ≤ ((ratFlat q).map (· + 1)).prod ∧
      q.den ≤ ((ratFlat q).map (· + 1)).prod := by
    rw [ratFlat_def]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have h1 : 1 ≤ (if q.num < 0 then 1 else 0) + 1 := by split_ifs <;> omega
    have ha : q.num.natAbs + q.den ≤ (q.num.natAbs + 1) * (q.den + 1) := by
      calc q.num.natAbs + q.den
          ≤ q.num.natAbs * q.den + q.num.natAbs + q.den + 1 := by omega
        _ = (q.num.natAbs + 1) * (q.den + 1) := by ring
    have hd : q.den ≤ (q.num.natAbs + 1) * (q.den + 1) :=
      (Nat.le_add_left q.den q.num.natAbs).trans ha
    exact ⟨ha.trans (Nat.le_mul_of_pos_left _ h1), hd.trans (Nat.le_mul_of_pos_left _ h1)⟩
  obtain ⟨ha1, hd1⟩ := hle3 s.1; obtain ⟨_, hd2⟩ := hle3 s.2.1; obtain ⟨ha3, hd3⟩ := hle3 s.2.2
  have hp1 := list_prod_add_one_pos (ratFlat s.1)
  have hp2 := list_prod_add_one_pos (ratFlat s.2.1)
  have hp3 := list_prod_add_one_pos (ratFlat s.2.2)
  rw [schoolTripleFlat_def, List.map_append, List.map_append, List.prod_append, List.prod_append]
  refine ⟨(hd1.trans (Nat.le_mul_of_pos_right _ hp2)).trans (Nat.le_mul_of_pos_right _ hp3), ?_,
    hd3.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hp1 hp2)),
    (Nat.mul_le_mul ha1 hd2).trans (Nat.le_mul_of_pos_right _ hp3),
    ha3.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hp1 hp2))⟩
  rw [mul_assoc]
  exact (hd2.trans (Nat.le_mul_of_pos_right _ hp3)).trans (Nat.le_mul_of_pos_left _ hp1)

end EncodingPolyUtils

end Papers.arxiv_2205_01869
