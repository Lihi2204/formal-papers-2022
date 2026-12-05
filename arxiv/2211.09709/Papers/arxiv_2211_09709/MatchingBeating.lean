module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Toy model of particle
   scattering theory", arXiv:2211.09709 (v1), https://arxiv.org/abs/2211.09709. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09709.Model

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching and Beating Relations for Particle Groups (Section 5.3 and Figure 1)

This module formalizes Section 5.3 (*"Matching and beating of the groups of the particles"*) and
Figure 1 (`beating.pdf`: `1 / ((1 + x) * (1 + y)) = 1 / 2`) of Kyeong Min Kim, *"Toy model of
particle scattering theory"*, `arXiv:2211.09709v1` (2022).

All results are proved under standard Lean axioms.

## Main declarations

- **Matching and beating relations**: `ParticlesMatched`, `particlesMatched_def`,
  `particlesMatched_iff`, `particlesMatched_comm`, `particlesMatched_self`,
  `particlesMatched_perm`, `ParticlesBeat`, `particlesBeat_def`, `particlesBeat_iff`,
  `particlesBeat_irrefl`, `particlesBeat_asymm`, `not_particlesBeat_of_particlesMatched`,
  `particlesBeat_swap_iff`, `particlesBeat_perm`, `particlesBeat_or_matched_trichotomy`.
- **Benchmark examples and non-transitivity of matching**: `matching_example_60`,
  `beating_example_two_particle`, `not_transitive_particlesMatched`.
- **Figure 1 matching curve (`1`-vs-`2` collision)**: `scatteringWinProb_one_vs_two`,
  `particlesMatched_one_vs_two_iff`, `particlesMatched_one_vs_two_prod_iff`,
  `particlesBeat_two_vs_one_iff`, `particlesBeat_one_vs_two_iff`, `matchingCurveY`,
  `particlesMatched_one_vs_two_curve_iff`, `particlesBeat_two_vs_one_curve_iff`,
  `particlesBeat_one_vs_two_curve_iff`.
- **Non-transitivity of beating**: `beating_cycle_paper_triple`, `not_transitive_particlesBeat`,
  `erratum_beating_prose_not_R_beats_Q`.

## Source correspondence

- Section 5.3 matching and beating definitions: `ParticlesMatched`, `ParticlesBeat`.
- Section 5.3 speed-`60` vs two-particle benchmarks and non-transitivity of matching:
  `matching_example_60`, `beating_example_two_particle`, `not_transitive_particlesMatched`.
- Section 5.3 & Figure 1 (`beating.pdf`: `1 / ((1 + x) * (1 + y)) = 1 / 2`):
  `scatteringWinProb_one_vs_two`, `particlesMatched_one_vs_two_prod_iff`, `matchingCurveY`,
  `particlesMatched_one_vs_two_curve_iff`, `particlesBeat_two_vs_one_curve_iff`,
  `particlesBeat_one_vs_two_curve_iff`.
- Section 5.3 non-transitivity of beating: `beating_cycle_paper_triple`,
  `not_transitive_particlesBeat`, `erratum_beating_prose_not_R_beats_Q`.

## Formalization Notes

1. Section 5.3 prose states `"P beats Q, Q beats R, but R beats Q"` when introducing a
   non-transitive beating triple; since `ParticlesBeat Q R` implies `¬ ParticlesBeat R Q`, the
   intended third clause is `ParticlesBeat R P`, verified on the paper's explicit triple in
   `beating_cycle_paper_triple` and `erratum_beating_prose_not_R_beats_Q`.
-/

public section

namespace Papers.arxiv_2211_09709

noncomputable section

/-! ### Matching and Beating Relations -/

/-- Two particle speed lists `a` and `b` are *matched* when `A` (with speeds `a`) wins against `B`
(with speeds `b`) with probability `1 / 2`. -/
def ParticlesMatched (a b : List ℝ) : Prop :=
  scatteringWinProb a b = 1 / 2

theorem particlesMatched_def :
    ParticlesMatched = fun a b => scatteringWinProb a b = 1 / 2 := by
  ext a b
  exact Iff.rfl

@[simp]
theorem particlesMatched_iff (a b : List ℝ) :
    ParticlesMatched a b ↔ scatteringWinProb a b = 1 / 2 := Iff.rfl

/-- Symmetry of matching for positive-speed particle lists. -/
theorem particlesMatched_comm {a b : List ℝ}
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ y ∈ b, 0 < y) :
    ParticlesMatched a b ↔ ParticlesMatched b a := by
  rw [particlesMatched_iff, particlesMatched_iff]
  by_cases hne : a ≠ [] ∨ b ≠ []
  · have hsum := scatteringWinProb_add_swap a b ha hb hne
    constructor <;> intro h <;> linarith
  · push Not at hne
    rcases hne with ⟨rfl, rfl⟩
    rfl

/-- Every nonempty positive-speed particle list is matched with itself. -/
theorem particlesMatched_self {a : List ℝ}
    (ha : ∀ x ∈ a, 0 < x) (hne : a ≠ []) :
    ParticlesMatched a a := by
  rw [particlesMatched_iff]
  have hsum := scatteringWinProb_add_swap a a ha ha (Or.inl hne)
  linarith

/-- Matching is invariant under arbitrary permutations of both particle lists. -/
theorem particlesMatched_perm {a₁ a₂ b₁ b₂ : List ℝ}
    (ha_perm : a₁.Perm a₂) (hb_perm : b₁.Perm b₂)
    (ha : ∀ x ∈ a₁, 0 < x) (hb : ∀ y ∈ b₁, 0 < y) :
    ParticlesMatched a₁ b₁ ↔ ParticlesMatched a₂ b₂ := by
  rw [particlesMatched_iff, particlesMatched_iff, scatteringWinProb_perm ha_perm hb_perm ha hb]

/-- Particle speed list `a` *beats* particle speed list `b` on average when `A` (with speeds `a`)
wins against `B` (with speeds `b`) with probability strictly greater than `1 / 2`. -/
def ParticlesBeat (a b : List ℝ) : Prop :=
  1 / 2 < scatteringWinProb a b

theorem particlesBeat_def :
    ParticlesBeat = fun a b => 1 / 2 < scatteringWinProb a b := by
  ext a b
  exact Iff.rfl

@[simp]
theorem particlesBeat_iff (a b : List ℝ) :
    ParticlesBeat a b ↔ 1 / 2 < scatteringWinProb a b := Iff.rfl

/-- Irreflexivity of `ParticlesBeat` for positive-speed particle lists. -/
theorem particlesBeat_irrefl (a : List ℝ) (ha : ∀ x ∈ a, 0 < x) :
    ¬ ParticlesBeat a a := by
  rw [particlesBeat_iff]
  by_cases hne : a = []
  · subst hne
    rw [scatteringWinProb_nil_left]
    norm_num
  · have hm := particlesMatched_self ha hne
    rw [particlesMatched_iff] at hm
    linarith

/-- Asymmetry of `ParticlesBeat` for positive-speed particle lists. -/
theorem particlesBeat_asymm {a b : List ℝ}
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ y ∈ b, 0 < y)
    (hab : ParticlesBeat a b) : ¬ ParticlesBeat b a := by
  rw [particlesBeat_iff] at hab ⊢
  by_cases hne : a ≠ [] ∨ b ≠ []
  · have hsum := scatteringWinProb_add_swap a b ha hb hne
    linarith
  · push Not at hne
    rcases hne with ⟨rfl, rfl⟩
    rw [scatteringWinProb_nil_left] at hab
    norm_num at hab

/-- Matched particle lists cannot beat one another. -/
theorem not_particlesBeat_of_particlesMatched {a b : List ℝ}
    (h : ParticlesMatched a b) : ¬ ParticlesBeat a b := by
  rw [particlesMatched_iff] at h
  rw [particlesBeat_iff]
  linarith

/-- Equivalence between `b` beating `a` and `scatteringWinProb a b < 1 / 2` when at least one
positive-speed list is nonempty. -/
theorem particlesBeat_swap_iff {a b : List ℝ}
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ y ∈ b, 0 < y) (hne : a ≠ [] ∨ b ≠ []) :
    ParticlesBeat b a ↔ scatteringWinProb a b < 1 / 2 := by
  rw [particlesBeat_iff]
  have hsum := scatteringWinProb_add_swap a b ha hb hne
  constructor <;> intro h <;> linarith

/-- Beating is invariant under arbitrary permutations of both particle lists. -/
theorem particlesBeat_perm {a₁ a₂ b₁ b₂ : List ℝ}
    (ha_perm : a₁.Perm a₂) (hb_perm : b₁.Perm b₂)
    (ha : ∀ x ∈ a₁, 0 < x) (hb : ∀ y ∈ b₁, 0 < y) :
    ParticlesBeat a₁ b₁ ↔ ParticlesBeat a₂ b₂ := by
  rw [particlesBeat_iff, particlesBeat_iff, scatteringWinProb_perm ha_perm hb_perm ha hb]

/-- Trichotomy for positive-speed lists with at least one nonempty list: either `a` beats `b`,
`a` and `b` are matched, or `b` beats `a`. -/
theorem particlesBeat_or_matched_trichotomy {a b : List ℝ}
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ y ∈ b, 0 < y) (hne : a ≠ [] ∨ b ≠ []) :
    ParticlesBeat a b ∨ ParticlesMatched a b ∨ ParticlesBeat b a := by
  rw [particlesBeat_iff, particlesMatched_iff, particlesBeat_swap_iff ha hb hne]
  rcases lt_trichotomy (scatteringWinProb a b) (1 / 2) with hlt | heq | hgt
  · exact Or.inr (Or.inr hlt)
  · exact Or.inr (Or.inl heq)
  · exact Or.inl hgt

/-! ### Benchmark Matching and Non-Transitivity of Matching -/

private lemma pos_list_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∀ z ∈ ([x, y] : List ℝ), 0 < z := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl <;> assumption

private lemma pos_list_one {x : ℝ} (hx : 0 < x) :
    ∀ z ∈ ([x] : List ℝ), 0 < z := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  subst hz
  exact hx

/-- Single particle of speed `60` is matched with each of `[20, 30]`, `[15, 36]`, and `[12, 40]`. -/
theorem matching_example_60 :
    ParticlesMatched [60] [20, 30] ∧
      ParticlesMatched [60] [15, 36] ∧
      ParticlesMatched [60] [12, 40] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [particlesMatched_iff, scatteringWinProb_one_left 60 [20, 30] (by norm_num)
      (pos_list_two (by norm_num) (by norm_num))]
    norm_num
  · rw [particlesMatched_iff, scatteringWinProb_one_left 60 [15, 36] (by norm_num)
      (pos_list_two (by norm_num) (by norm_num))]
    norm_num
  · rw [particlesMatched_iff, scatteringWinProb_one_left 60 [12, 40] (by norm_num)
      (pos_list_two (by norm_num) (by norm_num))]
    norm_num

/-- Pairwise win probabilities and beating order among `[20, 30]`, `[15, 36]`, and `[12, 40]`. -/
theorem beating_example_two_particle :
    (scatteringWinProb [20, 30] [15, 36] = 270 / 539 ∧
      ParticlesBeat [20, 30] [15, 36]) ∧
      (scatteringWinProb [15, 36] [12, 40] = 314 / 627 ∧
        ParticlesBeat [15, 36] [12, 40]) ∧
      (scatteringWinProb [12, 40] [20, 30] = 293 / 588 ∧
        ¬ ParticlesBeat [12, 40] [20, 30] ∧
        ParticlesBeat [20, 30] [12, 40]) := by
  have h1 : scatteringWinProb [20, 30] [15, 36] = 270 / 539 := by
    rw [scatteringWinProb_two_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hb1 : ParticlesBeat [20, 30] [15, 36] := by
    rw [particlesBeat_iff, h1]
    norm_num
  have h2 : scatteringWinProb [15, 36] [12, 40] = 314 / 627 := by
    rw [scatteringWinProb_two_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hb2 : ParticlesBeat [15, 36] [12, 40] := by
    rw [particlesBeat_iff, h2]
    norm_num
  have h3 : scatteringWinProb [12, 40] [20, 30] = 293 / 588 := by
    rw [scatteringWinProb_two_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hnb3 : ¬ ParticlesBeat [12, 40] [20, 30] := by
    rw [particlesBeat_iff, h3]
    norm_num
  have hb3 : ParticlesBeat [20, 30] [12, 40] := by
    rw [particlesBeat_swap_iff (pos_list_two (by norm_num) (by norm_num))
      (pos_list_two (by norm_num) (by norm_num)) (Or.inl (by simp)), h3]
    norm_num
  exact ⟨⟨h1, hb1⟩, ⟨h2, hb2⟩, ⟨h3, hnb3, hb3⟩⟩

/-- Matching is not a transitive relation on particle speed lists, witnessed by `[20, 30]`,
`[60]`, and `[15, 36]`. -/
theorem not_transitive_particlesMatched :
    ¬ IsTrans (List ℝ) ParticlesMatched := by
  intro htrans
  have h20_60 : ParticlesMatched [20, 30] [60] :=
    (particlesMatched_comm (pos_list_one (by norm_num))
      (pos_list_two (by norm_num) (by norm_num))).mp matching_example_60.1
  have h60_15 : ParticlesMatched [60] [15, 36] := matching_example_60.2.1
  have h20_15 : ParticlesMatched [20, 30] [15, 36] := htrans.trans _ _ _ h20_60 h60_15
  exact not_particlesBeat_of_particlesMatched h20_15 beating_example_two_particle.1.2

/-! ### Graphical Criterion for `1` vs `(x, y)` -/

/-- Exact win probability of `[1]` against `[x, y]` for positive speeds `x, y > 0`. -/
theorem scatteringWinProb_one_vs_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    scatteringWinProb [1] [x, y] = 1 / ((1 + x) * (1 + y)) := by
  rw [scatteringWinProb_one_left 1 [x, y] one_pos (pos_list_two hx hy)]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, one_pow,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- Matching characterization between `[1]` and `[x, y]` for `x, y > 0`:
`(1 + x) * (1 + y) = 2`. -/
theorem particlesMatched_one_vs_two_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ParticlesMatched [1] [x, y] ↔ (1 + x) * (1 + y) = 2 := by
  rw [particlesMatched_iff, scatteringWinProb_one_vs_two hx hy]
  have hd : 0 < (1 + x) * (1 + y) := by positivity
  constructor
  · intro h
    have hmul := congrArg (· * (2 * ((1 + x) * (1 + y)))) h
    field_simp at hmul
    linarith
  · intro h
    rw [h]

/-- Factored matching condition `(1 / (1 + x)) * (1 / (1 + y)) = 1 / 2` for `[1]` vs `[x, y]`. -/
theorem particlesMatched_one_vs_two_prod_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ParticlesMatched [1] [x, y] ↔ (1 / (1 + x)) * (1 / (1 + y)) = 1 / 2 := by
  rw [particlesMatched_iff, scatteringWinProb_one_vs_two hx hy, one_div_mul_one_div]

/-- `[x, y]` beats `[1]` for `x, y > 0` iff `(x, y)` lies strictly above the matching curve,
i.e., `2 < (1 + x) * (1 + y)`. -/
theorem particlesBeat_two_vs_one_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ParticlesBeat [x, y] [1] ↔ 2 < (1 + x) * (1 + y) := by
  rw [particlesBeat_swap_iff (pos_list_one one_pos) (pos_list_two hx hy) (Or.inl (by simp)),
    scatteringWinProb_one_vs_two hx hy]
  have hd : 0 < (1 + x) * (1 + y) := by positivity
  rw [div_lt_div_iff₀ hd (by norm_num)]
  constructor <;> intro h <;> linarith

/-- `[1]` beats `[x, y]` for `x, y > 0` iff `(x, y)` lies strictly below the matching curve,
i.e., `(1 + x) * (1 + y) < 2`. -/
theorem particlesBeat_one_vs_two_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ParticlesBeat [1] [x, y] ↔ (1 + x) * (1 + y) < 2 := by
  rw [particlesBeat_iff, scatteringWinProb_one_vs_two hx hy]
  have hd : 0 < (1 + x) * (1 + y) := by positivity
  rw [div_lt_div_iff₀ (by norm_num) hd]
  constructor <;> intro h <;> linarith

/-- Explicit height `(1 - x) / (1 + x)` of the matching curve `(1 + x) * (1 + y) = 2`. -/
@[expose] def matchingCurveY (x : ℝ) : ℝ :=
  (1 - x) / (1 + x)

theorem matchingCurveY_def : matchingCurveY = fun x => (1 - x) / (1 + x) := rfl

@[simp]
theorem matchingCurveY_apply (x : ℝ) : matchingCurveY x = (1 - x) / (1 + x) := rfl

/-- On `0 < x < 1`, `matchingCurveY x` is positive and strictly less than `1`. -/
theorem matchingCurveY_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < matchingCurveY x ∧ matchingCurveY x < 1 := by
  rw [matchingCurveY_apply]
  have h1x : 0 < 1 + x := by linarith
  refine ⟨div_pos (by linarith) h1x, (div_lt_one h1x).mpr (by linarith)⟩

/-- For `0 < x` and `0 < y`, `[1]` matches `[x, y]` iff `y = matchingCurveY x`. -/
theorem particlesMatched_one_vs_two_curve_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ParticlesMatched [1] [x, y] ↔ y = matchingCurveY x := by
  rw [particlesMatched_one_vs_two_iff hx hy, matchingCurveY_apply]
  have h1x : 1 + x ≠ 0 := by linarith
  rw [eq_div_iff h1x]
  constructor <;> intro h <;> linarith

/-- For `0 < x` and `0 < y`, `[x, y]` beats `[1]` iff `matchingCurveY x < y`. -/
theorem particlesBeat_two_vs_one_curve_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ParticlesBeat [x, y] [1] ↔ matchingCurveY x < y := by
  rw [particlesBeat_two_vs_one_iff hx hy, matchingCurveY_apply, div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- For `0 < x` and `0 < y`, `[1]` beats `[x, y]` iff `y < matchingCurveY x`. -/
theorem particlesBeat_one_vs_two_curve_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ParticlesBeat [1] [x, y] ↔ y < matchingCurveY x := by
  rw [particlesBeat_one_vs_two_iff hx hy, matchingCurveY_apply, lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-! ### Non-Transitivity of Beating -/

/-- Exact non-transitive 3-cycle on the paper's triple `P := [9 / 10, 526317 / 10000000]` (near
the end of the curve, slightly above), `Q := [1]`, and
`R := [414213 / 1000000, 414212 / 1000000]` (near the middle of the curve, slightly below):
`ParticlesBeat P Q ∧ ParticlesBeat Q R ∧ ParticlesBeat R P`. The informal narrative phrase
`"but R beats Q"` in the source corresponds to `ParticlesBeat R P`. -/
theorem beating_cycle_paper_triple :
    let P : List ℝ := [9 / 10, 526317 / 10000000]
    let Q : List ℝ := [1]
    let R : List ℝ := [414213 / 1000000, 414212 / 1000000]
    ParticlesBeat P Q ∧ ParticlesBeat Q R ∧ ParticlesBeat R P := by
  intro P Q R
  have hPQ : ParticlesBeat P Q := by
    dsimp only [P, Q]
    rw [particlesBeat_two_vs_one_iff (by norm_num) (by norm_num)]
    norm_num
  have hQR : ParticlesBeat Q R := by
    dsimp only [Q, R]
    rw [particlesBeat_one_vs_two_iff (by norm_num) (by norm_num)]
    norm_num
  have hRP : ParticlesBeat R P := by
    dsimp only [P, R]
    rw [particlesBeat_iff,
      scatteringWinProb_two_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hPQ, hQR, hRP⟩

/-- Beating on average is not a transitive relation on particle speed lists. -/
theorem not_transitive_particlesBeat :
    ¬ IsTrans (List ℝ) ParticlesBeat := by
  intro htrans
  let P : List ℝ := [9 / 10, 526317 / 10000000]
  let Q : List ℝ := [1]
  let R : List ℝ := [414213 / 1000000, 414212 / 1000000]
  have htriple := beating_cycle_paper_triple
  have hPR : ParticlesBeat P R := htrans.trans P Q R htriple.1 htriple.2.1
  exact particlesBeat_asymm (pos_list_two (by norm_num) (by norm_num))
    (pos_list_two (by norm_num) (by norm_num)) htriple.2.2 hPR

/-- On the paper's explicit triple `(P, Q, R)`, `Q` beats `R` so `R` does not beat `Q`
(disproving the literal prose slip `"but R beats Q"`), while `R` beats `P`. -/
theorem erratum_beating_prose_not_R_beats_Q :
    let P : List ℝ := [9 / 10, 526317 / 10000000]
    let Q : List ℝ := [1]
    let R : List ℝ := [414213 / 1000000, 414212 / 1000000]
    ParticlesBeat P Q ∧ ParticlesBeat Q R ∧ ¬ ParticlesBeat R Q ∧ ParticlesBeat R P := by
  intro P Q R
  have h := beating_cycle_paper_triple
  refine ⟨h.1, h.2.1, ?_, h.2.2⟩
  exact particlesBeat_asymm (pos_list_one (by norm_num))
    (pos_list_two (by norm_num) (by norm_num)) h.2.1

end

end Papers.arxiv_2211_09709
