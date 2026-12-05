module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tiskin, "The Chv\'atal-Sankoff
   problem: Understanding random string comparison through stochastic processes",
   arXiv:2212.01582, https://arxiv.org/abs/2212.01582. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01582.LocalFitAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 8 Boundary Counterexamples and Interior Redundancy of Total Probability

Formalizes the boundary disproofs and sharp interior repair for the redundancy remark in
Section 8 of Alexander Tiskin's *The Chvátal–Sankoff problem: Understanding random string
comparison through stochastic processes* (`arXiv:2212.01582`) under standard Lean axioms:

- **Boundary counterexamples on $[0, 1]^4$**: `erratum_boundary_half_zero_counterexample` exhibits
  the point $(1 / 2, 0, 0, 0)$ (with $0 < u < 1$) and
  `erratum_boundary_zero_family_counterexample` exhibits the entire two-parameter boundary family
  $(0, p_0, p_1, 1)$ for $p_0, p_1 \in [0, 1]$ satisfying time-invariance and the linking
  equations while violating the total-probability equation.
- **Sharp repair on $(0, 1)^4$**: `satisfiesTotalProb_of_interior` proves that on the open unit
  hypercube $(0, 1)^4$, time-invariance and the three linking equations imply the total-probability
  equation, and `unique_interior_solution_without_totalProb` deduces uniqueness of $B(\mathit{opt})$
  on $(0, 1)^4$ without assuming total probability.

## Main declarations

- `Papers.arxiv_2212_01582.erratum_boundary_half_zero_counterexample`
- `Papers.arxiv_2212_01582.erratum_boundary_zero_family_counterexample`
- `Papers.arxiv_2212_01582.satisfiesTotalProb_of_interior`
- `Papers.arxiv_2212_01582.unique_interior_solution_without_totalProb`

## Source correspondence

- `arXiv:2212.01582` (`cs-problem_jms.tex`, Section 8, lines
  1363–1365).

## Formalization Notes

- On the closed parameter domain $[0, 1]^4$, time-invariance and the linking equations do not
  imply the total-probability equation: $(1 / 2, 0, 0, 0)$ and $(0, p_0, p_1, 1)$ are genuine
  counterexamples. Restricting to the strict interior $(0, 1)^4$ restores the implication and
  uniqueness of $B(\mathit{opt})$.
-/

public section

namespace Papers.arxiv_2212_01582

/-! ### Boundary counterexamples on `[0, 1]^4` -/

/-- Boundary counterexample $(1 / 2, 0, 0, 0) \in [0, 1]^4$ (with $u = 1 / 2 \in (0, 1)$): it
satisfies time-invariance and the linking equations (with $q_0 = q_1 = r_1 = 0$), yet fails the
total-probability equation. -/
theorem erratum_boundary_half_zero_counterexample :
    IsAdmissibleParams (1 / 2) 0 0 0 ∧
      ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) ∧
      SatisfiesTimeInv (1 / 2) 0 ∧
      SatisfiesLinkingEqs (1 / 2) 0 0 0 ∧
      auxQ0 (1 / 2) 0 0 = 0 ∧ auxQ1 (1 / 2) 0 0 = 0 ∧ auxR1 (1 / 2) 0 = 0 ∧
      ¬ SatisfiesTotalProb (1 / 2) 0 0 0 := by
  refine ⟨?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isAdmissibleParams_def]; norm_num
  · rw [satisfiesTimeInv_def]; simp only [probCompl_def]; norm_num
  · rw [satisfiesLinkingEqs_def]; simp only [auxQ0_def, auxQ1_def, probCompl_def]; norm_num
  · rw [auxQ0_def]; simp only [probCompl_def]; norm_num
  · rw [auxQ1_def]; simp only [probCompl_def]; norm_num
  · rw [auxR1_def]; simp only [probCompl_def]; norm_num
  · rw [satisfiesTotalProb_def]; simp only [probCompl_def]; norm_num

/-- Two-parameter boundary counterexample family $(0, p_0, p_1, 1) \in [0, 1]^4$: for all
$p_0, p_1 \in [0, 1]$, this tuple satisfies time-invariance and the linking equations, yet fails
the total-probability equation. -/
theorem erratum_boundary_zero_family_counterexample {p₀ p₁ : ℝ}
    (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) :
    IsAdmissibleParams 0 p₀ p₁ 1 ∧
      SatisfiesTimeInv 0 1 ∧
      SatisfiesLinkingEqs 0 p₀ p₁ 1 ∧
      ¬ SatisfiesTotalProb 0 p₀ p₁ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isAdmissibleParams_def]
    exact ⟨⟨by norm_num, by norm_num⟩, hp₀, hp₁, ⟨by norm_num, by norm_num⟩⟩
  · rw [satisfiesTimeInv_def]; simp only [probCompl_def]; norm_num
  · rw [satisfiesLinkingEqs_def]
    simp only [auxQ0_def, auxQ1_def, probCompl_def]
    refine ⟨by ring, by ring, by ring⟩
  · rw [satisfiesTotalProb_def]; simp only [probCompl_def]; norm_num

/-! ### Algebraic elimination for the strict interior `(0, 1)^4` -/

private def a2Q (u : ℝ) : ℝ := 2 * u ^ 3 - 4 * u ^ 2 + 2 * u
private def a1Q (u p₀ : ℝ) : ℝ :=
  8 * p₀ * u ^ 3 - 20 * p₀ * u ^ 2 + 16 * p₀ * u - 4 * p₀ - 6 * u ^ 3 + 10 * u ^ 2 - 6 * u + 1
private def a0Q (u p₀ : ℝ) : ℝ :=
  -(2 * u - 1) * (4 * p₀ * u ^ 2 - 7 * p₀ * u + 3 * p₀ - 2 * u ^ 2 + u)

private def c1bQ (u p₀ : ℝ) : ℝ :=
  (2 * p₀ * u - 2 * p₀ + 1) * (2 * p₀ * u ^ 2 - 4 * p₀ * u + 2 * p₀ - u ^ 2)
private def c0bQ (u p₀ : ℝ) : ℝ :=
  -6 * p₀ ^ 2 * u ^ 3 + 16 * p₀ ^ 2 * u ^ 2 - 14 * p₀ ^ 2 * u + 4 * p₀ ^ 2 +
    3 * p₀ * u ^ 3 - 6 * p₀ * u ^ 2 + 4 * p₀ * u - p₀ + 2 * u ^ 2 - u

private def c1cQ (u p₀ : ℝ) : ℝ :=
  (2 * p₀ * u ^ 2 - 2 * p₀ * u + 1) * (2 * p₀ * u ^ 2 - 2 * p₀ * u + 2 * u - 1)
private def c0cQ (u p₀ : ℝ) : ℝ :=
  4 * p₀ ^ 3 * u ^ 5 - 12 * p₀ ^ 3 * u ^ 4 + 12 * p₀ ^ 3 * u ^ 3 - 4 * p₀ ^ 3 * u ^ 2 -
    2 * p₀ ^ 2 * u ^ 5 + 4 * p₀ ^ 2 * u ^ 4 - 4 * p₀ ^ 2 * u ^ 2 + 2 * p₀ ^ 2 * u -
    2 * p₀ * u ^ 4 - 2 * p₀ * u ^ 3 + 8 * p₀ * u ^ 2 - 5 * p₀ * u + p₀ - 2 * u ^ 2 + u

private def n6aQ (u p₀ q₀ : ℝ) : ℝ := a2Q u * q₀ ^ 2 + a1Q u p₀ * q₀ + a0Q u p₀
private def n6bQ (u p₀ q₀ : ℝ) : ℝ := c1bQ u p₀ * q₀ + c0bQ u p₀
private def n6cQ (u p₀ q₀ : ℝ) : ℝ := c1cQ u p₀ * q₀ + c0cQ u p₀

private def e1_5 (u : ℝ) : ℝ := 16 * u ^ 2 * (u - 1) ^ 4
private def e1_4 (u : ℝ) : ℝ := -8 * u * (u - 1) ^ 3 * (2 * u ^ 2 - 3 * u - 1)
private def e1_3 (u : ℝ) : ℝ := 4 * (u - 1) ^ 3 * (u ^ 3 - 5 * u ^ 2 - 4 * u + 1)
private def e1_2 (u : ℝ) : ℝ := 2 * (u - 1) * (3 * u ^ 4 - 5 * u ^ 3 - 8 * u ^ 2 + 11 * u - 3)
private def e1_1 (u : ℝ) : ℝ := 2 * u ^ 4 + 2 * u ^ 3 - 10 * u ^ 2 + 6 * u - 1
private def e1_0 (u : ℝ) : ℝ := u * (2 * u - 1)

private def e2_5 (u : ℝ) : ℝ := 16 * (u - 1) ^ 5 * (2 * u - 1) ^ 2
private def e2_4 (u : ℝ) : ℝ :=
  -8 * (u - 1) ^ 3 * (9 * u ^ 4 - 25 * u ^ 3 + 28 * u ^ 2 - 13 * u + 2)
private def e2_3 (u : ℝ) : ℝ :=
  4 * (u - 1) ^ 2 * (6 * u ^ 5 - 34 * u ^ 4 + 63 * u ^ 3 - 53 * u ^ 2 + 19 * u - 2)
private def e2_2 (u : ℝ) : ℝ :=
  -2 * (u - 1) * (u ^ 6 - 19 * u ^ 5 + 51 * u ^ 4 - 64 * u ^ 3 + 41 * u ^ 2 - 12 * u + 1)
private def e2_1 (u : ℝ) : ℝ := -u * (2 * u ^ 5 - 14 * u ^ 4 + 30 * u ^ 3 - 30 * u ^ 2 + 13 * u - 2)
private def e2_0 (u : ℝ) : ℝ := -u ^ 3 * (2 * u - 1)

private def polyE1 (u p₀ : ℝ) : ℝ :=
  e1_5 u * p₀ ^ 5 + e1_4 u * p₀ ^ 4 + e1_3 u * p₀ ^ 3 +
    e1_2 u * p₀ ^ 2 + e1_1 u * p₀ + e1_0 u

private def polyE2 (u p₀ : ℝ) : ℝ :=
  e2_5 u * p₀ ^ 5 + e2_4 u * p₀ ^ 4 + e2_3 u * p₀ ^ 3 +
    e2_2 u * p₀ ^ 2 + e2_1 u * p₀ + e2_0 u

private def polyP10 (u : ℝ) : ℝ :=
  3 * u ^ 10 - 6 * u ^ 9 - 106 * u ^ 8 + 500 * u ^ 7 - 1042 * u ^ 6 + 1282 * u ^ 5 -
    1020 * u ^ 4 + 540 * u ^ 3 - 188 * u ^ 2 + 40 * u - 4

private def polyM18 (u : ℝ) : ℝ :=
  162 * u ^ 18 - 1134 * u ^ 17 + 846 * u ^ 16 + 8403 * u ^ 15 - 47553 * u ^ 14 +
    174937 * u ^ 13 - 465695 * u ^ 12 + 889963 * u ^ 11 - 1243145 * u ^ 10 + 1301740 * u ^ 9 -
    1043206 * u ^ 8 + 648072 * u ^ 7 - 313256 * u ^ 6 + 117058 * u ^ 5 - 33216 * u ^ 4 +
    6932 * u ^ 3 - 1008 * u ^ 2 + 92 * u - 4

private def polyN16 (u : ℝ) : ℝ :=
  36 * u ^ 16 - 366 * u ^ 15 + 1893 * u ^ 14 - 7105 * u ^ 13 + 20095 * u ^ 12 - 46262 * u ^ 11 +
    90840 * u ^ 10 - 148212 * u ^ 9 + 191400 * u ^ 8 - 189433 * u ^ 7 + 141254 * u ^ 6 -
    78295 * u ^ 5 + 31658 * u ^ 4 - 9044 * u ^ 3 + 1724 * u ^ 2 - 196 * u + 10

private def r4_0 (u : ℝ) : ℝ :=
  u * (162 * u ^ 17 - 1233 * u ^ 16 + 2034 * u ^ 15 + 4494 * u ^ 14 - 34866 * u ^ 13 +
    121726 * u ^ 12 - 296710 * u ^ 11 + 526991 * u ^ 10 - 690602 * u ^ 9 + 676058 * u ^ 8 -
    499060 * u ^ 7 + 278642 * u ^ 6 - 116990 * u ^ 5 + 36288 * u ^ 4 - 8028 * u ^ 3 +
    1188 * u ^ 2 - 104 * u + 4)

private def polyR4 (u p₀ : ℝ) : ℝ := p₀ * (u - 1) * polyM18 u + r4_0 u

private def ae4 (u : ℝ) : ℝ := -16 * polyM18 u * (u - 1) ^ 4 * (2 * u - 1) ^ 2
private def ae3 (u : ℝ) : ℝ :=
  8 * (u - 1) ^ 2 * (1458 * u ^ 22 - 12960 * u ^ 21 + 28044 * u ^ 20 + 58239 * u ^ 19 -
    608544 * u ^ 18 + 2657250 * u ^ 17 - 8431175 * u ^ 16 + 20506329 * u ^ 15 -
    38595847 * u ^ 14 + 56949934 * u ^ 13 - 66919897 * u ^ 12 + 63532919 * u ^ 11 -
    49283902 * u ^ 10 + 31459188 * u ^ 9 - 16561226 * u ^ 8 + 7166868 * u ^ 7 -
    2525874 * u ^ 6 + 713352 * u ^ 5 - 157476 * u ^ 4 + 26164 * u ^ 3 - 3076 * u ^ 2 +
    228 * u - 8)
private def ae2 (u : ℝ) : ℝ :=
  -4 * (u - 1) ^ 2 * (972 * u ^ 22 - 8424 * u ^ 21 + 17424 * u ^ 20 + 41472 * u ^ 19 -
    403554 * u ^ 18 + 1791357 * u ^ 17 - 5981019 * u ^ 16 + 15434914 * u ^ 15 -
    30662211 * u ^ 14 + 47354242 * u ^ 13 - 57803159 * u ^ 12 + 56689003 * u ^ 11 -
    45265604 * u ^ 10 + 29685636 * u ^ 9 - 16038750 * u ^ 8 + 7114912 * u ^ 7 -
    2564798 * u ^ 6 + 738116 * u ^ 5 - 165148 * u ^ 4 + 27612 * u ^ 3 - 3236 * u ^ 2 +
    236 * u - 8)
private def ae1 (u : ℝ) : ℝ :=
  2 * (162 * u ^ 24 - 2268 * u ^ 23 + 10314 * u ^ 22 - 4989 * u ^ 21 - 120228 * u ^ 20 +
    724009 * u ^ 19 - 2841427 * u ^ 18 + 8327332 * u ^ 17 - 18287726 * u ^ 16 +
    30384104 * u ^ 15 - 38978375 * u ^ 14 + 39698240 * u ^ 13 - 33355652 * u ^ 12 +
    24364813 * u ^ 11 - 16329969 * u ^ 10 + 10254198 * u ^ 9 - 5849226 * u ^ 8 +
    2864846 * u ^ 7 - 1145184 * u ^ 6 + 359366 * u ^ 5 - 85484 * u ^ 4 + 14776 * u ^ 3 -
    1740 * u ^ 2 + 124 * u - 4)
private def ae0 (u : ℝ) : ℝ :=
  u ^ 2 * (270 * u ^ 20 - 1980 * u ^ 19 + 2136 * u ^ 18 + 1218 * u ^ 17 - 62776 * u ^ 16 +
    572058 * u ^ 15 - 2482783 * u ^ 14 + 6708768 * u ^ 13 - 12787481 * u ^ 12 +
    18369774 * u ^ 11 - 20628269 * u ^ 10 + 18455632 * u ^ 9 - 13255752 * u ^ 8 +
    7639142 * u ^ 7 - 3506570 * u ^ 6 + 1263966 * u ^ 5 - 349532 * u ^ 4 + 71436 * u ^ 3 -
    10136 * u ^ 2 + 888 * u - 36)

private def be4 (u : ℝ) : ℝ := 16 * polyM18 u * u ^ 2 * (u - 1) ^ 3
private def be3 (u : ℝ) : ℝ :=
  -8 * u * (u - 1) ^ 2 * (324 * u ^ 20 - 2430 * u ^ 19 + 2466 * u ^ 18 + 19470 * u ^ 17 -
    112173 * u ^ 16 + 414398 * u ^ 15 - 1165196 * u ^ 14 + 2408654 * u ^ 13 -
    3636502 * u ^ 12 + 4061748 * u ^ 11 - 3396371 * u ^ 10 + 2125902 * u ^ 9 -
    970238 * u ^ 8 + 291832 * u ^ 7 - 31774 * u ^ 6 - 19602 * u ^ 5 + 12780 * u ^ 4 -
    3932 * u ^ 3 + 732 * u ^ 2 - 80 * u + 4)
private def be2 (u : ℝ) : ℝ :=
  4 * (u - 1) * (162 * u ^ 22 - 1458 * u ^ 21 + 2484 * u ^ 20 + 13137 * u ^ 19 -
    79695 * u ^ 18 + 282934 * u ^ 17 - 829749 * u ^ 16 + 1812490 * u ^ 15 - 2626512 * u ^ 14 +
    2086603 * u ^ 13 + 254537 * u ^ 12 - 3221800 * u ^ 11 + 5016819 * u ^ 10 -
    4884580 * u ^ 9 + 3474170 * u ^ 8 - 1892950 * u ^ 7 + 800434 * u ^ 6 - 261250 * u ^ 5 +
    64560 * u ^ 4 - 11672 * u ^ 3 + 1456 * u ^ 2 - 112 * u + 4)
private def be1 (u : ℝ) : ℝ :=
  2 * (162 * u ^ 22 - 1026 * u ^ 21 - 1116 * u ^ 20 + 16227 * u ^ 19 - 54684 * u ^ 18 +
    143934 * u ^ 17 - 212771 * u ^ 16 - 353526 * u ^ 15 + 2805560 * u ^ 14 -
    7788989 * u ^ 13 + 13817154 * u ^ 12 - 17831440 * u ^ 11 + 17726467 * u ^ 10 -
    13993272 * u ^ 9 + 8903768 * u ^ 8 - 4581636 * u ^ 7 + 1893950 * u ^ 6 - 619130 * u ^ 5 +
    156068 * u ^ 4 - 29208 * u ^ 3 + 3820 * u ^ 2 - 312 * u + 12)
private def be0 (u : ℝ) : ℝ :=
  270 * u ^ 20 - 2304 * u ^ 19 + 2730 * u ^ 18 + 17922 * u ^ 17 - 139996 * u ^ 16 +
    543678 * u ^ 15 - 1277179 * u ^ 14 + 1858004 * u ^ 13 - 1537887 * u ^ 12 +
    276690 * u ^ 11 + 1002991 * u ^ 10 - 1435368 * u ^ 9 + 1062548 * u ^ 8 - 489326 * u ^ 7 +
    130030 * u ^ 6 - 6778 * u ^ 5 - 9316 * u ^ 4 + 3996 * u ^ 3 - 816 * u ^ 2 + 88 * u - 4

private def ar3 (u : ℝ) : ℝ := 8 * polyN16 u * (u - 1) ^ 4 * (2 * u - 1) ^ 2
private def ar2 (u : ℝ) : ℝ :=
  -4 * (u - 1) ^ 2 * (180 * u ^ 20 - 2082 * u ^ 19 + 13551 * u ^ 18 - 62894 * u ^ 17 +
    220028 * u ^ 16 - 625350 * u ^ 15 + 1529537 * u ^ 14 - 3235656 * u ^ 13 +
    5755122 * u ^ 12 - 8372356 * u ^ 11 + 9808779 * u ^ 10 - 9189729 * u ^ 9 +
    6856231 * u ^ 8 - 4052306 * u ^ 7 + 1881003 * u ^ 6 - 676015 * u ^ 5 + 183886 * u ^ 4 -
    36512 * u ^ 3 + 4980 * u ^ 2 - 416 * u + 16)
private def ar1 (u : ℝ) : ℝ :=
  2 * (u - 1) ^ 2 * (36 * u ^ 20 - 348 * u ^ 19 + 3480 * u ^ 18 - 21910 * u ^ 17 +
    99021 * u ^ 16 - 352114 * u ^ 15 + 1027523 * u ^ 14 - 2469119 * u ^ 13 +
    4812111 * u ^ 12 - 7497657 * u ^ 11 + 9267473 * u ^ 10 - 9056725 * u ^ 9 +
    6978877 * u ^ 8 - 4220350 * u ^ 7 + 1985379 * u ^ 6 - 715862 * u ^ 5 + 193200 * u ^ 4 -
    37582 * u ^ 3 + 4948 * u ^ 2 - 392 * u + 14)
private def ar0 (u : ℝ) : ℝ :=
  -(54 * u ^ 21 - 699 * u ^ 20 + 4200 * u ^ 19 - 12187 * u ^ 18 + 13135 * u ^ 17 +
    41944 * u ^ 16 - 268754 * u ^ 15 + 846316 * u ^ 14 - 1906619 * u ^ 13 + 3317439 * u ^ 12 -
    4570401 * u ^ 11 + 5032458 * u ^ 10 - 4440710 * u ^ 9 + 3135007 * u ^ 8 -
    1760300 * u ^ 7 + 777690 * u ^ 6 - 265704 * u ^ 5 + 68366 * u ^ 4 - 12714 * u ^ 3 +
    1598 * u ^ 2 - 120 * u + 4)

private def br3 (u : ℝ) : ℝ := -8 * polyN16 u * u ^ 2 * (u - 1) ^ 3
private def br2 (u : ℝ) : ℝ :=
  4 * u * (u - 1) ^ 2 * (36 * u ^ 18 - 384 * u ^ 17 + 2394 * u ^ 16 - 10237 * u ^ 15 +
    32294 * u ^ 14 - 83145 * u ^ 13 + 186112 * u ^ 12 - 351220 * u ^ 11 + 523510 * u ^ 10 -
    588688 * u ^ 9 + 484470 * u ^ 8 - 280516 * u ^ 7 + 103814 * u ^ 6 - 15779 * u ^ 5 -
    5930 * u ^ 4 + 4314 * u ^ 3 - 1202 * u ^ 2 + 170 * u - 10)
private def br1 (u : ℝ) : ℝ :=
  -2 * (u - 1) * (18 * u ^ 19 + 63 * u ^ 18 - 1179 * u ^ 17 + 6912 * u ^ 16 - 25907 * u ^ 15 +
    77105 * u ^ 14 - 179842 * u ^ 13 + 291765 * u ^ 12 - 266653 * u ^ 11 - 13669 * u ^ 10 +
    436841 * u ^ 9 - 715570 * u ^ 8 + 686736 * u ^ 7 - 452050 * u ^ 6 + 212477 * u ^ 5 -
    71460 * u ^ 4 + 16802 * u ^ 3 - 2618 * u ^ 2 + 242 * u - 10)
private def br0 (u : ℝ) : ℝ :=
  -(54 * u ^ 19 - 375 * u ^ 18 + 924 * u ^ 17 - 1306 * u ^ 16 + 6859 * u ^ 15 -
    40889 * u ^ 14 + 164970 * u ^ 13 - 499692 * u ^ 12 + 1152683 * u ^ 11 -
    2007286 * u ^ 10 + 2639399 * u ^ 9 - 2635351 * u ^ 8 + 2006708 * u ^ 7 -
    1164481 * u ^ 6 + 510854 * u ^ 5 - 166408 * u ^ 4 + 38954 * u ^ 3 - 6182 * u ^ 2 +
    594 * u - 26)

private lemma poly5_4_combo_eq {p₀ r₁ r₀
    e₅ e₄ e₃ e₂ e₁ e₀ f₅ f₄ f₃ f₂ f₁ f₀
    α₄ α₃ α₂ α₁ α₀ β₄ β₃ β₂ β₁ β₀ : ℝ}
    (h9 : α₄ * e₅ + β₄ * f₅ = 0)
    (h8 : α₄ * e₄ + α₃ * e₅ + β₄ * f₄ + β₃ * f₅ = 0)
    (h7 : α₄ * e₃ + α₃ * e₄ + α₂ * e₅ + β₄ * f₃ + β₃ * f₄ + β₂ * f₅ = 0)
    (h6 : α₄ * e₂ + α₃ * e₃ + α₂ * e₄ + α₁ * e₅ +
      β₄ * f₂ + β₃ * f₃ + β₂ * f₄ + β₁ * f₅ = 0)
    (h5 : α₄ * e₁ + α₃ * e₂ + α₂ * e₃ + α₁ * e₄ + α₀ * e₅ +
      β₄ * f₁ + β₃ * f₂ + β₂ * f₃ + β₁ * f₄ + β₀ * f₅ = 0)
    (h4 : α₄ * e₀ + α₃ * e₁ + α₂ * e₂ + α₁ * e₃ + α₀ * e₄ +
      β₄ * f₀ + β₃ * f₁ + β₂ * f₂ + β₁ * f₃ + β₀ * f₄ = 0)
    (h3 : α₃ * e₀ + α₂ * e₁ + α₁ * e₂ + α₀ * e₃ +
      β₃ * f₀ + β₂ * f₁ + β₁ * f₂ + β₀ * f₃ = 0)
    (h2 : α₂ * e₀ + α₁ * e₁ + α₀ * e₂ + β₂ * f₀ + β₁ * f₁ + β₀ * f₂ = 0)
    (h1 : α₁ * e₀ + α₀ * e₁ + β₁ * f₀ + β₀ * f₁ = r₁)
    (h0 : α₀ * e₀ + β₀ * f₀ = r₀) :
    (α₄ * p₀ ^ 4 + α₃ * p₀ ^ 3 + α₂ * p₀ ^ 2 + α₁ * p₀ + α₀) *
        (e₅ * p₀ ^ 5 + e₄ * p₀ ^ 4 + e₃ * p₀ ^ 3 + e₂ * p₀ ^ 2 + e₁ * p₀ + e₀) +
      (β₄ * p₀ ^ 4 + β₃ * p₀ ^ 3 + β₂ * p₀ ^ 2 + β₁ * p₀ + β₀) *
        (f₅ * p₀ ^ 5 + f₄ * p₀ ^ 4 + f₃ * p₀ ^ 3 + f₂ * p₀ ^ 2 + f₁ * p₀ + f₀) =
      r₁ * p₀ + r₀ := by
  have hexp :
      (α₄ * p₀ ^ 4 + α₃ * p₀ ^ 3 + α₂ * p₀ ^ 2 + α₁ * p₀ + α₀) *
          (e₅ * p₀ ^ 5 + e₄ * p₀ ^ 4 + e₃ * p₀ ^ 3 + e₂ * p₀ ^ 2 + e₁ * p₀ + e₀) +
        (β₄ * p₀ ^ 4 + β₃ * p₀ ^ 3 + β₂ * p₀ ^ 2 + β₁ * p₀ + β₀) *
          (f₅ * p₀ ^ 5 + f₄ * p₀ ^ 4 + f₃ * p₀ ^ 3 + f₂ * p₀ ^ 2 + f₁ * p₀ + f₀) =
      (α₄ * e₅ + β₄ * f₅) * p₀ ^ 9 +
      (α₄ * e₄ + α₃ * e₅ + β₄ * f₄ + β₃ * f₅) * p₀ ^ 8 +
      (α₄ * e₃ + α₃ * e₄ + α₂ * e₅ + β₄ * f₃ + β₃ * f₄ + β₂ * f₅) * p₀ ^ 7 +
      (α₄ * e₂ + α₃ * e₃ + α₂ * e₄ + α₁ * e₅ +
        β₄ * f₂ + β₃ * f₃ + β₂ * f₄ + β₁ * f₅) * p₀ ^ 6 +
      (α₄ * e₁ + α₃ * e₂ + α₂ * e₃ + α₁ * e₄ + α₀ * e₅ +
        β₄ * f₁ + β₃ * f₂ + β₂ * f₃ + β₁ * f₄ + β₀ * f₅) * p₀ ^ 5 +
      (α₄ * e₀ + α₃ * e₁ + α₂ * e₂ + α₁ * e₃ + α₀ * e₄ +
        β₄ * f₀ + β₃ * f₁ + β₂ * f₂ + β₁ * f₃ + β₀ * f₄) * p₀ ^ 4 +
      (α₃ * e₀ + α₂ * e₁ + α₁ * e₂ + α₀ * e₃ +
        β₃ * f₀ + β₂ * f₁ + β₁ * f₂ + β₀ * f₃) * p₀ ^ 3 +
      (α₂ * e₀ + α₁ * e₁ + α₀ * e₂ + β₂ * f₀ + β₁ * f₁ + β₀ * f₂) * p₀ ^ 2 +
      (α₁ * e₀ + α₀ * e₁ + β₁ * f₀ + β₀ * f₁) * p₀ +
      (α₀ * e₀ + β₀ * f₀) := by ring
  rw [hexp, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
  ring

private lemma resultant_E12_identity (u p₀ : ℝ) :
    (ae4 u * p₀ ^ 4 + ae3 u * p₀ ^ 3 + ae2 u * p₀ ^ 2 + ae1 u * p₀ + ae0 u) * polyE1 u p₀ +
      (be4 u * p₀ ^ 4 + be3 u * p₀ ^ 3 + be2 u * p₀ ^ 2 + be1 u * p₀ + be0 u) * polyE2 u p₀ =
      2 * u ^ 3 * (u - 1) ^ 2 * (2 * u - 1) ^ 2 * (3 * u - 2) ^ 2 *
        optQuarticPoly u * polyP10 u := by
  have h := poly5_4_combo_eq (p₀ := p₀)
    (r₁ := 0)
    (r₀ := 2 * u ^ 3 * (u - 1) ^ 2 * (2 * u - 1) ^ 2 * (3 * u - 2) ^ 2 *
      optQuarticPoly u * polyP10 u)
    (e₅ := e1_5 u) (e₄ := e1_4 u) (e₃ := e1_3 u) (e₂ := e1_2 u) (e₁ := e1_1 u) (e₀ := e1_0 u)
    (f₅ := e2_5 u) (f₄ := e2_4 u) (f₃ := e2_3 u) (f₂ := e2_2 u) (f₁ := e2_1 u) (f₀ := e2_0 u)
    (α₄ := ae4 u) (α₃ := ae3 u) (α₂ := ae2 u) (α₁ := ae1 u) (α₀ := ae0 u)
    (β₄ := be4 u) (β₃ := be3 u) (β₂ := be2 u) (β₁ := be1 u) (β₀ := be0 u)
    (by dsimp [ae4, e1_5, be4, e2_5]; ring)
    (by dsimp [ae4, e1_4, ae3, e1_5, be4, e2_4, be3, e2_5, polyM18]; ring)
    (by dsimp [ae4, e1_3, ae3, e1_4, ae2, e1_5, be4, e2_3, be3, e2_4, be2, e2_5, polyM18]; ring)
    (by dsimp [ae4, e1_2, ae3, e1_3, ae2, e1_4, ae1, e1_5,
          be4, e2_2, be3, e2_3, be2, e2_4, be1, e2_5, polyM18]; ring)
    (by dsimp [ae4, e1_1, ae3, e1_2, ae2, e1_3, ae1, e1_4, ae0, e1_5,
          be4, e2_1, be3, e2_2, be2, e2_3, be1, e2_4, be0, e2_5, polyM18]; ring)
    (by dsimp [ae4, e1_0, ae3, e1_1, ae2, e1_2, ae1, e1_3, ae0, e1_4,
          be4, e2_0, be3, e2_1, be2, e2_2, be1, e2_3, be0, e2_4, polyM18]; ring)
    (by dsimp [ae3, e1_0, ae2, e1_1, ae1, e1_2, ae0, e1_3,
          be3, e2_0, be2, e2_1, be1, e2_2, be0, e2_3]; ring)
    (by dsimp [ae2, e1_0, ae1, e1_1, ae0, e1_2, be2, e2_0, be1, e2_1, be0, e2_2]; ring)
    (by dsimp [ae1, e1_0, ae0, e1_1, be1, e2_0, be0, e2_1]; ring)
    (by rw [optQuarticPoly_def]; dsimp [ae0, e1_0, be0, e2_0, polyP10]; ring)
  simpa only [polyE1, polyE2, zero_mul, zero_add] using h

private lemma resultant_R4_identity (u p₀ : ℝ) :
    (ar3 u * p₀ ^ 3 + ar2 u * p₀ ^ 2 + ar1 u * p₀ + ar0 u) * polyE1 u p₀ +
      (br3 u * p₀ ^ 3 + br2 u * p₀ ^ 2 + br1 u * p₀ + br0 u) * polyE2 u p₀ =
      (u - 1) ^ 2 * (2 * u - 1) ^ 2 * polyR4 u p₀ := by
  have h := poly5_4_combo_eq (p₀ := p₀)
    (r₁ := (u - 1) ^ 2 * (2 * u - 1) ^ 2 * ((u - 1) * polyM18 u))
    (r₀ := (u - 1) ^ 2 * (2 * u - 1) ^ 2 * r4_0 u)
    (e₅ := e1_5 u) (e₄ := e1_4 u) (e₃ := e1_3 u) (e₂ := e1_2 u) (e₁ := e1_1 u) (e₀ := e1_0 u)
    (f₅ := e2_5 u) (f₄ := e2_4 u) (f₃ := e2_3 u) (f₂ := e2_2 u) (f₁ := e2_1 u) (f₀ := e2_0 u)
    (α₄ := 0) (α₃ := ar3 u) (α₂ := ar2 u) (α₁ := ar1 u) (α₀ := ar0 u)
    (β₄ := 0) (β₃ := br3 u) (β₂ := br2 u) (β₁ := br1 u) (β₀ := br0 u)
    (by ring)
    (by dsimp [ar3, e1_5, br3, e2_5]; ring)
    (by dsimp [ar3, e1_4, ar2, e1_5, br3, e2_4, br2, e2_5, polyN16]; ring)
    (by dsimp [ar3, e1_3, ar2, e1_4, ar1, e1_5, br3, e2_3, br2, e2_4, br1, e2_5, polyN16]; ring)
    (by dsimp [ar3, e1_2, ar2, e1_3, ar1, e1_4, ar0, e1_5,
          br3, e2_2, br2, e2_3, br1, e2_4, br0, e2_5, polyN16]; ring)
    (by dsimp [ar3, e1_1, ar2, e1_2, ar1, e1_3, ar0, e1_4,
          br3, e2_1, br2, e2_2, br1, e2_3, br0, e2_4, polyN16]; ring)
    (by dsimp [ar3, e1_0, ar2, e1_1, ar1, e1_2, ar0, e1_3,
          br3, e2_0, br2, e2_1, br1, e2_2, br0, e2_3, polyN16]; ring)
    (by dsimp [ar2, e1_0, ar1, e1_1, ar0, e1_2, br2, e2_0, br1, e2_1, br0, e2_2]; ring)
    (by dsimp [ar1, e1_0, ar0, e1_1, br1, e2_0, br0, e2_1, polyM18]; ring)
    (by dsimp [ar0, e1_0, br0, e2_0, r4_0]; ring)
  have hrhs : (u - 1) ^ 2 * (2 * u - 1) ^ 2 * ((u - 1) * polyM18 u) * p₀ +
      (u - 1) ^ 2 * (2 * u - 1) ^ 2 * r4_0 u =
      (u - 1) ^ 2 * (2 * u - 1) ^ 2 * polyR4 u p₀ := by dsimp [polyR4]; ring
  rw [hrhs] at h
  simpa only [polyE1, polyE2, zero_mul, zero_add] using h

private lemma n6_and_E12_eq_zero {u p₀ p₁ p₂ : ℝ} (hu0 : u ≠ 0) (hu1 : u ≠ 1)
    (hBI : SatisfiesTimeInv u p₂) (hBS : SatisfiesLinkingEqs u p₀ p₁ p₂) :
    n6bQ u p₀ (auxQ0 u p₀ p₁) = 0 ∧ polyE1 u p₀ = 0 ∧ polyE2 u p₀ = 0 := by
  have hU : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  let q₀ : ℝ := auxQ0 u p₀ p₁
  rw [satisfiesTimeInv_def, probCompl_def, probCompl_def] at hBI
  have hp2 : p₂ = (1 - 2 * u) / (1 - u) ^ 2 := by field_simp; linarith
  have hq0_eq : q₀ = (1 - u) * p₀ + u * p₁ := by dsimp [q₀]; rw [auxQ0_def, probCompl_def]
  have hp1 : p₁ = (q₀ - (1 - u) * p₀) / u := by field_simp; linarith
  rw [satisfiesLinkingEqs_def] at hBS
  rcases hBS with ⟨h6a, h6b, h6c⟩
  simp only [auxQ0_def, auxQ1_def, probCompl_def] at h6a h6b h6c
  have hna_eq : (1 - u) ^ 2 *
      ((1 - u) ^ 2 * p₂ -
        (2 * u ^ 2 * ((1 - u) * p₀ + u * p₁) * (1 - ((1 - u) * p₀ + u * p₁)) +
          2 * (1 - u) ^ 2 * u *
            (p₀ * p₂ * ((1 - u) * p₀ + u * p₁) +
              (1 - p₀) * p₂ * (1 - ((1 - u) * p₀ + u * p₁))) +
          (1 - u) ^ 2 * ((1 - u) ^ 2 - u ^ 2 * (1 - p₁)) * p₂ ^ 2)) =
      u * n6aQ u p₀ q₀ := by
    rw [hp2, hp1]; dsimp [n6aQ, a2Q, a1Q, a0Q]; field_simp; ring
  have hnb_eq : (1 - u) ^ 2 *
      (u * (1 - u) * p₀ -
        ((1 - u) * u *
            ((1 - p₀) * (1 - ((1 - u) * p₂ + u * p₀)) * ((1 - u) * p₀ + u * p₁) +
              p₀ * (1 - ((1 - u) * p₂ + u * p₀)) * (1 - ((1 - u) * p₀ + u * p₁))) +
          u * (1 - u) * u *
            (p₀ * p₀ * ((1 - u) * p₀ + u * p₁) +
              (1 - p₀) * p₀ * (1 - ((1 - u) * p₀ + u * p₁))) +
          u * (1 - u) * ((1 - u) ^ 2 - u ^ 2 * (1 - p₁)) * p₀ * p₂ +
          (1 - u) * (u ^ 2 * (1 - p₁)) * (1 - ((1 - u) * p₂ + u * p₀)) * p₂)) =
      u ^ 2 * n6bQ u p₀ q₀ := by
    rw [hp2, hp1]; dsimp [n6bQ, c1bQ, c0bQ]; field_simp; ring
  have hnc_eq : -(1 - u) ^ 2 *
      (u ^ 2 * p₁ -
        (u ^ 2 * ((1 - u) ^ 2 - u ^ 2 * (1 - p₁)) * p₀ ^ 2 +
          2 * u * (u ^ 2 * (1 - p₁)) * p₀ * (1 - ((1 - u) * p₂ + u * p₀)) +
          ((1 - u) ^ 2 - u ^ 2 * (1 - p₁)) * (1 - ((1 - u) * p₂ + u * p₀)) ^ 2)) =
      u * n6cQ u p₀ q₀ := by
    rw [hp2, hp1]; dsimp [n6cQ, c1cQ, c0cQ]; field_simp; ring
  have hna0 : n6aQ u p₀ q₀ = 0 := by
    have h0 : u * n6aQ u p₀ q₀ = 0 := by rw [← hna_eq, h6a]; ring
    exact (mul_eq_zero.mp h0).resolve_left hu0
  have hnb0 : n6bQ u p₀ q₀ = 0 := by
    have h0 : u ^ 2 * n6bQ u p₀ q₀ = 0 := by rw [← hnb_eq, h6b]; ring
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hu0)
  have hnc0 : n6cQ u p₀ q₀ = 0 := by
    have h0 : u * n6cQ u p₀ q₀ = 0 := by rw [← hnc_eq, h6c]; ring
    exact (mul_eq_zero.mp h0).resolve_left hu0
  have hE1_id : (1 - u) ^ 2 * polyE1 u p₀ =
      c1bQ u p₀ * n6cQ u p₀ q₀ - c1cQ u p₀ * n6bQ u p₀ q₀ := by
    dsimp [polyE1, e1_5, e1_4, e1_3, e1_2, e1_1, e1_0, n6cQ, n6bQ, c1bQ, c0bQ, c1cQ, c0cQ]; ring
  have hE2_id : (1 - u) ^ 2 * polyE2 u p₀ =
      c1bQ u p₀ ^ 2 * n6aQ u p₀ q₀ -
        (a2Q u * c1bQ u p₀ * q₀ + a1Q u p₀ * c1bQ u p₀ - a2Q u * c0bQ u p₀) * n6bQ u p₀ q₀ := by
    dsimp [polyE2, e2_5, e2_4, e2_3, e2_2, e2_1, e2_0, n6aQ, n6bQ, a2Q, a1Q, a0Q, c1bQ, c0bQ]; ring
  have hU2 : (1 - u) ^ 2 ≠ 0 := pow_ne_zero 2 hU
  have hE10 : polyE1 u p₀ = 0 := by
    rw [hnb0, hnc0, mul_zero, mul_zero, sub_zero] at hE1_id
    exact (mul_eq_zero.mp hE1_id).resolve_left hU2
  have hE20 : polyE2 u p₀ = 0 := by
    rw [hna0, hnb0, mul_zero, mul_zero, sub_zero] at hE2_id
    exact (mul_eq_zero.mp hE2_id).resolve_left hU2
  exact ⟨hnb0, hE10, hE20⟩

/-! ### Exclusion of the spurious degree-10 branch `polyP10 u = 0` -/

private lemma polyP10_neg_on_Icc_zero_four_ninths {u : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 4 / 9) :
    polyP10 u < 0 := by
  let t : ℝ := 4 / 9 - u
  have ht0 : 0 ≤ t := sub_nonneg.mpr hu4
  have ht4 : t ≤ 4 / 9 := by dsimp [t]; linarith
  have hid : (9 : ℝ) ^ 10 * polyP10 u =
      t ^ 9 * (10460353203 * t - 25569752274) - 360301054770 * t ^ 8 -
        390692039796 * t ^ 7 - 322113830274 * t ^ 6 - 139085549874 * t ^ 5 -
        69522166836 * t ^ 4 - 23255726940 * t ^ 3 - 9009468972 * t ^ 2 -
        1386157320 * t - 1515876 := by
    have hu : u = 4 / 9 - t := by dsimp [t]; ring
    rw [hu]; dsimp [polyP10]; ring
  have htop : t ^ 9 * (10460353203 * t - 25569752274) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht0 9) (by linarith)
  have hneg : (9 : ℝ) ^ 10 * polyP10 u < 0 := by
    linarith [hid, htop, pow_nonneg ht0 8, pow_nonneg ht0 7, pow_nonneg ht0 6,
      pow_nonneg ht0 5, pow_nonneg ht0 4, pow_nonneg ht0 3, pow_nonneg ht0 2]
  nlinarith

private lemma polyP10_neg_on_Icc_four_ninths_45_101 {u : ℝ}
    (hu4 : 4 / 9 ≤ u) (hu45 : u ≤ 45 / 101) :
    polyP10 u < 0 := by
  let s : ℝ := u - 4 / 9
  have hs0 : 0 ≤ s := sub_nonneg.mpr hu4
  have hs1 : s ≤ 1 / 909 := by dsimp [s]; linarith
  have hid : (9 : ℝ) ^ 10 * polyP10 u =
      10460353203 * s ^ 10 + 25569752274 * s ^ 9 - 360301054770 * s ^ 8 +
        390692039796 * s ^ 7 - 322113830274 * s ^ 6 + 139085549874 * s ^ 5 -
        69522166836 * s ^ 4 + 23255726940 * s ^ 3 - 9009468972 * s ^ 2 +
        1386157320 * s - 1515876 := by
    have hu : u = 4 / 9 + s := by dsimp [s]; ring
    rw [hu]; dsimp [polyP10]; ring
  have hquad : -9009468972 * s ^ 2 + 1386157320 * s ≤
      -9009468972 * (1 / 909 : ℝ) ^ 2 + 1386157320 * (1 / 909) := by
    have hdiff : (-9009468972 * (1 / 909 : ℝ) ^ 2 + 1386157320 * (1 / 909)) -
        (-9009468972 * s ^ 2 + 1386157320 * s) =
        (1 / 909 - s) * (1386157320 - 9009468972 * (1 / 909 + s)) := by ring
    have hnn : 0 ≤ (1 / 909 - s) * (1386157320 - 9009468972 * (1 / 909 + s)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hs3 : s ^ 3 ≤ (1 / 909 : ℝ) ^ 3 := pow_le_pow_left₀ hs0 hs1 3
  have hs_hi (k : ℕ) (hk : 3 ≤ k) : s ^ k ≤ (1 / 909 : ℝ) ^ 3 :=
    le_trans (pow_le_pow_of_le_one hs0 (by linarith) hk) hs3
  have hneg : (9 : ℝ) ^ 10 * polyP10 u < 0 := by
    linarith [hid, hquad, hs3, hs_hi 5 (by norm_num), hs_hi 7 (by norm_num),
      hs_hi 9 (by norm_num), hs_hi 10 (by norm_num),
      pow_nonneg hs0 8, pow_nonneg hs0 6, pow_nonneg hs0 4]
  nlinarith

private lemma polyP10_pos_on_Icc_401_900_half {u : ℝ} (hu401 : 401 / 900 ≤ u) (hu2 : u ≤ 1 / 2) :
    0 < polyP10 u := by
  let t : ℝ := 1 / 2 - u
  have ht0 : 0 ≤ t := sub_nonneg.mpr hu2
  have ht1 : t ≤ 49 / 900 := by dsimp [t]; linarith
  have hid : (2 : ℝ) ^ 10 * polyP10 u =
      3072 * t ^ 10 - 9216 * t ^ 9 - 101632 * t ^ 8 - 68608 * t ^ 7 - 59008 * t ^ 6 -
        15744 * t ^ 5 - 12832 * t ^ 4 - 3264 * t ^ 3 - 1828 * t ^ 2 - 164 * t + 15 := by
    have hu : u = 1 / 2 - t := by dsimp [t]; ring
    rw [hu]; dsimp [polyP10]; ring
  have hb (k : ℕ) : t ^ k ≤ (49 / 900 : ℝ) ^ k := pow_le_pow_left₀ ht0 ht1 k
  have hpos : 0 < (2 : ℝ) ^ 10 * polyP10 u := by
    linarith [hid, pow_nonneg ht0 10, hb 9, hb 8, hb 7, hb 6, hb 5, hb 4, hb 3, hb 2, ht1]
  nlinarith

private lemma polyM18_neg_on_window {u : ℝ} (hu_lo : 45 / 101 < u) (hu_hi : u < 401 / 900) :
    polyM18 u < 0 := by
  let v : ℝ := 9 * u - 4
  have hv_lo : 1 / 101 < v := by dsimp [v]; linarith
  have hv_hi : v < 1 / 100 := by dsimp [v]; linarith
  have hv0 : 0 ≤ v := by linarith
  have hid : (3 : ℝ) ^ 36 * polyM18 u =
      162 * v ^ 18 + 1458 * v ^ 17 - 228906 * v ^ 16 - 3236517 * v ^ 15 -
        130138893 * v ^ 14 + 808432569 * v ^ 13 - 6643731051 * v ^ 12 +
        14795710371 * v ^ 11 - 144333028197 * v ^ 10 + 404520852276 * v ^ 9 -
        946817961030 * v ^ 8 - 2272837376376 * v ^ 7 + 7975364099256 * v ^ 6 +
        59589787667922 * v ^ 5 - 175145933415384 * v ^ 4 - 69507337826124 * v ^ 3 +
        566243971629696 * v ^ 2 - 432110926567044 * v + 3988411133868 := by
    have hu : u = (4 + v) / 9 := by dsimp [v]; ring
    rw [hu]; dsimp [polyM18]; ring
  have hv2 : v ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hv0 hv_hi.le 2
  have hv5 : v ^ 5 ≤ (1 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ hv0 hv_hi.le 5
  have hv_hi5 (k : ℕ) (hk : 5 ≤ k) : v ^ k ≤ (1 / 100 : ℝ) ^ 5 :=
    le_trans (pow_le_pow_of_le_one hv0 (by linarith) hk) hv5
  have hneg : (3 : ℝ) ^ 36 * polyM18 u < 0 := by
    linarith [hid, hv_lo, hv2, hv5, hv_hi5 6 (by norm_num), hv_hi5 9 (by norm_num),
      hv_hi5 11 (by norm_num), hv_hi5 13 (by norm_num), hv_hi5 17 (by norm_num),
      hv_hi5 18 (by norm_num), pow_nonneg hv0 16, pow_nonneg hv0 15, pow_nonneg hv0 14,
      pow_nonneg hv0 12, pow_nonneg hv0 10, pow_nonneg hv0 8, pow_nonneg hv0 7,
      pow_nonneg hv0 4, pow_nonneg hv0 3]
  nlinarith

private lemma polyR4_one_neg_on_window {u : ℝ} (hu_lo : 45 / 101 < u) (hu_hi : u < 401 / 900) :
    polyR4 u 1 < 0 := by
  let v : ℝ := 9 * u - 4
  have hv_lo : 1 / 101 < v := by dsimp [v]; linarith
  have hv_hi : v < 1 / 100 := by dsimp [v]; linarith
  have hv0 : 0 ≤ v := by linarith
  have hid : (3 : ℝ) ^ 38 * polyR4 u 1 =
      162 * v ^ 19 + 2106 * v ^ 18 - 231093 * v ^ 17 - 3831381 * v ^ 16 -
        130753926 * v ^ 15 + 812047680 * v ^ 14 - 6669233658 * v ^ 13 +
        22616928540 * v ^ 12 - 248038258725 * v ^ 11 + 1267889020551 * v ^ 10 -
        4430154110544 * v ^ 9 + 5757690972762 * v ^ 8 + 5952707732034 * v ^ 7 +
        36654735574404 * v ^ 6 - 269084978130402 * v ^ 5 + 291870082559952 * v ^ 4 +
        736838122565088 * v ^ 3 - 1833517409399676 * v ^ 2 + 1116246783103236 * v -
        11651631951564 := by
    have hu : u = (4 + v) / 9 := by dsimp [v]; ring
    rw [hu]; dsimp [polyR4, polyM18, r4_0]; ring
  have hv3 : v ^ 3 ≤ (1 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hv0 hv_hi.le 3
  have hv4 : v ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hv0 hv_hi.le 4
  have hv_hi4 (k : ℕ) (hk : 4 ≤ k) : v ^ k ≤ (1 / 100 : ℝ) ^ 4 :=
    le_trans (pow_le_pow_of_le_one hv0 (by linarith) hk) hv4
  have hneg : (3 : ℝ) ^ 38 * polyR4 u 1 < 0 := by
    linarith [hid, hv_hi, hv3, hv4, hv_hi4 6 (by norm_num), hv_hi4 7 (by norm_num),
      hv_hi4 8 (by norm_num), hv_hi4 10 (by norm_num), hv_hi4 12 (by norm_num),
      hv_hi4 14 (by norm_num), hv_hi4 18 (by norm_num), hv_hi4 19 (by norm_num),
      pow_nonneg hv0 17, pow_nonneg hv0 16, pow_nonneg hv0 15, pow_nonneg hv0 13,
      pow_nonneg hv0 11, pow_nonneg hv0 9, pow_nonneg hv0 5, pow_nonneg hv0 2]
  nlinarith

private lemma not_polyP10_eq_zero {u p₀ : ℝ} (hu0 : 0 < u) (hu2 : u < 1 / 2)
    (hp0_lt : p₀ < 1) (hR4 : polyR4 u p₀ = 0) : polyP10 u ≠ 0 := by
  intro hP10
  have hu_lo : 45 / 101 < u := by
    by_contra hle; push Not at hle
    by_cases h4 : u ≤ 4 / 9
    · linarith [polyP10_neg_on_Icc_zero_four_ninths hu0.le h4]
    · push Not at h4
      linarith [polyP10_neg_on_Icc_four_ninths_45_101 h4.le hle]
  have hu_hi : u < 401 / 900 := by
    by_contra hge; push Not at hge
    linarith [polyP10_pos_on_Icc_401_900_half hge hu2.le]
  have hM : polyM18 u < 0 := polyM18_neg_on_window hu_lo hu_hi
  have hR1 : polyR4 u 1 < 0 := polyR4_one_neg_on_window hu_lo hu_hi
  have hsplit : polyR4 u p₀ = (u - 1) * polyM18 u * (p₀ - 1) + polyR4 u 1 := by
    dsimp [polyR4]; ring
  have hpos : 0 < (u - 1) * polyM18 u := mul_pos_of_neg_of_neg (by linarith) hM
  have hterm : (u - 1) * polyM18 u * (p₀ - 1) < 0 := mul_neg_of_pos_of_neg hpos (by linarith)
  linarith

/-! ### Deduction of `SatisfiesTotalProb` and interior uniqueness -/

private lemma polyM18_ne_zero_of_optQuarticPoly {u : ℝ} (hQ : optQuarticPoly u = 0) :
    polyM18 u ≠ 0 := by
  intro hM
  let qm : ℝ := 4374 * u ^ 14 - 48114 * u ^ 13 + 243000 * u ^ 12 - 1061505 * u ^ 11 +
    4630851 * u ^ 10 - 21187008 * u ^ 9 + 104414670 * u ^ 8 - 540516834 * u ^ 7 +
    2847837636 * u ^ 6 - 15064978302 * u ^ 5 + 79744234788 * u ^ 4 - 422145376428 * u ^ 3 +
    2234742422808 * u ^ 2 - 11830226866912 * u + 62626577664004
  let rem : ℝ := -248648331659194 * u ^ 3 + 321695383223133 * u ^ 2 -
    128210712042873 * u + 15656644415920
  let sm : ℝ := 109805532306 * u ^ 3 + 561249869673 * u ^ 2 -
    115843501319 * u - 51757002136
  let tm : ℝ := 9100987471612209782973788 * u ^ 2 -
    1660646238804595360498864 * u - 810340978477363955059639
  have hdiv : 81 * polyM18 u = optQuarticPoly u * qm + 4 * rem := by
    rw [optQuarticPoly_def]; dsimp [polyM18, qm, rem]; ring
  have hbez : sm * rem + tm * optQuarticPoly u = 42654519 := by
    rw [optQuarticPoly_def]; dsimp [rem, sm, tm]; ring
  rw [hM, hQ] at hdiv
  have hrem : rem = 0 := by linarith
  rw [hrem, hQ] at hbez
  norm_num at hbez

private lemma p0Poly_pos_on_Icc_zero_third {u : ℝ} (hu0 : 0 ≤ u) (hu3 : u ≤ 1 / 3) :
    0 < 3 * u ^ 3 + 6 * u ^ 2 - 49 * u + 16 := by
  have hid : (1 / 3 : ℝ) * (3 * u ^ 3 + 6 * u ^ 2 - 49 * u + 16) =
      144 * (1 / 3 - u) ^ 3 + 285 * (1 / 3 - u) ^ 2 * u +
        144 * (1 / 3 - u) * u ^ 2 + 4 * u ^ 3 := by ring
  have h13 : 0 ≤ 1 / 3 - u := sub_nonneg.mpr hu3
  have hpos : 0 < 144 * (1 / 3 - u) ^ 3 + 285 * (1 / 3 - u) ^ 2 * u +
      144 * (1 / 3 - u) * u ^ 2 + 4 * u ^ 3 := by
    by_cases h6 : u ≤ 1 / 6
    · have h16 : 0 < 1 / 3 - u := by linarith
      nlinarith [mul_nonneg (sq_nonneg (1 / 3 - u)) hu0, mul_nonneg h13 (sq_nonneg u),
        pow_pos h16 3, pow_nonneg hu0 3]
    · have hu_pos : 0 < u := by linarith
      nlinarith [mul_nonneg (sq_nonneg (1 / 3 - u)) hu0, mul_nonneg h13 (sq_nonneg u),
        pow_nonneg h13 3, pow_pos hu_pos 3]
  linarith

/-- **Interior redundancy theorem (sharp repair)**: on the open unit hypercube $(0, 1)^4$,
time-invariance (`SatisfiesTimeInv`) and the three linking equations (`SatisfiesLinkingEqs`)
imply the total-probability equation (`SatisfiesTotalProb`). -/
theorem satisfiesTotalProb_of_interior {u p₀ p₁ p₂ : ℝ}
    (hint : IsInteriorParams u p₀ p₁ p₂) (hBI : SatisfiesTimeInv u p₂)
    (hBS : SatisfiesLinkingEqs u p₀ p₁ p₂) :
    SatisfiesTotalProb u p₀ p₁ p₂ := by
  have hu_le : u ≤ 1 / 2 := hBI.le_half hint.isAdmissibleParams
  rw [isInteriorParams_def] at hint
  have hu0_pos : 0 < u := hint.1.1
  have hu_lt : u < 1 / 2 := by
    refine lt_of_le_of_ne hu_le fun hh ↦ ?_
    rw [satisfiesTimeInv_def, hh, probCompl_def, probCompl_def] at hBI
    linarith [hint.2.2.2.1]
  have hu0 : u ≠ 0 := hu0_pos.ne'
  have hu1 : u ≠ 1 := by linarith
  have h2u1 : 2 * u - 1 ≠ 0 := by linarith
  have h3u2 : 3 * u - 2 ≠ 0 := by linarith
  obtain ⟨hnb0, hE10, hE20⟩ := n6_and_E12_eq_zero hu0 hu1 hBI hBS
  have hres := resultant_E12_identity u p₀
  rw [hE10, hE20, mul_zero, mul_zero, add_zero] at hres
  have hpref : 2 * u ^ 3 * (u - 1) ^ 2 * (2 * u - 1) ^ 2 * (3 * u - 2) ^ 2 ≠ 0 := by
    have : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
    positivity
  have hprod : optQuarticPoly u * polyP10 u = 0 := by
    have hmul : (2 * u ^ 3 * (u - 1) ^ 2 * (2 * u - 1) ^ 2 * (3 * u - 2) ^ 2) *
        (optQuarticPoly u * polyP10 u) = 0 := by linarith [hres]
    exact (mul_eq_zero.mp hmul).resolve_left hpref
  have hR4_mul := resultant_R4_identity u p₀
  rw [hE10, hE20, mul_zero, mul_zero, add_zero] at hR4_mul
  have hR4 : polyR4 u p₀ = 0 := by
    have hmul : (u - 1) ^ 2 * (2 * u - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hu1)) (pow_ne_zero 2 h2u1)
    exact (mul_eq_zero.mp hR4_mul.symm).resolve_left hmul
  have hQ : optQuarticPoly u = 0 :=
    (mul_eq_zero.mp hprod).resolve_right (not_polyP10_eq_zero hu0_pos hu_lt hint.2.1.2 hR4)
  have hM_ne : polyM18 u ≠ 0 := polyM18_ne_zero_of_optQuarticPoly hQ
  let linP0 : ℝ := 6 * p₀ + 3 * u ^ 3 + 6 * u ^ 2 - 49 * u + 16
  let qU : ℝ := -162 * u ^ 18 + 1620 * u ^ 17 - 4248 * u ^ 16 - 5865 * u ^ 15 +
    72600 * u ^ 14 - 315850 * u ^ 13 + 982892 * u ^ 12 - 2260477 * u ^ 11 +
    3835148 * u ^ 10 - 4859374 * u ^ 9 + 4673152 * u ^ 8 - 3453570 * u ^ 7 +
    1971686 * u ^ 6 - 865840 * u ^ 5 + 287628 * u ^ 4 - 69956 * u ^ 3 +
    11784 * u ^ 2 - 1244 * u + 64
  have hR4_lin : 6 * polyR4 u p₀ = (u - 1) * polyM18 u * linP0 + qU * optQuarticPoly u := by
    rw [optQuarticPoly_def]; dsimp [polyR4, polyM18, r4_0, linP0, qU]; ring
  rw [hR4, hQ, mul_zero, mul_zero, add_zero] at hR4_lin
  have hlin : linP0 = 0 := by
    have hcoeff : (u - 1) * polyM18 u ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hu1) hM_ne
    exact (mul_eq_zero.mp hR4_lin.symm).resolve_left hcoeff
  have hu_gt_third : 1 / 3 < u := by
    by_contra hle; push Not at hle
    have hpos := p0Poly_pos_on_Icc_zero_third hu0_pos.le hle
    dsimp [linP0] at hlin
    linarith [hint.2.1.1]
  have hu_eq : u = uOpt := optQuarticPoly_strictAntiOn.injOn ⟨hu_gt_third.le, hu_le⟩
    ⟨uOpt_mem_Ioo.1.le, uOpt_mem_Ioo.2.le⟩ (by rw [hQ, optQuarticPoly_uOpt])
  let q₀ : ℝ := auxQ0 u p₀ p₁
  let qbP : ℝ :=
    p₀ * (12 * q₀ * u ^ 3 - 36 * q₀ * u ^ 2 + 36 * q₀ * u - 12 * q₀ - 18 * u ^ 3 +
        48 * u ^ 2 - 42 * u + 12) -
      6 * q₀ * u ^ 6 + 6 * q₀ * u ^ 5 + 116 * q₀ * u ^ 4 - 362 * q₀ * u ^ 3 +
      414 * q₀ * u ^ 2 - 206 * q₀ * u + 38 * q₀ + 9 * u ^ 6 - 6 * u ^ 5 - 174 * u ^ 4 +
      485 * u ^ 3 - 501 * u ^ 2 + 222 * u - 35
  let qbU : ℝ :=
    q₀ * (6 * u ^ 5 - 18 * u ^ 4 - 116 * u ^ 3 + 594 * u ^ 2 - 888 * u + 464) -
      9 * u ^ 5 + 24 * u ^ 4 + 180 * u ^ 3 - 827 * u ^ 2 + 1102 * u - 488
  have hnb_id : 18 * n6bQ u p₀ q₀ =
      qbP * linP0 + qbU * optQuarticPoly u -
        9 * (2 * q₀ - 1) * (6 * u ^ 3 + 25 * u ^ 2 - 31 * u + 8) := by
    rw [optQuarticPoly_def]; dsimp [n6bQ, c1bQ, c0bQ, linP0, qbP, qbU]; ring
  have hcub_neg : 6 * u ^ 3 + 25 * u ^ 2 - 31 * u + 8 < 0 := by
    have hlo : (2 : ℝ) / 5 < u := by rw [hu_eq]; linarith [uOpt_bounds.1]
    have hhi : u < 5 / 12 := by rw [hu_eq]; linarith [uOpt_bounds.2]
    let t : ℝ := u - 2 / 5
    have ht0 : 0 < t := by dsimp [t]; linarith
    have ht1 : t < 1 / 60 := by dsimp [t]; linarith
    have hid : 125 * (6 * u ^ 3 + 25 * u ^ 2 - 31 * u + 8) =
        -2 - t * (1015 - 4025 * t - 750 * t ^ 2) := by
      have hu : u = 2 / 5 + t := by dsimp [t]; ring
      rw [hu]; ring
    have hinner : 0 < 1015 - 4025 * t - 750 * t ^ 2 := by nlinarith
    have hprod_pos : 0 < t * (1015 - 4025 * t - 750 * t ^ 2) := mul_pos ht0 hinner
    linarith
  have hq0_half : q₀ = 1 / 2 := by
    change n6bQ u p₀ q₀ = 0 at hnb0
    rw [hnb0, hlin, hQ, mul_zero, mul_zero, mul_zero, add_zero, zero_sub] at hnb_id
    have hmul0 : (2 * q₀ - 1) * (6 * u ^ 3 + 25 * u ^ 2 - 31 * u + 8) = 0 := by linarith
    have h2q : 2 * q₀ - 1 = 0 := (mul_eq_zero.mp hmul0).resolve_right hcub_neg.ne
    linarith
  rw [satisfiesTotalProb_def, probCompl_def]
  rw [satisfiesTimeInv_def, probCompl_def, probCompl_def] at hBI
  have hBI_eq : (1 - u) ^ 2 * p₂ - (1 - 2 * u) = 0 := by linarith
  have hq0_eq : (1 - u) * p₀ + u * p₁ - 1 / 2 = 0 := by
    have : q₀ = (1 - u) * p₀ + u * p₁ := by dsimp [q₀]; rw [auxQ0_def, probCompl_def]
    linarith
  have htot : 6 * ((1 - u) ^ 2 * p₂ + 2 * u * (1 - u) * p₀ + u ^ 2 * p₁ - 1 / 2) =
      6 * ((1 - u) ^ 2 * p₂ - (1 - 2 * u)) + 6 * u * ((1 - u) * p₀ + u * p₁ - 1 / 2) -
        u * (u - 1) * linP0 + (u - 3) * optQuarticPoly u := by
    rw [optQuarticPoly_def]; dsimp [linP0]; ring
  rw [hBI_eq, hq0_eq, hlin, hQ] at htot
  linarith

/-- **Uniqueness on the open hypercube without assuming total probability**: on $(0, 1)^4$,
$B(\mathit{opt})$ is the unique solution of time-invariance (`SatisfiesTimeInv`) and the three
linking equations (`SatisfiesLinkingEqs`). -/
theorem unique_interior_solution_without_totalProb {u p₀ p₁ p₂ : ℝ}
    (hint : IsInteriorParams u p₀ p₁ p₂) (hBI : SatisfiesTimeInv u p₂)
    (hBS : SatisfiesLinkingEqs u p₀ p₁ p₂) :
    u = uOpt ∧ p₀ = p0Opt ∧ p₁ = p1Opt ∧ p₂ = p2Opt :=
  unique_admissible_solution hint.isAdmissibleParams hBI
    (satisfiesTotalProb_of_interior hint hBI hBS) hBS

end Papers.arxiv_2212_01582
