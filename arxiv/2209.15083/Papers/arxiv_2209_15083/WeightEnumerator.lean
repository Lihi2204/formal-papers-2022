module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Livia A. Stone, Doron Zeilberger, "The
   Average AMS fellow who died before Aug. 2022 lived 83.36 years, published 98.53 papers, and
   was cited 2473.23 times", arXiv:2209.15083 (v1), https://arxiv.org/abs/2209.15083. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import PaperLib.Statistics.Nonparametric.GeneratingFunctionMoments
public import «Papers».arxiv_2209_15083.Dataset

/-!
# Trivariate Weight-Enumerator Polynomial of Deceased AMS Fellows

Formalizes the Lemma of Livia A. Stone and Doron Zeilberger (`arXiv:2209.15083v1`,
lines 53--135), expressing the trivariate weight-enumerator polynomial
$F(a, p, c) = \sum_{i} a^{\mathrm{age}_i} p^{\mathrm{pub}_i} c^{\mathrm{cit}_i}$ in
`MvPolynomial (Fin 3) ℤ` as the explicit $145$-term polynomial grouped by powers of $a$,
verifying $F(1, 1, 1) = 145$ and partial degrees $(100, 453, 27492)$, and connecting $F / 145$
to `ProbabilityTheory.trivariatePowerGeneratingFunction`.

## Main declarations

- `Papers.«arxiv-2209.15083».weightEnumerator`: trivariate weight-enumerator $F(a, p, c)$
  in `MvPolynomial (Fin 3) ℤ` defined from the $145$ fellow records.
- `Papers.«arxiv-2209.15083».displayedWeightEnumerator`: the explicit polynomial displayed
  in the Lemma grouped by powers of $a$.
- `Papers.«arxiv-2209.15083».weightEnumerator_eq_displayed`,
  `Papers.«arxiv-2209.15083».eval_one_weightEnumerator`,
  `Papers.«arxiv-2209.15083».amsFellows_weightEnumerator_lemma`: complete verification of the
  Lemma.
- `Papers.«arxiv-2209.15083».fellowPGF`,
  `Papers.«arxiv-2209.15083».fellowPGF_eq_eval_weightEnumerator_div`: normalized probability
  generating function $f(a, p, c) = F(a, p, c) / 145$.

## Source correspondence

From `main.tex` (`arXiv:2209.15083v1`):

- Lemma (lines 53--135): `weightEnumerator`, `displayedWeightEnumerator`,
  `weightEnumerator_eq_displayed`, `eval_one_weightEnumerator`,
  `degreeOf_age_weightEnumerator`, `degreeOf_publications_weightEnumerator`,
  `degreeOf_citations_weightEnumerator`, `amsFellows_weightEnumerator_lemma`.
- Equation (line 140): `fellowPGF`, `fellowPGF_eq_eval_weightEnumerator_div`.
-/

public section

namespace Papers.arxiv_2209_15083

open MvPolynomial ProbabilityTheory

private noncomputable def aVar : MvPolynomial (Fin 3) ℤ := X 0
private noncomputable def pVar : MvPolynomial (Fin 3) ℤ := X 1
private noncomputable def cVar : MvPolynomial (Fin 3) ℤ := X 2

/-- Monomial $a^{e_1} p^{e_2} c^{e_3}$ in `MvPolynomial (Fin 3) ℤ` where `X 0 = a`, `X 1 = p`,
`X 2 = c`. -/
noncomputable def weightMonomial (t : ℕ × ℕ × ℕ) : MvPolynomial (Fin 3) ℤ :=
  aVar ^ t.1 * pVar ^ t.2.1 * cVar ^ t.2.2

private noncomputable def displayedMonomial (t : ℕ × ℕ × ℕ) : MvPolynomial (Fin 3) ℤ :=
  cVar ^ t.2.2 * pVar ^ t.2.1 * aVar ^ t.1

private lemma displayedMonomial_eq_weightMonomial (t : ℕ × ℕ × ℕ) :
    displayedMonomial t = weightMonomial t := by
  simp only [displayedMonomial, weightMonomial]
  ring

private def fellowTriplesA : List (ℕ × ℕ × ℕ) :=
  statsChunkA.map fun t ↦ (t.2.2.1, t.2.2.2.1, t.2.2.2.2)
private def fellowTriplesB : List (ℕ × ℕ × ℕ) :=
  statsChunkB.map fun t ↦ (t.2.2.1, t.2.2.2.1, t.2.2.2.2)
private def fellowTriplesC : List (ℕ × ℕ × ℕ) :=
  statsChunkC.map fun t ↦ (t.2.2.1, t.2.2.2.1, t.2.2.2.2)

/-- The list of `(age, publications, citations)` triples of the $145$ deceased AMS Fellows. -/
def fellowWeightTriples : List (ℕ × ℕ × ℕ) :=
  fellowTriplesA ++ (fellowTriplesB ++ fellowTriplesC)

private def dispTriples1 : List (ℕ × ℕ × ℕ) := [
  (48, 24, 173), (58, 122, 2898), (58, 111, 1859), (59, 48, 2116), (59, 57, 1265),
  (60, 113, 8482), (63, 40, 101)
]

private def dispTriples2 : List (ℕ × ℕ × ℕ) := [
  (65, 453, 9810), (65, 46, 882), (66, 84, 2084), (66, 92, 1337), (66, 39, 366),
  (68, 117, 3924), (70, 55, 756), (72, 323, 11987)
]

private def dispTriples3 : List (ℕ × ℕ × ℕ) := [
  (73, 133, 1692), (73, 50, 734), (74, 122, 6030), (74, 186, 2677), (74, 77, 1624),
  (74, 18, 341), (75, 47, 749), (75, 42, 658), (75, 25, 145), (76, 106, 3918),
  (76, 107, 1867), (76, 136, 1781), (76, 183, 1309), (77, 175, 2137), (77, 45, 451)
]

private def dispTriples4 : List (ℕ × ℕ × ℕ) := [
  (78, 189, 4633), (78, 132, 4068), (78, 66, 1891), (78, 61, 914), (79, 48, 2563),
  (79, 65, 1596), (79, 70, 1550), (79, 34, 181), (79, 29, 157), (80, 168, 3732),
  (80, 49, 1370), (80, 33, 503), (80, 23, 428), (80, 37, 281), (81, 159, 15121),
  (81, 166, 1937), (81, 31, 873), (81, 67, 560), (81, 39, 121), (82, 181, 4096),
  (82, 138, 2776), (82, 149, 2336), (82, 190, 2111), (82, 64, 2035), (82, 84, 1507),
  (82, 164, 1281)
]

private def dispTriples5 : List (ℕ × ℕ × ℕ) := [
  (83, 79, 2604), (83, 153, 1746), (83, 81, 1658), (83, 78, 1509), (83, 26, 781),
  (83, 27, 133), (84, 118, 3509), (84, 82, 3484), (84, 146, 1497), (84, 53, 1510),
  (84, 74, 1172), (84, 46, 542), (84, 34, 526), (84, 23, 336), (84, 31, 161),
  (85, 363, 7500), (85, 193, 4772), (85, 126, 4490), (85, 164, 2116), (85, 47, 1231),
  (86, 163, 4802), (86, 57, 2165), (86, 66, 1826), (86, 71, 1118), (86, 46, 452),
  (86, 42, 275), (87, 237, 27492), (87, 29, 3185), (87, 71, 2519), (87, 105, 1642),
  (87, 31, 1211), (87, 41, 978)
]

private def dispTriples6 : List (ℕ × ℕ × ℕ) := [
  (88, 102, 2845), (88, 106, 1850), (88, 69, 1726), (88, 49, 1173), (88, 29, 1146),
  (88, 81, 1086), (88, 35, 426), (88, 19, 142), (88, 11, 12), (89, 115, 6664),
  (89, 180, 5937), (89, 200, 4743), (89, 114, 4367), (89, 167, 4066), (89, 271, 3814),
  (89, 101, 2248), (89, 89, 1610), (89, 159, 1130), (89, 111, 1107), (89, 61, 1054),
  (89, 87, 791), (89, 99, 239), (90, 269, 12281), (90, 110, 3685), (90, 222, 2851),
  (90, 37, 145), (91, 288, 2639), (91, 57, 1183), (91, 118, 664), (91, 39, 525),
  (91, 17, 152), (91, 36, 52)
]

private def dispTriples7 : List (ℕ × ℕ × ℕ) := [
  (92, 59, 1601), (92, 59, 1065), (92, 99, 498), (93, 114, 8722), (93, 70, 4107),
  (93, 321, 3655), (93, 105, 3633), (93, 87, 2886), (93, 178, 2128), (93, 37, 1254),
  (93, 19, 41), (94, 95, 5626), (94, 82, 1295), (94, 27, 214), (94, 5, 2),
  (95, 175, 17621), (95, 58, 586), (95, 182, 400)
]

private def dispTriples8 : List (ℕ × ℕ × ℕ) := [
  (96, 90, 1632), (96, 46, 712), (96, 66, 206), (97, 96, 5215), (97, 75, 778),
  (99, 86, 272), (100, 93, 401)
]

/-- The list of `(age, publications, citations)` triples in the exact term order of the
displayed polynomial in the Lemma (`main.tex` lines 64--134). -/
def displayedWeightTriples : List (ℕ × ℕ × ℕ) :=
  (dispTriples1 ++ dispTriples2 ++ dispTriples3 ++ dispTriples4) ++
    (dispTriples5 ++ dispTriples6 ++ dispTriples7 ++ dispTriples8)

/-- Trivariate weight-enumerator polynomial $F(a, p, c) = \sum_i a^{\mathrm{age}_i}
p^{\mathrm{pub}_i} c^{\mathrm{cit}_i}$ of the $145$ deceased AMS Fellows. -/
noncomputable def weightEnumerator : MvPolynomial (Fin 3) ℤ :=
  ∑ i : Fin 145, weightMonomial (fellowAge i, fellowPublications i, fellowCitations i)

private noncomputable def displayedPart1 : MvPolynomial (Fin 3) ℤ :=
  cVar ^ 173 * pVar ^ 24 * aVar ^ 48 +
  (cVar ^ 2898 * pVar ^ 122 + cVar ^ 1859 * pVar ^ 111) * aVar ^ 58 +
  (cVar ^ 2116 * pVar ^ 48 + cVar ^ 1265 * pVar ^ 57) * aVar ^ 59 +
  cVar ^ 8482 * pVar ^ 113 * aVar ^ 60 +
  cVar ^ 101 * pVar ^ 40 * aVar ^ 63

private noncomputable def displayedPart2 : MvPolynomial (Fin 3) ℤ :=
  (cVar ^ 9810 * pVar ^ 453 + cVar ^ 882 * pVar ^ 46) * aVar ^ 65 +
  (cVar ^ 2084 * pVar ^ 84 + cVar ^ 1337 * pVar ^ 92 + cVar ^ 366 * pVar ^ 39) * aVar ^ 66 +
  cVar ^ 3924 * pVar ^ 117 * aVar ^ 68 +
  cVar ^ 756 * pVar ^ 55 * aVar ^ 70 +
  cVar ^ 11987 * pVar ^ 323 * aVar ^ 72

private noncomputable def displayedPart3 : MvPolynomial (Fin 3) ℤ :=
  (cVar ^ 1692 * pVar ^ 133 + cVar ^ 734 * pVar ^ 50) * aVar ^ 73 +
  (cVar ^ 6030 * pVar ^ 122 + cVar ^ 2677 * pVar ^ 186 + cVar ^ 1624 * pVar ^ 77
    + cVar ^ 341 * pVar ^ 18) * aVar ^ 74 +
  (cVar ^ 749 * pVar ^ 47 + cVar ^ 658 * pVar ^ 42 + cVar ^ 145 * pVar ^ 25) * aVar ^ 75 +
  (cVar ^ 3918 * pVar ^ 106 + cVar ^ 1867 * pVar ^ 107 + cVar ^ 1781 * pVar ^ 136
    + cVar ^ 1309 * pVar ^ 183) * aVar ^ 76 +
  (cVar ^ 2137 * pVar ^ 175 + cVar ^ 451 * pVar ^ 45) * aVar ^ 77

private noncomputable def displayedPart4 : MvPolynomial (Fin 3) ℤ :=
  (cVar ^ 4633 * pVar ^ 189 + cVar ^ 4068 * pVar ^ 132 + cVar ^ 1891 * pVar ^ 66
    + cVar ^ 914 * pVar ^ 61) * aVar ^ 78 +
  (cVar ^ 2563 * pVar ^ 48 + cVar ^ 1596 * pVar ^ 65 + cVar ^ 1550 * pVar ^ 70
    + cVar ^ 181 * pVar ^ 34 + cVar ^ 157 * pVar ^ 29) * aVar ^ 79 +
  (cVar ^ 3732 * pVar ^ 168 + cVar ^ 1370 * pVar ^ 49 + cVar ^ 503 * pVar ^ 33
    + cVar ^ 428 * pVar ^ 23 + cVar ^ 281 * pVar ^ 37) * aVar ^ 80 +
  (cVar ^ 15121 * pVar ^ 159 + cVar ^ 1937 * pVar ^ 166 + cVar ^ 873 * pVar ^ 31
    + cVar ^ 560 * pVar ^ 67 + cVar ^ 121 * pVar ^ 39) * aVar ^ 81 +
  (cVar ^ 4096 * pVar ^ 181 + cVar ^ 2776 * pVar ^ 138 + cVar ^ 2336 * pVar ^ 149
    + cVar ^ 2111 * pVar ^ 190 + cVar ^ 2035 * pVar ^ 64 + cVar ^ 1507 * pVar ^ 84
    + cVar ^ 1281 * pVar ^ 164) * aVar ^ 82

private noncomputable def displayedPart5 : MvPolynomial (Fin 3) ℤ :=
  (cVar ^ 2604 * pVar ^ 79 + cVar ^ 1746 * pVar ^ 153 + cVar ^ 1658 * pVar ^ 81
    + cVar ^ 1509 * pVar ^ 78 + cVar ^ 781 * pVar ^ 26 + cVar ^ 133 * pVar ^ 27) * aVar ^ 83 +
  (cVar ^ 3509 * pVar ^ 118 + cVar ^ 3484 * pVar ^ 82 + cVar ^ 1497 * pVar ^ 146
    + cVar ^ 1510 * pVar ^ 53 + cVar ^ 1172 * pVar ^ 74 + cVar ^ 542 * pVar ^ 46
    + cVar ^ 526 * pVar ^ 34 + cVar ^ 336 * pVar ^ 23 + cVar ^ 161 * pVar ^ 31) * aVar ^ 84 +
  (cVar ^ 7500 * pVar ^ 363 + cVar ^ 4772 * pVar ^ 193 + cVar ^ 4490 * pVar ^ 126
    + cVar ^ 2116 * pVar ^ 164 + cVar ^ 1231 * pVar ^ 47) * aVar ^ 85 +
  (cVar ^ 4802 * pVar ^ 163 + cVar ^ 2165 * pVar ^ 57 + cVar ^ 1826 * pVar ^ 66
    + cVar ^ 1118 * pVar ^ 71 + cVar ^ 452 * pVar ^ 46 + cVar ^ 275 * pVar ^ 42) * aVar ^ 86 +
  (cVar ^ 27492 * pVar ^ 237 + cVar ^ 3185 * pVar ^ 29 + cVar ^ 2519 * pVar ^ 71
    + cVar ^ 1642 * pVar ^ 105 + cVar ^ 1211 * pVar ^ 31 + cVar ^ 978 * pVar ^ 41) * aVar ^ 87

private noncomputable def displayedPart6 : MvPolynomial (Fin 3) ℤ :=
  (cVar ^ 2845 * pVar ^ 102 + cVar ^ 1850 * pVar ^ 106 + cVar ^ 1726 * pVar ^ 69
    + cVar ^ 1173 * pVar ^ 49 + cVar ^ 1146 * pVar ^ 29 + cVar ^ 1086 * pVar ^ 81
    + cVar ^ 426 * pVar ^ 35 + cVar ^ 142 * pVar ^ 19 + cVar ^ 12 * pVar ^ 11) * aVar ^ 88 +
  (cVar ^ 6664 * pVar ^ 115 + cVar ^ 5937 * pVar ^ 180 + cVar ^ 4743 * pVar ^ 200
    + cVar ^ 4367 * pVar ^ 114 + cVar ^ 4066 * pVar ^ 167 + cVar ^ 3814 * pVar ^ 271
    + cVar ^ 2248 * pVar ^ 101 + cVar ^ 1610 * pVar ^ 89 + cVar ^ 1130 * pVar ^ 159
    + cVar ^ 1107 * pVar ^ 111 + cVar ^ 1054 * pVar ^ 61 + cVar ^ 791 * pVar ^ 87
    + cVar ^ 239 * pVar ^ 99) * aVar ^ 89 +
  (cVar ^ 12281 * pVar ^ 269 + cVar ^ 3685 * pVar ^ 110 + cVar ^ 2851 * pVar ^ 222
    + cVar ^ 145 * pVar ^ 37) * aVar ^ 90 +
  (cVar ^ 2639 * pVar ^ 288 + cVar ^ 1183 * pVar ^ 57 + cVar ^ 664 * pVar ^ 118
    + cVar ^ 525 * pVar ^ 39 + cVar ^ 152 * pVar ^ 17 + cVar ^ 52 * pVar ^ 36) * aVar ^ 91

private noncomputable def displayedPart7 : MvPolynomial (Fin 3) ℤ :=
  (cVar ^ 1601 * pVar ^ 59 + cVar ^ 1065 * pVar ^ 59 + cVar ^ 498 * pVar ^ 99) * aVar ^ 92 +
  (cVar ^ 8722 * pVar ^ 114 + cVar ^ 4107 * pVar ^ 70 + cVar ^ 3655 * pVar ^ 321
    + cVar ^ 3633 * pVar ^ 105 + cVar ^ 2886 * pVar ^ 87 + cVar ^ 2128 * pVar ^ 178
    + cVar ^ 1254 * pVar ^ 37 + cVar ^ 41 * pVar ^ 19) * aVar ^ 93 +
  (cVar ^ 5626 * pVar ^ 95 + cVar ^ 1295 * pVar ^ 82 + cVar ^ 214 * pVar ^ 27
    + cVar ^ 2 * pVar ^ 5) * aVar ^ 94 +
  (cVar ^ 17621 * pVar ^ 175 + cVar ^ 586 * pVar ^ 58 + cVar ^ 400 * pVar ^ 182) * aVar ^ 95

private noncomputable def displayedPart8 : MvPolynomial (Fin 3) ℤ :=
  (cVar ^ 1632 * pVar ^ 90 + cVar ^ 712 * pVar ^ 46 + cVar ^ 206 * pVar ^ 66) * aVar ^ 96 +
  (cVar ^ 5215 * pVar ^ 96 + cVar ^ 778 * pVar ^ 75) * aVar ^ 97 +
  cVar ^ 272 * pVar ^ 86 * aVar ^ 99 +
  cVar ^ 401 * pVar ^ 93 * aVar ^ 100

/-- The explicit $145$-term polynomial displayed in the Lemma, grouped by powers of $a$. -/
noncomputable def displayedWeightEnumerator : MvPolynomial (Fin 3) ℤ :=
  (displayedPart1 + displayedPart2 + displayedPart3 + displayedPart4) +
    (displayedPart5 + displayedPart6 + displayedPart7 + displayedPart8)

private lemma fellowWeightTriples_eq_map :
    fellowWeightTriples = amsFellowStatsList.map fun t ↦ (t.2.2.1, t.2.2.2.1, t.2.2.2.2) := by
  simp only [fellowWeightTriples, amsFellowStatsList, fellowTriplesA, fellowTriplesB,
    fellowTriplesC, List.map_append]

private lemma fellowWeightTriples_eq_ofFn :
    fellowWeightTriples =
      List.ofFn (fun i : Fin 145 ↦ (fellowAge i, fellowPublications i, fellowCitations i)) := by
  rw [fellowWeightTriples_eq_map]
  apply List.ext_getElem
  · rw [List.length_map, amsFellowStatsList_length, List.length_ofFn]
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_ofFn]
    rfl

private lemma weightEnumerator_eq_list_sum :
    weightEnumerator = (fellowWeightTriples.map weightMonomial).sum := by
  rw [fellowWeightTriples_eq_ofFn, List.map_ofFn, List.sum_ofFn]
  rfl

private lemma displayedPart1_eq : displayedPart1 = (dispTriples1.map weightMonomial).sum := by
  simp only [displayedPart1, dispTriples1, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, ← displayedMonomial_eq_weightMonomial, displayedMonomial]
  ring

private lemma displayedPart2_eq : displayedPart2 = (dispTriples2.map weightMonomial).sum := by
  simp only [displayedPart2, dispTriples2, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, ← displayedMonomial_eq_weightMonomial, displayedMonomial]
  ring

private lemma displayedPart3_eq : displayedPart3 = (dispTriples3.map weightMonomial).sum := by
  simp only [displayedPart3, dispTriples3, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, ← displayedMonomial_eq_weightMonomial, displayedMonomial]
  ring

private lemma displayedPart4_eq : displayedPart4 = (dispTriples4.map weightMonomial).sum := by
  simp only [displayedPart4, dispTriples4, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, ← displayedMonomial_eq_weightMonomial, displayedMonomial]
  ring

private lemma displayedPart5_eq : displayedPart5 = (dispTriples5.map weightMonomial).sum := by
  simp only [displayedPart5, dispTriples5, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, ← displayedMonomial_eq_weightMonomial, displayedMonomial]
  ring

private lemma displayedPart6_eq : displayedPart6 = (dispTriples6.map weightMonomial).sum := by
  simp only [displayedPart6, dispTriples6, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, ← displayedMonomial_eq_weightMonomial, displayedMonomial]
  ring

private lemma displayedPart7_eq : displayedPart7 = (dispTriples7.map weightMonomial).sum := by
  simp only [displayedPart7, dispTriples7, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, ← displayedMonomial_eq_weightMonomial, displayedMonomial]
  ring

private lemma displayedPart8_eq : displayedPart8 = (dispTriples8.map weightMonomial).sum := by
  simp only [displayedPart8, dispTriples8, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, ← displayedMonomial_eq_weightMonomial, displayedMonomial]
  ring

private lemma displayedWeightEnumerator_eq_list_sum :
    displayedWeightEnumerator = (displayedWeightTriples.map weightMonomial).sum := by
  simp only [displayedWeightEnumerator, displayedWeightTriples, List.map_append,
    List.sum_append, displayedPart1_eq, displayedPart2_eq, displayedPart3_eq,
    displayedPart4_eq, displayedPart5_eq, displayedPart6_eq, displayedPart7_eq,
    displayedPart8_eq]

private def leTriple (x y : ℕ × ℕ × ℕ) : Bool :=
  decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2 ≤ y.2.2))))

private def ltTriple (x y : ℕ × ℕ × ℕ) : Bool :=
  decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2 < y.2.2))))

private lemma ltTriple_irrefl (x : ℕ × ℕ × ℕ) : ltTriple x x = false := by
  simp [ltTriple]

private lemma ltTriple_trans {x y z : ℕ × ℕ × ℕ}
    (hxy : ltTriple x y = true) (hyz : ltTriple y z = true) : ltTriple x z = true := by
  simp only [ltTriple, decide_eq_true_eq] at hxy hyz ⊢
  omega

private def insertTriple (x : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [] => [x]
  | y :: ys => if leTriple x y then x :: y :: ys else y :: insertTriple x ys

private lemma insertTriple_perm (x : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) :
    (insertTriple x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertTriple]
  | cons y ys ih =>
    simp only [insertTriple]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private def sortSmall : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [] => []
  | x :: xs => insertTriple x (sortSmall xs)

private lemma sortSmall_perm (l : List (ℕ × ℕ × ℕ)) : (sortSmall l).Perm l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons x xs ih => exact (insertTriple_perm x (sortSmall xs)).trans (ih.cons x)

private def bucketLow (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  l.filter fun t ↦ decide (t.1 ≤ 82)

private def bucketMid (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  l.filter fun t ↦ decide (83 ≤ t.1 ∧ t.1 ≤ 88)

private def bucketHigh (l : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  l.filter fun t ↦ decide (89 ≤ t.1)

private lemma bucket_perm (l : List (ℕ × ℕ × ℕ)) :
    (bucketLow l ++ (bucketMid l ++ bucketHigh l)).Perm l := by
  induction l with
  | nil => simp [bucketLow, bucketMid, bucketHigh]
  | cons x xs ih =>
    by_cases h1 : x.1 ≤ 82
    · have h2 : ¬(83 ≤ x.1 ∧ x.1 ≤ 88) := by omega
      have h3 : ¬(89 ≤ x.1) := by omega
      simp only [bucketLow, bucketMid, bucketHigh, List.filter_cons, decide_eq_true h1,
        decide_eq_false h2, decide_eq_false h3, Bool.false_eq_true, ↓reduceIte,
        List.cons_append]
      exact ih.cons x
    · by_cases h2 : 83 ≤ x.1 ∧ x.1 ≤ 88
      · have h3 : ¬(89 ≤ x.1) := by omega
        simp only [bucketLow, bucketMid, bucketHigh, List.filter_cons, decide_eq_false h1,
          decide_eq_true h2, decide_eq_false h3, Bool.false_eq_true, ↓reduceIte,
          List.cons_append]
        exact List.perm_middle.trans (ih.cons x)
      · have h3 : 89 ≤ x.1 := by omega
        simp only [bucketLow, bucketMid, bucketHigh, List.filter_cons, decide_eq_false h1,
          decide_eq_false h2, decide_eq_true h3, Bool.false_eq_true, ↓reduceIte]
        have hm : (bucketLow xs ++ (bucketMid xs ++ x :: bucketHigh xs)).Perm
            (x :: (bucketLow xs ++ (bucketMid xs ++ bucketHigh xs))) := by
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.perm_middle
        exact hm.trans (ih.cons x)

private lemma bucketLow_append (l₁ l₂ : List (ℕ × ℕ × ℕ)) :
    bucketLow (l₁ ++ l₂) = bucketLow l₁ ++ bucketLow l₂ := by
  simp [bucketLow, List.filter_append]

private lemma bucketMid_append (l₁ l₂ : List (ℕ × ℕ × ℕ)) :
    bucketMid (l₁ ++ l₂) = bucketMid l₁ ++ bucketMid l₂ := by
  simp [bucketMid, List.filter_append]

private lemma bucketHigh_append (l₁ l₂ : List (ℕ × ℕ × ℕ)) :
    bucketHigh (l₁ ++ l₂) = bucketHigh l₁ ++ bucketHigh l₂ := by
  simp [bucketHigh, List.filter_append]

private lemma fellowBucketLow_perm_disp :
    (bucketLow fellowWeightTriples).Perm (bucketLow displayedWeightTriples) := by
  have h1 : sortSmall (bucketLow fellowTriplesA ++ (bucketLow fellowTriplesB ++
      bucketLow fellowTriplesC)) =
      sortSmall ((bucketLow dispTriples1 ++ bucketLow dispTriples2 ++ bucketLow dispTriples3 ++
        bucketLow dispTriples4) ++ (bucketLow dispTriples5 ++ bucketLow dispTriples6 ++
        bucketLow dispTriples7 ++ bucketLow dispTriples8)) := by decide
  have hp1 := sortSmall_perm (bucketLow fellowTriplesA ++ (bucketLow fellowTriplesB ++
    bucketLow fellowTriplesC))
  have hp2 := sortSmall_perm ((bucketLow dispTriples1 ++ bucketLow dispTriples2 ++
    bucketLow dispTriples3 ++ bucketLow dispTriples4) ++ (bucketLow dispTriples5 ++
    bucketLow dispTriples6 ++ bucketLow dispTriples7 ++ bucketLow dispTriples8))
  rw [h1] at hp1
  simpa only [fellowWeightTriples, displayedWeightTriples, bucketLow_append] using
    hp1.symm.trans hp2

private lemma fellowBucketMid_perm_disp :
    (bucketMid fellowWeightTriples).Perm (bucketMid displayedWeightTriples) := by
  have h1 : sortSmall (bucketMid fellowTriplesA ++ (bucketMid fellowTriplesB ++
      bucketMid fellowTriplesC)) =
      sortSmall ((bucketMid dispTriples1 ++ bucketMid dispTriples2 ++ bucketMid dispTriples3 ++
        bucketMid dispTriples4) ++ (bucketMid dispTriples5 ++ bucketMid dispTriples6 ++
        bucketMid dispTriples7 ++ bucketMid dispTriples8)) := by decide
  have hp1 := sortSmall_perm (bucketMid fellowTriplesA ++ (bucketMid fellowTriplesB ++
    bucketMid fellowTriplesC))
  have hp2 := sortSmall_perm ((bucketMid dispTriples1 ++ bucketMid dispTriples2 ++
    bucketMid dispTriples3 ++ bucketMid dispTriples4) ++ (bucketMid dispTriples5 ++
    bucketMid dispTriples6 ++ bucketMid dispTriples7 ++ bucketMid dispTriples8))
  rw [h1] at hp1
  simpa only [fellowWeightTriples, displayedWeightTriples, bucketMid_append] using
    hp1.symm.trans hp2

private lemma fellowBucketHigh_perm_disp :
    (bucketHigh fellowWeightTriples).Perm (bucketHigh displayedWeightTriples) := by
  have h1 : sortSmall (bucketHigh fellowTriplesA ++ (bucketHigh fellowTriplesB ++
      bucketHigh fellowTriplesC)) =
      sortSmall ((bucketHigh dispTriples1 ++ bucketHigh dispTriples2 ++ bucketHigh dispTriples3 ++
        bucketHigh dispTriples4) ++ (bucketHigh dispTriples5 ++ bucketHigh dispTriples6 ++
        bucketHigh dispTriples7 ++ bucketHigh dispTriples8)) := by decide
  have hp1 := sortSmall_perm (bucketHigh fellowTriplesA ++ (bucketHigh fellowTriplesB ++
    bucketHigh fellowTriplesC))
  have hp2 := sortSmall_perm ((bucketHigh dispTriples1 ++ bucketHigh dispTriples2 ++
    bucketHigh dispTriples3 ++ bucketHigh dispTriples4) ++ (bucketHigh dispTriples5 ++
    bucketHigh dispTriples6 ++ bucketHigh dispTriples7 ++ bucketHigh dispTriples8))
  rw [h1] at hp1
  simpa only [fellowWeightTriples, displayedWeightTriples, bucketHigh_append] using
    hp1.symm.trans hp2

private lemma fellowWeightTriples_perm_displayed :
    fellowWeightTriples.Perm displayedWeightTriples := by
  refine (bucket_perm fellowWeightTriples).symm.trans ?_
  refine (fellowBucketLow_perm_disp.append
    (fellowBucketMid_perm_disp.append fellowBucketHigh_perm_disp)).trans ?_
  exact bucket_perm displayedWeightTriples

/-- **Lemma (`arXiv:2209.15083v1`, lines 53--135)**: the weight-enumerator polynomial
$F(a, p, c)$ of the $145$ deceased AMS Fellows equals the displayed polynomial. -/
theorem weightEnumerator_eq_displayed : weightEnumerator = displayedWeightEnumerator := by
  rw [weightEnumerator_eq_list_sum, displayedWeightEnumerator_eq_list_sum]
  exact (fellowWeightTriples_perm_displayed.map weightMonomial).sum_eq

private theorem fellowTriplesA_len : fellowTriplesA.length = 50 := by decide
private theorem fellowTriplesB_len : fellowTriplesB.length = 50 := by decide
private theorem fellowTriplesC_len : fellowTriplesC.length = 45 := by decide

private theorem fellowWeightTriples_length : fellowWeightTriples.length = 145 := by
  simp [fellowWeightTriples, fellowTriplesA_len, fellowTriplesB_len, fellowTriplesC_len]

/-- Evaluating $F(a, p, c)$ at $(1, 1, 1)$ gives the total count $145$ of deceased fellows. -/
theorem eval_one_weightEnumerator : MvPolynomial.eval (fun _ ↦ (1 : ℤ)) weightEnumerator = 145 := by
  rw [weightEnumerator_eq_list_sum]
  have heval : ∀ l : List (ℕ × ℕ × ℕ),
      MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (l.map weightMonomial).sum = (l.length : ℤ) := by
    intro l
    induction l with
    | nil => simp
    | cons t ts ih => simp [weightMonomial, aVar, pVar, cVar, ih]; ring
  rw [heval, fellowWeightTriples_length]
  norm_num

private def isStrictIncTriplesAux : ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | prev, x :: xs => ltTriple prev x && isStrictIncTriplesAux x xs

private def isStrictIncTriples : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | x :: xs => isStrictIncTriplesAux x xs

private lemma nodup_of_isStrictIncTriplesAux {prev : ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ)}
    (h : isStrictIncTriplesAux prev l = true) :
    (∀ x ∈ l, ltTriple prev x = true) ∧ l.Nodup := by
  induction l generalizing prev with
  | nil => simp
  | cons x xs ih =>
    simp only [isStrictIncTriplesAux, Bool.and_eq_true] at h
    obtain ⟨hpx, hxs⟩ := h
    obtain ⟨hall, hnodup⟩ := ih hxs
    refine ⟨?_, List.nodup_cons.mpr ⟨fun hx ↦ ?_, hnodup⟩⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hpx
      · exact ltTriple_trans hpx (hall y hy')
    · have hfalse := ltTriple_irrefl x
      rw [hall x hx] at hfalse
      cases hfalse

private lemma nodup_of_isStrictIncTriples {l : List (ℕ × ℕ × ℕ)}
    (h : isStrictIncTriples l = true) : l.Nodup := by
  cases l with
  | nil => exact List.nodup_nil
  | cons x xs =>
    obtain ⟨hall, hnd⟩ := nodup_of_isStrictIncTriplesAux h
    refine List.nodup_cons.mpr ⟨fun hx ↦ ?_, hnd⟩
    have hfalse := ltTriple_irrefl x
    rw [hall x hx] at hfalse
    cases hfalse

private lemma fellowWeightTriples_nodup : fellowWeightTriples.Nodup := by
  have hlow_nd : (bucketLow fellowWeightTriples).Nodup := by
    have hinc : isStrictIncTriples (sortSmall (bucketLow fellowTriplesA ++
        (bucketLow fellowTriplesB ++ bucketLow fellowTriplesC))) = true := by decide
    simpa only [fellowWeightTriples, bucketLow_append] using
      ((sortSmall_perm _).nodup_iff).mp (nodup_of_isStrictIncTriples hinc)
  have hmid_nd : (bucketMid fellowWeightTriples).Nodup := by
    have hinc : isStrictIncTriples (sortSmall (bucketMid fellowTriplesA ++
        (bucketMid fellowTriplesB ++ bucketMid fellowTriplesC))) = true := by decide
    simpa only [fellowWeightTriples, bucketMid_append] using
      ((sortSmall_perm _).nodup_iff).mp (nodup_of_isStrictIncTriples hinc)
  have hhigh_nd : (bucketHigh fellowWeightTriples).Nodup := by
    have hinc : isStrictIncTriples (sortSmall (bucketHigh fellowTriplesA ++
        (bucketHigh fellowTriplesB ++ bucketHigh fellowTriplesC))) = true := by decide
    simpa only [fellowWeightTriples, bucketHigh_append] using
      ((sortSmall_perm _).nodup_iff).mp (nodup_of_isStrictIncTriples hinc)
  refine ((bucket_perm fellowWeightTriples).nodup_iff).mp ?_
  rw [List.nodup_append, List.nodup_append]
  refine ⟨hlow_nd, ⟨hmid_nd, hhigh_nd, ?_⟩, ?_⟩
  · intro x hx y hy rfl
    have hx' := (List.mem_filter.mp hx).2
    have hy' := (List.mem_filter.mp hy).2
    simp only [decide_eq_true_eq] at hx' hy'
    omega
  · intro x hx y hy rfl
    have hx' := (List.mem_filter.mp hx).2
    simp only [bucketMid, bucketHigh, List.mem_append, List.mem_filter,
      decide_eq_true_eq] at hx' hy
    rcases hy with hy1 | hy2 <;> omega

private noncomputable def tripleExp (t : ℕ × ℕ × ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 t.1 + Finsupp.single 1 t.2.1 + Finsupp.single 2 t.2.2

private lemma tripleExp_apply_zero (t : ℕ × ℕ × ℕ) : tripleExp t 0 = t.1 := by simp [tripleExp]
private lemma tripleExp_apply_one (t : ℕ × ℕ × ℕ) : tripleExp t 1 = t.2.1 := by simp [tripleExp]
private lemma tripleExp_apply_two (t : ℕ × ℕ × ℕ) : tripleExp t 2 = t.2.2 := by simp [tripleExp]

private lemma tripleExp_injective : Function.Injective tripleExp := by
  intro t₁ t₂ h
  have h0 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
  have h1 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
  have h2 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
  simp only [tripleExp_apply_zero, tripleExp_apply_one, tripleExp_apply_two] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

private lemma weightMonomial_eq_monomial (t : ℕ × ℕ × ℕ) :
    weightMonomial t = MvPolynomial.monomial (tripleExp t) (1 : ℤ) := by
  simp only [weightMonomial, aVar, pVar, cVar, tripleExp, X_pow_eq_monomial,
    monomial_mul_monomial, one_mul]

private lemma support_weightEnumerator :
    weightEnumerator.support = fellowWeightTriples.toFinset.image tripleExp := by
  rw [weightEnumerator_eq_list_sum]
  have hmap : fellowWeightTriples.map weightMonomial =
      fellowWeightTriples.map (fun t ↦ MvPolynomial.monomial (tripleExp t) (1 : ℤ)) :=
    List.map_congr_left fun t _ ↦ weightMonomial_eq_monomial t
  rw [hmap, ← List.sum_toFinset _ fellowWeightTriples_nodup]
  ext m
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.mem_image, List.mem_toFinset]
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    have hzero : ∀ t ∈ fellowWeightTriples,
        (if tripleExp t = m then (1 : ℤ) else 0) = 0 := by
      intro t ht
      rw [ite_eq_right]
      exact fun h ↦ absurd h (hnot t ht)
    apply hne
    exact Finset.sum_eq_zero fun t ht ↦ hzero t (List.mem_toFinset.mp ht)
  · rintro ⟨t, ht, rfl⟩
    rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ hne
      rw [ite_eq_right]
      exact fun h ↦ absurd (tripleExp_injective h) hne
    · intro hnot
      exact False.elim (hnot (List.mem_toFinset.mpr ht))

private def listSupAux {α : Type*} (f : α → ℕ) : List α → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => listSupAux f xs (max (f x) acc)

private lemma listSupAux_eq {α : Type*} [DecidableEq α] (f : α → ℕ) (l : List α) (acc : ℕ) :
    listSupAux f l acc = max (l.toFinset.sup f) acc := by
  induction l generalizing acc with
  | nil => simp [listSupAux]
  | cons x xs ih =>
    simp only [listSupAux, List.toFinset_cons, Finset.sup_insert, ih]
    omega

private lemma listSupAux_append {α : Type*} (f : α → ℕ) (l₁ l₂ : List α) (acc : ℕ) :
    listSupAux f (l₁ ++ l₂) acc = listSupAux f l₂ (listSupAux f l₁ acc) := by
  induction l₁ generalizing acc with
  | nil => simp [listSupAux]
  | cons x xs ih => simp [listSupAux, ih]

/-- The degree of $F(a, p, c)$ in the age variable $a$ is $100$. -/
theorem degreeOf_age_weightEnumerator : MvPolynomial.degreeOf 0 weightEnumerator = 100 := by
  rw [MvPolynomial.degreeOf_eq_sup, support_weightEnumerator, Finset.sup_image]
  simp only [Function.comp_def, tripleExp_apply_zero]
  have hA : listSupAux (fun t : ℕ × ℕ × ℕ ↦ t.1) fellowTriplesA 0 = 100 := by decide
  have hB : listSupAux (fun t : ℕ × ℕ × ℕ ↦ t.1) fellowTriplesB 100 = 100 := by decide
  have hC : listSupAux (fun t : ℕ × ℕ × ℕ ↦ t.1) fellowTriplesC 100 = 100 := by decide
  have hsup : listSupAux (fun t : ℕ × ℕ × ℕ ↦ t.1) fellowWeightTriples 0 = 100 := by
    simp only [fellowWeightTriples, listSupAux_append, hA, hB, hC]
  rwa [listSupAux_eq, Nat.max_zero] at hsup

/-- The degree of $F(a, p, c)$ in the publication variable $p$ is $453$. -/
theorem degreeOf_publications_weightEnumerator :
    MvPolynomial.degreeOf 1 weightEnumerator = 453 := by
  rw [MvPolynomial.degreeOf_eq_sup, support_weightEnumerator, Finset.sup_image]
  simp only [Function.comp_def, tripleExp_apply_one]
  have hA : listSupAux (fun t : ℕ × ℕ × ℕ ↦ t.2.1) fellowTriplesA 0 = 321 := by decide
  have hB : listSupAux (fun t : ℕ × ℕ × ℕ ↦ t.2.1) fellowTriplesB 321 = 363 := by decide
  have hC : listSupAux (fun t : ℕ × ℕ × ℕ ↦ t.2.1) fellowTriplesC 363 = 453 := by decide
  have hsup : listSupAux (fun t : ℕ × ℕ × ℕ ↦ t.2.1) fellowWeightTriples 0 = 453 := by
    simp only [fellowWeightTriples, listSupAux_append, hA, hB, hC]
  rwa [listSupAux_eq, Nat.max_zero] at hsup

/-- The degree of $F(a, p, c)$ in the citation variable $c$ is $27492$. -/
theorem degreeOf_citations_weightEnumerator :
    MvPolynomial.degreeOf 2 weightEnumerator = 27492 := by
  rw [MvPolynomial.degreeOf_eq_sup, support_weightEnumerator, Finset.sup_image]
  simp only [Function.comp_def, tripleExp_apply_two]
  have hA : listSupAux (fun t : ℕ × ℕ × ℕ ↦ t.2.2) fellowTriplesA 0 = 17621 := by decide
  have hB : listSupAux (fun t : ℕ × ℕ × ℕ ↦ t.2.2) fellowTriplesB 17621 = 27492 := by decide
  have hC : listSupAux (fun t : ℕ × ℕ × ℕ ↦ t.2.2) fellowTriplesC 27492 = 27492 := by decide
  have hsup : listSupAux (fun t : ℕ × ℕ × ℕ ↦ t.2.2) fellowWeightTriples 0 = 27492 := by
    simp only [fellowWeightTriples, listSupAux_append, hA, hB, hC]
  rwa [listSupAux_eq, Nat.max_zero] at hsup

/-- Complete statement of the paper's Lemma (`arXiv:2209.15083v1`, lines 53--135): the
weight-enumerator $F(a, p, c)$ equals the displayed $145$-term polynomial, evaluates to
$145$ at $(1, 1, 1)$, and has partial degrees $100$, $453$, and $27492$. -/
theorem amsFellows_weightEnumerator_lemma :
    weightEnumerator = displayedWeightEnumerator ∧
      MvPolynomial.eval (fun _ ↦ (1 : ℤ)) weightEnumerator = 145 ∧
      MvPolynomial.degreeOf 0 weightEnumerator = 100 ∧
      MvPolynomial.degreeOf 1 weightEnumerator = 453 ∧
      MvPolynomial.degreeOf 2 weightEnumerator = 27492 :=
  ⟨weightEnumerator_eq_displayed, eval_one_weightEnumerator, degreeOf_age_weightEnumerator,
    degreeOf_publications_weightEnumerator, degreeOf_citations_weightEnumerator⟩

/-- Normalized probability generating function $f(a, p, c) = F(a, p, c) / 145$ of the $145$
deceased AMS Fellows (`arXiv:2209.15083v1`, line 140). -/
@[expose]
noncomputable def fellowPGF (a p c : ℝ) : ℝ :=
  trivariatePowerGeneratingFunction fellowAgeReal fellowPublicationsReal fellowCitationsReal a p c

/-- Unfolding lemma for `Papers.«arxiv-2209.15083».fellowPGF`. -/
lemma fellowPGF_def :
    fellowPGF =
      trivariatePowerGeneratingFunction fellowAgeReal fellowPublicationsReal fellowCitationsReal :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2209.15083».fellowPGF`. -/
@[simp]
lemma fellowPGF_apply (a p c : ℝ) :
    fellowPGF a p c =
      trivariatePowerGeneratingFunction fellowAgeReal fellowPublicationsReal fellowCitationsReal
        a p c :=
  rfl

/-- For $a, p, c \in \mathbb{R}$, $f(a, p, c)$ equals the real evaluation of $F(a, p, c)$
divided by $145$. -/
theorem fellowPGF_eq_eval_weightEnumerator_div (a p c : ℝ) :
    fellowPGF a p c =
      MvPolynomial.eval (![a, p, c] : Fin 3 → ℝ)
        (MvPolynomial.map (Int.castRingHom ℝ) weightEnumerator) / 145 := by
  simp only [fellowPGF_apply, trivariatePowerGeneratingFunction_apply, weightEnumerator,
    weightMonomial, aVar, pVar, cVar, map_sum, map_mul, map_pow, MvPolynomial.map_X,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Real.rpow_natCast, fellowAgeReal, fellowPublicationsReal,
    fellowCitationsReal, Fintype.card_fin]
  norm_num

end Papers.arxiv_2209_15083

