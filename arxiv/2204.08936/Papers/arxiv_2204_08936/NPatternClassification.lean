module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "On
   Permutations Avoiding Partially Ordered Patterns Defined by Bipartite Graphs",
   arXiv:2204.08936, https://arxiv.org/abs/2204.08936, DOI: https://doi.org/10.37236/11199.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08936.NPatternClassOne2143
public import Papers.arxiv_2204_08936.NPatternClassOne1234
public import Papers.arxiv_2204_08936.NPatternClassOne1324
public import Papers.arxiv_2204_08936.NPatternClassOne1432
public import Papers.arxiv_2204_08936.NPatternClassTwo3124
public import Papers.arxiv_2204_08936.NPatternClassTwo1423
public import Papers.arxiv_2204_08936.NPatternClassThree3142
public import Papers.arxiv_2204_08936.CompleteBipartiteGapOne
public import Papers.arxiv_2204_08936.ExceptionalPopTheorem

/-!
# Complete Classification of N-Patterns and Length-5 Bipartite Separation

Complete Table 1 Wilf-equivalence classification across all `24` N-patterns into the three disjoint
classes of sizes `14`, `8`, and `2`, pairwise non-Wilf-equivalence via `n = 5` counts
(`59 ≠ 60 ≠ 61`), and separation between the generic and exceptional length-`5` complete bipartite
POPs (`2376 ≠ 2364` at `n = 7`) for Sergey Kitaev and Artem Pyatkin, *On permutations avoiding
partially ordered patterns defined by bipartite graphs* (`arXiv:2204.08936`,
`main.tex`), formalized under standard Lean axioms.

## Main declarations

- `isWilfEquivalent_nWord1423_nWord3124`: Wilf-equivalence of the two class-2 orbit representatives
  `nPattern nWord1423` and `nPattern nWord3124`.
- `isWilfEquivalent_nWord2134_of_classOne`, `avoidCount_of_classOne`, `avoidOgf_of_classOne`:
  complete avoidance count, OGF, and Wilf-equivalence for all `14` N-words in Wilf-class 1.
- `isWilfEquivalent_nWord3124_of_classTwo`, `avoidCount_of_classTwo`, `avoidOgf_of_classTwo`:
  complete avoidance count, OGF, and Wilf-equivalence for all `8` N-words in Wilf-class 2.
- `isWilfEquivalent_nWord3142_of_classThree`, `avoidOgf_of_classThree`: complete OGF and
  Wilf-equivalence for the `2` N-words in Wilf-class 3.
- `isWilfEquivalent_nPattern_iff`, `exists_unique_wilfClass_rep_of_isNPattern`: exact
  if-and-only-if classification of Wilf-equivalence across all `24` N-patterns (Table 1).
- `not_isWilfEquivalent_completeBipartite_five_generic_exceptional`: proof that no generic
  length-`5` complete bipartite POP with `|A| = 2` is Wilf-equivalent to `exceptionalPop14` or
  `exceptionalPop25`.
- `witness_nPattern_classification_joint`: intended-domain joint witness.

## Source correspondence

Corresponds to Section 2 (lines 273–275) and Section 3 (, Table 1
, lines 477–846) of `main.tex`
(`arXiv:2204.08936`).

## Formalization Notes

None in this module; see `NPatternClassTwo3124.lean` and `NPatternClassTwo1423.lean` for the
`n = 2` boundary disproofs of Theorems 3.2 and 3.7 and `CompleteBipartiteExtreme.lean` for the
`k = 2, 3` reduced-OGF counterexamples of Theorem 1.2.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section ClassTwoEquivalence

/-- Non-trivial Wilf-equivalence between `nPattern nWord1423` and `nPattern nWord3124`. -/
theorem isWilfEquivalent_nWord1423_nWord3124 :
    (nPattern nWord1423).IsWilfEquivalent (nPattern nWord3124) := by
  rw [isWilfEquivalent_def]
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [avoidCount_nWord1423 hn, avoidCount_nWord3124 hn]

end ClassTwoEquivalence

section UniversalTableOneClassification

/-- Every N-word in Wilf-class 1 defines an N-pattern Wilf-equivalent to `nPattern nWord2134`. -/
theorem isWilfEquivalent_nWord2134_of_classOne {w : Equiv.Perm (Fin 4)}
    (hw : nPatternWilfClass w = .classOne) :
    (nPattern w).IsWilfEquivalent (nPattern nWord2134) := by
  rcases (nPatternWilfClass_eq_classOne_iff w).mp hw with ⟨r, hr, hmem⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact isWilfEquivalent_of_mem_nWordOrbit hmem
  · exact (isWilfEquivalent_of_mem_nWordOrbit hmem).trans isWilfEquivalent_nWord2143_nWord2134
  · exact (isWilfEquivalent_of_mem_nWordOrbit hmem).trans isWilfEquivalent_nWord1234_nWord2134
  · exact (isWilfEquivalent_of_mem_nWordOrbit hmem).trans isWilfEquivalent_nWord1324_nWord2134
  · exact (isWilfEquivalent_of_mem_nWordOrbit hmem).trans isWilfEquivalent_nWord1432_nWord2134

/-- Closed-form avoidance count `(3 ^ n + 3 - 2 * n) / 4` for every N-word in Wilf-class 1. -/
theorem avoidCount_of_classOne {w : Equiv.Perm (Fin 4)}
    (hw : nPatternWilfClass w = .classOne) (n : ℕ) :
    (nPattern w).avoidCount n = (3 ^ n + 3 - 2 * n) / 4 := by
  rw [(isWilfEquivalent_def _ _).mp (isWilfEquivalent_nWord2134_of_classOne hw) n,
    avoidCount_nWord2134]

/-- Rational ordinary generating function `(1 - 2 X)^2 * ((1 - 3 X) (1 - X)^2)⁻¹` for every
N-word in Wilf-class 1. -/
theorem avoidOgf_of_classOne {w : Equiv.Perm (Fin 4)}
    (hw : nPatternWilfClass w = .classOne) :
    (nPattern w).avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 * ((1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2)⁻¹ := by
  rw [(isWilfEquivalent_iff_avoidOgf_eq _ _).mp (isWilfEquivalent_nWord2134_of_classOne hw),
    avoidOgf_nWord2134]

/-- Every N-word in Wilf-class 2 defines an N-pattern Wilf-equivalent to `nPattern nWord3124`. -/
theorem isWilfEquivalent_nWord3124_of_classTwo {w : Equiv.Perm (Fin 4)}
    (hw : nPatternWilfClass w = .classTwo) :
    (nPattern w).IsWilfEquivalent (nPattern nWord3124) := by
  rcases (nPatternWilfClass_eq_classTwo_iff w).mp hw with ⟨r, hr, hmem⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact isWilfEquivalent_of_mem_nWordOrbit hmem
  · exact (isWilfEquivalent_of_mem_nWordOrbit hmem).trans isWilfEquivalent_nWord1423_nWord3124

/-- Closed-form binomial sum `∑_{i=0}^{n-1} C(n + 2i - 1, 3i)` (`n ≥ 1`) for every N-word in
Wilf-class 2. -/
theorem avoidCount_of_classTwo {w : Equiv.Perm (Fin 4)}
    (hw : nPatternWilfClass w = .classTwo) {n : ℕ} (hn : 1 ≤ n) :
    (nPattern w).avoidCount n = ∑ i ∈ Finset.range n, (n + 2 * i - 1).choose (3 * i) := by
  rw [(isWilfEquivalent_def _ _).mp (isWilfEquivalent_nWord3124_of_classTwo hw) n,
    avoidCount_nWord3124 hn]

/-- Rational ordinary generating function `(1 - 3 X + X^2) * (1 - 4 X + 3 X^2 - X^3)⁻¹` for
every N-word in Wilf-class 2. -/
theorem avoidOgf_of_classTwo {w : Equiv.Perm (Fin 4)}
    (hw : nPatternWilfClass w = .classTwo) :
    (nPattern w).avoidOgf =
      (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) *
        (1 - 4 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3)⁻¹ := by
  rw [(isWilfEquivalent_iff_avoidOgf_eq _ _).mp (isWilfEquivalent_nWord3124_of_classTwo hw),
    avoidOgf_nWord3124]

/-- Every N-word in Wilf-class 3 defines an N-pattern Wilf-equivalent to `nPattern nWord3142`. -/
theorem isWilfEquivalent_nWord3142_of_classThree {w : Equiv.Perm (Fin 4)}
    (hw : nPatternWilfClass w = .classThree) :
    (nPattern w).IsWilfEquivalent (nPattern nWord3142) := by
  rcases (nPatternWilfClass_eq_classThree_iff w).mp hw with ⟨r, hr, hmem⟩
  rw [Finset.mem_singleton] at hr
  subst hr
  exact isWilfEquivalent_of_mem_nWordOrbit hmem

/-- Rational ordinary generating function `(1 - 2 X - 2 X^2) * (1 - 3 X - X^2 + X^3)⁻¹` for
every N-word in Wilf-class 3. -/
theorem avoidOgf_of_classThree {w : Equiv.Perm (Fin 4)}
    (hw : nPatternWilfClass w = .classThree) :
    (nPattern w).avoidOgf =
      (1 - 2 * PowerSeries.X - 2 * PowerSeries.X ^ 2) *
        (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3)⁻¹ := by
  rw [(isWilfEquivalent_iff_avoidOgf_eq _ _).mp (isWilfEquivalent_nWord3142_of_classThree hw),
    avoidOgf_nWord3142]

end UniversalTableOneClassification

section PairwiseSeparationAndMainTheorem

/-- Every N-pattern in Wilf-class 1 has length-`5` avoidance count `59`. -/
theorem avoidCount_five_of_classOne {w : Equiv.Perm (Fin 4)}
    (hw : nPatternWilfClass w = .classOne) : (nPattern w).avoidCount 5 = 59 := by
  rw [(isWilfEquivalent_def _ _).mp (isWilfEquivalent_nWord2134_of_classOne hw) 5,
    avoidCount_nWord2134]; decide

/-- Every N-pattern in Wilf-class 2 has length-`5` avoidance count `60`. -/
theorem avoidCount_five_of_classTwo {w : Equiv.Perm (Fin 4)}
    (hw : nPatternWilfClass w = .classTwo) : (nPattern w).avoidCount 5 = 60 := by
  rw [(isWilfEquivalent_def _ _).mp (isWilfEquivalent_nWord3124_of_classTwo hw) 5,
    avoidCount_nWord3124_init.2.2.2.2.2]

/-- Every N-pattern in Wilf-class 3 has length-`5` avoidance count `61`. -/
theorem avoidCount_five_of_classThree {w : Equiv.Perm (Fin 4)}
    (hw : nPatternWilfClass w = .classThree) : (nPattern w).avoidCount 5 = 61 := by
  rw [(isWilfEquivalent_def _ _).mp (isWilfEquivalent_nWord3142_of_classThree hw) 5,
    avoidCount_nWord3142_init.2.2.2.2.2]

/-- Wilf-class 1 (`2134`, `a(5) = 59`) and Wilf-class 2 (`3124`, `a(5) = 60`) are not
Wilf-equivalent. -/
theorem not_isWilfEquivalent_nWord2134_nWord3124 :
    ¬ (nPattern nWord2134).IsWilfEquivalent (nPattern nWord3124) := by
  intro heq
  have h5 := (isWilfEquivalent_def _ _).mp heq 5
  have h1 : (nPattern nWord2134).avoidCount 5 = 59 := avoidCount_five_of_classOne (by decide)
  have h2 : (nPattern nWord3124).avoidCount 5 = 60 := avoidCount_nWord3124_init.2.2.2.2.2
  omega

/-- Wilf-class 1 (`2134`, `a(5) = 59`) and Wilf-class 3 (`3142`, `a(5) = 61`) are not
Wilf-equivalent. -/
theorem not_isWilfEquivalent_nWord2134_nWord3142 :
    ¬ (nPattern nWord2134).IsWilfEquivalent (nPattern nWord3142) := by
  intro heq
  have h5 := (isWilfEquivalent_def _ _).mp heq 5
  have h1 : (nPattern nWord2134).avoidCount 5 = 59 := avoidCount_five_of_classOne (by decide)
  have h3 : (nPattern nWord3142).avoidCount 5 = 61 := avoidCount_nWord3142_init.2.2.2.2.2
  omega

/-- Wilf-class 2 (`3124`, `a(5) = 60`) and Wilf-class 3 (`3142`, `a(5) = 61`) are not
Wilf-equivalent. -/
theorem not_isWilfEquivalent_nWord3124_nWord3142 :
    ¬ (nPattern nWord3124).IsWilfEquivalent (nPattern nWord3142) := by
  intro heq
  have h5 := (isWilfEquivalent_def _ _).mp heq 5
  have h2 : (nPattern nWord3124).avoidCount 5 = 60 := avoidCount_nWord3124_init.2.2.2.2.2
  have h3 : (nPattern nWord3142).avoidCount 5 = 61 := avoidCount_nWord3142_init.2.2.2.2.2
  omega

/-- Exact Wilf-equivalence classification for N-patterns (Table 1): two N-patterns `nPattern u` and
`nPattern v` are Wilf-equivalent iff `u` and `v` lie in the same class `nPatternWilfClass`. -/
theorem isWilfEquivalent_nPattern_iff (u v : Equiv.Perm (Fin 4)) :
    (nPattern u).IsWilfEquivalent (nPattern v) ↔ nPatternWilfClass u = nPatternWilfClass v := by
  constructor
  · intro huv
    have h5 := (isWilfEquivalent_def _ _).mp huv 5
    cases hu : nPatternWilfClass u <;> cases hv : nPatternWilfClass v
    · rfl
    · have h1 := avoidCount_five_of_classOne hu
      have h2 := avoidCount_five_of_classTwo hv
      omega
    · have h1 := avoidCount_five_of_classOne hu
      have h3 := avoidCount_five_of_classThree hv
      omega
    · have h2 := avoidCount_five_of_classTwo hu
      have h1 := avoidCount_five_of_classOne hv
      omega
    · rfl
    · have h2 := avoidCount_five_of_classTwo hu
      have h3 := avoidCount_five_of_classThree hv
      omega
    · have h3 := avoidCount_five_of_classThree hu
      have h1 := avoidCount_five_of_classOne hv
      omega
    · have h3 := avoidCount_five_of_classThree hu
      have h2 := avoidCount_five_of_classTwo hv
      omega
    · rfl
  · intro heq
    cases hu : nPatternWilfClass u with
    | classOne =>
      have hv : nPatternWilfClass v = .classOne := heq.symm.trans hu
      exact (isWilfEquivalent_nWord2134_of_classOne hu).trans
        (isWilfEquivalent_nWord2134_of_classOne hv).symm
    | classTwo =>
      have hv : nPatternWilfClass v = .classTwo := heq.symm.trans hu
      exact (isWilfEquivalent_nWord3124_of_classTwo hu).trans
        (isWilfEquivalent_nWord3124_of_classTwo hv).symm
    | classThree =>
      have hv : nPatternWilfClass v = .classThree := heq.symm.trans hu
      exact (isWilfEquivalent_nWord3142_of_classThree hu).trans
        (isWilfEquivalent_nWord3142_of_classThree hv).symm

/-- Every N-pattern `p` (`IsNPattern p`) is Wilf-equivalent to a unique representative among the
three canonical class representatives `{nPattern nWord2134, nPattern nWord3124,
nPattern nWord3142}`, partitioning all `24` N-patterns into classes of sizes `14`, `8`, and `2`. -/
theorem exists_unique_wilfClass_rep_of_isNPattern {p : PosetPattern} (hp : IsNPattern p) :
    ∃! c : NPatternWilfClass,
      match c with
      | .classOne => p.IsWilfEquivalent (nPattern nWord2134)
      | .classTwo => p.IsWilfEquivalent (nPattern nWord3124)
      | .classThree => p.IsWilfEquivalent (nPattern nWord3142) := by
  rw [isNPattern_def] at hp
  rcases hp with ⟨w, rfl⟩
  refine ⟨nPatternWilfClass w, ?_, fun c hc ↦ ?_⟩
  · cases hw : nPatternWilfClass w with
    | classOne => exact isWilfEquivalent_nWord2134_of_classOne hw
    | classTwo => exact isWilfEquivalent_nWord3124_of_classTwo hw
    | classThree => exact isWilfEquivalent_nWord3142_of_classThree hw
  · cases c with
    | classOne =>
      exact (((isWilfEquivalent_nPattern_iff w nWord2134).mp hc).trans
        (by decide : nPatternWilfClass nWord2134 = .classOne)).symm
    | classTwo =>
      exact (((isWilfEquivalent_nPattern_iff w nWord3124).mp hc).trans
        (by decide : nPatternWilfClass nWord3124 = .classTwo)).symm
    | classThree =>
      exact (((isWilfEquivalent_nPattern_iff w nWord3142).mp hc).trans
        (by decide : nPatternWilfClass nWord3142 = .classThree)).symm

end PairwiseSeparationAndMainTheorem

section LengthFiveCompleteBipartiteSeparation

/-- Every generic complete bipartite POP of length `5` with `|A| = 2` (`A ∉ { {0, 3}, {1, 4} }`)
is not Wilf-equivalent to the exceptional POPs `exceptionalPop14` and `exceptionalPop25`
(`2376 ≠ 2364` at `n = 7`). -/
theorem not_isWilfEquivalent_completeBipartite_five_generic_exceptional
    {A : Finset (Fin 5)} (hA : A.card = 2) (h03 : A ≠ {0, 3}) (h14 : A ≠ {1, 4}) :
    ¬ (completeBipartite 5 (by decide) A).IsWilfEquivalent exceptionalPop14 ∧
      ¬ (completeBipartite 5 (by decide) A).IsWilfEquivalent exceptionalPop25 := by
  have hgen := avoidCount_completeBipartite_five_card_two_generic_initial hA h03 h14
  have h7 : (completeBipartite 5 (by decide) A).avoidCount 7 = 2376 := by
    have hmem := congrArg (fun xs ↦ xs[7]?) hgen
    simpa using hmem
  have he14 : exceptionalPop14.avoidCount 7 = 2364 := avoidCount_exceptionalPop14_seven
  have he25 : exceptionalPop25.avoidCount 7 = 2364 :=
    avoidCount_exceptionalPop25_init.2.2.2.2.2.2.2.1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := (isWilfEquivalent_def _ _).mp h 7; omega
  · have := (isWilfEquivalent_def _ _).mp h 7; omega

end LengthFiveCompleteBipartiteSeparation

section Witnesses

/-- Intended-domain joint non-vacuity and classification witness tying together all `24`
N-patterns, the three distinct Wilf-equivalence classes (`14 + 8 + 2 = 24`, separated at `n = 5` by
`59 ≠ 60 ≠ 61`), non-trivial cross-row equivalences, and length-`5` complete bipartite separation
(`2376 ≠ 2364` at `n = 7`). -/
theorem witness_nPattern_classification_joint :
    (Finset.univ.filter fun w : Equiv.Perm (Fin 4) ↦ nPatternWilfClass w = .classOne).card = 14 ∧
      (Finset.univ.filter fun w : Equiv.Perm (Fin 4) ↦ nPatternWilfClass w = .classTwo).card = 8 ∧
      (Finset.univ.filter fun w : Equiv.Perm (Fin 4) ↦ nPatternWilfClass w = .classThree).card =
        2 ∧
      (nPattern nWord1432).IsWilfEquivalent (nPattern nWord2134) ∧
      (nPattern nWord1423).IsWilfEquivalent (nPattern nWord3124) ∧
      ¬ (nPattern nWord2134).IsWilfEquivalent (nPattern nWord3124) ∧
      ¬ (nPattern nWord2134).IsWilfEquivalent (nPattern nWord3142) ∧
      ¬ (nPattern nWord3124).IsWilfEquivalent (nPattern nWord3142) ∧
      ¬ (completeBipartite 5 (by decide) {0, 1}).IsWilfEquivalent exceptionalPop14 :=
  ⟨card_filter_nPatternWilfClass_classOne, card_filter_nPatternWilfClass_classTwo,
    card_filter_nPatternWilfClass_classThree, isWilfEquivalent_nWord1432_nWord2134,
    isWilfEquivalent_nWord1423_nWord3124, not_isWilfEquivalent_nWord2134_nWord3124,
    not_isWilfEquivalent_nWord2134_nWord3142, not_isWilfEquivalent_nWord3124_nWord3142,
    (not_isWilfEquivalent_completeBipartite_five_generic_exceptional
      (A := {0, 1}) (by decide) (by decide) (by decide)).1⟩

end Witnesses

end Papers.arxiv_2204_08936
