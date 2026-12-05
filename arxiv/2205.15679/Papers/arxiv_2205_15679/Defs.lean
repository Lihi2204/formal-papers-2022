module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilio De Santis, Fabio Spizzichino,
   "Existence and construction of voting situations concordant with ranking patterns",
   arXiv:2205.15679v1, https://arxiv.org/abs/2205.15679v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ranking Patterns, Voting Situations, and Concordance

Foundational definitions and preliminary results from Sections 2 and 3 of Emilio De Santis and
Fabio Spizzichino, *Existence and construction of voting situations concordant with ranking
patterns* (`arXiv:2205.15679`).

## Main declarations

* `IsRankingFunction`, `IsStrictRankingFunction`, `RankingPattern`, `RankingPattern.IsStrict`:
  ranking functions and (strict) ranking patterns over `Fin m`.
* `VotingSituation`, `totalVoters`, `isWinnerIn`, `votes`, `IsQConcordant`: voting situations,
  plurality vote counts, and `q`-concordance.
* `IsNoTie`, `permEvent`, `permProb`, `winEvent`, `winProb`, `IsPConcordant`: multivariate
  no-tie random variables, permutation and winning probabilities, and `p`-concordance.
* `winProb_eq_sum_permProb`, `existsUnique_isPConcordant`: determination of winning probabilities
  from permutation probabilities and uniqueness of the `p`-concordant ranking pattern.
* `votingPMF`, `votingMeasure`, `discreteRV`, `permProb_votingMeasure`, `winProb_votingMeasure`,
  `isPConcordant_iff_isQConcordant`: the discrete probability model associated to a voting
  situation and equivalence between `p`-concordance and `q`-concordance.
* `smulVS`, `shiftVS`, `addVS`, `isQConcordant_smulVS`, `isQConcordant_shiftVS`, `votes_addVS`:
  operations on voting situations and their concordance preservation properties.

## Source correspondence

* `IsRankingFunction`, `IsStrictRankingFunction`: Definition `RankFunctns` (`main.tex:376-390`).
* `RankingPattern`, `RankingPattern.IsStrict`: Definition `RankPattExdef1` (`main.tex:392-400`).
* `IsPConcordant`: Definition `def2` (`main.tex:405-419`).
* `winProb_eq_sum_permProb`: Remark `RemADetermined` (`main.tex:333-337`).
* `IsQConcordant`: Definition `AnalogDefinition` (`main.tex:470-482`).
* `winProb_votingMeasure`: Proposition `BasicEq` (`main.tex:570-577`).
* `isPConcordant_iff_isQConcordant`: Proposition `EquivConcorda` (`main.tex:594-603`).
* `isQConcordant_smulVS`, `isQConcordant_shiftVS`: Proposition `trasforma` (`main.tex:706-742`).
* `votes_addVS`: Proposition `prop+` (`main.tex:747-750`).
-/

@[expose] public section

namespace Papers.arxiv_2205_15679

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal

/-! ### Ranking functions and ranking patterns -/

/-- A function `f : A → ℕ` on a candidate subset `A ⊆ Fin m` is a ranking function if every value
lies in `{1, ..., |A|}` and equals `1` plus the number of elements in `A` whose value lies in
`{1, ..., f i - 1}`. -/
def IsRankingFunction {m : ℕ} (A : Finset (Fin m)) (f : A → ℕ) : Prop :=
  (∀ i : A, 1 ≤ f i ∧ f i ≤ A.card) ∧
  ∀ i : A, f i = 1 + ∑ j : A, if f j ∈ Finset.Icc 1 (f i - 1) then 1 else 0

/-- Unfolding lemma for `IsRankingFunction`. -/
theorem isRankingFunction_def {m : ℕ} (A : Finset (Fin m)) (f : A → ℕ) :
    IsRankingFunction A f ↔
      (∀ i : A, 1 ≤ f i ∧ f i ≤ A.card) ∧
      ∀ i : A, f i = 1 + ∑ j : A, if f j ∈ Finset.Icc 1 (f i - 1) then 1 else 0 :=
  Iff.rfl

/-- Equivalent characterization of a ranking function: `f i` equals `1` plus the number of
elements `j ∈ A` strictly preceding `i` (`f j < f i`). -/
theorem isRankingFunction_iff_card_lt {m : ℕ} (A : Finset (Fin m)) (f : A → ℕ) :
    IsRankingFunction A f ↔
      ∀ i : A, f i = 1 + (Finset.univ.filter (fun j : A ↦ f j < f i)).card := by
  constructor
  · rintro ⟨hbnd, hsum⟩ i
    conv_lhs => rw [hsum i]
    rw [Finset.card_filter]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji := (hbnd j).1
    have hii := (hbnd i).1
    have hiff : f j ∈ Finset.Icc 1 (f i - 1) ↔ f j < f i := by
      simp only [Finset.mem_Icc]
      omega
    simp only [hiff]
  · intro hcard
    have hone : ∀ i : A, 1 ≤ f i := fun i ↦ by
      rw [hcard i]; omega
    have hle : ∀ i : A, f i ≤ A.card := fun i ↦ by
      rw [hcard i]
      have hss : Finset.univ.filter (fun j : A ↦ f j < f i) ⊆ Finset.univ.erase i := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
        exact ⟨fun hji ↦ by subst hji; exact lt_irrefl _ hj, trivial⟩
      have hc := Finset.card_le_card hss
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_coe] at hc
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨i.1, i.2⟩
      omega
    refine ⟨fun i ↦ ⟨hone i, hle i⟩, fun i ↦ ?_⟩
    conv_lhs => rw [hcard i]
    rw [Finset.card_filter]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji := hone j
    have hii := hone i
    have hiff : f j < f i ↔ f j ∈ Finset.Icc 1 (f i - 1) := by
      simp only [Finset.mem_Icc]
      omega
    simp only [hiff]

/-- Every value of a ranking function is at least `1`. -/
theorem IsRankingFunction.one_le {m : ℕ} {A : Finset (Fin m)} {f : A → ℕ}
    (hf : IsRankingFunction A f) (i : A) : 1 ≤ f i :=
  (hf.1 i).1

/-- Every value of a ranking function is at most `A.card`. -/
theorem IsRankingFunction.le_card {m : ℕ} {A : Finset (Fin m)} {f : A → ℕ}
    (hf : IsRankingFunction A f) (i : A) : f i ≤ A.card :=
  (hf.1 i).2

/-- A ranking function equals `1` plus the cardinality of the set of strictly lower-ranked
elements. -/
theorem IsRankingFunction.eq_one_add_card_lt {m : ℕ} {A : Finset (Fin m)} {f : A → ℕ}
    (hf : IsRankingFunction A f) (i : A) :
    f i = 1 + (Finset.univ.filter (fun j : A ↦ f j < f i)).card :=
  (isRankingFunction_iff_card_lt A f).mp hf i

/-- A ranking function is strict if all values are distinct (i.e. it is injective). -/
def IsStrictRankingFunction {m : ℕ} (A : Finset (Fin m)) (f : A → ℕ) : Prop :=
  IsRankingFunction A f ∧ Function.Injective f

/-- A strict ranking function is equivalent to an injective map from `A` into `{1, ..., |A|}`. -/
theorem isStrictRankingFunction_iff_inj_bounds {m : ℕ} (A : Finset (Fin m)) (f : A → ℕ) :
    IsStrictRankingFunction A f ↔
      (∀ i : A, 1 ≤ f i ∧ f i ≤ A.card) ∧ Function.Injective f := by
  constructor
  · exact fun ⟨hr, hinj⟩ ↦ ⟨hr.1, hinj⟩
  · rintro ⟨hbnd, hinj⟩
    refine ⟨(isRankingFunction_iff_card_lt A f).mpr fun i ↦ ?_, hinj⟩
    have himg_sub : Finset.univ.image f ⊆ Finset.Icc 1 A.card := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact Finset.mem_Icc.mpr (hbnd j)
    have himg_eq : Finset.univ.image f = Finset.Icc 1 A.card := by
      refine Finset.eq_of_subset_of_card_le himg_sub ?_
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe,
        Nat.card_Icc]
      omega
    have hlt_img :
        (Finset.univ.filter (fun j : A ↦ f j < f i)).image f = Finset.Icc 1 (f i - 1) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
      constructor
      · rintro ⟨j, hlt, rfl⟩
        exact ⟨(hbnd j).1, by omega⟩
      · rintro ⟨h1, h2⟩
        have hy : y ∈ Finset.Icc 1 A.card := Finset.mem_Icc.mpr ⟨h1, by have := (hbnd i).2; omega⟩
        rw [← himg_eq] at hy
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact ⟨j, by have := (hbnd i).1; omega, rfl⟩
    have hcard :
        (Finset.univ.filter (fun j : A ↦ f j < f i)).card = (Finset.Icc 1 (f i - 1)).card := by
      rw [← hlt_img, Finset.card_image_of_injective _ hinj]
    rw [hcard, Nat.card_Icc]
    have := (hbnd i).1
    omega

/-- A ranking pattern over `Fin m` assigns a ranking function `rank A hA : A → ℕ` to every
candidate subset `A ⊆ Fin m` of cardinality at least `2`. -/
@[ext]
structure RankingPattern (m : ℕ) where
  /-- Ranking function on each candidate subset `A` with `|A| ≥ 2`. -/
  rank : ∀ (A : Finset (Fin m)), 2 ≤ A.card → A → ℕ
  /-- Every assigned function satisfies the ranking-function condition. -/
  isRanking : ∀ (A : Finset (Fin m)) (hA : 2 ≤ A.card), IsRankingFunction A (rank A hA)

/-- A ranking pattern is strict if every component ranking function is injective. -/
def RankingPattern.IsStrict {m : ℕ} (σ : RankingPattern m) : Prop :=
  ∀ (A : Finset (Fin m)) (hA : 2 ≤ A.card), Function.Injective (σ.rank A hA)

/-- Unfolding lemma for `RankingPattern.IsStrict`. -/
theorem RankingPattern.isStrict_iff {m : ℕ} (σ : RankingPattern m) :
    σ.IsStrict ↔ ∀ (A : Finset (Fin m)) (hA : 2 ≤ A.card), Function.Injective (σ.rank A hA) :=
  Iff.rfl

/-- Every component of a strict ranking pattern is a strict ranking function. -/
theorem RankingPattern.IsStrict.isStrictRankingFunction {m : ℕ} {σ : RankingPattern m}
    (hσ : σ.IsStrict) (A : Finset (Fin m)) (hA : 2 ≤ A.card) :
    IsStrictRankingFunction A (σ.rank A hA) :=
  ⟨σ.isRanking A hA, hσ A hA⟩

/-- The all-tied ranking pattern assigning rank `1` to every candidate in every subset. -/
def RankingPattern.allTied (m : ℕ) : RankingPattern m where
  rank _ _ _ := 1
  isRanking A hA := (isRankingFunction_iff_card_lt A (fun _ ↦ 1)).mpr fun _ ↦ by simp

@[simp]
theorem RankingPattern.allTied_rank {m : ℕ} (A : Finset (Fin m)) (hA : 2 ≤ A.card) (i : A) :
    (RankingPattern.allTied m).rank A hA i = 1 :=
  rfl

instance instNonemptyRankingPattern (m : ℕ) : Nonempty (RankingPattern m) :=
  ⟨RankingPattern.allTied m⟩

noncomputable instance instFintypeRankingPattern (m : ℕ) : Fintype (RankingPattern m) :=
  Fintype.ofInjective
    (fun (σ : RankingPattern m) (A : {A : Finset (Fin m) // 2 ≤ A.card}) (i : A.1) ↦
      (⟨σ.rank A.1 A.2 i, by
        have h1 := (σ.isRanking A.1 A.2).le_card i
        have h2 : A.1.card ≤ m := by
          simpa [Fintype.card_fin] using Finset.card_le_univ A.1
        omega⟩ : Fin (m + 1)))
    (fun σ₁ σ₂ h ↦ by
      ext A hA i
      have hi := congrFun (congrFun h ⟨A, hA⟩) i
      exact congrArg Fin.val hi)

/-- Ranking function induced on `A` by real-valued scores `s : Fin m → ℝ` (higher score gives
smaller rank). -/
noncomputable def rankingFromScores {m : ℕ} (A : Finset (Fin m)) (s : Fin m → ℝ) (i : A) : ℕ :=
  1 + (Finset.univ.filter (fun j : A ↦ s i.1 < s j.1)).card

/-- Strict score ordering corresponds to reverse strict rank ordering under `rankingFromScores`. -/
theorem rankingFromScores_lt_iff {m : ℕ} (A : Finset (Fin m)) (s : Fin m → ℝ) (i j : A) :
    rankingFromScores A s i < rankingFromScores A s j ↔ s j.1 < s i.1 := by
  classical
  unfold rankingFromScores
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have hsub : Finset.univ.filter (fun k : A ↦ s j.1 < s k.1) ⊆
        Finset.univ.filter (fun k : A ↦ s i.1 < s k.1) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      linarith
    have hc := Finset.card_le_card hsub
    omega
  · intro hlt
    have hss : Finset.univ.filter (fun k : A ↦ s i.1 < s k.1) ⊂
        Finset.univ.filter (fun k : A ↦ s j.1 < s k.1) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i, ?_, ?_⟩
        · simp [hlt]
        · simp
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        linarith
    have hc := Finset.card_lt_card hss
    omega

/-- Equal scores correspond to equal ranks under `rankingFromScores`. -/
theorem rankingFromScores_eq_iff {m : ℕ} (A : Finset (Fin m)) (s : Fin m → ℝ) (i j : A) :
    rankingFromScores A s i = rankingFromScores A s j ↔ s i.1 = s j.1 := by
  constructor
  · intro heq
    rcases lt_trichotomy (s i.1) (s j.1) with hlt | hEq | hgt
    · exact absurd ((rankingFromScores_lt_iff A s j i).mpr hlt) (by omega)
    · exact hEq
    · exact absurd ((rankingFromScores_lt_iff A s i j).mpr hgt) (by omega)
  · intro hEq
    unfold rankingFromScores
    congr 1
    exact congrArg Finset.card (by ext k; simp [hEq])

/-- `rankingFromScores A s` is a valid ranking function on `A`. -/
theorem isRankingFunction_rankingFromScores {m : ℕ} (A : Finset (Fin m)) (s : Fin m → ℝ) :
    IsRankingFunction A (rankingFromScores A s) := by
  classical
  rw [isRankingFunction_iff_card_lt]
  intro i
  have hfilt : Finset.univ.filter (fun j : A ↦ rankingFromScores A s j < rankingFromScores A s i) =
      Finset.univ.filter (fun j : A ↦ s i.1 < s j.1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rankingFromScores_lt_iff]
  rw [hfilt]
  rfl

/-- Two ranking functions on `A` inducing the same strict order coincide. -/
theorem eq_of_isRankingFunction_of_lt_iff {m : ℕ} {A : Finset (Fin m)} {f g : A → ℕ}
    (hf : IsRankingFunction A f) (hg : IsRankingFunction A g)
    (hlt : ∀ i j : A, f i < f j ↔ g i < g j) : f = g := by
  classical
  funext i
  rw [hf.eq_one_add_card_lt i, hg.eq_one_add_card_lt i]
  congr 1
  exact congrArg Finset.card (by ext j; simp [hlt])

/-! ### Voting situations and `q`-concordance -/

/-- A voting situation over `m` candidates, assigning to each linear preference ranking
`π : Equiv.Perm (Fin m)` (with `π 0` most preferred and `π.symm i` the position of candidate `i`)
the number of voters holding that preference ranking. -/
abbrev VotingSituation (m : ℕ) := Equiv.Perm (Fin m) → ℕ

/-- Total number of voters `n(N^(m)) = ∑_{π ∈ Π_m} N^(m)(π)`. -/
def totalVoters {m : ℕ} (N : VotingSituation m) : ℕ :=
  ∑ π : Equiv.Perm (Fin m), N π

/-- Unfolding lemma for `totalVoters`. -/
theorem totalVoters_def {m : ℕ} (N : VotingSituation m) :
    totalVoters N = ∑ π : Equiv.Perm (Fin m), N π :=
  rfl

/-- Candidate `i` wins the election on candidate subset `A` under linear preference ranking `π`
if `i ∈ A` and `i` precedes every other candidate in `A` (`π.symm i < π.symm j`). -/
def isWinnerIn {m : ℕ} (π : Equiv.Perm (Fin m)) (A : Finset (Fin m)) (i : Fin m) : Prop :=
  i ∈ A ∧ ∀ j ∈ A, j ≠ i → π.symm i < π.symm j

instance instDecidableIsWinnerIn {m : ℕ} (π : Equiv.Perm (Fin m))
    (A : Finset (Fin m)) (i : Fin m) : Decidable (isWinnerIn π A i) :=
  inferInstanceAs (Decidable (i ∈ A ∧ ∀ j ∈ A, j ≠ i → π.symm i < π.symm j))

/-- Equivalent characterization of `isWinnerIn` using non-strict inequality. -/
theorem isWinnerIn_iff_le {m : ℕ} (π : Equiv.Perm (Fin m)) (A : Finset (Fin m)) (i : Fin m) :
    isWinnerIn π A i ↔ i ∈ A ∧ ∀ j ∈ A, π.symm i ≤ π.symm j := by
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨hi, fun j hj ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; exact le_rfl
    · exact le_of_lt (h j hj hji)
  · rintro ⟨hi, h⟩
    refine ⟨hi, fun j hj hji ↦ lt_of_le_of_ne (h j hj) ?_⟩
    intro heq
    exact hji (π.symm.injective heq).symm

/-- Every nonempty candidate subset `A` has a unique winner under each preference ranking `π`. -/
theorem existsUnique_isWinnerIn {m : ℕ} (π : Equiv.Perm (Fin m)) {A : Finset (Fin m)}
    (hA : A.Nonempty) : ∃! i : Fin m, isWinnerIn π A i := by
  obtain ⟨i, hiA, himin⟩ := Finset.exists_min_image A (fun j ↦ π.symm j) hA
  refine ⟨i, (isWinnerIn_iff_le π A i).mpr ⟨hiA, himin⟩, fun j hj ↦ ?_⟩
  dsimp only at hj
  rw [isWinnerIn_iff_le] at hj
  exact π.symm.injective (le_antisymm (hj.2 i hiA) (himin j hj.1))

/-- Number of votes `n_i(A)` obtained by candidate `i` in an election on candidate subset `A`
under voting situation `N`. -/
def votes {m : ℕ} (N : VotingSituation m) (A : Finset (Fin m)) (i : Fin m) : ℕ :=
  ∑ π : Equiv.Perm (Fin m), if isWinnerIn π A i then N π else 0

/-- Unfolding lemma for `votes`. -/
theorem votes_def {m : ℕ} (N : VotingSituation m) (A : Finset (Fin m)) (i : Fin m) :
    votes N A i = ∑ π : Equiv.Perm (Fin m), if isWinnerIn π A i then N π else 0 :=
  rfl

/-- For `i ∈ A`, `votes N A i` equals the indicator-product sum over permutations. -/
theorem votes_eq_sum_prod {m : ℕ} (N : VotingSituation m) (A : Finset (Fin m))
    {i : Fin m} (hi : i ∈ A) :
    votes N A i = ∑ π : Equiv.Perm (Fin m),
      N π * ∏ j ∈ A.erase i, if π.symm i < π.symm j then 1 else 0 := by
  rw [votes_def]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  by_cases hw : isWinnerIn π A i
  · simp only [hw, ↓reduceIte]
    have hprod : (∏ j ∈ A.erase i, if π.symm i < π.symm j then (1 : ℕ) else 0) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        rw [Finset.mem_erase] at hj
        simp only [hw.2 j hj.2 hj.1, ↓reduceIte]
    rw [hprod, mul_one]
  · simp only [hw, ↓reduceIte]
    have hex : ∃ j ∈ A.erase i, ¬(π.symm i < π.symm j) := by
      by_contra hall
      push Not at hall
      refine hw ⟨hi, fun j hj hne ↦ hall j (Finset.mem_erase.mpr ⟨hne, hj⟩)⟩
    rcases hex with ⟨j, hj, hnot⟩
    have hprod : (∏ k ∈ A.erase i, if π.symm i < π.symm k then (1 : ℕ) else 0) = 0 :=
      Finset.prod_eq_zero hj (by simp only [hnot, ↓reduceIte])
    rw [hprod, mul_zero]

/-- In any election on a nonempty candidate subset `A`, the votes cast sum to `totalVoters N`. -/
theorem sum_votes_eq_totalVoters {m : ℕ} (N : VotingSituation m) {A : Finset (Fin m)}
    (hA : A.Nonempty) : ∑ i ∈ A, votes N A i = totalVoters N := by
  simp_rw [votes_def]
  rw [Finset.sum_comm, totalVoters_def]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  obtain ⟨w, hw, huniq⟩ := existsUnique_isWinnerIn π hA
  rw [Finset.sum_eq_single w]
  · simp only [hw, ↓reduceIte]
  · intro b _ hbw
    have hnb : ¬isWinnerIn π A b := fun hb ↦ hbw (huniq b hb)
    simp only [hnb, ↓reduceIte]
  · intro hwA
    exact absurd hw.1 hwA

/-- Every candidate's vote count in any election is bounded above by `totalVoters N`. -/
theorem votes_le_totalVoters {m : ℕ} (N : VotingSituation m) (A : Finset (Fin m)) (i : Fin m) :
    votes N A i ≤ totalVoters N := by
  rw [votes_def, totalVoters_def]
  exact Finset.sum_le_sum fun π _ ↦ by split_ifs <;> omega

/-- Voting situation `N` and ranking pattern `σ` are `q`-concordant if for every `A ⊆ Fin m`
with `|A| ≥ 2` and distinct `i, j ∈ A`, strict and equal rank comparisons correspond to reverse
strict and equal vote counts. -/
def IsQConcordant {m : ℕ} (N : VotingSituation m) (σ : RankingPattern m) : Prop :=
  ∀ (A : Finset (Fin m)) (hA : 2 ≤ A.card) (i j : A), i ≠ j →
    (σ.rank A hA i < σ.rank A hA j ↔ votes N A j.1 < votes N A i.1) ∧
    (σ.rank A hA i = σ.rank A hA j ↔ votes N A i.1 = votes N A j.1)

/-- For a strict ranking pattern, `q`-concordance is equivalent to the one-way strict implication
`σ.rank A hA i < σ.rank A hA j → votes N A j < votes N A i`. -/
theorem isQConcordant_iff_of_isStrict {m : ℕ} (N : VotingSituation m) {σ : RankingPattern m}
    (hσ : σ.IsStrict) :
    IsQConcordant N σ ↔
      ∀ (A : Finset (Fin m)) (hA : 2 ≤ A.card) (i j : A),
        σ.rank A hA i < σ.rank A hA j → votes N A j.1 < votes N A i.1 := by
  constructor
  · intro h A hA i j hlt
    have hne : i ≠ j := fun heq ↦ by subst heq; exact lt_irrefl _ hlt
    exact (h A hA i j hne).1.mp hlt
  · intro h A hA i j hne
    have hneq : σ.rank A hA i ≠ σ.rank A hA j := fun heq ↦ hne (hσ A hA heq)
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hv := h A hA i j hlt
      exact ⟨⟨fun _ ↦ hv, fun _ ↦ hlt⟩, ⟨fun heq ↦ absurd heq hneq, fun heq ↦ by omega⟩⟩
    · have hv := h A hA j i hgt
      exact ⟨⟨fun h' ↦ by omega, fun h' ↦ by omega⟩,
        ⟨fun heq ↦ absurd heq hneq, fun heq ↦ by omega⟩⟩

/-! ### No-tie random variables, winning probabilities, and `p`-concordance -/

/-- The random variables `X : Fin m → Ω → ℝ` satisfy the no-tie condition under `P` if
`P {ω | X i ω ≠ X j ω} = 1` for all distinct `i, j`. -/
def IsNoTie {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (P : Measure Ω)
    (X : Fin m → Ω → ℝ) : Prop :=
  ∀ i j : Fin m, i ≠ j → P {ω | X i ω ≠ X j ω} = 1

/-- Under a probability measure, the no-tie condition is equivalent to pairwise ties having
probability `0`. -/
theorem isNoTie_iff_measure_eq_zero {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Fin m → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) :
    IsNoTie P X ↔ ∀ i j : Fin m, i ≠ j → P {ω | X i ω = X j ω} = 0 := by
  constructor
  · intro h i j hij
    have hm : MeasurableSet {ω | X i ω = X j ω} :=
      measurableSet_eq_fun (hX i) (hX j)
    have hc : ({ω | X i ω = X j ω} : Set Ω)ᶜ = {ω | X i ω ≠ X j ω} := rfl
    have hsum : P {ω | X i ω = X j ω} + P ({ω | X i ω = X j ω}ᶜ) = 1 := by
      rw [measure_add_measure_compl hm, measure_univ]
    rw [hc, h i j hij] at hsum
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (by simpa using hsum)
  · intro h i j hij
    have hm : MeasurableSet {ω | X i ω = X j ω} :=
      measurableSet_eq_fun (hX i) (hX j)
    have hc : ({ω | X i ω = X j ω} : Set Ω)ᶜ = {ω | X i ω ≠ X j ω} := rfl
    rw [← hc, prob_compl_eq_one_sub hm, h i j hij, tsub_zero]

/-- Under a probability measure, measurable no-tie random variables are almost surely pairwise
distinct (i.e. `i ↦ X i ω` is almost surely injective). -/
theorem IsNoTie.ae_injective {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin m → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hnt : IsNoTie P X) :
    ∀ᵐ ω ∂P, Function.Injective (fun i ↦ X i ω) := by
  have hzero : ∀ p : Fin m × Fin m, p.1 ≠ p.2 → P {ω | X p.1 ω = X p.2 ω} = 0 := fun p hp ↦
    (isNoTie_iff_measure_eq_zero P hX).mp hnt p.1 p.2 hp
  have hunion : P (⋃ (i : Fin m) (j : Fin m) (_ : i ≠ j), {ω | X i ω = X j ω}) = 0 := by
    refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦ ?_
    exact hzero (i, j) hij
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hunion
  simp only [Set.mem_ofPred_eq, Function.Injective, not_forall] at hω
  rcases hω with ⟨i, j, heq, hne⟩
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hne, heq⟩⟩⟩

private theorem strictMono_perm_eq_id {m : ℕ} {π : Equiv.Perm (Fin m)} (hπ : StrictMono π) :
    π = Equiv.refl (Fin m) := by
  have hle : ∀ r : Fin m, r ≤ π r := by
    intro r
    rcases r with ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < m := Nat.lt_of_succ_lt hk
      have h1 : k ≤ (π ⟨k, hk'⟩).val := ih hk'
      have h2 : (π ⟨k, hk'⟩).val < (π ⟨k + 1, hk⟩).val :=
        hπ (show (⟨k, hk'⟩ : Fin m) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
  have hsymm : StrictMono π.symm := fun a b hab ↦ by
    by_contra h
    push Not at h
    exact not_lt_of_ge (hπ.monotone h) (by simpa using hab)
  have hle' : ∀ r : Fin m, r ≤ π.symm r := by
    intro r
    rcases r with ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < m := Nat.lt_of_succ_lt hk
      have h1 : k ≤ (π.symm ⟨k, hk'⟩).val := ih hk'
      have h2 : (π.symm ⟨k, hk'⟩).val < (π.symm ⟨k + 1, hk⟩).val :=
        hsymm (show (⟨k, hk'⟩ : Fin m) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
  exact Equiv.ext fun r ↦ le_antisymm (by simpa using hle' (π r)) (hle r)

/-- Event `{ω | X (π 0) ω < X (π 1) ω < ... < X (π (m - 1)) ω}` that the order statistics realize
the permutation `π : Equiv.Perm (Fin m)`. -/
def permEvent {Ω : Type*} {m : ℕ} (X : Fin m → Ω → ℝ) (π : Equiv.Perm (Fin m)) : Set Ω :=
  {ω | StrictMono (fun r : Fin m ↦ X (π r) ω)}

/-- `permEvent X π` is measurable when all `X i` are measurable. -/
theorem measurableSet_permEvent {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {X : Fin m → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (π : Equiv.Perm (Fin m)) :
    MeasurableSet (permEvent X π) := by
  have heq : permEvent X π =
      ⋂ (r : Fin m) (s : Fin m) (_ : r < s), {ω | X (π r) ω < X (π s) ω} := by
    ext ω
    simp [permEvent, StrictMono]
  rw [heq]
  exact MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun s ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lt (hX (π r)) (hX (π s))

/-- The permutation events `{permEvent X π}` are pairwise disjoint. -/
theorem pairwise_disjoint_permEvent {Ω : Type*} {m : ℕ} (X : Fin m → Ω → ℝ) :
    Pairwise fun π₁ π₂ : Equiv.Perm (Fin m) ↦ Disjoint (permEvent X π₁) (permEvent X π₂) := by
  intro π₁ π₂ hne
  rw [Set.disjoint_left]
  intro ω h1 h2
  have h1' : StrictMono (fun r : Fin m ↦ X (π₁ r) ω) := h1
  have h2' : StrictMono (fun r : Fin m ↦ X (π₂ r) ω) := h2
  have hcomp : StrictMono (π₁.trans π₂.symm) := by
    intro r s hrs
    have hlt : X (π₁ r) ω < X (π₁ s) ω := h1' hrs
    have : X (π₂ (π₂.symm (π₁ r))) ω < X (π₂ (π₂.symm (π₁ s))) ω := by simpa using hlt
    exact h2'.lt_iff_lt.mp this
  have hid := strictMono_perm_eq_id hcomp
  apply hne
  exact Equiv.ext fun r ↦ by
    have := Equiv.congr_fun hid r
    simpa [Equiv.trans_apply] using congrArg π₂ this

/-- Any injective `m`-tuple of reals realizes a unique permutation event `permEvent X π`. -/
theorem exists_mem_permEvent_of_injective {Ω : Type*} {m : ℕ} {X : Fin m → Ω → ℝ} {ω : Ω}
    (hinj : Function.Injective (fun i ↦ X i ω)) :
    ∃ π : Equiv.Perm (Fin m), ω ∈ permEvent X π := by
  let e : Fin m ≃ Fin m := (Tuple.sort (fun i ↦ X i ω))
  refine ⟨e, fun r s hrs ↦ ?_⟩
  have hmono : Monotone (fun r : Fin m ↦ X (e r) ω) := Tuple.monotone_sort (fun i ↦ X i ω)
  exact lt_of_le_of_ne (hmono (le_of_lt hrs)) fun heq ↦
    ne_of_lt hrs (e.injective (hinj heq))

/-- Probability `p_m(π) = P(J_1 = π 0, ..., J_m = π (m - 1))`. -/
noncomputable def permProb {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : Fin m → Ω → ℝ) (π : Equiv.Perm (Fin m)) : ℝ :=
  P.real (permEvent X π)

/-- Unfolding lemma for `permProb`. -/
theorem permProb_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : Fin m → Ω → ℝ) (π : Equiv.Perm (Fin m)) :
    permProb P X π = P.real (permEvent X π) :=
  rfl

/-- Every permutation probability is non-negative. -/
theorem permProb_nonneg {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : Fin m → Ω → ℝ) (π : Equiv.Perm (Fin m)) :
    0 ≤ permProb P X π :=
  measureReal_nonneg

/-- Event `{ω | j ∈ A ∧ X j ω = min_{i ∈ A} X i ω}` that candidate `j` achieves the minimum on
`A`. -/
def winEvent {Ω : Type*} {m : ℕ} (X : Fin m → Ω → ℝ) (A : Finset (Fin m)) (j : Fin m) : Set Ω :=
  {ω | j ∈ A ∧ ∀ i ∈ A, X j ω ≤ X i ω}

/-- `winEvent X A j` is measurable when all `X i` are measurable. -/
theorem measurableSet_winEvent {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {X : Fin m → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (A : Finset (Fin m)) (j : Fin m) :
    MeasurableSet (winEvent X A j) := by
  by_cases hj : j ∈ A
  · have heq : winEvent X A j = ⋂ i ∈ A, {ω | X j ω ≤ X i ω} := by
      ext ω; simp [winEvent, hj]
    rw [heq]
    exact MeasurableSet.biInter A.countable_toSet fun i _ ↦ measurableSet_le (hX j) (hX i)
  · have heq : winEvent X A j = ∅ := by
      ext ω; simp [winEvent, hj]
    rw [heq]
    exact MeasurableSet.empty

/-- Winning probability `α_j(A) = P(X_j = min_{i ∈ A} X_i)`. -/
noncomputable def winProb {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : Fin m → Ω → ℝ) (A : Finset (Fin m)) (j : Fin m) : ℝ :=
  P.real (winEvent X A j)

/-- Unfolding lemma for `winProb`. -/
theorem winProb_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : Fin m → Ω → ℝ) (A : Finset (Fin m)) (j : Fin m) :
    winProb P X A j = P.real (winEvent X A j) :=
  rfl

/-- Remark `RemADetermined` (and Proposition 1 of De Santis–Spizzichino): for measurable no-tie
random variables, `α_j(A)` equals the sum of `p_m(π)` over all permutations `π` in which `j`
wins in `A`. -/
theorem winProb_eq_sum_permProb {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Fin m → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hnt : IsNoTie P X)
    (A : Finset (Fin m)) (j : Fin m) :
    winProb P X A j =
      ∑ π : Equiv.Perm (Fin m), if isWinnerIn π A j then permProb P X π else 0 := by
  let S : Finset (Equiv.Perm (Fin m)) := Finset.univ.filter (fun π ↦ isWinnerIn π A j)
  have hsum : (∑ π : Equiv.Perm (Fin m), if isWinnerIn π A j then permProb P X π else 0) =
      ∑ π ∈ S, P.real (permEvent X π) := by
    simp [S, permProb_def, Finset.sum_filter]
  rw [hsum, winProb_def]
  have hae : winEvent X A j =ᵐ[P] ⋃ π ∈ S, permEvent X π := by
    filter_upwards [hnt.ae_injective hX] with ω hinj
    simp only [Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hjA, hmin⟩
      obtain ⟨π, hπ⟩ := exists_mem_permEvent_of_injective hinj
      refine ⟨π, ⟨hjA, fun i hi hne ↦ ?_⟩, hπ⟩
      have hlt : X j ω < X i ω := lt_of_le_of_ne (hmin i hi) fun heq ↦ hne (hinj heq).symm
      have : X (π (π.symm j)) ω < X (π (π.symm i)) ω := by simpa using hlt
      exact hπ.lt_iff_lt.mp this
    · rintro ⟨π, ⟨hjA, hw⟩, hπ⟩
      refine ⟨hjA, fun i hi ↦ ?_⟩
      by_cases hij : i = j
      · subst hij; exact le_rfl
      · have := hπ (hw i hi hij)
        simpa using le_of_lt this
  rw [measureReal_congr hae]
  rw [measureReal_biUnion_finset]
  · intro π₁ _ π₂ _ hne
    exact pairwise_disjoint_permEvent X hne
  · intro π _
    exact measurableSet_permEvent hX π

/-- For measurable no-tie random variables, the permutation probabilities sum to `1`. -/
theorem sum_permProb_eq_one {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Fin m → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hnt : IsNoTie P X) :
    ∑ π : Equiv.Perm (Fin m), permProb P X π = 1 := by
  have hae : (Set.univ : Set Ω) =ᵐ[P] ⋃ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
      permEvent X π := by
    filter_upwards [hnt.ae_injective hX] with ω hinj
    simp only [Set.mem_univ, true_iff, Set.mem_iUnion, Finset.mem_univ]
    rcases exists_mem_permEvent_of_injective hinj with ⟨π, hπ⟩
    exact ⟨π, trivial, hπ⟩
  have h1 : P.real Set.univ = 1 := by simp [measureReal_def]
  rw [← h1, measureReal_congr hae, measureReal_biUnion_finset]
  · rfl
  · intro π₁ _ π₂ _ hne
    exact pairwise_disjoint_permEvent X hne
  · intro π _
    exact measurableSet_permEvent hX π

/-- Two measurable no-tie random tuples with the same permutation probabilities have the same
winning probabilities. -/
theorem winProb_eq_of_permProb_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {m : ℕ} (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    {X₁ : Fin m → Ω₁ → ℝ} {X₂ : Fin m → Ω₂ → ℝ}
    (hX₁ : ∀ i, Measurable (X₁ i)) (hX₂ : ∀ i, Measurable (X₂ i))
    (hnt₁ : IsNoTie P₁ X₁) (hnt₂ : IsNoTie P₂ X₂)
    (heq : ∀ π : Equiv.Perm (Fin m), permProb P₁ X₁ π = permProb P₂ X₂ π)
    (A : Finset (Fin m)) (j : Fin m) :
    winProb P₁ X₁ A j = winProb P₂ X₂ A j := by
  rw [winProb_eq_sum_permProb P₁ hX₁ hnt₁, winProb_eq_sum_permProb P₂ hX₂ hnt₂]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [heq π]

/-- An `m`-tuple of random variables `X` and a ranking pattern `σ` are `p`-concordant if for every
`A ⊆ Fin m` with `|A| ≥ 2` and distinct `i, j ∈ A`, strict and equal rank comparisons correspond
to reverse strict and equal winning probabilities. -/
def IsPConcordant {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : Fin m → Ω → ℝ) (σ : RankingPattern m) : Prop :=
  ∀ (A : Finset (Fin m)) (hA : 2 ≤ A.card) (i j : A), i ≠ j →
    (σ.rank A hA i < σ.rank A hA j ↔ winProb P X A j.1 < winProb P X A i.1) ∧
    (σ.rank A hA i = σ.rank A hA j ↔ winProb P X A i.1 = winProb P X A j.1)

/-- For a strict ranking pattern, `p`-concordance is equivalent to the one-way strict implication
`σ.rank A hA i < σ.rank A hA j → winProb P X A j < winProb P X A i`. -/
theorem isPConcordant_iff_of_isStrict {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : Fin m → Ω → ℝ) {σ : RankingPattern m} (hσ : σ.IsStrict) :
    IsPConcordant P X σ ↔
      ∀ (A : Finset (Fin m)) (hA : 2 ≤ A.card) (i j : A),
        σ.rank A hA i < σ.rank A hA j → winProb P X A j.1 < winProb P X A i.1 := by
  constructor
  · intro h A hA i j hlt
    have hne : i ≠ j := fun heq ↦ by subst heq; exact lt_irrefl _ hlt
    exact (h A hA i j hne).1.mp hlt
  · intro h A hA i j hne
    have hneq : σ.rank A hA i ≠ σ.rank A hA j := fun heq ↦ hne (hσ A hA heq)
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hv := h A hA i j hlt
      exact ⟨⟨fun _ ↦ hv, fun _ ↦ hlt⟩, ⟨fun heq ↦ absurd heq hneq, fun heq ↦ by linarith⟩⟩
    · have hv := h A hA j i hgt
      exact ⟨⟨fun h' ↦ by omega, fun h' ↦ by linarith⟩,
        ⟨fun heq ↦ absurd heq hneq, fun heq ↦ by linarith⟩⟩

/-- For any `m`-tuple of random variables `(X_1, ..., X_m)`, there exists a unique ranking pattern
`σ` that is `p`-concordant with `(X_1, ..., X_m)`. -/
theorem existsUnique_isPConcordant {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (X : Fin m → Ω → ℝ) :
    ∃! σ : RankingPattern m, IsPConcordant P X σ := by
  let σ₀ : RankingPattern m :=
    { rank := fun A _ i ↦ rankingFromScores A (fun j ↦ winProb P X A j) i
      isRanking := fun A _ ↦ isRankingFunction_rankingFromScores A (fun j ↦ winProb P X A j) }
  refine ⟨σ₀, ?_, ?_⟩
  · intro A hA i j _
    exact ⟨rankingFromScores_lt_iff A (fun k ↦ winProb P X A k) i j,
      rankingFromScores_eq_iff A (fun k ↦ winProb P X A k) i j⟩
  · intro σ hσ
    ext A hA i
    have hf := eq_of_isRankingFunction_of_lt_iff (σ.isRanking A hA) (σ₀.isRanking A hA)
      fun a b ↦ by
        by_cases hab : a = b
        · subst hab; simp
        · exact (hσ A hA a b hab).1.trans (rankingFromScores_lt_iff A _ a b).symm
    exact congrFun hf i

/-! ### Invariance under `HasLaw` -/

/-- `permProb` depends only on the joint law of `X`. -/
theorem permProb_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {μ : Measure (Fin m → ℝ)} {X : Fin m → Ω → ℝ}
    (hlaw : HasLaw (fun ω i ↦ X i ω) μ P) (π : Equiv.Perm (Fin m)) :
    permProb P X π = permProb μ (fun i x ↦ x i) π := by
  have hm : MeasurableSet (permEvent (fun i (x : Fin m → ℝ) ↦ x i) π) :=
    measurableSet_permEvent (fun i ↦ measurable_pi_apply i) π
  rw [permProb_def, permProb_def, measureReal_def, measureReal_def, ← hlaw.map_eq,
    Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm]
  rfl

/-- `winProb` depends only on the joint law of `X`. -/
theorem winProb_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {μ : Measure (Fin m → ℝ)} {X : Fin m → Ω → ℝ}
    (hlaw : HasLaw (fun ω i ↦ X i ω) μ P) (A : Finset (Fin m)) (j : Fin m) :
    winProb P X A j = winProb μ (fun i x ↦ x i) A j := by
  have hm : MeasurableSet (winEvent (fun i (x : Fin m → ℝ) ↦ x i) A j) :=
    measurableSet_winEvent (fun i ↦ measurable_pi_apply i) A j
  rw [winProb_def, winProb_def, measureReal_def, measureReal_def, ← hlaw.map_eq,
    Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm]
  rfl

/-- `IsPConcordant` depends only on the joint law of `X`. -/
theorem isPConcordant_iff_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {μ : Measure (Fin m → ℝ)} {X : Fin m → Ω → ℝ}
    (hlaw : HasLaw (fun ω i ↦ X i ω) μ P) (σ : RankingPattern m) :
    IsPConcordant P X σ ↔ IsPConcordant μ (fun i x ↦ x i) σ := by
  simp only [IsPConcordant, winProb_eq_of_hasLaw hlaw]

/-- `IsNoTie` depends only on the joint law of `X`. -/
theorem isNoTie_iff_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {μ : Measure (Fin m → ℝ)} {X : Fin m → Ω → ℝ}
    (hlaw : HasLaw (fun ω i ↦ X i ω) μ P) :
    IsNoTie P X ↔ IsNoTie μ (fun i x ↦ x i) := by
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  have hm : MeasurableSet {x : Fin m → ℝ | x i ≠ x j} :=
    (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
  rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hm]
  rfl

/-! ### Discrete probability model associated to a voting situation -/

/-- Scoped discrete measurable space on `Equiv.Perm (Fin m)` for the finite probability space
`(Π_m, P^N)`. -/
scoped instance instMeasurableSpacePerm (m : ℕ) : MeasurableSpace (Equiv.Perm (Fin m)) := ⊤

/-- Every subset of `Equiv.Perm (Fin m)` is measurable under `instMeasurableSpacePerm`. -/
scoped instance instDiscreteMeasurableSpacePerm (m : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin m)) :=
  ⟨fun _ ↦ trivial⟩

/-- Probability mass function `P^N(π) = N(π) / n` on `Equiv.Perm (Fin m)` associated to a voting
situation `N` with `n = totalVoters N > 0`. -/
noncomputable def votingPMF {m : ℕ} (N : VotingSituation m) (hn : 0 < totalVoters N) :
    PMF (Equiv.Perm (Fin m)) :=
  ⟨fun π ↦ (N π : ℝ≥0∞) / (totalVoters N : ℝ≥0∞), by
    have hsum : ∑ π : Equiv.Perm (Fin m), (N π : ℝ≥0∞) / (totalVoters N : ℝ≥0∞) = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, ← totalVoters_def, ← div_eq_mul_inv]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr (ne_of_gt hn)) (ENNReal.natCast_ne_top _)
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Probability measure `P^N` on `Equiv.Perm (Fin m)` associated to a voting situation `N`. -/
noncomputable def votingMeasure {m : ℕ} (N : VotingSituation m) (hn : 0 < totalVoters N) :
    Measure (Equiv.Perm (Fin m)) :=
  (votingPMF N hn).toMeasure

instance instIsProbabilityMeasureVotingMeasure {m : ℕ} (N : VotingSituation m)
    (hn : 0 < totalVoters N) : IsProbabilityMeasure (votingMeasure N hn) :=
  PMF.toMeasure.isProbabilityMeasure (votingPMF N hn)

/-- Discrete random variable `X̂_i(π) = ϕ_π(i) = π.symm i + 1` on `Equiv.Perm (Fin m)`. -/
def discreteRV {m : ℕ} (i : Fin m) (π : Equiv.Perm (Fin m)) : ℝ :=
  ((π.symm i : ℕ) + 1 : ℝ)

/-- Each `discreteRV i` is strictly positive (hence non-negative). -/
theorem discreteRV_pos {m : ℕ} (i : Fin m) (π : Equiv.Perm (Fin m)) :
    0 < discreteRV i π := by
  unfold discreteRV
  positivity

/-- Each `discreteRV i` is measurable on `(Equiv.Perm (Fin m), ⊤)`. -/
theorem measurable_discreteRV {m : ℕ} (i : Fin m) : Measurable (@discreteRV m i) :=
  measurable_of_countable _

/-- The discrete random variables `X̂_1, ..., X̂_m` satisfy the no-tie condition. -/
theorem isNoTie_discreteRV {m : ℕ} (N : VotingSituation m) (hn : 0 < totalVoters N) :
    IsNoTie (votingMeasure N hn) discreteRV := by
  intro i j hij
  have heq : {π : Equiv.Perm (Fin m) | discreteRV i π ≠ discreteRV j π} = Set.univ := by
    ext π
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, discreteRV]
    intro h
    have hnat : (π.symm i : ℕ) = (π.symm j : ℕ) := by
      have : ((π.symm i : ℕ) : ℝ) = ((π.symm j : ℕ) : ℝ) := by linarith
      exact Nat.cast_injective this
    exact hij (π.symm.injective (Fin.ext hnat))
  rw [heq, measure_univ]

/-- Permutation probabilities of `(X̂_1, ..., X̂_m)` under `P^N` equal `N(π) / n`. -/
theorem permProb_votingMeasure {m : ℕ} (N : VotingSituation m) (hn : 0 < totalVoters N)
    (π : Equiv.Perm (Fin m)) :
    permProb (votingMeasure N hn) discreteRV π = (N π : ℝ) / (totalVoters N : ℝ) := by
  have hev : permEvent discreteRV π = {π} := by
    ext π'
    simp only [permEvent, Set.mem_ofPred_eq, Set.mem_singleton_iff, discreteRV]
    constructor
    · intro hsm
      have hcomp : StrictMono (π.trans π'.symm) := by
        intro r s hrs
        have hlt : ((π'.symm (π r) : ℕ) + 1 : ℝ) < ((π'.symm (π s) : ℕ) + 1 : ℝ) := hsm hrs
        have hnat : (π'.symm (π r) : ℕ) < (π'.symm (π s) : ℕ) := by
          exact_mod_cast (show ((π'.symm (π r) : ℕ) : ℝ) < ((π'.symm (π s) : ℕ) : ℝ) by linarith)
        exact Fin.mk_lt_mk.mpr hnat
      have hid := strictMono_perm_eq_id hcomp
      exact Equiv.ext fun r ↦ by
        have := Equiv.congr_fun hid r
        simpa [Equiv.trans_apply] using (congrArg π' this).symm
    · rintro rfl r s hrs
      simp only [Equiv.symm_apply_apply]
      have : (r : ℕ) < (s : ℕ) := hrs
      exact_mod_cast Nat.add_lt_add_right this 1
  rw [permProb_def, hev, measureReal_def, votingMeasure,
    PMF.toMeasure_apply_singleton _ _ (DiscreteMeasurableSpace.forall_measurableSet _)]
  change ((N π : ℝ≥0∞) / (totalVoters N : ℝ≥0∞)).toReal = (N π : ℝ) / (totalVoters N : ℝ)
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Proposition `BasicEq`: under the discrete probability model `(Π_m, P^N)`, the winning
probability `α̂_i(A)` equals `n_i(A) / n`. -/
theorem winProb_votingMeasure {m : ℕ} (N : VotingSituation m) (hn : 0 < totalVoters N)
    (A : Finset (Fin m)) (i : Fin m) :
    winProb (votingMeasure N hn) discreteRV A i = (votes N A i : ℝ) / (totalVoters N : ℝ) := by
  rw [winProb_eq_sum_permProb (votingMeasure N hn) measurable_discreteRV
    (isNoTie_discreteRV N hn)]
  simp_rw [permProb_votingMeasure N hn]
  rw [votes_def, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  split_ifs <;> simp

/-- Proposition `EquivConcorda`: if `X_1, ..., X_m` are measurable no-tie random variables whose
permutation probabilities satisfy `p_m(π) = N(π) / n`, then `X` is `p`-concordant with `σ` if
and only if `N` is `q`-concordant with `σ`. -/
theorem isPConcordant_iff_isQConcordant {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (N : VotingSituation m) (hn : 0 < totalVoters N)
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Fin m → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hnt : IsNoTie P X)
    (hpm : ∀ π : Equiv.Perm (Fin m), permProb P X π = (N π : ℝ) / (totalVoters N : ℝ))
    (σ : RankingPattern m) :
    IsPConcordant P X σ ↔ IsQConcordant N σ := by
  have hwin : ∀ (A : Finset (Fin m)) (i : Fin m),
      winProb P X A i = (votes N A i : ℝ) / (totalVoters N : ℝ) := fun A i ↦ by
    rw [← winProb_votingMeasure N hn A i]
    exact winProb_eq_of_permProb_eq P (votingMeasure N hn) hX measurable_discreteRV hnt
      (isNoTie_discreteRV N hn) (fun π ↦ (hpm π).trans (permProb_votingMeasure N hn π).symm) A i
  have hn_pos : (0 : ℝ) < (totalVoters N : ℝ) := Nat.cast_pos.mpr hn
  refine forall_congr' fun A ↦ forall_congr' fun hA ↦ forall_congr' fun i ↦
    forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  rw [hwin A i.1, hwin A j.1]
  have hlt_iff : ((votes N A j.1 : ℝ) / (totalVoters N : ℝ) <
      (votes N A i.1 : ℝ) / (totalVoters N : ℝ)) ↔ votes N A j.1 < votes N A i.1 := by
    rw [div_lt_div_iff_of_pos_right hn_pos, Nat.cast_lt]
  have heq_iff : ((votes N A i.1 : ℝ) / (totalVoters N : ℝ) =
      (votes N A j.1 : ℝ) / (totalVoters N : ℝ)) ↔ votes N A i.1 = votes N A j.1 := by
    rw [div_left_inj₀ (ne_of_gt hn_pos), Nat.cast_inj]
  exact and_congr (iff_congr Iff.rfl hlt_iff) (iff_congr Iff.rfl heq_iff)

/-! ### Operations on voting situations (Section 3) -/

/-- Scalar multiplication `ℓ × N^(m)` of a voting situation by `ℓ ∈ ℕ`. -/
def smulVS {m : ℕ} (ℓ : ℕ) (N : VotingSituation m) : VotingSituation m :=
  fun π ↦ ℓ * N π

/-- Uniform addition `ℓ ⊕ N^(m)` adding `ℓ` voters to every preference ranking. -/
def shiftVS {m : ℕ} (ℓ : ℕ) (N : VotingSituation m) : VotingSituation m :=
  fun π ↦ ℓ + N π

/-- Internal addition `N^(m) + N'^(m)` of two voting situations. -/
def addVS {m : ℕ} (N N' : VotingSituation m) : VotingSituation m :=
  fun π ↦ N π + N' π

@[simp]
theorem smulVS_apply {m : ℕ} (ℓ : ℕ) (N : VotingSituation m) (π : Equiv.Perm (Fin m)) :
    smulVS ℓ N π = ℓ * N π :=
  rfl

@[simp]
theorem shiftVS_apply {m : ℕ} (ℓ : ℕ) (N : VotingSituation m) (π : Equiv.Perm (Fin m)) :
    shiftVS ℓ N π = ℓ + N π :=
  rfl

@[simp]
theorem addVS_apply {m : ℕ} (N N' : VotingSituation m) (π : Equiv.Perm (Fin m)) :
    addVS N N' π = N π + N' π :=
  rfl

/-- Total voters of `ℓ × N`. -/
theorem totalVoters_smulVS {m : ℕ} (ℓ : ℕ) (N : VotingSituation m) :
    totalVoters (smulVS ℓ N) = ℓ * totalVoters N := by
  simp only [totalVoters_def, smulVS_apply, Finset.mul_sum]

/-- Total voters of `ℓ ⊕ N`. -/
theorem totalVoters_shiftVS {m : ℕ} (ℓ : ℕ) (N : VotingSituation m) :
    totalVoters (shiftVS ℓ N) = ℓ * m.factorial + totalVoters N := by
  simp only [totalVoters_def, shiftVS_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Total voters of `N + N'`. -/
theorem totalVoters_addVS {m : ℕ} (N N' : VotingSituation m) :
    totalVoters (addVS N N') = totalVoters N + totalVoters N' := by
  simp only [totalVoters_def, addVS_apply, Finset.sum_add_distrib]

/-- Votes under `ℓ × N` scale by `ℓ`. -/
theorem votes_smulVS {m : ℕ} (ℓ : ℕ) (N : VotingSituation m)
    (A : Finset (Fin m)) (i : Fin m) :
    votes (smulVS ℓ N) A i = ℓ * votes N A i := by
  simp only [votes_def, smulVS_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  split_ifs <;> simp

/-- Proposition `prop+`: votes under `N + N'` add componentwise. -/
theorem votes_addVS {m : ℕ} (N N' : VotingSituation m) (A : Finset (Fin m)) (i : Fin m) :
    votes (addVS N N') A i = votes N A i + votes N' A i := by
  simp only [votes_def, addVS_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  split_ifs <;> simp

/-- For any `a, b ∈ A`, the number of permutations in which `a` wins in `A` equals the number of
permutations in which `b` wins in `A` (by interchanging the positions of `a` and `b`). -/
theorem card_isWinnerIn_eq {m : ℕ} (A : Finset (Fin m)) {a b : Fin m}
    (ha : a ∈ A) (hb : b ∈ A) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ isWinnerIn π A a)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ isWinnerIn π A b)).card := by
  refine Finset.card_bij (fun π _ ↦ π.trans (Equiv.swap a b)) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    refine ⟨hb, fun j hj hjb ↦ ?_⟩
    have hsymm : ∀ x, (π.trans (Equiv.swap a b)).symm x = π.symm (Equiv.swap a b x) := fun x ↦ by
      simp
    rw [hsymm, hsymm, Equiv.swap_apply_right]
    by_cases hja : j = a
    · subst hja
      rw [Equiv.swap_apply_left]
      exact hπ.2 b hb (Ne.symm hjb)
    · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
      exact hπ.2 j hj hja
  · intro π₁ _ π₂ _ h
    exact Equiv.ext fun r ↦ by
      have := Equiv.congr_fun h r
      exact (Equiv.swap a b).injective this
  · intro π hπ
    refine ⟨π.trans (Equiv.swap a b), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      refine ⟨ha, fun j hj hja ↦ ?_⟩
      have hsymm : ∀ x, (π.trans (Equiv.swap a b)).symm x = π.symm (Equiv.swap a b x) :=
        fun x ↦ by simp
      rw [hsymm, hsymm, Equiv.swap_apply_left]
      by_cases hjb : j = b
      · subst hjb
        rw [Equiv.swap_apply_right]
        exact hπ.2 a ha (Ne.symm hja)
      · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
        exact hπ.2 j hj hjb
    · exact Equiv.ext fun r ↦ by
        simp [Equiv.trans_apply]

/-- Votes under `ℓ ⊕ N` increase by `ℓ` times the number of permutations where `i` wins in `A`. -/
theorem votes_shiftVS {m : ℕ} (ℓ : ℕ) (N : VotingSituation m) (A : Finset (Fin m)) (i : Fin m) :
    votes (shiftVS ℓ N) A i =
      ℓ * (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ isWinnerIn π A i)).card +
        votes N A i := by
  simp only [votes_def, shiftVS_apply]
  rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  split_ifs <;> simp

/-- Proposition `trasforma` (first claim): for any `ℓ > 0`, `ℓ × N` is `q`-concordant with the
same ranking pattern as `N`. -/
theorem isQConcordant_smulVS {m : ℕ} {ℓ : ℕ} (hℓ : 0 < ℓ) (N : VotingSituation m)
    (σ : RankingPattern m) :
    IsQConcordant (smulVS ℓ N) σ ↔ IsQConcordant N σ := by
  refine forall_congr' fun A ↦ forall_congr' fun hA ↦ forall_congr' fun i ↦
    forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  simp only [votes_smulVS]
  exact and_congr
    (iff_congr Iff.rfl (Nat.mul_lt_mul_left hℓ))
    (iff_congr Iff.rfl (Nat.mul_right_inj (ne_of_gt hℓ)))

/-- Proposition `trasforma` (second claim): for any `ℓ`, `ℓ ⊕ N` is `q`-concordant with the
same ranking pattern as `N`. -/
theorem isQConcordant_shiftVS {m : ℕ} (ℓ : ℕ) (N : VotingSituation m) (σ : RankingPattern m) :
    IsQConcordant (shiftVS ℓ N) σ ↔ IsQConcordant N σ := by
  refine forall_congr' fun A ↦ forall_congr' fun hA ↦ forall_congr' fun i ↦
    forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  rw [votes_shiftVS, votes_shiftVS, card_isWinnerIn_eq A j.2 i.2]
  exact and_congr
    (iff_congr Iff.rfl (Nat.add_lt_add_iff_left))
    (iff_congr Iff.rfl Nat.add_right_inj)

end Papers.arxiv_2205_15679
