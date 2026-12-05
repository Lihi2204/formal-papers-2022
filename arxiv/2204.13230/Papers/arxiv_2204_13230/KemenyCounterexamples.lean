module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Saari, "Connecting Arrow's Theorem,
   voting theory, and the traveling salesperson problem", arXiv:2204.13230,
   https://arxiv.org/abs/2204.13230. Original paper copyright (c) 2022 Donald Saari, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13230.KemenyBorda

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Sharpness Witnesses for Kemeny–Borda–Transitive Converses

This module formalizes concrete and general $n \ge 5$ voter-profile counterexamples to the
converse assertions of Theorem  and Section 5 (,
lines 813–819) in `arXiv:2204.13230`, together with the $n = 4$ Kemeny-tie sharpness witness for
`ballotPrefers_bordaWinner_bordaLoser_of_kemeny_fin4`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_13230.counterexampleVec5`,
  `Papers.arxiv_2204_13230.counterexampleVoterCount5`,
  `Papers.arxiv_2204_13230.counterexampleProfile5`,
  `Papers.arxiv_2204_13230.counterexampleProfile5_spec`,
  `Papers.arxiv_2204_13230.exists_counterexample_kemtoborda_fin5`:
  concrete 5-candidate McGarvey-realized voter profile with transitive pairwise majorities,
  unique Borda winner `2`, unique Borda loser `1`, and unique Kemeny-optimal ranking
  `Equiv.refl (Fin 5)` ranking `1` strictly above `2` and having `0 < d_{1, 2}`.
* `Papers.arxiv_2204_13230.counterexampleVecGeFive`,
  `Papers.arxiv_2204_13230.asymVertexSum_counterexampleVecGeFive`,
  `Papers.arxiv_2204_13230.exists_counterexample_kemtoborda_ge_five`,
  `Papers.arxiv_2204_13230.exists_counterexample_stProj_top_bot_ge_five`:
  general $n \ge 5$ family of McGarvey-realized voter profiles refuting both the transitive and
  Kemeny-optimal converse assertions for every $n \ge 5$, as well as the Section 5 (`L813–819`)
  top-over-bottom `stProj` claim.
* `Papers.arxiv_2204_13230.counterexampleVecTie4`,
  `Papers.arxiv_2204_13230.counterexampleTieBallot4`,
  `Papers.arxiv_2204_13230.exists_counterexample_kemeny_tie_fin4`:
  $n = 4$ Kemeny-tie profile with non-constant Borda scores where an optimal Kemeny ballot places
  Borda loser `2` above Borda winner `1`, demonstrating sharpness of the uniqueness hypothesis in
  `ballotPrefers_bordaWinner_bordaLoser_of_kemeny_fin4`.

## Source correspondence

* Section 2 (, lines 242–244) and Section 5 (,
  lines 813–819): `counterexampleVec5`, `counterexampleProfile5`, `counterexampleVecGeFive`,
  `exists_counterexample_kemtoborda_ge_five`, `exists_counterexample_stProj_top_bot_ge_five`.
* Sharpness of $n = 4$ Kemeny converse (`KemenyBorda.lean`
  `ballotPrefers_bordaWinner_bordaLoser_of_kemeny_fin4`): `counterexampleVecTie4`,
  `counterexampleTieBallot4`, `exists_counterexample_kemeny_tie_fin4`.

## Formalization Notes

See `README.md#formalization-notes` for  and Section 5 (L813–819)
regarding $n \ge 5$ converse counterexamples and $n = 4$ non-unique Kemeny tie behavior.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2204_13230

/-! ### 1. General Structural Helpers for Counterexamples -/

private def skewUpperInt {n : ℕ} (f : Fin n → Fin n → ℤ) (i j : Fin n) : ℤ :=
  if i < j then f i j else if j < i then -f j i else 0

private theorem skewUpperInt_swap {n : ℕ} (f : Fin n → Fin n → ℤ) (i j : Fin n) :
    skewUpperInt f j i = -skewUpperInt f i j := by
  dsimp only [skewUpperInt]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_left_iff.mpr (fun h => absurd hij h),
      ite_eq_right_iff.mpr (fun h => absurd (lt_asymm hij h) id),
      ite_eq_left_iff.mpr (fun h => absurd hij h)]
  · simp
  · rw [ite_eq_left_iff.mpr (fun h => absurd hji h),
      ite_eq_right_iff.mpr (fun h => absurd (lt_asymm hji h) id),
      ite_eq_left_iff.mpr (fun h => absurd hji h), neg_neg]

private def ofSkewUpperInt {n : ℕ} (f : Fin n → Fin n → ℤ) : AsymPairSpace n :=
  ofSkewFun (fun i j => (skewUpperInt f i j : ℝ))
    (fun i j => by exact_mod_cast skewUpperInt_swap f i j)

private theorem asymEntry_ofSkewUpperInt_lt {n : ℕ} (f : Fin n → Fin n → ℤ)
    {i j : Fin n} (hij : i < j) :
    asymEntry (ofSkewUpperInt f) i j = (f i j : ℝ) := by
  dsimp only [ofSkewUpperInt]
  rw [asymEntry_ofSkewFun, skewUpperInt, ite_eq_left_iff.mpr fun h => absurd hij h]

private theorem exists_profile_ofSkewUpperInt {n : ℕ} (f : Fin n → Fin n → ℤ) :
    ∃ (N : ℕ) (P : Profile N n), profilePairVec P = ofSkewUpperInt f :=
  exists_profile_profilePairVec_eq_of_int (ofSkewUpperInt f) fun p =>
    ⟨f p.1.1 p.1.2, by rw [← asymEntry_of_lt _ p.2, asymEntry_ofSkewUpperInt_lt f p.2]⟩

private theorem isTransitivePairVec_of_lt_pos {n : ℕ} {d : AsymPairSpace n}
    (hpos : ∀ i j : Fin n, i < j → 0 < asymEntry d i j) : IsTransitivePairVec d := by
  rw [isTransitivePairVec_def]
  intro i j k hij hjk
  have hle : ∀ a b : Fin n, 0 ≤ asymEntry d a b → a ≤ b := fun a b hab => by
    by_contra hnot
    have hneg : asymEntry d a b < 0 := by
      rw [asymEntry_swap]
      linarith [hpos b a (lt_of_not_ge hnot)]
    linarith
  rcases eq_or_lt_of_le (le_trans (hle i j hij) (hle j k hjk)) with rfl | hik
  · simp
  · exact le_of_lt (hpos i k hik)

private theorem isUniqueKemenyOptimal_refl_of_lt_pos {n : ℕ} {d : AsymPairSpace n}
    (hpos : ∀ i j : Fin n, i < j → 0 < asymEntry d i j) :
    IsUniqueKemenyOptimal d (Equiv.refl (Fin n)) :=
  isUniqueKemenyOptimal_of_strict_pos fun i j hij =>
    hpos i j ((ballotPrefers_refl_iff i j).mp hij)

private theorem bordaScore_lt_iff_asymVertexSum_lt {N n : ℕ} (P : Profile N n) (j k : Fin n) :
    bordaScore P j < bordaScore P k ↔
      asymVertexSum (profilePairVec P) j < asymVertexSum (profilePairVec P) k := by
  have h := bordaScore_sub_bordaScore P k j
  constructor <;> intro hlt <;> linarith

private theorem bordaScore_le_iff_asymVertexSum_le {N n : ℕ} (P : Profile N n) (j k : Fin n) :
    bordaScore P j ≤ bordaScore P k ↔
      asymVertexSum (profilePairVec P) j ≤ asymVertexSum (profilePairVec P) k := by
  have h := bordaScore_sub_bordaScore P k j
  constructor <;> intro hle <;> linarith

private theorem isUniqueBordaWinner_of_asymVertexSum_lt {N n : ℕ} {P : Profile N n} {w : Fin n}
    (h : ∀ k : Fin n, k ≠ w →
      asymVertexSum (profilePairVec P) k < asymVertexSum (profilePairVec P) w) :
    IsUniqueBordaWinner P w := by
  rw [isUniqueBordaWinner_def]
  intro k hkw
  rw [bordaScore_lt_iff_asymVertexSum_lt]
  exact h k hkw

private theorem isUniqueBordaLoser_of_asymVertexSum_lt {N n : ℕ} {P : Profile N n} {l : Fin n}
    (h : ∀ k : Fin n, k ≠ l →
      asymVertexSum (profilePairVec P) l < asymVertexSum (profilePairVec P) k) :
    IsUniqueBordaLoser P l := by
  rw [isUniqueBordaLoser_def]; intro k hkl; rw [bordaScore_lt_iff_asymVertexSum_lt]; exact h k hkl

private theorem isBordaWinner_of_asymVertexSum_le {N n : ℕ} {P : Profile N n} {w : Fin n}
    (h : ∀ k : Fin n, asymVertexSum (profilePairVec P) k ≤ asymVertexSum (profilePairVec P) w) :
    IsBordaWinner P w := by
  rw [isBordaWinner_def]; intro k; rw [bordaScore_le_iff_asymVertexSum_le]; exact h k

private theorem isBordaLoser_of_asymVertexSum_le {N n : ℕ} {P : Profile N n} {l : Fin n}
    (h : ∀ k : Fin n, asymVertexSum (profilePairVec P) l ≤ asymVertexSum (profilePairVec P) k) :
    IsBordaLoser P l := by
  rw [isBordaLoser_def]; intro k; rw [bordaScore_le_iff_asymVertexSum_le]; exact h k

/-! ### 2. Concrete 5-Candidate Counterexample -/

private def counterexampleUpper5 (i j : Fin 5) : ℤ :=
  if i = 0 ∧ j = 1 then 18
  else if i = 2 ∧ j = 3 then 13
  else if i = 2 ∧ j = 4 then 11
  else 1

/-- Skew-symmetric integer pairwise vector in $\mathbb{R}_A^{\binom{5}{2}}$ with
upper-triangular entries $d_{0, 1} = 18$, $d_{2, 3} = 13$, $d_{2, 4} = 11$, and $d_{i, j} = 1$
for all other $0 \le i < j < 5$. -/
def counterexampleVec5 : AsymPairSpace 5 :=
  ofSkewUpperInt counterexampleUpper5

/-- Upper-triangular entries of `counterexampleVec5`. -/
theorem asymEntry_counterexampleVec5_of_lt {i j : Fin 5} (hij : i < j) :
    asymEntry counterexampleVec5 i j =
      if i = 0 ∧ j = 1 then 18
      else if i = 2 ∧ j = 3 then 13
      else if i = 2 ∧ j = 4 then 11
      else 1 := by
  rw [counterexampleVec5, asymEntry_ofSkewUpperInt_lt counterexampleUpper5 hij]
  dsimp only [counterexampleUpper5]
  split_ifs <;> norm_num

private theorem asymEntry_counterexampleVec5_lt_pos {i j : Fin 5} (hij : i < j) :
    0 < asymEntry counterexampleVec5 i j := by
  rw [asymEntry_counterexampleVec5_of_lt hij]
  split_ifs <;> norm_num

/-- Vertex sums $\mathcal{S}_A(A_j)$ of `counterexampleVec5` equal `(21, -15, 22, -14, -14)`. -/
theorem asymVertexSum_counterexampleVec5 :
    asymVertexSum counterexampleVec5 = ![21, -15, 22, -14, -14] := by
  funext j
  fin_cases j <;>
    · simp only [asymVertexSum_def, Fin.sum_univ_five, counterexampleVec5, ofSkewUpperInt,
        asymEntry_ofSkewFun, skewUpperInt, counterexampleUpper5]
      norm_num

/-- Existence of a finite voter profile realizing `counterexampleVec5`. -/
theorem exists_profile_counterexampleVec5 :
    ∃ (N : ℕ) (P : Profile N 5), profilePairVec P = counterexampleVec5 :=
  exists_profile_ofSkewUpperInt counterexampleUpper5

/-- Voter count in the realized 5-candidate counterexample profile `counterexampleProfile5`. -/
noncomputable def counterexampleVoterCount5 : ℕ :=
  Classical.choose exists_profile_counterexampleVec5

/-- Concrete 5-candidate voter profile realizing `counterexampleVec5`. -/
noncomputable def counterexampleProfile5 : Profile counterexampleVoterCount5 5 :=
  Classical.choose (Classical.choose_spec exists_profile_counterexampleVec5)

/-- The pairwise difference vector of `counterexampleProfile5` equals `counterexampleVec5`. -/
theorem profilePairVec_counterexampleProfile5 :
    profilePairVec counterexampleProfile5 = counterexampleVec5 :=
  Classical.choose_spec (Classical.choose_spec exists_profile_counterexampleVec5)

/-- Combined 5-candidate counterexample properties for `counterexampleProfile5`: unique Borda
winner `2`, unique Borda loser `1`, strict transitivity, unique Kemeny optimality of
`Equiv.refl (Fin 5)`, and strict reversal `1 ≻ 2` in both pairwise majority and Kemeny. -/
theorem counterexampleProfile5_spec :
    IsUniqueBordaWinner counterexampleProfile5 2 ∧
      IsBordaWinner counterexampleProfile5 2 ∧
      IsUniqueBordaLoser counterexampleProfile5 1 ∧
      IsBordaLoser counterexampleProfile5 1 ∧
      bordaScore counterexampleProfile5 1 < bordaScore counterexampleProfile5 2 ∧
      IsTransitivePairVec (profilePairVec counterexampleProfile5) ∧
      (∀ i j : Fin 5, i < j → 0 < asymEntry (profilePairVec counterexampleProfile5) i j) ∧
      IsUniqueKemenyOptimal (profilePairVec counterexampleProfile5) (Equiv.refl (Fin 5)) ∧
      0 < asymEntry (profilePairVec counterexampleProfile5) 1 2 ∧
      ballotPrefers (Equiv.refl (Fin 5)) 1 2 := by
  have hP := profilePairVec_counterexampleProfile5
  have hv := asymVertexSum_counterexampleVec5
  have hs0 : asymVertexSum (profilePairVec counterexampleProfile5) 0 = 21 := by
    rw [hP]; simpa using congrFun hv 0
  have hs1 : asymVertexSum (profilePairVec counterexampleProfile5) 1 = -15 := by
    rw [hP]; simpa using congrFun hv 1
  have hs2 : asymVertexSum (profilePairVec counterexampleProfile5) 2 = 22 := by
    rw [hP]; simpa using congrFun hv 2
  have hs3 : asymVertexSum (profilePairVec counterexampleProfile5) 3 = -14 := by
    rw [hP]; simpa using congrFun hv 3
  have hs4 : asymVertexSum (profilePairVec counterexampleProfile5) 4 = -14 := by
    rw [hP]; simpa using congrFun hv 4
  have hbw : IsUniqueBordaWinner counterexampleProfile5 2 :=
    isUniqueBordaWinner_of_asymVertexSum_lt fun k hk => by fin_cases k <;> simp_all <;> norm_num
  have hbl : IsUniqueBordaLoser counterexampleProfile5 1 :=
    isUniqueBordaLoser_of_asymVertexSum_lt fun k hk => by fin_cases k <;> simp_all <;> norm_num
  have hlt : bordaScore counterexampleProfile5 1 < bordaScore counterexampleProfile5 2 :=
    (isUniqueBordaWinner_def _ 2).mp hbw 1 (by decide)
  have hpos : ∀ i j : Fin 5,
      i < j → 0 < asymEntry (profilePairVec counterexampleProfile5) i j := fun i j hij => by
    rw [hP]; exact asymEntry_counterexampleVec5_lt_pos hij
  exact ⟨hbw, hbw.isBordaWinner, hbl, hbl.isBordaLoser, hlt,
    isTransitivePairVec_of_lt_pos hpos, hpos, isUniqueKemenyOptimal_refl_of_lt_pos hpos,
    hpos 1 2 (by decide), (ballotPrefers_refl_iff (1 : Fin 5) 2).mpr (by decide)⟩

/-- Candidate `2` is the unique Borda winner of `counterexampleProfile5`. -/
theorem isUniqueBordaWinner_counterexampleProfile5 :
    IsUniqueBordaWinner counterexampleProfile5 2 :=
  counterexampleProfile5_spec.1

/-- Candidate `1` is the unique Borda loser of `counterexampleProfile5`. -/
theorem isUniqueBordaLoser_counterexampleProfile5 :
    IsUniqueBordaLoser counterexampleProfile5 1 :=
  counterexampleProfile5_spec.2.2.1

/-- Borda loser `1` has strictly lower Borda score than Borda winner `2` in
`counterexampleProfile5`. -/
theorem bordaScore_counterexampleProfile5_lt :
    bordaScore counterexampleProfile5 1 < bordaScore counterexampleProfile5 2 :=
  counterexampleProfile5_spec.2.2.2.2.1

/-- The pairwise majority vector of `counterexampleProfile5` is transitive. -/
theorem isTransitivePairVec_counterexampleProfile5 :
    IsTransitivePairVec (profilePairVec counterexampleProfile5) :=
  counterexampleProfile5_spec.2.2.2.2.2.1

/-- `Equiv.refl (Fin 5)` is the unique Kemeny-optimal ranking for `counterexampleProfile5`. -/
theorem isUniqueKemenyOptimal_counterexampleProfile5 :
    IsUniqueKemenyOptimal (profilePairVec counterexampleProfile5) (Equiv.refl (Fin 5)) :=
  counterexampleProfile5_spec.2.2.2.2.2.2.2.1

/-- Existential 5-candidate counterexample to both converse directions for $n \ge 5$. -/
theorem exists_counterexample_kemtoborda_fin5 :
    ∃ (N : ℕ) (P : Profile N 5),
      IsUniqueBordaWinner P 2 ∧
        IsUniqueBordaLoser P 1 ∧
        bordaScore P 1 < bordaScore P 2 ∧
        IsTransitivePairVec (profilePairVec P) ∧
        IsUniqueKemenyOptimal (profilePairVec P) (Equiv.refl (Fin 5)) ∧
        0 < asymEntry (profilePairVec P) 1 2 ∧
        ballotPrefers (Equiv.refl (Fin 5)) 1 2 :=
  ⟨counterexampleVoterCount5, counterexampleProfile5,
    isUniqueBordaWinner_counterexampleProfile5, isUniqueBordaLoser_counterexampleProfile5,
    bordaScore_counterexampleProfile5_lt, isTransitivePairVec_counterexampleProfile5,
    isUniqueKemenyOptimal_counterexampleProfile5,
    counterexampleProfile5_spec.2.2.2.2.2.2.2.2.1,
    counterexampleProfile5_spec.2.2.2.2.2.2.2.2.2⟩

/-! ### 3. General $n \ge 5$ Counterexample Family -/

private def counterexampleUpperGeFive (n : ℕ) (i j : Fin n) : ℤ :=
  if i.1 = 0 ∧ j.1 = 1 then 18 * (n : ℤ)
  else if i.1 = 2 ∧ j.1 = 3 then 13 * (n : ℤ)
  else if i.1 = 2 ∧ j.1 = 4 then 11 * (n : ℤ)
  else 1

/-- Skew-symmetric integer pairwise vector in $\mathbb{R}_A^{\binom{n}{2}}$ with upper-triangular
entries $d_{0, 1} = 18n$, $d_{2, 3} = 13n$, $d_{2, 4} = 11n$, and $d_{i, j} = 1$ elsewhere. -/
def counterexampleVecGeFive (n : ℕ) : AsymPairSpace n :=
  ofSkewUpperInt (counterexampleUpperGeFive n)

/-- Upper-triangular entries of `counterexampleVecGeFive n`. -/
theorem asymEntry_counterexampleVecGeFive_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    asymEntry (counterexampleVecGeFive n) i j =
      if i.1 = 0 ∧ j.1 = 1 then 18 * (n : ℝ)
      else if i.1 = 2 ∧ j.1 = 3 then 13 * (n : ℝ)
      else if i.1 = 2 ∧ j.1 = 4 then 11 * (n : ℝ)
      else 1 := by
  rw [counterexampleVecGeFive, asymEntry_ofSkewUpperInt_lt (counterexampleUpperGeFive n) hij]
  dsimp only [counterexampleUpperGeFive]
  split_ifs <;> push_cast <;> rfl

private theorem asymEntry_counterexampleVecGeFive_lt_pos {n : ℕ} (hn : 5 ≤ n)
    {i j : Fin n} (hij : i < j) :
    0 < asymEntry (counterexampleVecGeFive n) i j := by
  rw [asymEntry_counterexampleVecGeFive_of_lt hij]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  split_ifs <;> linarith

private theorem card_filter_lt_fin {n : ℕ} (x : Fin n) :
    (Finset.univ.filter fun y : Fin n => y < x).card = x.1 := by
  have h : (Finset.univ.filter fun y : Fin n => y < x).card =
      (Finset.univ : Finset (Fin x.1)).card :=
    Finset.card_bij (fun y hy => (⟨y.1, (Finset.mem_filter.mp hy).2⟩ : Fin x.1))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin x.1 → ℕ) h))
      (fun z _ => ⟨⟨z.1, Nat.lt_trans z.2 x.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩)
  simpa using h

private theorem card_filter_gt_fin {n : ℕ} (x : Fin n) :
    (Finset.univ.filter fun y : Fin n => x < y).card = n - 1 - x.1 := by
  have h : (Finset.univ.filter fun y : Fin n => x < y).card =
      (Finset.univ : Finset (Fin (n - 1 - x.1))).card :=
    Finset.card_bij (fun y hy => ⟨y.1 - x.1 - 1, by
        have hy_lt := y.2; have hxy : x.1 < y.1 := (Finset.mem_filter.mp hy).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb heq => by
        have ha' : x.1 < a.1 := (Finset.mem_filter.mp ha).2
        have hb' : x.1 < b.1 := (Finset.mem_filter.mp hb).2
        have hv := congrArg (Fin.val : Fin (n - 1 - x.1) → ℕ) heq
        dsimp at hv; exact Fin.ext (by omega))
      (fun z _ => ⟨⟨x.1 + 1 + z.1, by have := z.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩,
        by ext; dsimp; omega⟩)
  simpa using h

private theorem sum_sign_fin {n : ℕ} (x : Fin n) :
    (∑ y : Fin n, if x < y then (1 : ℝ) else if y < x then -1 else 0) =
      (n : ℝ) - 1 - 2 * (x.1 : ℝ) := by
  have hterm : ∀ y : Fin n,
      (if x < y then (1 : ℝ) else if y < x then -1 else 0) =
        (if x < y then (1 : ℝ) else 0) - (if y < x then (1 : ℝ) else 0) := fun y => by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · simp [hxy, lt_asymm hxy]
    · simp
    · simp [hyx, lt_asymm hyx]
  have hgt : (∑ y : Fin n, if x < y then (1 : ℝ) else 0) = ((n - 1 - x.1 : ℕ) : ℝ) := by
    rw [← card_filter_gt_fin x, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_; split_ifs <;> simp
  have hlt : (∑ y : Fin n, if y < x then (1 : ℝ) else 0) = (x.1 : ℝ) := by
    rw [← card_filter_lt_fin x, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_; split_ifs <;> simp
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [hgt, hlt]
  have hx : x.1 + 1 ≤ n := x.2
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  ring

private theorem asymEntry_counterexampleVecGeFive_decomp {n : ℕ} (x y : Fin n) :
    asymEntry (counterexampleVecGeFive n) x y =
      (if x < y then (1 : ℝ) else if y < x then -1 else 0) +
        (if x.1 = 0 ∧ y.1 = 1 then 18 * (n : ℝ) - 1
          else if x.1 = 1 ∧ y.1 = 0 then -(18 * (n : ℝ) - 1) else 0) +
        (if x.1 = 2 ∧ y.1 = 3 then 13 * (n : ℝ) - 1
          else if x.1 = 3 ∧ y.1 = 2 then -(13 * (n : ℝ) - 1) else 0) +
        (if x.1 = 2 ∧ y.1 = 4 then 11 * (n : ℝ) - 1
          else if x.1 = 4 ∧ y.1 = 2 then -(11 * (n : ℝ) - 1) else 0) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hxy_nat : x.1 < y.1 := hxy
    rw [asymEntry_counterexampleVecGeFive_of_lt hxy, ite_eq_left_iff.mpr (fun h => absurd hxy h)]
    split_ifs <;> first | omega | ring
  · simp only [asymEntry_self, lt_irrefl, ↓reduceIte]
    split_ifs <;> first | omega | norm_num
  · have hyx_nat : y.1 < x.1 := hyx
    rw [asymEntry_swap, asymEntry_counterexampleVecGeFive_of_lt hyx,
      ite_eq_right_iff.mpr (fun h => absurd hyx (lt_asymm h)),
      ite_eq_left_iff.mpr (fun h => absurd hyx h)]
    split_ifs <;> first | omega | ring

private theorem sum_pair_corr {n : ℕ} {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (c : ℝ) (x : Fin n) :
    (∑ y : Fin n, if x.1 = a ∧ y.1 = b then c else if x.1 = b ∧ y.1 = a then -c else 0) =
      if x.1 = a then c else if x.1 = b then -c else 0 := by
  by_cases hxa : x.1 = a
  · rw [ite_eq_left_iff.mpr (fun h => absurd hxa h)]
    have hterm : ∀ y : Fin n,
        (if x.1 = a ∧ y.1 = b then c else if x.1 = b ∧ y.1 = a then -c else 0) =
          if y = ⟨b, hb⟩ then c else 0 := fun y => by
      by_cases hyb : y = ⟨b, hb⟩
      · subst hyb
        rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hxa, rfl⟩ h),
          ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      · have hyb' : y.1 ≠ b := fun h => hyb (Fin.ext h)
        rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hyb'),
          ite_eq_right_iff.mpr (fun h => absurd (hxa ▸ h.1) hab),
          ite_eq_right_iff.mpr (fun h => absurd h hyb)]
    simp_rw [hterm]; simp
  · by_cases hxb : x.1 = b
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hxa),
        ite_eq_left_iff.mpr (fun h => absurd hxb h)]
      have hterm : ∀ y : Fin n,
          (if x.1 = a ∧ y.1 = b then c else if x.1 = b ∧ y.1 = a then -c else 0) =
            if y = ⟨a, ha⟩ then -c else 0 := fun y => by
        by_cases hya : y = ⟨a, ha⟩
        · subst hya
          rw [ite_eq_right_iff.mpr (fun h => absurd (hxb ▸ h.1) hab.symm),
            ite_eq_left_iff.mpr (fun h => absurd ⟨hxb, rfl⟩ h),
            ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        · have hya' : y.1 ≠ a := fun h => hya (Fin.ext h)
          rw [ite_eq_right_iff.mpr (fun h => absurd (hxb ▸ h.1) hab.symm),
            ite_eq_right_iff.mpr (fun h => absurd h.2 hya'),
            ite_eq_right_iff.mpr (fun h => absurd h hya)]
      simp_rw [hterm]; simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hxa),
        ite_eq_right_iff.mpr (fun h => absurd h hxb)]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hxa),
        ite_eq_right_iff.mpr (fun h => absurd h.1 hxb)]

/-- Exact vertex sums $\mathcal{S}_A(A_x)$ of `counterexampleVecGeFive n` for all $n \ge 5$. -/
theorem asymVertexSum_counterexampleVecGeFive {n : ℕ} (hn : 5 ≤ n) (x : Fin n) :
    asymVertexSum (counterexampleVecGeFive n) x =
      if x.1 = 0 then 19 * (n : ℝ) - 2
      else if x.1 = 1 then -17 * (n : ℝ) - 2
      else if x.1 = 2 then 25 * (n : ℝ) - 7
      else if x.1 = 3 then -12 * (n : ℝ) - 6
      else if x.1 = 4 then -10 * (n : ℝ) - 8
      else (n : ℝ) - 1 - 2 * (x.1 : ℝ) := by
  rw [asymVertexSum_def]
  simp_rw [asymEntry_counterexampleVecGeFive_decomp, Finset.sum_add_distrib, sum_sign_fin x,
    sum_pair_corr (by omega : 0 < n) (by omega : 1 < n) (by decide) (18 * (n : ℝ) - 1) x,
    sum_pair_corr (by omega : 2 < n) (by omega : 3 < n) (by decide) (13 * (n : ℝ) - 1) x,
    sum_pair_corr (by omega : 2 < n) (by omega : 4 < n) (by decide) (11 * (n : ℝ) - 1) x]
  rcases (by omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 ∨ 5 ≤ x.1) with
    h | h | h | h | h | h
  · simp [h]; ring
  · simp [h]; ring
  · simp [h]; ring
  · simp [h]; ring
  · simp [h]; ring
  · simp only [show x.1 ≠ 0 by omega, show x.1 ≠ 1 by omega, show x.1 ≠ 2 by omega,
      show x.1 ≠ 3 by omega, show x.1 ≠ 4 by omega, ↓reduceIte]; ring

/-- For $x \ge 5$, `asymVertexSum (counterexampleVecGeFive n) x` lies in $[-(n - 1), n - 11]$. -/
theorem asymVertexSum_counterexampleVecGeFive_bounds {n : ℕ} (hn : 5 ≤ n) {x : Fin n}
    (hx : 5 ≤ x.1) :
    -((n : ℝ) - 1) ≤ asymVertexSum (counterexampleVecGeFive n) x ∧
      asymVertexSum (counterexampleVecGeFive n) x ≤ (n : ℝ) - 11 := by
  rw [asymVertexSum_counterexampleVecGeFive hn x]
  simp only [show x.1 ≠ 0 by omega, show x.1 ≠ 1 by omega, show x.1 ≠ 2 by omega,
    show x.1 ≠ 3 by omega, show x.1 ≠ 4 by omega, ↓reduceIte]
  have hx5 : (5 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hx
  have hxn : (x.1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : x.1 + 1 ≤ n := x.2
    have hreal : (x.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Existence of a finite $N$-voter profile realizing `counterexampleVecGeFive n` for all $n$. -/
theorem exists_profile_counterexampleVecGeFive (n : ℕ) :
    ∃ (N : ℕ) (P : Profile N n), profilePairVec P = counterexampleVecGeFive n :=
  exists_profile_ofSkewUpperInt (counterexampleUpperGeFive n)

/-- General $n \ge 5$ counterexample to both Kemeny–Borda–transitivity converse assertions:
there exist a finite profile $P$, unique Borda winner $w$, unique Borda loser $l$, and unique
Kemeny-optimal ranking $\sigma$ such that `profilePairVec P` is strictly transitive, yet the Borda
loser $l$ strictly beats the Borda winner $w$ both in pairwise majority and in $\sigma$. -/
theorem exists_counterexample_kemtoborda_ge_five {n : ℕ} (hn : 5 ≤ n) :
    ∃ (N : ℕ) (P : Profile N n) (w l : Fin n) (σ : Ballot n),
      IsUniqueBordaWinner P w ∧
        IsUniqueBordaLoser P l ∧
        bordaScore P l < bordaScore P w ∧
        IsTransitivePairVec (profilePairVec P) ∧
        (∀ i j : Fin n, i < j → 0 < asymEntry (profilePairVec P) i j) ∧
        IsUniqueKemenyOptimal (profilePairVec P) σ ∧
        0 < asymEntry (profilePairVec P) l w ∧
        ballotPrefers σ l w := by
  obtain ⟨N, P, hP⟩ := exists_profile_counterexampleVecGeFive n
  let w : Fin n := ⟨2, by omega⟩
  let l : Fin n := ⟨1, by omega⟩
  let σ : Ballot n := Equiv.refl (Fin n)
  have hn_real : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsw : asymVertexSum (profilePairVec P) w = 25 * (n : ℝ) - 7 := by
    rw [hP, asymVertexSum_counterexampleVecGeFive hn w]; simp [w]
  have hsl : asymVertexSum (profilePairVec P) l = -17 * (n : ℝ) - 2 := by
    rw [hP, asymVertexSum_counterexampleVecGeFive hn l]; simp [l]
  have hbw : IsUniqueBordaWinner P w := isUniqueBordaWinner_of_asymVertexSum_lt fun k hk => by
    have hk_ne2 : k.1 ≠ 2 := fun h => hk (Fin.ext h)
    rw [hsw, hP, asymVertexSum_counterexampleVecGeFive hn k]
    rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 3 ∨ k.1 = 4 ∨ 5 ≤ k.1) with
      h | h | h | h | hge5
    · simp [h]; linarith
    · simp [h]; linarith
    · simp [h]; linarith
    · simp [h]; linarith
    · have hbd := (asymVertexSum_counterexampleVecGeFive_bounds hn hge5).2
      rw [asymVertexSum_counterexampleVecGeFive hn k] at hbd
      simp only [show k.1 ≠ 0 by omega, show k.1 ≠ 1 by omega, hk_ne2,
        show k.1 ≠ 3 by omega, show k.1 ≠ 4 by omega, ↓reduceIte] at hbd ⊢
      linarith
  have hbl : IsUniqueBordaLoser P l := isUniqueBordaLoser_of_asymVertexSum_lt fun k hk => by
    have hk_ne1 : k.1 ≠ 1 := fun h => hk (Fin.ext h)
    rw [hsl, hP, asymVertexSum_counterexampleVecGeFive hn k]
    rcases (by omega : k.1 = 0 ∨ k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4 ∨ 5 ≤ k.1) with
      h | h | h | h | hge5
    · simp [h]; linarith
    · simp [h]; linarith
    · simp [h]; linarith
    · simp [h]; linarith
    · have hbd := (asymVertexSum_counterexampleVecGeFive_bounds hn hge5).1
      rw [asymVertexSum_counterexampleVecGeFive hn k] at hbd
      simp only [show k.1 ≠ 0 by omega, hk_ne1, show k.1 ≠ 2 by omega,
        show k.1 ≠ 3 by omega, show k.1 ≠ 4 by omega, ↓reduceIte] at hbd ⊢
      linarith
  have hlt : bordaScore P l < bordaScore P w :=
    (isUniqueBordaWinner_def P w).mp hbw l fun h => by
      have hv : (1 : ℕ) = 2 := congrArg Fin.val h; omega
  have hpos : ∀ i j : Fin n, i < j → 0 < asymEntry (profilePairVec P) i j := fun i j hij => by
    rw [hP]; exact asymEntry_counterexampleVecGeFive_lt_pos hn hij
  have hlw : l < w := Fin.lt_def.mpr (by change (1 : ℕ) < 2; omega)
  exact ⟨N, P, w, l, σ, hbw, hbl, hlt, isTransitivePairVec_of_lt_pos hpos, hpos,
    isUniqueKemenyOptimal_refl_of_lt_pos hpos, hpos l w hlw, (ballotPrefers_refl_iff l w).mpr hlw⟩

/-- Explicit counterexample for every $n \ge 5$ showing that strict top/bottom placement in
`stProj n (profilePairVec P)` together with `IsTransitivePairVec (profilePairVec P)` does not
guarantee `0 < asymEntry (profilePairVec P) w l`; in fact `0 < asymEntry (profilePairVec P) l w`.
-/
theorem exists_counterexample_stProj_top_bot_ge_five {n : ℕ} (hn : 5 ≤ n) :
    ∃ (N : ℕ) (P : Profile N n) (w l : Fin n),
      (∀ k : Fin n, k ≠ w → 0 < asymEntry (stProj n (profilePairVec P)) w k) ∧
        (∀ k : Fin n, k ≠ l → 0 < asymEntry (stProj n (profilePairVec P)) k l) ∧
        IsTransitivePairVec (profilePairVec P) ∧
        0 < asymEntry (profilePairVec P) l w := by
  obtain ⟨N, P, w, l, _, hbw, hbl, _, htrans, _, _, hlw_pos, _⟩ :=
    exists_counterexample_kemtoborda_ge_five hn
  refine ⟨N, P, w, l, fun k hkw => ?_, fun k hkl => ?_, htrans, hlw_pos⟩
  · exact (bordaScore_lt_iff_asymEntry_stProj_pos P w k).mp
      ((isUniqueBordaWinner_def P w).mp hbw k hkw)
  · exact (bordaScore_lt_iff_asymEntry_stProj_pos P k l).mp
      ((isUniqueBordaLoser_def P l).mp hbl k hkl)

/-! ### 4. Sharpness $n = 4$ Kemeny-Tie Witness -/

private def counterexampleUpperTie4 (i j : Fin 4) : ℤ :=
  if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 2 else 0

/-- Skew-symmetric integer vector in $\mathbb{R}_A^{\binom{4}{2}}$ with $d_{0, 2} = 2$,
$d_{1, 3} = 2$, and $0$ on all other upper-triangular pairs. -/
def counterexampleVecTie4 : AsymPairSpace 4 :=
  ofSkewUpperInt counterexampleUpperTie4

/-- Upper-triangular entries of `counterexampleVecTie4`. -/
theorem asymEntry_counterexampleVecTie4_of_lt {i j : Fin 4} (hij : i < j) :
    asymEntry counterexampleVecTie4 i j =
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 2 else 0 := by
  rw [counterexampleVecTie4, asymEntry_ofSkewUpperInt_lt counterexampleUpperTie4 hij]
  dsimp only [counterexampleUpperTie4]
  split_ifs <;> norm_num

/-- Vertex sums $\mathcal{S}_A(A_j)$ of `counterexampleVecTie4` equal `(2, 2, -2, -2)`. -/
theorem asymVertexSum_counterexampleVecTie4 :
    asymVertexSum counterexampleVecTie4 = ![2, 2, -2, -2] := by
  funext j
  fin_cases j <;>
    · simp only [asymVertexSum_def, Fin.sum_univ_four, counterexampleVecTie4, ofSkewUpperInt,
        asymEntry_ofSkewFun, skewUpperInt, counterexampleUpperTie4]
      norm_num

/-- Ballot `0 ≻ 2 ≻ 1 ≻ 3` on `Fin 4` witnessing Kemeny optimality with Borda loser `2` ranked
above Borda winner `1`. -/
def counterexampleTieBallot4 : Ballot 4 where
  toFun := ![0, 2, 1, 3]
  invFun := ![0, 2, 1, 3]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

@[simp, grind =]
theorem counterexampleTieBallot4_apply (r : Fin 4) :
    counterexampleTieBallot4 r = ![0, 2, 1, 3] r := by rfl

private theorem ballotPrefers_counterexampleTieBallot4_02 :
    ballotPrefers counterexampleTieBallot4 0 2 := by
  change ballotPrefers counterexampleTieBallot4
    (counterexampleTieBallot4 0) (counterexampleTieBallot4 1)
  rw [ballotPrefers_apply_iff]; decide

private theorem ballotPrefers_counterexampleTieBallot4_13 :
    ballotPrefers counterexampleTieBallot4 1 3 := by
  change ballotPrefers counterexampleTieBallot4
    (counterexampleTieBallot4 2) (counterexampleTieBallot4 3)
  rw [ballotPrefers_apply_iff]; decide

private theorem ballotPrefers_counterexampleTieBallot4_21 :
    ballotPrefers counterexampleTieBallot4 2 1 := by
  change ballotPrefers counterexampleTieBallot4
    (counterexampleTieBallot4 1) (counterexampleTieBallot4 2)
  rw [ballotPrefers_apply_iff]; decide

private theorem kemenyScore_counterexampleVecTie4 (τ : Ballot 4) :
    kemenyScore counterexampleVecTie4 τ =
      (if ballotPrefers τ 0 2 then (2 : ℝ) else -2) +
        (if ballotPrefers τ 1 3 then (2 : ℝ) else -2) := by
  rw [kemenyScore_def]
  simp only [Fin.sum_univ_four, counterexampleVecTie4, ofSkewUpperInt, asymEntry_ofSkewFun,
    skewUpperInt, counterexampleUpperTie4]
  norm_num
  have h20 : ballotRank τ 2 < ballotRank τ 0 ↔ ¬ ballotRank τ 0 < ballotRank τ 2 := by
    simpa only [ballotPrefers_iff_rank_lt] using (not_ballotPrefers_iff_of_ne τ (by decide)).symm
  have h31 : ballotRank τ 3 < ballotRank τ 1 ↔ ¬ ballotRank τ 1 < ballotRank τ 3 := by
    simpa only [ballotPrefers_iff_rank_lt] using (not_ballotPrefers_iff_of_ne τ (by decide)).symm
  simp only [h20, h31]
  by_cases h02 : ballotRank τ 0 < ballotRank τ 2 <;>
    by_cases h13 : ballotRank τ 1 < ballotRank τ 3 <;>
    simp [h02, h13]

/-- Ballot `counterexampleTieBallot4` (`0 ≻ 2 ≻ 1 ≻ 3`) is Kemeny-optimal for
`counterexampleVecTie4`. -/
theorem isKemenyOptimal_counterexampleVecTie4 :
    IsKemenyOptimal counterexampleVecTie4 counterexampleTieBallot4 := by
  rw [isKemenyOptimal_def]
  intro τ
  have hopt : kemenyScore counterexampleVecTie4 counterexampleTieBallot4 = 4 := by
    rw [kemenyScore_counterexampleVecTie4,
      ite_eq_left_iff.mpr (fun h => absurd ballotPrefers_counterexampleTieBallot4_02 h),
      ite_eq_left_iff.mpr (fun h => absurd ballotPrefers_counterexampleTieBallot4_13 h)]
    norm_num
  have hτ : kemenyScore counterexampleVecTie4 τ ≤ 4 := by
    rw [kemenyScore_counterexampleVecTie4]; split_ifs <;> norm_num
  linarith

/-- `counterexampleTieBallot4` is not uniquely Kemeny-optimal for `counterexampleVecTie4`, since
`Equiv.refl (Fin 4)` achieves the same maximum Kemeny score `4`. -/
theorem not_isUniqueKemenyOptimal_counterexampleVecTie4 :
    ¬ IsUniqueKemenyOptimal counterexampleVecTie4 counterexampleTieBallot4 := by
  intro huniq
  have hne : Equiv.refl (Fin 4) ≠ counterexampleTieBallot4 := by
    intro h
    have h1 := congrArg (fun f : Ballot 4 => f 1) h
    simp [counterexampleTieBallot4_apply] at h1
  have hrefl : kemenyScore counterexampleVecTie4 (Equiv.refl (Fin 4)) = 4 := by
    rw [kemenyScore_counterexampleVecTie4,
      ite_eq_left_iff.mpr (fun h =>
        absurd ((ballotPrefers_refl_iff (0 : Fin 4) 2).mpr (by decide)) h),
      ite_eq_left_iff.mpr (fun h =>
        absurd ((ballotPrefers_refl_iff (1 : Fin 4) 3).mpr (by decide)) h)]
    norm_num
  have hopt : kemenyScore counterexampleVecTie4 counterexampleTieBallot4 = 4 := by
    rw [kemenyScore_counterexampleVecTie4,
      ite_eq_left_iff.mpr (fun h => absurd ballotPrefers_counterexampleTieBallot4_02 h),
      ite_eq_left_iff.mpr (fun h => absurd ballotPrefers_counterexampleTieBallot4_13 h)]
    norm_num
  linarith [(isUniqueKemenyOptimal_def _ _).mp huniq (Equiv.refl (Fin 4)) hne]

/-- Existence of a finite voter profile realizing `counterexampleVecTie4`. -/
theorem exists_profile_counterexampleVecTie4 :
    ∃ (N : ℕ) (P : Profile N 4), profilePairVec P = counterexampleVecTie4 :=
  exists_profile_ofSkewUpperInt counterexampleUpperTie4

/-- Sharpness witness for `ballotPrefers_bordaWinner_bordaLoser_of_kemeny_fin4`: for $n = 4$,
there exists a finite voter profile $P$ with non-constant Borda scores (`bordaScore P 2 <
bordaScore P 1`), Borda winner `1`, Borda loser `2`, and Kemeny-optimal ranking
`counterexampleTieBallot4` (`0 ≻ 2 ≻ 1 ≻ 3`) that ranks `2` strictly above `1` (showing that the
uniqueness disjunction `huniq` cannot be omitted). -/
theorem exists_counterexample_kemeny_tie_fin4 :
    ∃ (N : ℕ) (P : Profile N 4),
      IsBordaWinner P 1 ∧
        IsBordaLoser P 2 ∧
        bordaScore P 2 < bordaScore P 1 ∧
        IsKemenyOptimal (profilePairVec P) counterexampleTieBallot4 ∧
        ballotPrefers counterexampleTieBallot4 2 1 := by
  obtain ⟨N, P, hP⟩ := exists_profile_counterexampleVecTie4
  have hv := asymVertexSum_counterexampleVecTie4
  have hs0 : asymVertexSum (profilePairVec P) 0 = 2 := by rw [hP]; simpa using congrFun hv 0
  have hs1 : asymVertexSum (profilePairVec P) 1 = 2 := by rw [hP]; simpa using congrFun hv 1
  have hs2 : asymVertexSum (profilePairVec P) 2 = -2 := by rw [hP]; simpa using congrFun hv 2
  have hs3 : asymVertexSum (profilePairVec P) 3 = -2 := by rw [hP]; simpa using congrFun hv 3
  have hbw : IsBordaWinner P 1 := isBordaWinner_of_asymVertexSum_le fun k => by
    fin_cases k <;> simp_all
  have hbl : IsBordaLoser P 2 := isBordaLoser_of_asymVertexSum_le fun k => by
    fin_cases k <;> simp_all
  have hlt : bordaScore P 2 < bordaScore P 1 := by
    rw [bordaScore_lt_iff_asymVertexSum_lt, hs2, hs1]; norm_num
  have hkopt : IsKemenyOptimal (profilePairVec P) counterexampleTieBallot4 := by
    rw [hP]; exact isKemenyOptimal_counterexampleVecTie4
  exact ⟨N, P, hbw, hbl, hlt, hkopt, ballotPrefers_counterexampleTieBallot4_21⟩

end Papers.arxiv_2204_13230
