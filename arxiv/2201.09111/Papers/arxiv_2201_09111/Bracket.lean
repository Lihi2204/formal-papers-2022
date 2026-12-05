module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sviatlana Kniahnitskaya, Michele Ortiz,
   Olivia Ramirez, Katharine Shultis, Hays Whitlatch, "Counting Power Domination Sets in
   Complete m-ary Trees", arXiv:2201.09111, https://arxiv.org/abs/2201.09111. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09111.Defs
public import Papers.arxiv_2201_09111.BracketComb

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Bracket Summation Bridge, Subtree Partition Counts, and Height-1 Identities

Specialization of `monotonePairSum` to the extended-tree Type II / Type I counts $H_{m,h}^k$ and
$E_{m,h}^k$ (`bracketSum`), the constructive combinatorial bijection identifying
`bracketSum m h l k` with stem- and root-avoiding subsets whose `m` extended branches decompose into
`l` Type II sets and `m - l` Type I sets, parallel branch-partition finsets on
`extCompleteMaryTree m (h + 1)` and `completeMaryTree m (h + 1)`, and the height-`1` bracket
identities.

## Main declarations

- **Bracket sum wrapper (`bracketSum`)**: `Papers.arxiv_2201_09111.bracketSum`,
  `Papers.arxiv_2201_09111.bracketSum_def`, `Papers.arxiv_2201_09111.bracketSum_of_neg`,
  `Papers.arxiv_2201_09111.bracketSum_of_gt`, `Papers.arxiv_2201_09111.bracketSum_ofNat`,
  `Papers.arxiv_2201_09111.bracketSum_eq_choose_mul_sum_antidiagonal`,
  `Papers.arxiv_2201_09111.bracketSum_eq_sum_powersetCard`,
  `Papers.arxiv_2201_09111.sum_filter_bracketSum_eq_sum_finAntidiagonal`,
  `Papers.arxiv_2201_09111.sum_bracketSum_eq_sum_finAntidiagonal_prod_add`,
  `Papers.arxiv_2201_09111.bracketSum_zero`, `Papers.arxiv_2201_09111.bracketSum_zero_int`.
- **Extended-tree branch-partition finsets and cardinality**:
  `Papers.arxiv_2201_09111.extSubtreeBracketFinsets`,
  `Papers.arxiv_2201_09111.coe_finsetExtCompleteMaryNoStemSuccEquiv_snd`,
  `Papers.arxiv_2201_09111.card_extSubtreeBracketFinsets`,
  `Papers.arxiv_2201_09111.extRootBracketFinsets`,
  `Papers.arxiv_2201_09111.card_extRootBracketFinsets`,
  `Papers.arxiv_2201_09111.pairwiseDisjoint_extSubtreeBracketFinsets`,
  `Papers.arxiv_2201_09111.pairwiseDisjoint_extRootBracketFinsets`,
  `Papers.arxiv_2201_09111.disjoint_extSubtree_extRootBracketFinsets`.
- **Complete-tree branch-partition finsets and cardinality**:
  `Papers.arxiv_2201_09111.maryNoRootBracketFinsets`,
  `Papers.arxiv_2201_09111.coe_finsetOptionSomeEquiv_finsetCompleteMarySuccEquiv_snd`,
  `Papers.arxiv_2201_09111.card_maryNoRootBracketFinsets`,
  `Papers.arxiv_2201_09111.maryRootBracketFinsets`,
  `Papers.arxiv_2201_09111.card_maryRootBracketFinsets`,
  `Papers.arxiv_2201_09111.pairwiseDisjoint_maryNoRootBracketFinsets`,
  `Papers.arxiv_2201_09111.pairwiseDisjoint_maryRootBracketFinsets`,
  `Papers.arxiv_2201_09111.disjoint_maryNoRoot_maryRootBracketFinsets`.
- **Height-1 bracket expressions**: `Papers.arxiv_2201_09111.helpCount_one_eq_bracketSum`,
  `Papers.arxiv_2201_09111.exitCount_one_eq_bracketSum`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.09111`, Section 2):
- Notation 2 (lines 182–187): `bracketSum` and its combinatorial identities.
- Lemma 1 (, lines 189–200): `extSubtreeBracketFinsets`,
  `card_extSubtreeBracketFinsets`, together with the root-included and complete-tree variants
  `extRootBracketFinsets`, `card_extRootBracketFinsets`, `maryNoRootBracketFinsets`,
  `card_maryNoRootBracketFinsets`, `maryRootBracketFinsets`, `card_maryRootBracketFinsets`, and
  pairwise disjointness lemmas.
- Corollary 1 (second part, lines 242–271): `bracketSum_zero`, `bracketSum_zero_int`,
  `helpCount_one_eq_bracketSum`, `exitCount_one_eq_bracketSum`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2201_09111

open SimpleGraph

/-! ### 1. Bracket Sum Wrapper and Height-0 Evaluation -/

section BracketSum

/-- The bracket summation $\langle \mathcal{H}^{\ell} \oplus \mathcal{E}^{m-\ell}
\rangle_{m,h}^{k}$, instantiated from `monotonePairSum` with weights `helpCount m h` and
`exitCount m h`. -/
noncomputable def bracketSum (m h l : ℕ) (k : ℤ) : ℕ :=
  monotonePairSum (helpCount m h) (exitCount m h) m l k

/-- Definitional unfolding of `bracketSum`. -/
theorem bracketSum_def (m h l : ℕ) (k : ℤ) :
    bracketSum m h l k = monotonePairSum (helpCount m h) (exitCount m h) m l k := rfl

/-- When `k < 0`, `bracketSum` vanishes. -/
@[simp]
theorem bracketSum_of_neg (m h l : ℕ) {k : ℤ} (hk : k < 0) : bracketSum m h l k = 0 :=
  monotonePairSum_of_neg (helpCount m h) (exitCount m h) m l hk

/-- When `m < l`, `bracketSum` vanishes. -/
@[simp]
theorem bracketSum_of_gt {m : ℕ} (h : ℕ) {l : ℕ} (hl : m < l) (k : ℤ) :
    bracketSum m h l k = 0 :=
  monotonePairSum_of_gt (helpCount m h) (exitCount m h) hl k

/-- Explicit sorted-tuple multinomial formula for `bracketSum` at a nonnegative integer `n`. -/
theorem bracketSum_ofNat (m h l n : ℕ) :
    bracketSum m h l n =
      ∑ ab ∈ monotonePairFinset m l n,
        m.choose l *
          Nat.multinomial (Finset.range (n + 1))
            (fun α ↦ (Finset.univ.filter (fun j ↦ ab.1 j = α)).card) *
          Nat.multinomial (Finset.range (n + 1))
            (fun β ↦ (Finset.univ.filter (fun j ↦ ab.2 j = β)).card) *
          (∏ i : Fin l, helpCount m h (ab.1 i)) *
          (∏ j : Fin (m - l), exitCount m h (ab.2 j)) :=
  monotonePairSum_ofNat (helpCount m h) (exitCount m h) m l n

/-- Explicit antidiagonal convolution formula for `bracketSum` when `l ≤ m`. -/
theorem bracketSum_eq_choose_mul_sum_antidiagonal (m h : ℕ) {l : ℕ} (hl : l ≤ m) (n : ℕ) :
    bracketSum m h l n =
      m.choose l * ∑ pq ∈ Finset.antidiagonal n,
        (∑ c₁ ∈ Finset.finAntidiagonal l pq.1, ∏ i : Fin l, helpCount m h (c₁ i)) *
          (∑ c₂ ∈ Finset.finAntidiagonal (m - l) pq.2,
            ∏ j : Fin (m - l), exitCount m h (c₂ j)) :=
  monotonePairSum_eq_choose_mul_sum_antidiagonal (helpCount m h) (exitCount m h) hl n

/-- Subset-partition formula for `bracketSum` when `l ≤ m`: sum over all compositions
`c ∈ Finset.finAntidiagonal m n` and all `l`-element subsets `I` of `Fin m`. -/
theorem bracketSum_eq_sum_powersetCard (m h : ℕ) {l : ℕ} (hl : l ≤ m) (n : ℕ) :
    bracketSum m h l n =
      ∑ c ∈ Finset.finAntidiagonal m n,
        ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard l,
          (∏ j ∈ I, helpCount m h (c j)) * (∏ j ∈ Finset.univ \ I, exitCount m h (c j)) :=
  monotonePairSum_eq_sum_powersetCard (helpCount m h) (exitCount m h) hl n

/-- Filtered sum over `l ≤ m` of `bracketSum` equals the sum over `Finset.finAntidiagonal m n`
and subsets `I : Finset (Fin m)` whose cardinality satisfies `p`. -/
theorem sum_filter_bracketSum_eq_sum_finAntidiagonal (m h n : ℕ)
    (p : ℕ → Prop) [DecidablePred p] :
    ∑ l ∈ (Finset.range (m + 1)).filter p, bracketSum m h l n =
      ∑ c ∈ Finset.finAntidiagonal m n,
        ∑ I ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun I ↦ p I.card),
          (∏ j ∈ I, helpCount m h (c j)) * (∏ j ∈ Finset.univ \ I, exitCount m h (c j)) :=
  sum_filter_monotonePairSum_eq_sum_finAntidiagonal (helpCount m h) (exitCount m h) m n p

/-- Full sum over `0 ≤ l ≤ m` of `bracketSum` collapses to the sum over compositions of
`∏ j, (helpCount m h (c j) + exitCount m h (c j))`. -/
theorem sum_bracketSum_eq_sum_finAntidiagonal_prod_add (m h n : ℕ) :
    ∑ l ∈ Finset.range (m + 1), bracketSum m h l n =
      ∑ c ∈ Finset.finAntidiagonal m n,
        ∏ j : Fin m, (helpCount m h (c j) + exitCount m h (c j)) :=
  sum_monotonePairSum_eq_sum_finAntidiagonal_prod_add (helpCount m h) (exitCount m h) m n

private lemma sum_finAntidiagonal_helpCount_zero (m r p : ℕ) :
    (∑ c ∈ Finset.finAntidiagonal r p, ∏ i : Fin r, helpCount m 0 (c i)) =
      if p = 0 then 1 else 0 := by
  classical
  have hprod : ∀ c : Fin r → ℕ,
      (∏ i : Fin r, helpCount m 0 (c i)) = if c = (fun _ ↦ 0) then 1 else 0 := fun c ↦ by
    split_ifs with hc
    · subst hc
      simp [helpCount_zero]
    · have hex : ∃ i : Fin r, c i ≠ 0 := by
        by_contra h
        push Not at h
        exact hc (funext h)
      obtain ⟨i, hi⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [helpCount_zero]
      simp [hi]
  simp_rw [hprod]
  simp only [Finset.sum_ite_eq', Finset.mem_finAntidiagonal, Finset.sum_const_zero]
  simp [eq_comm]

private lemma sum_finAntidiagonal_exitCount_zero (m r p : ℕ) :
    (∑ c ∈ Finset.finAntidiagonal r p, ∏ j : Fin r, exitCount m 0 (c j)) =
      if p = r then 1 else 0 := by
  classical
  have hprod : ∀ c : Fin r → ℕ,
      (∏ j : Fin r, exitCount m 0 (c j)) = if c = (fun _ ↦ 1) then 1 else 0 := fun c ↦ by
    split_ifs with hc
    · subst hc
      simp [exitCount_zero]
    · have hex : ∃ j : Fin r, c j ≠ 1 := by
        by_contra h
        push Not at h
        exact hc (funext h)
      obtain ⟨j, hj⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [exitCount_zero]
      have hjZ : (c j : ℤ) ≠ 1 := by omega
      simp [hjZ]
  simp_rw [hprod]
  simp only [Finset.sum_ite_eq', Finset.mem_finAntidiagonal, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  simp [eq_comm]

/-- Explicit height-`0` evaluation of `bracketSum` at nonnegative integer size `n` when
`l ≤ m`. -/
theorem bracketSum_zero (m l : ℕ) (hl : l ≤ m) (n : ℕ) :
    bracketSum m 0 l (n : ℤ) = if n = m - l then m.choose l else 0 := by
  classical
  rw [bracketSum_eq_choose_mul_sum_antidiagonal m 0 hl n]
  simp_rw [sum_finAntidiagonal_helpCount_zero, sum_finAntidiagonal_exitCount_zero]
  have hpair : ∀ pq : ℕ × ℕ,
      (if pq.1 = 0 then 1 else 0) * (if pq.2 = m - l then 1 else 0) =
        if pq = (0, m - l) then 1 else 0 := fun pq ↦ by
    rcases pq with ⟨p, q⟩
    by_cases hp : p = 0 <;> by_cases hq : q = m - l <;> simp [hp, hq]
  simp_rw [hpair]
  simp only [Finset.sum_ite_eq', Finset.mem_antidiagonal, zero_add]
  simp [eq_comm]

/-- Integer-indexed height-`0` evaluation of `bracketSum` for all `m, l : ℕ` and `k : ℤ`. -/
theorem bracketSum_zero_int (m l : ℕ) (k : ℤ) :
    bracketSum m 0 l k = if k = (m : ℤ) - (l : ℤ) then m.choose l else 0 := by
  by_cases hl : l ≤ m
  · by_cases hk : k < 0
    · rw [bracketSum_of_neg m 0 l hk]
      split_ifs with h
      · omega
      · rfl
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk)
      rw [bracketSum_zero m l hl n]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rfl
  · have hlt : m < l := lt_of_not_ge hl
    rw [bracketSum_of_gt 0 hlt k, Nat.choose_eq_zero_of_lt hlt]
    split_ifs <;> rfl

end BracketSum

/-! ### 2. Branch-Partition Finsets and Bijective Counting -/

section BranchPartitions

/-- The finset of stem- and root-avoiding subsets `S` of `extCompleteMaryTree m (h + 1)` of integer
size `k` whose `m` extended subtrees are all Type I or Type II, with exactly `l` Type II
branches. -/
noncomputable def extSubtreeBracketFinsets (m h l : ℕ) (k : ℤ) :
    Finset (Finset (Option (CompleteMaryVert m (h + 1)))) :=
  @Finset.filter _ (fun S ↦
    ∃ hnone : none ∉ S,
      some (completeMaryRoot m (h + 1)) ∉ S ∧ (S.card : ℤ) = k ∧
        (∀ i : Fin m,
          IsTypeI m h
            (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
              Set (Option (CompleteMaryVert m h))) ∨
          IsTypeII m h
            (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
              Set (Option (CompleteMaryVert m h)))) ∧
        (@Finset.filter (Fin m) (fun i ↦
          IsTypeII m h
            (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
              Set (Option (CompleteMaryVert m h))))
          (Classical.decPred _) Finset.univ).card = l)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `extSubtreeBracketFinsets`. -/
theorem extSubtreeBracketFinsets_def (m h l : ℕ) (k : ℤ) :
    extSubtreeBracketFinsets m h l k =
      @Finset.filter _ (fun S ↦
        ∃ hnone : none ∉ S,
          some (completeMaryRoot m (h + 1)) ∉ S ∧ (S.card : ℤ) = k ∧
            (∀ i : Fin m,
              IsTypeI m h
                (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
                  Set (Option (CompleteMaryVert m h))) ∨
              IsTypeII m h
                (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
                  Set (Option (CompleteMaryVert m h)))) ∧
            (@Finset.filter (Fin m) (fun i ↦
              IsTypeII m h
                (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
                  Set (Option (CompleteMaryVert m h))))
              (Classical.decPred _) Finset.univ).card = l)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `extSubtreeBracketFinsets`. -/
@[simp, grind =]
theorem mem_extSubtreeBracketFinsets (m h l : ℕ) (k : ℤ)
    (S : Finset (Option (CompleteMaryVert m (h + 1)))) :
    S ∈ extSubtreeBracketFinsets m h l k ↔
      ∃ hnone : none ∉ S,
        some (completeMaryRoot m (h + 1)) ∉ S ∧ (S.card : ℤ) = k ∧
          (∀ i : Fin m,
            IsTypeI m h
              (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
                Set (Option (CompleteMaryVert m h))) ∨
            IsTypeII m h
              (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
                Set (Option (CompleteMaryVert m h)))) ∧
          (@Finset.filter (Fin m) (fun i ↦
            IsTypeII m h
              (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
                Set (Option (CompleteMaryVert m h))))
            (Classical.decPred _) Finset.univ).card = l := by
  rw [extSubtreeBracketFinsets_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact and_iff_right (Finset.mem_univ S)

/-- Explicit subtree-restriction identity for the `i`-th branch of
`finsetExtCompleteMaryNoStemSuccEquiv`: as a set on `Option (CompleteMaryVert m h)`, it equals the
preimage of `S` under `extMarySubtreeEmbed m h i` with the stem `none` (corresponding to the root
`some (completeMaryRoot m (h + 1))`) removed. -/
theorem coe_finsetExtCompleteMaryNoStemSuccEquiv_snd (m h : ℕ)
    {S : Finset (Option (CompleteMaryVert m (h + 1)))} (hnone : none ∉ S) (i : Fin m) :
    (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
        Set (Option (CompleteMaryVert m h))) =
      (extMarySubtreeEmbed m h i) ⁻¹'
        (S : Set (Option (CompleteMaryVert m (h + 1)))) \ {none} := by
  ext x
  cases x with
  | none =>
    simp [((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).2]
  | some v =>
    simp

/-- The finset of stem-avoiding, root-containing subsets `S` of `extCompleteMaryTree m (h + 1)`
of integer size `k` whose `m` extended subtrees are all Type I or Type II, with exactly `l`
Type II branches. -/
noncomputable def extRootBracketFinsets (m h l : ℕ) (k : ℤ) :
    Finset (Finset (Option (CompleteMaryVert m (h + 1)))) :=
  @Finset.filter _ (fun S ↦
    ∃ hnone : none ∉ S,
      some (completeMaryRoot m (h + 1)) ∈ S ∧ (S.card : ℤ) = k ∧
        (∀ i : Fin m,
          IsTypeI m h
            (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
              Set (Option (CompleteMaryVert m h))) ∨
          IsTypeII m h
            (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
              Set (Option (CompleteMaryVert m h)))) ∧
        (@Finset.filter (Fin m) (fun i ↦
          IsTypeII m h
            (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
              Set (Option (CompleteMaryVert m h))))
          (Classical.decPred _) Finset.univ).card = l)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `extRootBracketFinsets`. -/
theorem extRootBracketFinsets_def (m h l : ℕ) (k : ℤ) :
    extRootBracketFinsets m h l k =
      @Finset.filter _ (fun S ↦
        ∃ hnone : none ∉ S,
          some (completeMaryRoot m (h + 1)) ∈ S ∧ (S.card : ℤ) = k ∧
            (∀ i : Fin m,
              IsTypeI m h
                (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
                  Set (Option (CompleteMaryVert m h))) ∨
              IsTypeII m h
                (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
                  Set (Option (CompleteMaryVert m h)))) ∧
            (@Finset.filter (Fin m) (fun i ↦
              IsTypeII m h
                (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
                  Set (Option (CompleteMaryVert m h))))
              (Classical.decPred _) Finset.univ).card = l)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `extRootBracketFinsets`. -/
@[simp, grind =]
theorem mem_extRootBracketFinsets (m h l : ℕ) (k : ℤ)
    (S : Finset (Option (CompleteMaryVert m (h + 1)))) :
    S ∈ extRootBracketFinsets m h l k ↔
      ∃ hnone : none ∉ S,
        some (completeMaryRoot m (h + 1)) ∈ S ∧ (S.card : ℤ) = k ∧
          (∀ i : Fin m,
            IsTypeI m h
              (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
                Set (Option (CompleteMaryVert m h))) ∨
            IsTypeII m h
              (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
                Set (Option (CompleteMaryVert m h)))) ∧
          (@Finset.filter (Fin m) (fun i ↦
            IsTypeII m h
              (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
                Set (Option (CompleteMaryVert m h))))
            (Classical.decPred _) Finset.univ).card = l := by
  rw [extRootBracketFinsets_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact and_iff_right (Finset.mem_univ S)

/-- The finset of root-avoiding subsets `S` of `completeMaryTree m (h + 1)` of integer size `k`
whose `m` branches are all Type I or Type II, with exactly `l` Type II branches. -/
noncomputable def maryNoRootBracketFinsets (m h l : ℕ) (k : ℤ) :
    Finset (Finset (CompleteMaryVert m (h + 1))) :=
  @Finset.filter _ (fun S ↦
    completeMaryRoot m (h + 1) ∉ S ∧ (S.card : ℤ) = k ∧
      (∀ i : Fin m,
        IsTypeI m h
          ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
            Set (Option (CompleteMaryVert m h))) ∨
        IsTypeII m h
          ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
            Set (Option (CompleteMaryVert m h)))) ∧
      (@Finset.filter (Fin m) (fun i ↦
        IsTypeII m h
          ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
            Set (Option (CompleteMaryVert m h))))
        (Classical.decPred _) Finset.univ).card = l)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `maryNoRootBracketFinsets`. -/
theorem maryNoRootBracketFinsets_def (m h l : ℕ) (k : ℤ) :
    maryNoRootBracketFinsets m h l k =
      @Finset.filter _ (fun S ↦
        completeMaryRoot m (h + 1) ∉ S ∧ (S.card : ℤ) = k ∧
          (∀ i : Fin m,
            IsTypeI m h
              ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
                Set (Option (CompleteMaryVert m h))) ∨
            IsTypeII m h
              ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
                Set (Option (CompleteMaryVert m h)))) ∧
          (@Finset.filter (Fin m) (fun i ↦
            IsTypeII m h
              ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
                Set (Option (CompleteMaryVert m h))))
            (Classical.decPred _) Finset.univ).card = l)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `maryNoRootBracketFinsets`. -/
@[simp, grind =]
theorem mem_maryNoRootBracketFinsets (m h l : ℕ) (k : ℤ)
    (S : Finset (CompleteMaryVert m (h + 1))) :
    S ∈ maryNoRootBracketFinsets m h l k ↔
      completeMaryRoot m (h + 1) ∉ S ∧ (S.card : ℤ) = k ∧
        (∀ i : Fin m,
          IsTypeI m h
            ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
              Set (Option (CompleteMaryVert m h))) ∨
          IsTypeII m h
            ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
              Set (Option (CompleteMaryVert m h)))) ∧
        (@Finset.filter (Fin m) (fun i ↦
          IsTypeII m h
            ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
              Set (Option (CompleteMaryVert m h))))
          (Classical.decPred _) Finset.univ).card = l := by
  rw [maryNoRootBracketFinsets_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact and_iff_right (Finset.mem_univ S)

/-- Explicit subtree-restriction identity for the `i`-th branch of
`finsetCompleteMarySuccEquiv` lifted via `finsetOptionSomeEquiv`: it equals the preimage of `S`
under `marySubtreeEmbed m h i` with the stem `none` removed. -/
theorem coe_finsetOptionSomeEquiv_finsetCompleteMarySuccEquiv_snd (m h : ℕ)
    (S : Finset (CompleteMaryVert m (h + 1))) (i : Fin m) :
    ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
        Set (Option (CompleteMaryVert m h))) =
      (marySubtreeEmbed m h i) ⁻¹' (S : Set (CompleteMaryVert m (h + 1))) \ {none} := by
  ext x
  cases x with
  | none => simp
  | some v => simp

/-- The finset of root-containing subsets `S` of `completeMaryTree m (h + 1)` of integer size `k`
whose `m` branches are all Type I or Type II, with exactly `l` Type II branches. -/
noncomputable def maryRootBracketFinsets (m h l : ℕ) (k : ℤ) :
    Finset (Finset (CompleteMaryVert m (h + 1))) :=
  @Finset.filter _ (fun S ↦
    completeMaryRoot m (h + 1) ∈ S ∧ (S.card : ℤ) = k ∧
      (∀ i : Fin m,
        IsTypeI m h
          ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
            Set (Option (CompleteMaryVert m h))) ∨
        IsTypeII m h
          ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
            Set (Option (CompleteMaryVert m h)))) ∧
      (@Finset.filter (Fin m) (fun i ↦
        IsTypeII m h
          ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
            Set (Option (CompleteMaryVert m h))))
        (Classical.decPred _) Finset.univ).card = l)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `maryRootBracketFinsets`. -/
theorem maryRootBracketFinsets_def (m h l : ℕ) (k : ℤ) :
    maryRootBracketFinsets m h l k =
      @Finset.filter _ (fun S ↦
        completeMaryRoot m (h + 1) ∈ S ∧ (S.card : ℤ) = k ∧
          (∀ i : Fin m,
            IsTypeI m h
              ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
                Set (Option (CompleteMaryVert m h))) ∨
            IsTypeII m h
              ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
                Set (Option (CompleteMaryVert m h)))) ∧
          (@Finset.filter (Fin m) (fun i ↦
            IsTypeII m h
              ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
                Set (Option (CompleteMaryVert m h))))
            (Classical.decPred _) Finset.univ).card = l)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `maryRootBracketFinsets`. -/
@[simp, grind =]
theorem mem_maryRootBracketFinsets (m h l : ℕ) (k : ℤ)
    (S : Finset (CompleteMaryVert m (h + 1))) :
    S ∈ maryRootBracketFinsets m h l k ↔
      completeMaryRoot m (h + 1) ∈ S ∧ (S.card : ℤ) = k ∧
        (∀ i : Fin m,
          IsTypeI m h
            ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
              Set (Option (CompleteMaryVert m h))) ∨
          IsTypeII m h
            ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
              Set (Option (CompleteMaryVert m h)))) ∧
        (@Finset.filter (Fin m) (fun i ↦
          IsTypeII m h
            ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
              Set (Option (CompleteMaryVert m h))))
          (Classical.decPred _) Finset.univ).card = l := by
  rw [maryRootBracketFinsets_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact and_iff_right (Finset.mem_univ S)

private lemma notMem_none_of_mem_ite {m h : ℕ} {I : Finset (Fin m)} {c : Fin m → ℕ}
    {i : Fin m} {T : Finset (Option (CompleteMaryVert m h))}
    (hT : T ∈ if i ∈ I then typeIIFinsets m h (c i) else typeIFinsets m h (c i)) :
    none ∉ T := by
  by_cases hi : i ∈ I
  · simp only [hi, ↓reduceIte, mem_typeIIFinsets] at hT
    exact hT.1.notMem_none
  · simp only [hi, ↓reduceIte, mem_typeIFinsets] at hT
    exact hT.1.notMem_none

private lemma mem_ite_type_card {m h : ℕ} {I : Finset (Fin m)} {c : Fin m → ℕ}
    {i : Fin m} {T : Finset (Option (CompleteMaryVert m h))}
    (hT : T ∈ if i ∈ I then typeIIFinsets m h (c i) else typeIFinsets m h (c i)) :
    (IsTypeI m h (T : Set (Option (CompleteMaryVert m h))) ∨
      IsTypeII m h (T : Set (Option (CompleteMaryVert m h)))) ∧
    (IsTypeII m h (T : Set (Option (CompleteMaryVert m h))) ↔ i ∈ I) ∧
    T.card = c i := by
  by_cases hi : i ∈ I
  · simp only [hi, ↓reduceIte, mem_typeIIFinsets, Nat.cast_inj] at hT
    exact ⟨Or.inr hT.1, ⟨fun _ ↦ hi, fun _ ↦ hT.1⟩, hT.2⟩
  · simp only [hi, ↓reduceIte, mem_typeIFinsets, Nat.cast_inj] at hT
    exact ⟨Or.inl hT.1, ⟨fun hII ↦ absurd hII hT.1.not_isTypeII, fun h ↦ absurd h hi⟩, hT.2⟩

private lemma filter_isTypeII_card_eq_of_eq {m h : ℕ}
    {f g : Fin m → Finset (Option (CompleteMaryVert m h))} (hfg : ∀ i, f i = g i) :
    (@Finset.filter (Fin m) (fun i ↦ IsTypeII m h (f i : Set (Option (CompleteMaryVert m h))))
      (Classical.decPred _) Finset.univ).card =
    (@Finset.filter (Fin m) (fun i ↦ IsTypeII m h (g i : Set (Option (CompleteMaryVert m h))))
      (Classical.decPred _) Finset.univ).card := by
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfg i]

/-- Branch-partition cardinality theorem on `extCompleteMaryTree m (h + 1)`: for all `m, h, l : ℕ`
and `k : ℤ`, `bracketSum m h l k` equals the number of stem- and root-avoiding subsets of size `k`
for which `l` extended subtrees receive Type II sets and `m - l` extended subtrees receive Type I
sets. -/
theorem card_extSubtreeBracketFinsets (m h l : ℕ) (k : ℤ) :
    (extSubtreeBracketFinsets m h l k).card = bracketSum m h l k := by
  classical
  by_cases hk : k < 0
  · have hempty : extSubtreeBracketFinsets m h l k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      obtain ⟨_, _, hcard, _⟩ := (mem_extSubtreeBracketFinsets m h l k S).mp hS
      omega
    rw [hempty, Finset.card_empty, bracketSum_of_neg m h l hk]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk)
    by_cases hl : m < l
    · have hempty : extSubtreeBracketFinsets m h l (n : ℤ) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        obtain ⟨hnone, _, _, _, hcount⟩ := (mem_extSubtreeBracketFinsets m h l (n : ℤ) S).mp hS
        have hle : (@Finset.filter (Fin m) (fun i ↦
            IsTypeII m h
              (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
                Set (Option (CompleteMaryVert m h))))
            (Classical.decPred _) Finset.univ).card ≤ m :=
          (Finset.card_filter_le _ _).trans_eq (by simp)
        omega
      rw [hempty, Finset.card_empty, bracketSum_of_gt h hl (n : ℤ)]
    · have hl_le : l ≤ m := le_of_not_gt hl
      let e := finsetExtCompleteMaryNoStemSuccEquiv m h
      let P : Finset ((c : Fin m → ℕ) × (I : Finset (Fin m)) ×
          (Fin m → Finset (Option (CompleteMaryVert m h)))) :=
        (Finset.finAntidiagonal m n).sigma fun c ↦
          ((Finset.univ : Finset (Fin m)).powersetCard l).sigma fun I ↦
            Fintype.piFinset fun i ↦
              if i ∈ I then typeIIFinsets m h (c i) else typeIFinsets m h (c i)
      have hPcard : P.card = bracketSum m h l n := by
        rw [bracketSum_eq_sum_powersetCard m h hl_le n]
        simp only [P, Finset.card_sigma, Fintype.card_piFinset]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
        have hprod :
            ∏ i : Fin m, (if i ∈ I then typeIIFinsets m h (c i) else typeIFinsets m h (c i)).card =
              ∏ i : Fin m, (if i ∈ I then helpCount m h (c i) else exitCount m h (c i)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp [helpCount_def, exitCount_def]
        rw [hprod, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
        congr 2
        ext i
        simp
      rw [← hPcard]
      symm
      refine Finset.card_bij
        (fun x hx ↦
          (e.symm (false, fun i ↦ ⟨x.2.2 i,
            notMem_none_of_mem_ite (Fintype.mem_piFinset.mp
              (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx).2).2 i)⟩)).1)
        (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_) (fun S hS ↦ ?_)
      · rcases x with ⟨c, I, f⟩
        simp only [P, Finset.mem_sigma, Finset.mem_finAntidiagonal, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, Fintype.mem_piFinset] at hx
        rcases hx with ⟨hc, hI, hf⟩
        let S_sub := e.symm (false, fun i ↦ ⟨f i, notMem_none_of_mem_ite (hf i)⟩)
        have heS : e S_sub = (false, fun i ↦ ⟨f i, notMem_none_of_mem_ite (hf i)⟩) :=
          e.apply_symm_apply _
        have hroot : some (completeMaryRoot m (h + 1)) ∉ S_sub.1 := by
          have h1 := congrArg Prod.fst heS
          rw [finsetExtCompleteMaryNoStemSuccEquiv_fst] at h1
          simpa using h1
        have hbranch : ∀ i : Fin m, ((e S_sub).2 i).1 = f i := fun i ↦
          congrArg Subtype.val (congrFun (congrArg Prod.snd heS) i)
        have hcard : (S_sub.1.card : ℤ) = (n : ℤ) := by
          have hcs := card_finsetExtCompleteMaryNoStemSuccEquiv m h S_sub
          have h1 : (e S_sub).1 = false := congrArg Prod.fst heS
          rw [h1] at hcs
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hcs
          have hsum : ∑ i : Fin m, ((e S_sub).2 i).1.card = n := by
            rw [← hc]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [hbranch i, (mem_ite_type_card (hf i)).2.2]
          exact_mod_cast hcs.trans hsum
        have htypes : ∀ i : Fin m,
            IsTypeI m h (((e S_sub).2 i).1 : Set (Option (CompleteMaryVert m h))) ∨
              IsTypeII m h (((e S_sub).2 i).1 : Set (Option (CompleteMaryVert m h))) := fun i ↦ by
          rw [hbranch i]
          exact (mem_ite_type_card (hf i)).1
        have hfilt : (@Finset.filter (Fin m) (fun i ↦
              IsTypeII m h (((e S_sub).2 i).1 : Set (Option (CompleteMaryVert m h))))
            (Classical.decPred _) Finset.univ) = I := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hbranch i]
          exact (mem_ite_type_card (hf i)).2.1
        rw [mem_extSubtreeBracketFinsets]
        refine ⟨S_sub.2, hroot, hcard, htypes, ?_⟩
        rw [hfilt, hI]
      · rcases x₁ with ⟨c₁, I₁, f₁⟩
        rcases x₂ with ⟨c₂, I₂, f₂⟩
        simp only [P, Finset.mem_sigma, Fintype.mem_piFinset] at hx₁ hx₂
        have hf₁ := hx₁.2.2
        have hf₂ := hx₂.2.2
        have hsub :
            (e.symm (false, fun i ↦ ⟨f₁ i, notMem_none_of_mem_ite (hf₁ i)⟩)) =
              (e.symm (false, fun i ↦ ⟨f₂ i, notMem_none_of_mem_ite (hf₂ i)⟩)) :=
          Subtype.ext hEq
        have hpair := congrArg Prod.snd (e.symm.injective hsub)
        have hfeq : f₁ = f₂ := funext fun i ↦ congrArg Subtype.val (congrFun hpair i)
        have hceq : c₁ = c₂ := funext fun i ↦ by
          rw [← (mem_ite_type_card (hf₁ i)).2.2, ← (mem_ite_type_card (hf₂ i)).2.2, hfeq]
        have hIeq : I₁ = I₂ := Finset.ext fun i ↦ by
          rw [← (mem_ite_type_card (hf₁ i)).2.1, ← (mem_ite_type_card (hf₂ i)).2.1, hfeq]
        subst hceq hIeq hfeq
        rfl
      · obtain ⟨hnone, hroot, hcard, htypes, hcount⟩ :=
          (mem_extSubtreeBracketFinsets m h l (n : ℤ) S).mp hS
        let f : Fin m → Finset (Option (CompleteMaryVert m h)) := fun i ↦ ((e ⟨S, hnone⟩).2 i).1
        let c : Fin m → ℕ := fun i ↦ (f i).card
        let I : Finset (Fin m) :=
          @Finset.filter (Fin m) (fun i ↦ IsTypeII m h (f i : Set (Option (CompleteMaryVert m h))))
            (Classical.decPred _) Finset.univ
        have hfst : (e ⟨S, hnone⟩).1 = false := by
          rw [finsetExtCompleteMaryNoStemSuccEquiv_fst]
          simp [hroot]
        have hsum : ∑ i : Fin m, c i = n := by
          have hcs := card_finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩
          rw [hfst] at hcs
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hcs
          have hSn : S.card = n := by exact_mod_cast hcard
          exact hcs.symm.trans hSn
        have hfmem : ∀ i : Fin m,
            f i ∈ if i ∈ I then typeIIFinsets m h (c i) else typeIFinsets m h (c i) := fun i ↦ by
          by_cases hi : i ∈ I
          · have hiII : IsTypeII m h (f i : Set (Option (CompleteMaryVert m h))) := by
              simpa [I] using hi
            simp only [hi, ↓reduceIte, mem_typeIIFinsets]
            exact ⟨hiII, rfl⟩
          · have hnotII : ¬ IsTypeII m h (f i : Set (Option (CompleteMaryVert m h))) := by
              simpa [I] using hi
            have hI_type : IsTypeI m h (f i : Set (Option (CompleteMaryVert m h))) :=
              (htypes i).resolve_right hnotII
            simp only [hi, ↓reduceIte, mem_typeIFinsets]
            exact ⟨hI_type, rfl⟩
        have hxP : (⟨c, I, f⟩ : (c : Fin m → ℕ) × (I : Finset (Fin m)) ×
            (Fin m → Finset (Option (CompleteMaryVert m h)))) ∈ P := by
          simp only [P, Finset.mem_sigma, Finset.mem_finAntidiagonal, Finset.mem_powersetCard,
            Finset.subset_univ, true_and, Fintype.mem_piFinset]
          exact ⟨hsum, hcount, hfmem⟩
        refine ⟨⟨c, I, f⟩, hxP, ?_⟩
        have heq_pair : (false, fun i ↦ ⟨f i, notMem_none_of_mem_ite (hfmem i)⟩) =
            e ⟨S, hnone⟩ := by
          refine Prod.ext hfst.symm (funext fun i ↦ Subtype.ext rfl)
        dsimp only
        rw [heq_pair, e.symm_apply_apply ⟨S, hnone⟩]

private lemma branch_insert_root_eq (m h : ℕ)
    {S : Finset (Option (CompleteMaryVert m (h + 1)))} (hnone : none ∉ S)
    (hnone' : none ∉ insert (some (completeMaryRoot m (h + 1))) S) (i : Fin m) :
    ((finsetExtCompleteMaryNoStemSuccEquiv m h
      ⟨insert (some (completeMaryRoot m (h + 1))) S, hnone'⟩).2 i).1 =
      ((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 := by
  ext x
  cases x with
  | none =>
    simp [((finsetExtCompleteMaryNoStemSuccEquiv m h _).2 i).2]
  | some v =>
    simp

/-- Root-included branch-partition cardinality theorem on `extCompleteMaryTree m (h + 1)`: for all
`m, h, l : ℕ` and `k : ℤ`, `bracketSum m h l (k - 1)` equals the number of stem-avoiding,
root-containing subsets of size `k` for which `l` extended subtrees receive Type II sets and
`m - l` extended subtrees receive Type I sets. -/
theorem card_extRootBracketFinsets (m h l : ℕ) (k : ℤ) :
    (extRootBracketFinsets m h l k).card = bracketSum m h l (k - 1) := by
  rw [← card_extSubtreeBracketFinsets m h l (k - 1)]
  symm
  refine Finset.card_bij (fun S _ ↦ insert (some (completeMaryRoot m (h + 1))) S)
    (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ hEq ↦ ?_) (fun T hT ↦ ?_)
  · obtain ⟨hnone, hroot, hcard, htypes, hcount⟩ :=
      (mem_extSubtreeBracketFinsets m h l (k - 1) S).mp hS
    have hnone' : none ∉ insert (some (completeMaryRoot m (h + 1))) S := by simp [hnone]
    have hcard' : ((insert (some (completeMaryRoot m (h + 1))) S).card : ℤ) = k := by
      rw [Finset.card_insert_of_notMem hroot, Nat.cast_add, Nat.cast_one, hcard, sub_add_cancel]
    have hbr := branch_insert_root_eq m h hnone hnone'
    rw [mem_extRootBracketFinsets]
    exact ⟨hnone', Finset.mem_insert_self _ _, hcard', fun i ↦ (hbr i).symm ▸ htypes i,
      (filter_isTypeII_card_eq_of_eq hbr).trans hcount⟩
  · have hr₁ := ((mem_extSubtreeBracketFinsets m h l (k - 1) S₁).mp hS₁).2.1
    have hr₂ := ((mem_extSubtreeBracketFinsets m h l (k - 1) S₂).mp hS₂).2.1
    have h1 := congrArg (fun T : Finset (Option (CompleteMaryVert m (h + 1))) ↦
      T.erase (some (completeMaryRoot m (h + 1)))) hEq
    simpa [Finset.erase_insert hr₁, Finset.erase_insert hr₂] using h1
  · obtain ⟨hnone, hroot, hcard, htypes, hcount⟩ :=
      (mem_extRootBracketFinsets m h l k T).mp hT
    let S := T.erase (some (completeMaryRoot m (h + 1)))
    have hnoneS : none ∉ S := fun hm ↦ hnone (Finset.mem_of_mem_erase hm)
    have hrootS : some (completeMaryRoot m (h + 1)) ∉ S := Finset.notMem_erase _ _
    have hinsert : insert (some (completeMaryRoot m (h + 1))) S = T := Finset.insert_erase hroot
    have hcardS : (S.card : ℤ) = k - 1 := by
      have hc : (T.card : ℤ) = (S.card : ℤ) + 1 := by
        rw [← hinsert, Finset.card_insert_of_notMem hrootS, Nat.cast_add, Nat.cast_one]
      omega
    have hbr : ∀ i : Fin m,
        ((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnoneS⟩).2 i).1 =
          ((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨T, hnone⟩).2 i).1 := fun i ↦ by
      simpa [hinsert] using (branch_insert_root_eq m h hnoneS (hinsert ▸ hnone) i).symm
    refine ⟨S, (mem_extSubtreeBracketFinsets m h l (k - 1) S).mpr
      ⟨hnoneS, hrootS, hcardS, fun i ↦ (hbr i).symm ▸ htypes i,
        (filter_isTypeII_card_eq_of_eq hbr).trans hcount⟩, hinsert⟩

private lemma branch_finsetOptionSomeEquiv_eq (m h : ℕ)
    (S : Finset (CompleteMaryVert m (h + 1))) (i : Fin m) :
    ((finsetExtCompleteMaryNoStemSuccEquiv m h
      ⟨(finsetOptionSomeEquiv m (h + 1) S).1,
        none_notMem_finsetOptionSomeEquiv m (h + 1) S⟩).2 i).1 =
      (finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 := by
  ext x
  cases x with
  | none =>
    simp [((finsetExtCompleteMaryNoStemSuccEquiv m h _).2 i).2]
  | some v =>
    simp

/-- Root-avoiding branch-partition cardinality theorem on `completeMaryTree m (h + 1)`: for all
`m, h, l : ℕ` and `k : ℤ`, `bracketSum m h l k` equals the number of root-avoiding subsets of size
`k` for which `l` branches receive Type II sets and `m - l` branches receive Type I sets. -/
theorem card_maryNoRootBracketFinsets (m h l : ℕ) (k : ℤ) :
    (maryNoRootBracketFinsets m h l k).card = bracketSum m h l k := by
  rw [← card_extSubtreeBracketFinsets m h l k]
  refine Finset.card_bij (fun S _ ↦ (finsetOptionSomeEquiv m (h + 1) S).1)
    (fun S hS ↦ ?_) (fun S₁ _ S₂ _ hEq ↦ ?_) (fun T hT ↦ ?_)
  · obtain ⟨hroot, hcard, htypes, hcount⟩ := (mem_maryNoRootBracketFinsets m h l k S).mp hS
    have hnone := none_notMem_finsetOptionSomeEquiv m (h + 1) S
    have hbr := branch_finsetOptionSomeEquiv_eq m h S
    rw [mem_extSubtreeBracketFinsets]
    exact ⟨hnone, by simpa using hroot, by simpa using hcard,
      fun i ↦ (hbr i).symm ▸ htypes i, (filter_isTypeII_card_eq_of_eq hbr).trans hcount⟩
  · exact (finsetOptionSomeEquiv m (h + 1)).injective (Subtype.ext hEq)
  · obtain ⟨hnone, hroot, hcard, htypes, hcount⟩ :=
      (mem_extSubtreeBracketFinsets m h l k T).mp hT
    let S := (finsetOptionSomeEquiv m (h + 1)).symm ⟨T, hnone⟩
    have hST : (finsetOptionSomeEquiv m (h + 1) S).1 = T :=
      congrArg Subtype.val ((finsetOptionSomeEquiv m (h + 1)).apply_symm_apply ⟨T, hnone⟩)
    have hbr : ∀ i : Fin m,
        (finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 =
          ((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨T, hnone⟩).2 i).1 := fun i ↦ by
      simpa [hST] using (branch_finsetOptionSomeEquiv_eq m h S i).symm
    refine ⟨S, (mem_maryNoRootBracketFinsets m h l k S).mpr
      ⟨by simpa [S] using hroot, by simpa [S] using hcard,
        fun i ↦ (hbr i).symm ▸ htypes i, (filter_isTypeII_card_eq_of_eq hbr).trans hcount⟩, hST⟩

/-- Root-containing branch-partition cardinality theorem on `completeMaryTree m (h + 1)`: for all
`m, h, l : ℕ` and `k : ℤ`, `bracketSum m h l (k - 1)` equals the number of root-containing subsets
of size `k` for which `l` branches receive Type II sets and `m - l` branches receive Type I
sets. -/
theorem card_maryRootBracketFinsets (m h l : ℕ) (k : ℤ) :
    (maryRootBracketFinsets m h l k).card = bracketSum m h l (k - 1) := by
  rw [← card_extRootBracketFinsets m h l k]
  refine Finset.card_bij (fun S _ ↦ (finsetOptionSomeEquiv m (h + 1) S).1)
    (fun S hS ↦ ?_) (fun S₁ _ S₂ _ hEq ↦ ?_) (fun T hT ↦ ?_)
  · obtain ⟨hroot, hcard, htypes, hcount⟩ := (mem_maryRootBracketFinsets m h l k S).mp hS
    have hnone := none_notMem_finsetOptionSomeEquiv m (h + 1) S
    have hbr := branch_finsetOptionSomeEquiv_eq m h S
    rw [mem_extRootBracketFinsets]
    exact ⟨hnone, by simpa using hroot, by simpa using hcard,
      fun i ↦ (hbr i).symm ▸ htypes i, (filter_isTypeII_card_eq_of_eq hbr).trans hcount⟩
  · exact (finsetOptionSomeEquiv m (h + 1)).injective (Subtype.ext hEq)
  · obtain ⟨hnone, hroot, hcard, htypes, hcount⟩ :=
      (mem_extRootBracketFinsets m h l k T).mp hT
    let S := (finsetOptionSomeEquiv m (h + 1)).symm ⟨T, hnone⟩
    have hST : (finsetOptionSomeEquiv m (h + 1) S).1 = T :=
      congrArg Subtype.val ((finsetOptionSomeEquiv m (h + 1)).apply_symm_apply ⟨T, hnone⟩)
    have hbr : ∀ i : Fin m,
        (finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 =
          ((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨T, hnone⟩).2 i).1 := fun i ↦ by
      simpa [hST] using (branch_finsetOptionSomeEquiv_eq m h S i).symm
    refine ⟨S, (mem_maryRootBracketFinsets m h l k S).mpr
      ⟨by simpa [S] using hroot, by simpa [S] using hcard,
        fun i ↦ (hbr i).symm ▸ htypes i, (filter_isTypeII_card_eq_of_eq hbr).trans hcount⟩, hST⟩

/-- Pairwise disjointness of `extSubtreeBracketFinsets m h l k` across distinct `l : ℕ`. -/
theorem pairwiseDisjoint_extSubtreeBracketFinsets (m h : ℕ) (k : ℤ) :
    (Set.univ : Set ℕ).PairwiseDisjoint fun l ↦ extSubtreeBracketFinsets m h l k := by
  intro l₁ _ l₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro S hS₁ hS₂
  obtain ⟨_, _, _, _, hc₁⟩ := (mem_extSubtreeBracketFinsets m h l₁ k S).mp hS₁
  obtain ⟨_, _, _, _, hc₂⟩ := (mem_extSubtreeBracketFinsets m h l₂ k S).mp hS₂
  exact hne (hc₁.symm.trans hc₂)

/-- Pairwise disjointness of `extRootBracketFinsets m h l k` across distinct `l : ℕ`. -/
theorem pairwiseDisjoint_extRootBracketFinsets (m h : ℕ) (k : ℤ) :
    (Set.univ : Set ℕ).PairwiseDisjoint fun l ↦ extRootBracketFinsets m h l k := by
  intro l₁ _ l₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro S hS₁ hS₂
  obtain ⟨_, _, _, _, hc₁⟩ := (mem_extRootBracketFinsets m h l₁ k S).mp hS₁
  obtain ⟨_, _, _, _, hc₂⟩ := (mem_extRootBracketFinsets m h l₂ k S).mp hS₂
  exact hne (hc₁.symm.trans hc₂)

/-- Root-avoiding and root-containing extended-tree branch-partition finsets are disjoint. -/
theorem disjoint_extSubtree_extRootBracketFinsets (m h l₁ l₂ : ℕ) (k₁ k₂ : ℤ) :
    Disjoint (extSubtreeBracketFinsets m h l₁ k₁) (extRootBracketFinsets m h l₂ k₂) := by
  rw [Finset.disjoint_left]
  intro S hS₁ hS₂
  obtain ⟨_, hnot, _⟩ := (mem_extSubtreeBracketFinsets m h l₁ k₁ S).mp hS₁
  obtain ⟨_, hmem, _⟩ := (mem_extRootBracketFinsets m h l₂ k₂ S).mp hS₂
  exact hnot hmem

/-- Pairwise disjointness of `maryNoRootBracketFinsets m h l k` across distinct `l : ℕ`. -/
theorem pairwiseDisjoint_maryNoRootBracketFinsets (m h : ℕ) (k : ℤ) :
    (Set.univ : Set ℕ).PairwiseDisjoint fun l ↦ maryNoRootBracketFinsets m h l k := by
  intro l₁ _ l₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro S hS₁ hS₂
  obtain ⟨_, _, _, hc₁⟩ := (mem_maryNoRootBracketFinsets m h l₁ k S).mp hS₁
  obtain ⟨_, _, _, hc₂⟩ := (mem_maryNoRootBracketFinsets m h l₂ k S).mp hS₂
  exact hne (hc₁.symm.trans hc₂)

/-- Pairwise disjointness of `maryRootBracketFinsets m h l k` across distinct `l : ℕ`. -/
theorem pairwiseDisjoint_maryRootBracketFinsets (m h : ℕ) (k : ℤ) :
    (Set.univ : Set ℕ).PairwiseDisjoint fun l ↦ maryRootBracketFinsets m h l k := by
  intro l₁ _ l₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro S hS₁ hS₂
  obtain ⟨_, _, _, hc₁⟩ := (mem_maryRootBracketFinsets m h l₁ k S).mp hS₁
  obtain ⟨_, _, _, hc₂⟩ := (mem_maryRootBracketFinsets m h l₂ k S).mp hS₂
  exact hne (hc₁.symm.trans hc₂)

/-- Root-avoiding and root-containing complete-tree branch-partition finsets are disjoint. -/
theorem disjoint_maryNoRoot_maryRootBracketFinsets (m h l₁ l₂ : ℕ) (k₁ k₂ : ℤ) :
    Disjoint (maryNoRootBracketFinsets m h l₁ k₁) (maryRootBracketFinsets m h l₂ k₂) := by
  rw [Finset.disjoint_left]
  intro S hS₁ hS₂
  obtain ⟨hnot, _⟩ := (mem_maryNoRootBracketFinsets m h l₁ k₁ S).mp hS₁
  obtain ⟨hmem, _⟩ := (mem_maryRootBracketFinsets m h l₂ k₂ S).mp hS₂
  exact hnot hmem

end BranchPartitions

/-! ### 3. Height-1 Bracket Identities -/

section HeightOneBracket

private lemma sum_range_bracketSum_zero (m : ℕ) (x : ℤ) :
    ∑ l ∈ Finset.range (m + 1), bracketSum m 0 l x = chooseInt m x := by
  simp_rw [bracketSum_zero_int]
  by_cases hx0 : 0 ≤ x
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hx0
    rw [chooseInt_ofNat]
    by_cases hdm : d ≤ m
    · have huniq : ∀ l ∈ Finset.range (m + 1),
          ((d : ℤ) = (m : ℤ) - (l : ℤ) ↔ l = m - d) := fun l hl ↦ by
        have hl_le : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        omega
      have hsum :
          ∑ l ∈ Finset.range (m + 1),
            (if (d : ℤ) = (m : ℤ) - (l : ℤ) then m.choose l else 0) =
          ∑ l ∈ Finset.range (m + 1),
            (if l = m - d then m.choose l else 0) :=
        Finset.sum_congr rfl fun l hl ↦ if_congr (huniq l hl) rfl rfl
      rw [hsum, Finset.sum_ite_eq' (Finset.range (m + 1)) (m - d) (fun l ↦ m.choose l)]
      simp only [Finset.mem_range, Nat.lt_succ_iff, Nat.sub_le, ↓reduceIte]
      exact Nat.choose_symm hdm
    · have hmt : m < d := lt_of_not_ge hdm
      rw [Nat.choose_eq_zero_of_lt hmt]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hl_le : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      split_ifs with h
      · omega
      · rfl
  · have hneg : x < 0 := lt_of_not_ge hx0
    rw [chooseInt_of_neg m hneg]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl_le : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    split_ifs with h
    · omega
    · rfl

/-- For `2 ≤ m`, the height-`1` Type II count $H_{m,1}^k$ equals `bracketSum m 0 1 k`. -/
theorem helpCount_one_eq_bracketSum (m : ℕ) (hm : 2 ≤ m) (k : ℤ) :
    helpCount m 1 k = bracketSum m 0 1 k := by
  rw [helpCount_one m hm k, bracketSum_zero_int m 1 k, Nat.choose_one_right, Nat.cast_one]

/-- For `2 ≤ m`, the height-`1` Type I count $E_{m,1}^k$ equals
`bracketSum m 0 0 k + ∑ l ∈ Finset.range (m + 1), bracketSum m 0 l (k - 1)`. -/
theorem exitCount_one_eq_bracketSum (m : ℕ) (hm : 2 ≤ m) (k : ℤ) :
    exitCount m 1 k =
      bracketSum m 0 0 k + ∑ l ∈ Finset.range (m + 1), bracketSum m 0 l (k - 1) := by
  rw [exitCount_one m hm k, bracketSum_zero_int m 0 k, sum_range_bracketSum_zero m (k - 1),
    Nat.choose_zero_right, Nat.cast_zero, sub_zero]
  split_ifs with hk
  · subst hk
    rw [show ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) by omega, chooseInt_ofNat,
      Nat.choose_symm (by omega), Nat.choose_one_right, add_comm]
  · rw [zero_add]

end HeightOneBracket

end Papers.arxiv_2201_09111
