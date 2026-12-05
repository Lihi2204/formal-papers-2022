module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Kassie Archer', 'Christina Gravies'], "A
   new statistic on Dyck paths for counting 3-dimensional Catalan words", arXiv:2205.09686 (v1),
   https://arxiv.org/abs/2205.09686, DOI:
   https://doi.org/https://doi.org/10.1016/j.disc.2022.113247. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Papers.arxiv_2205_09686.CatalanWords
public import Papers.arxiv_2205_09686.DyckStats
public import Papers.arxiv_2205_09686.MotzkinBallot
public import Papers.arxiv_2205_09686.MotzkinWords
public import Papers.arxiv_2205_09686.SingleStarObs
public import Papers.arxiv_2205_09686.SingleStarEnum
public import Papers.arxiv_2205_09686.PrimeL
public import Papers.arxiv_2205_09686.TwoStarCriteria
public import Papers.arxiv_2205_09686.FourTypes1
public import Papers.arxiv_2205_09686.FourTypes1Fwd
public import Papers.arxiv_2205_09686.FourTypes1Inv
public import Papers.arxiv_2205_09686.FourTypes2
public import Papers.arxiv_2205_09686.FourTypes3
public import Papers.arxiv_2205_09686.FourTypes4

/-!
# Dyck Paths with Composite $L(D)$: Complete $L = 4$ Enumeration, $L = 6$ Remarks, and Summary

Combines the single-star and four two-star subfamilies to prove the closed-form enumeration of
$|\mathcal{D}_n^4|$ (`Theorem \ref{thm:L4}`), formalizes the structural decomposition and
single-star enumerations for $L(D) = 6$ (`Section \ref{SecRemarks}`), verifies the summary table
values (`Figure \ref{TableL}`) and return-weighted sums (`(\ref{eqnSumL2})`), and provides an
end-to-end witness theorem connecting 3-dimensional Catalan words, Dyck paths, and modified Motzkin
words across $L(D) \in \{1, 2, 3, 4, 6\}$.

## Main declarations

- `dyckTwoStarFourPartitionEquiv`, `card_dyckTwoStarFour`, `card_dyckTwoStarFour_of_four_le`,
  `card_dyckTwoStarFour_three`, `card_dyckTwoStarFour_lt_three`: partition of
  $\widehat{\mathcal{D}}_n$ into Types 1–4 and its cardinality for all $n$.
- `choose_eq_four_iff`, `lStat_eq_four_iff`, `dyckWithLFourEquiv`: decomposition
  $\mathcal{D}_n^4 \simeq \mathcal{D}_n^{1,3} \oplus \mathcal{D}_n^{3,1} \oplus
  \widehat{\mathcal{D}}_n$.
- `thm_L4_of_seven_le`, `thm_L4`, `card_dyckWithL_three_four`, `card_dyckWithL_lt_three_four`:
  complete enumeration of $|\mathcal{D}_n^4|$.
- `IsDyckTwoStarSix`, `isDyckTwoStarSix_iff`, `isDyckTwoStarSix_iff_rs`, `lStat_eq_six_iff`,
  `dyckWithLSixEquiv`, `card_dyckSingleStar_one_five`, `card_dyckSingleStar_two_two`:
  decomposition and single-star enumerations for $L(D) = 6$.
- `figure_tableL_rows`, `card_dyckWithLSix_four`, `returnWeightedLStatSum`,
  `returnWeightedLStatSum_small`, `paper_end_to_end_witness`: summary table checks, $L = 6$
  base counts, return-weighted sum values, and non-degenerate end-to-end witness theorem.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:143–165` (`(\ref{eqnSumL2})`, `Figure \ref{TableL}`): `returnWeightedLStatSum`,
  `returnWeightedLStatSum_small`, `figure_tableL_rows`, `card_dyckWithLSix_four`.
- `main.tex:653–705, 881–886` (`Theorem \ref{thm:L4}`): `dyckTwoStarFourPartitionEquiv`,
  `lStat_eq_four_iff`, `dyckWithLFourEquiv`, `thm_L4_of_seven_le`, `thm_L4`,
  `card_dyckWithL_three_four`, `card_dyckWithL_lt_three_four`.
- `main.tex:889–907` (`Section \ref{SecRemarks}`): `IsDyckTwoStarSix`, `isDyckTwoStarSix_iff_rs`,
  `lStat_eq_six_iff`, `dyckWithLSixEquiv`, `card_dyckSingleStar_one_five`,
  `card_dyckSingleStar_two_two`.

## Formalization Notes

None.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_09686

/-! ### Partition and Enumeration of Two-Star Paths $\widehat{\mathcal{D}}_n$ -/

/-- Exhaustive four-way partition of $\widehat{\mathcal{D}}_n$ according to the relation between
$x_1(D)$ and $y_2(D)$:
1. $x_1(D) \notin \{y_2(D), y_2(D) + 1\}$,
2. $x_1(D) = 1$ and $y_2(D) = 0$,
3. $x_1(D) = y_2(D) + 1 \ge 2$,
4. $x_1(D) = y_2(D)$. -/
def dyckTwoStarFourPartitionEquiv (n : ℕ) :
    dyckTwoStarFour n ≃
      { D : dyckTwoStarFour n //
          x1Stat D.2.one_le_n D.1 ≠ y2Stat D.2.one_le_n D.1 ∧
            x1Stat D.2.one_le_n D.1 ≠ y2Stat D.2.one_le_n D.1 + 1 } ⊕
      { D : dyckTwoStarFour n //
          x1Stat D.2.one_le_n D.1 = 1 ∧ y2Stat D.2.one_le_n D.1 = 0 } ⊕
      { D : dyckTwoStarFour n //
          x1Stat D.2.one_le_n D.1 = y2Stat D.2.one_le_n D.1 + 1 ∧
            2 ≤ x1Stat D.2.one_le_n D.1 } ⊕
      { D : dyckTwoStarFour n //
          x1Stat D.2.one_le_n D.1 = y2Stat D.2.one_le_n D.1 } where
  toFun D :=
    if heq0 : x1Stat D.2.one_le_n D.1 = y2Stat D.2.one_le_n D.1 then
      Sum.inr (Sum.inr (Sum.inr ⟨D, heq0⟩))
    else if heq1 : x1Stat D.2.one_le_n D.1 = y2Stat D.2.one_le_n D.1 + 1 then
      if hge2 : 2 ≤ x1Stat D.2.one_le_n D.1 then
        Sum.inr (Sum.inr (Sum.inl ⟨D, heq1, hge2⟩))
      else
        Sum.inr (Sum.inl ⟨D, by omega, by omega⟩)
    else
      Sum.inl ⟨D, heq0, heq1⟩
  invFun
    | Sum.inl D => D.1
    | Sum.inr (Sum.inl D) => D.1
    | Sum.inr (Sum.inr (Sum.inl D)) => D.1
    | Sum.inr (Sum.inr (Sum.inr D)) => D.1
  left_inv D := by dsimp only; split_ifs <;> rfl
  right_inv
    | Sum.inl ⟨D, h1, h2⟩ => by
      dsimp only; split_ifs <;> first | rfl | contradiction
    | Sum.inr (Sum.inl ⟨D, hx1, hy2⟩) => by
      dsimp only; split_ifs <;> first | rfl | omega
    | Sum.inr (Sum.inr (Sum.inl ⟨D, heq1, hge2⟩)) => by
      dsimp only; split_ifs <;> first | rfl | omega
    | Sum.inr (Sum.inr (Sum.inr ⟨D, heq0⟩)) => by
      dsimp only; simp only [heq0, ↓reduceDIte]

/-- For $n \ge 7$, $|\widehat{\mathcal{D}}_n| = \binom{n-5}{2} M_{n-7} + M_{n-5} +
2 \sum_{i=0}^{n-7} (i + 1) M_i M_{n - 7 - i}$. -/
theorem card_dyckTwoStarFour {n : ℕ} (hn : 7 ≤ n) :
    Fintype.card (dyckTwoStarFour n) =
      (n - 5).choose 2 * Nat.motzkin (n - 7) + Nat.motzkin (n - 5) +
        2 * ∑ i ∈ Finset.Icc 0 (n - 7), (i + 1) * Nat.motzkin i * Nat.motzkin (n - 7 - i) := by
  rw [Fintype.card_congr (dyckTwoStarFourPartitionEquiv n), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum, l4Type1 hn, l4Type2 (by omega), l4Type3 hn, l4Type4 hn]
  omega

/-- For $n \ge 4$, $|\widehat{\mathcal{D}}_n| = \binom{n-5}{2} M_{n-7} +
(\text{if } 5 \le n \text{ then } M_{n-5} \text{ else } 0) +
2 \sum_{i < n-6} (i + 1) M_i M_{n - 7 - i}$. -/
theorem card_dyckTwoStarFour_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    Fintype.card (dyckTwoStarFour n) =
      (n - 5).choose 2 * Nat.motzkin (n - 7) +
        (if 5 ≤ n then Nat.motzkin (n - 5) else 0) +
        2 * ∑ i ∈ Finset.range (n - 6), (i + 1) * Nat.motzkin i * Nat.motzkin (n - 7 - i) := by
  by_cases hn7 : 7 ≤ n
  · rw [card_dyckTwoStarFour hn7]
    simp only [show 5 ≤ n by omega, ↓reduceIte]
    have hset : Finset.Icc 0 (n - 7) = Finset.range (n - 6) := by
      ext i; simp only [Finset.mem_Icc, Nat.zero_le, true_and, Finset.mem_range]; omega
    rw [hset]
  · rw [Fintype.card_congr (dyckTwoStarFourPartitionEquiv n), Fintype.card_sum, Fintype.card_sum,
      Fintype.card_sum, l4Type1_lt_seven (by omega), l4Type3_lt_seven (by omega),
      l4Type4_other_small (by omega) (by omega), show n - 6 = 0 by omega,
      Finset.range_zero, Finset.sum_empty]
    have hch0 : (n - 5).choose 2 = 0 := by
      have : n - 5 = 0 ∨ n - 5 = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [hch0, zero_mul]
    split_ifs with hn5
    · rw [l4Type2 hn5]; omega
    · rw [l4Type2_lt_five (by omega)]; rfl

/-- Boundary case $n = 3$: $|\widehat{\mathcal{D}}_3| = 1$ (corresponding to $D = ududud$). -/
theorem card_dyckTwoStarFour_three : Fintype.card (dyckTwoStarFour 3) = 1 := by
  rw [Fintype.card_congr (dyckTwoStarFourPartitionEquiv 3), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum, l4Type1_lt_seven (by decide), l4Type2_lt_five (by decide),
    l4Type3_lt_seven (by decide), l4Type4_three]

/-- When $n < 3$, $\widehat{\mathcal{D}}_n$ is empty. -/
theorem card_dyckTwoStarFour_lt_three {n : ℕ} (hn : n < 3) :
    Fintype.card (dyckTwoStarFour n) = 0 := by
  rw [Fintype.card_congr (dyckTwoStarFourPartitionEquiv n), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum, l4Type1_lt_seven (by omega), l4Type2_lt_five (by omega),
    l4Type3_lt_seven (by omega), l4Type4_other_small (by omega) (by omega)]

/-! ### Factorization of $L(D) = 4$ and Enumeration of $\mathcal{D}_n^4$ -/

private lemma two_le_choose_of_pos_comp {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    2 ≤ (r + s).choose r := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by omega, Nat.choose_succ_succ, Nat.succ_eq_add_one]
  have h1 := Nat.choose_pos (by omega : a ≤ a + b + 1)
  have h2 := Nat.choose_pos (by omega : a + 1 ≤ a + b + 1)
  omega

private lemma six_le_choose_of_two_le :
    ∀ a b : ℕ, 6 ≤ ((a + 2) + (b + 2)).choose (a + 2)
  | 0, 0 => by decide
  | 0, b + 1 => by
    have ih := six_le_choose_of_two_le 0 b
    have hstep : (2 + (b + 3)).choose 2 = (1 + (b + 3)).choose 1 + (1 + (b + 3)).choose 2 := by
      simpa [show 2 + (b + 3) = (1 + (b + 3)) + 1 by omega] using
        Nat.choose_succ_succ (1 + (b + 3)) 1
    have h1 : (1 + (b + 3)).choose 1 = b + 4 := by simp [Nat.choose_one_right]; omega
    have h2 : (1 + (b + 3)).choose 2 = (2 + (b + 2)).choose 2 := by congr 1; omega
    simp only [zero_add] at ih ⊢
    rw [hstep, h1, h2]; omega
  | a + 1, b => by
    have ih := six_le_choose_of_two_le a b
    have hstep : ((a + 3) + (b + 2)).choose (a + 3) =
        ((a + 2) + (b + 2)).choose (a + 2) + ((a + 2) + (b + 2)).choose (a + 3) := by
      simpa [show (a + 3) + (b + 2) = ((a + 2) + (b + 2)) + 1 by omega] using
        Nat.choose_succ_succ ((a + 2) + (b + 2)) (a + 2)
    rw [hstep]; omega

/-- For $r, s \ge 1$, $\binom{r + s}{r} = 4$ holds if and only if $(r, s) = (1, 3)$ or
$(r, s) = (3, 1)$. -/
theorem choose_eq_four_iff {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (r + s).choose r = 4 ↔ (r = 1 ∧ s = 3) ∨ (r = 3 ∧ s = 1) := by
  constructor
  · intro heq
    by_cases hr1 : r = 1
    · subst hr1; simp only [Nat.choose_one_right] at heq; left; omega
    · by_cases hs1 : s = 1
      · subst hs1; rw [Nat.choose_symm_add, Nat.choose_one_right] at heq; right; omega
      · obtain ⟨a, rfl⟩ : ∃ a, r = a + 2 := ⟨r - 2, by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b, s = b + 2 := ⟨s - 2, by omega⟩
        have := six_le_choose_of_two_le a b; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

private lemma list_prod_eq_four_of_two_le :
    ∀ {l : List ℕ}, (∀ x ∈ l, 2 ≤ x) → l.prod = 4 → l = [4] ∨ l = [2, 2]
  | [], _, h => by simp at h
  | [a], _, h => by
    simp only [List.prod_cons, List.prod_nil, mul_one] at h; exact Or.inl (by simp [h])
  | [a, b], hge, h => by
    have ha : 2 ≤ a := hge a (by simp)
    have hb : 2 ≤ b := hge b (by simp)
    simp only [List.prod_cons, List.prod_nil, mul_one] at h
    rcases a with _ | _ | _ | a
    · omega
    · omega
    · exact Or.inr (by simp [show b = 2 by omega])
    · have : 3 * 2 ≤ (a + 1 + 1 + 1) * b := Nat.mul_le_mul (by omega) hb
      omega
  | a :: b :: c :: rest, hge, h => by
    have ha : 2 ≤ a := hge a (by simp)
    have hb : 2 ≤ b := hge b (by simp)
    have hc : 2 ≤ c := hge c (by simp)
    have hrest : 1 ≤ rest.prod :=
      List.one_le_prod_of_one_le fun x hx ↦ le_trans (by decide : 1 ≤ 2) (hge x (by simp [hx]))
    simp only [List.prod_cons] at h
    have hge8 : 8 ≤ a * (b * (c * rest.prod)) := by
      calc 8 = 2 * (2 * (2 * 1)) := rfl
        _ ≤ a * (b * (c * rest.prod)) :=
          Nat.mul_le_mul ha (Nat.mul_le_mul hb (Nat.mul_le_mul hc hrest))
    omega

/-- A Dyck path $D \in \mathcal{D}_n$ satisfies $L(D) = 4$ if and only if
$D \in \mathcal{D}_n^{1,3}$, $D \in \mathcal{D}_n^{3,1}$, or $D \in \widehat{\mathcal{D}}_n$. -/
theorem lStat_eq_four_iff {n : ℕ} (D : DyckPathN n) :
    lStat D.1 = 4 ↔
      IsDyckSingleStar n 1 3 D ∨ IsDyckSingleStar n 3 1 D ∨ IsDyckTwoStarFour n D := by
  by_cases hn : 1 ≤ n
  · constructor
    · intro hl
      have hl' := hl
      rw [lStat_eq_prod_star_positions hn D] at hl'
      set si := starIndices (starMotzkinOfDyck hn D).1
      have hge2 : ∀ x ∈ si.map (fun j ↦
          (rStep D.1 (j + 1) + sStep D.1 (j + 1)).choose (rStep D.1 (j + 1))), 2 ≤ x := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hj_mem := (mem_starIndices_iff _ j).mp hj
        have hj_lt : j < n - 1 := by
          rw [← (starMotzkinOfDyck hn D).2.1]; exact (List.getElem?_eq_some_iff.mp hj_mem).1
        rw [starMotzkinOfDyck_getElem? hn D j hj_lt] at hj_mem
        have hrs : 1 ≤ rStep D.1 (j + 1) ∧ 1 ≤ sStep D.1 (j + 1) := by
          by_cases hr : 0 < rStep D.1 (j + 1) <;> by_cases hs : 0 < sStep D.1 (j + 1) <;>
            simp [hr, hs] at hj_mem ⊢; omega
        exact two_le_choose_of_pos_comp hrs.1 hrs.2
      rcases list_prod_eq_four_of_two_le hge2 hl' with h1 | h2
      · have hlen1 : si.length = 1 := by have := congrArg List.length h1; simpa using this
        obtain ⟨j, hsi_eq⟩ := List.length_eq_one_iff.mp hlen1
        have hcnt1 : (starMotzkinOfDyck hn D).1.count .star = 1 := by
          rw [← starIndices_length]; exact hlen1
        rw [hsi_eq, List.map_singleton, List.cons.injEq] at h1
        have hj_mem : (starMotzkinOfDyck hn D).1[j]? = some .star :=
          (mem_starIndices_iff _ j).mp (by simp [si, hsi_eq])
        have hj_lt : j < n - 1 := by
          rw [← (starMotzkinOfDyck hn D).2.1]; exact (List.getElem?_eq_some_iff.mp hj_mem).1
        rw [starMotzkinOfDyck_getElem? hn D j hj_lt] at hj_mem
        have hrs : 1 ≤ rStep D.1 (j + 1) ∧ 1 ≤ sStep D.1 (j + 1) := by
          by_cases hr : 0 < rStep D.1 (j + 1) <;> by_cases hs : 0 < sStep D.1 (j + 1) <;>
            simp [hr, hs] at hj_mem ⊢; omega
        rcases (choose_eq_four_iff hrs.1 hrs.2).mp h1.1 with ⟨hr_v, hs_v⟩ | ⟨hr_v, hs_v⟩
        · exact Or.inl ((isDyckSingleStar_iff n 1 3 D).mpr
            ⟨hn, hcnt1, j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hrs.1, hrs.2, hr_v, hs_v⟩)
        · exact Or.inr (Or.inl ((isDyckSingleStar_iff n 3 1 D).mpr
            ⟨hn, hcnt1, j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hrs.1, hrs.2, hr_v, hs_v⟩))
      · have hlen2 : si.length = 2 := by have := congrArg List.length h2; simpa using this
        have hcnt2 : (starMotzkinOfDyck hn D).1.count .star = 2 := by
          rw [← starIndices_length]; exact hlen2
        exact Or.inr (Or.inr ((isDyckTwoStarFour_iff n D).mpr ⟨hl, hn, hcnt2⟩))
    · rintro (h | h | h)
      · rw [h.lStat_eq]; decide
      · rw [h.lStat_eq]; decide
      · exact h.lStat_eq
  · have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨fun hl ↦ ?_, fun h ↦ ?_⟩
    · rw [lStat_def, D.2] at hl; simp at hl
    · rcases h with h | h | h
      · exact absurd h.one_le_n (by decide)
      · exact absurd h.one_le_n (by decide)
      · exact absurd h.one_le_n (by decide)

private lemma singleStar_disjoint_rs {n r₁ s₁ r₂ s₂ : ℕ} {D : DyckPathN n}
    (h₁ : IsDyckSingleStar n r₁ s₁ D) (h₂ : IsDyckSingleStar n r₂ s₂ D) :
    r₁ = r₂ ∧ s₁ = s₂ := by
  obtain ⟨hn, hcnt, k₁, hk₁, hr₁, hs₁, rfl, rfl⟩ := (isDyckSingleStar_iff n r₁ s₁ D).mp h₁
  obtain ⟨_, _, k₂, hk₂, hr₂, hs₂, rfl, rfl⟩ := (isDyckSingleStar_iff n r₂ s₂ D).mp h₂
  rw [Finset.mem_Icc] at hk₁ hk₂
  have hm₁ : k₁ - 1 ∈ starIndices (starMotzkinOfDyck hn D).1 := by
    rw [mem_starIndices_iff, starMotzkinOfDyck_getElem? hn D (k₁ - 1) (by omega),
      show k₁ - 1 + 1 = k₁ by omega]; simp [hr₁, hs₁]
  have hm₂ : k₂ - 1 ∈ starIndices (starMotzkinOfDyck hn D).1 := by
    rw [mem_starIndices_iff, starMotzkinOfDyck_getElem? hn D (k₂ - 1) (by omega),
      show k₂ - 1 + 1 = k₂ by omega]; simp [hr₂, hs₂]
  obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp (by rw [starIndices_length, hcnt])
  rw [hj, List.mem_singleton] at hm₁ hm₂
  have hk_eq : k₁ = k₂ := by omega
  subst hk_eq; exact ⟨rfl, rfl⟩

/-- Decomposition $\mathcal{D}_n^4 \simeq \mathcal{D}_n^{1,3} \oplus \mathcal{D}_n^{3,1} \oplus
\widehat{\mathcal{D}}_n$. -/
def dyckWithLFourEquiv (n : ℕ) :
    dyckWithL n 4 ≃ dyckSingleStar n 1 3 ⊕ dyckSingleStar n 3 1 ⊕ dyckTwoStarFour n where
  toFun D :=
    if h13 : IsDyckSingleStar n 1 3 D.1 then Sum.inl ⟨D.1, h13⟩
    else if h31 : IsDyckSingleStar n 3 1 D.1 then Sum.inr (Sum.inl ⟨D.1, h31⟩)
    else Sum.inr (Sum.inr ⟨D.1,
      (((lStat_eq_four_iff D.1).mp D.2).resolve_left h13).resolve_left h31⟩)
  invFun
    | Sum.inl D => ⟨D.1, (lStat_eq_four_iff D.1).mpr (Or.inl D.2)⟩
    | Sum.inr (Sum.inl D) => ⟨D.1, (lStat_eq_four_iff D.1).mpr (Or.inr (Or.inl D.2))⟩
    | Sum.inr (Sum.inr D) => ⟨D.1, (lStat_eq_four_iff D.1).mpr (Or.inr (Or.inr D.2))⟩
  left_inv D := by dsimp only; split_ifs <;> rfl
  right_inv
    | Sum.inl ⟨D, h13⟩ => by dsimp only; simp [h13]
    | Sum.inr (Sum.inl ⟨D, h31⟩) => by
      dsimp only
      have hnot13 : ¬ IsDyckSingleStar n 1 3 D := fun h13 ↦ by
        have := (singleStar_disjoint_rs h13 h31).1; omega
      simp [hnot13, h31]
    | Sum.inr (Sum.inr ⟨D, h2s⟩) => by
      dsimp only
      have hnot13 : ¬ IsDyckSingleStar n 1 3 D := fun h13 ↦ by
        obtain ⟨_, hc1, _⟩ := (isDyckSingleStar_iff n 1 3 D).mp h13
        obtain ⟨_, _, hc2⟩ := (isDyckTwoStarFour_iff n D).mp h2s; omega
      have hnot31 : ¬ IsDyckSingleStar n 3 1 D := fun h31 ↦ by
        obtain ⟨_, hc1, _⟩ := (isDyckSingleStar_iff n 3 1 D).mp h31
        obtain ⟨_, _, hc2⟩ := (isDyckTwoStarFour_iff n D).mp h2s; omega
      simp [hnot13, hnot31]

/-- For $n \ge 4$, the number of Dyck paths of semilength $n$ with $L(D) = 4$ is
$2 \left(T_{n-2, 3} + \sum_{i < n-5} (i + 1) M_i T_{n-4-i, 3}\right) + \binom{n-5}{2} M_{n-7} +
(\text{if } 5 \le n \text{ then } M_{n-5} \text{ else } 0) +
2 \sum_{i < n-6} (i + 1) M_i M_{n-7-i}$. -/
theorem thm_L4 {n : ℕ} (hn : 4 ≤ n) :
    Fintype.card (dyckWithL n 4) =
      2 * (motzkinBallot (n - 2) 3 +
        ∑ i ∈ Finset.range (n - 5), (i + 1) * Nat.motzkin i * motzkinBallot (n - 4 - i) 3) +
      (n - 5).choose 2 * Nat.motzkin (n - 7) +
      (if 5 ≤ n then Nat.motzkin (n - 5) else 0) +
      2 * ∑ i ∈ Finset.range (n - 6), (i + 1) * Nat.motzkin i * Nat.motzkin (n - 7 - i) := by
  rw [Fintype.card_congr (dyckWithLFourEquiv n), Fintype.card_sum, Fintype.card_sum,
    ← card_dyckSingleStar_eq_of_add_eq n (r₁ := 1) (s₁ := 3) (r₂ := 3) (s₂ := 1)
      le_rfl (by decide) (by decide) le_rfl rfl,
    ← add_assoc, ← two_mul, oneterm le_rfl (by decide) (by omega),
    card_dyckTwoStarFour_of_four_le hn]
  have hsub : n - 1 - 1 - 3 = n - 5 := by omega
  rw [show 1 + 3 - 1 = 3 from rfl, hsub]; omega

/-- Closed-interval form of $|\mathcal{D}_n^4|$ for $n \ge 7$:
$|\mathcal{D}_n^4| = 2 \left(T_{n-2, 3} + \sum_{i=0}^{n-6} (i + 1) M_i T_{n-4-i, 3}\right) +
\binom{n-5}{2} M_{n-7} + M_{n-5} + 2 \sum_{i=0}^{n-7} (i + 1) M_i M_{n-7-i}$. -/
theorem thm_L4_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    Fintype.card (dyckWithL n 4) =
      2 * (motzkinBallot (n - 2) 3 +
        ∑ i ∈ Finset.Icc 0 (n - 6), (i + 1) * Nat.motzkin i * motzkinBallot (n - 4 - i) 3) +
      (n - 5).choose 2 * Nat.motzkin (n - 7) +
      Nat.motzkin (n - 5) +
      2 * ∑ i ∈ Finset.Icc 0 (n - 7), (i + 1) * Nat.motzkin i * Nat.motzkin (n - 7 - i) := by
  rw [thm_L4 (by omega)]
  simp only [show 5 ≤ n by omega, ↓reduceIte]
  have hs1 : Finset.range (n - 5) = Finset.Icc 0 (n - 6) := by
    ext i; simp only [Finset.mem_range, Finset.mem_Icc, Nat.zero_le, true_and]; omega
  have hs2 : Finset.range (n - 6) = Finset.Icc 0 (n - 7) := by
    ext i; simp only [Finset.mem_range, Finset.mem_Icc, Nat.zero_le, true_and]; omega
  rw [hs1, hs2]

/-- Boundary case $|\mathcal{D}_3^4| = 1$. -/
theorem card_dyckWithL_three_four : Fintype.card (dyckWithL 3 4) = 1 := by
  rw [Fintype.card_congr (dyckWithLFourEquiv 3), Fintype.card_sum, Fintype.card_sum,
    oneterm_lt (by decide), oneterm_lt (by decide), card_dyckTwoStarFour_three]

/-- When $n < 3$, $\mathcal{D}_n^4$ is empty. -/
theorem card_dyckWithL_lt_three_four {n : ℕ} (hn : n < 3) :
    Fintype.card (dyckWithL n 4) = 0 := by
  rw [Fintype.card_congr (dyckWithLFourEquiv n), Fintype.card_sum, Fintype.card_sum,
    oneterm_lt (by omega), oneterm_lt (by omega), card_dyckTwoStarFour_lt_three hn]

/-! ### Decomposition and Partial Enumeration for $L(D) = 6$ -/

/-- Predicate for two-star Dyck paths of semilength $n$ having $L(D) = 6$. -/
def IsDyckTwoStarSix (n : ℕ) (D : DyckPathN n) : Prop :=
  lStat D.1 = 6 ∧ ∃ hn : 1 ≤ n, (starMotzkinOfDyck hn D).1.count .star = 2

theorem isDyckTwoStarSix_iff (n : ℕ) (D : DyckPathN n) :
    IsDyckTwoStarSix n D ↔
      lStat D.1 = 6 ∧ ∃ hn : 1 ≤ n, (starMotzkinOfDyck hn D).1.count .star = 2 := Iff.rfl

instance instDecidablePredIsDyckTwoStarSix (n : ℕ) :
    DecidablePred (IsDyckTwoStarSix n) := fun D ↦
  if hn : 1 ≤ n then
    decidable_of_iff (lStat D.1 = 6 ∧ (starMotzkinOfDyck hn D).1.count .star = 2)
      ⟨fun ⟨h6, hc⟩ ↦ (isDyckTwoStarSix_iff n D).mpr ⟨h6, hn, hc⟩,
       fun h ↦ by obtain ⟨h6, _, hc⟩ := (isDyckTwoStarSix_iff n D).mp h; exact ⟨h6, hc⟩⟩
  else isFalse fun h ↦ by obtain ⟨_, hn', _⟩ := (isDyckTwoStarSix_iff n D).mp h; exact hn hn'

/-- Subtype of two-star Dyck paths of semilength $n$ with $L(D) = 6$. -/
abbrev dyckTwoStarSix (n : ℕ) : Type := { D : DyckPathN n // IsDyckTwoStarSix n D }

private lemma ten_le_choose_of_two_three :
    ∀ a b : ℕ, 10 ≤ ((a + 2) + (b + 3)).choose (a + 2)
  | 0, 0 => by decide
  | 0, b + 1 => by
    have ih := ten_le_choose_of_two_three 0 b
    have hstep : (2 + (b + 4)).choose 2 = (1 + (b + 4)).choose 1 + (1 + (b + 4)).choose 2 := by
      simpa [show 2 + (b + 4) = (1 + (b + 4)) + 1 by omega] using
        Nat.choose_succ_succ (1 + (b + 4)) 1
    have h1 : (1 + (b + 4)).choose 1 = b + 5 := by simp [Nat.choose_one_right]; omega
    have h2 : (1 + (b + 4)).choose 2 = (2 + (b + 3)).choose 2 := by congr 1; omega
    simp only [zero_add] at ih ⊢
    rw [hstep, h1, h2]; omega
  | a + 1, b => by
    have ih := ten_le_choose_of_two_three a b
    have hstep : ((a + 3) + (b + 3)).choose (a + 3) =
        ((a + 2) + (b + 3)).choose (a + 2) + ((a + 2) + (b + 3)).choose (a + 3) := by
      simpa [show (a + 3) + (b + 3) = ((a + 2) + (b + 3)) + 1 by omega] using
        Nat.choose_succ_succ ((a + 2) + (b + 3)) (a + 2)
    rw [hstep]; omega

/-- For $r, s \ge 1$, $\binom{r + s}{r} = 6$ holds if and only if
$(r, s) \in \{(1, 5), (5, 1), (2, 2)\}$. -/
theorem choose_eq_six_iff {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (r + s).choose r = 6 ↔ (r = 1 ∧ s = 5) ∨ (r = 5 ∧ s = 1) ∨ (r = 2 ∧ s = 2) := by
  constructor
  · intro heq
    by_cases hr1 : r = 1
    · subst hr1; simp only [Nat.choose_one_right] at heq; left; omega
    · by_cases hs1 : s = 1
      · subst hs1; rw [Nat.choose_symm_add, Nat.choose_one_right] at heq; right; left; omega
      · by_cases hr2 : r = 2
        · subst hr2
          by_cases hs2 : s = 2
          · subst hs2; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · obtain ⟨b, rfl⟩ : ∃ b, s = b + 3 := ⟨s - 3, by omega⟩
            have := ten_le_choose_of_two_three 0 b; simp only [zero_add] at this; omega
        · by_cases hs2 : s = 2
          · subst hs2
            obtain ⟨a, rfl⟩ : ∃ a, r = a + 3 := ⟨r - 3, by omega⟩
            rw [Nat.choose_symm_add] at heq
            have := ten_le_choose_of_two_three 0 a
            simp only [zero_add, add_comm 2 (a + 3)] at this; omega
          · obtain ⟨a, rfl⟩ : ∃ a, r = a + 3 := ⟨r - 3, by omega⟩
            obtain ⟨b, rfl⟩ : ∃ b, s = b + 3 := ⟨s - 3, by omega⟩
            have := ten_le_choose_of_two_three (a + 1) b
            simp only [show a + 1 + 2 = a + 3 by omega] at this; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

private lemma list_prod_eq_six_of_two_le :
    ∀ {l : List ℕ}, (∀ x ∈ l, 2 ≤ x) → l.prod = 6 → l = [6] ∨ l = [2, 3] ∨ l = [3, 2]
  | [], _, h => by simp at h
  | [a], _, h => by
    simp only [List.prod_cons, List.prod_nil, mul_one] at h; exact Or.inl (by simp [h])
  | [a, b], hge, h => by
    have ha : 2 ≤ a := hge a (by simp)
    have hb : 2 ≤ b := hge b (by simp)
    simp only [List.prod_cons, List.prod_nil, mul_one] at h
    rcases a with _ | _ | _ | _ | a
    · omega
    · omega
    · exact Or.inr (Or.inl (by simp [show b = 3 by omega]))
    · exact Or.inr (Or.inr (by simp [show b = 2 by omega]))
    · have : 4 * 2 ≤ (a + 1 + 1 + 1 + 1) * b := Nat.mul_le_mul (by omega) hb
      omega
  | a :: b :: c :: rest, hge, h => by
    have ha : 2 ≤ a := hge a (by simp)
    have hb : 2 ≤ b := hge b (by simp)
    have hc : 2 ≤ c := hge c (by simp)
    have hrest : 1 ≤ rest.prod :=
      List.one_le_prod_of_one_le fun x hx ↦ le_trans (by decide : 1 ≤ 2) (hge x (by simp [hx]))
    simp only [List.prod_cons] at h
    have hge8 : 8 ≤ a * (b * (c * rest.prod)) := by
      calc 8 = 2 * (2 * (2 * 1)) := rfl
        _ ≤ a * (b * (c * rest.prod)) :=
          Nat.mul_le_mul ha (Nat.mul_le_mul hb (Nat.mul_le_mul hc hrest))
    omega

/-- A Dyck path $D \in \mathcal{D}_n$ satisfies $L(D) = 6$ if and only if
$D \in \mathcal{D}_n^{1,5}$, $D \in \mathcal{D}_n^{5,1}$, $D \in \mathcal{D}_n^{2,2}$, or
$D$ is a two-star path with $L(D) = 6$. -/
theorem lStat_eq_six_iff {n : ℕ} (D : DyckPathN n) :
    lStat D.1 = 6 ↔
      IsDyckSingleStar n 1 5 D ∨ IsDyckSingleStar n 5 1 D ∨
        IsDyckSingleStar n 2 2 D ∨ IsDyckTwoStarSix n D := by
  by_cases hn : 1 ≤ n
  · constructor
    · intro hl
      have hl' := hl
      rw [lStat_eq_prod_star_positions hn D] at hl'
      set si := starIndices (starMotzkinOfDyck hn D).1
      have hge2 : ∀ x ∈ si.map (fun j ↦
          (rStep D.1 (j + 1) + sStep D.1 (j + 1)).choose (rStep D.1 (j + 1))), 2 ≤ x := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        have hj_mem := (mem_starIndices_iff _ j).mp hj
        have hj_lt : j < n - 1 := by
          rw [← (starMotzkinOfDyck hn D).2.1]; exact (List.getElem?_eq_some_iff.mp hj_mem).1
        rw [starMotzkinOfDyck_getElem? hn D j hj_lt] at hj_mem
        have hrs : 1 ≤ rStep D.1 (j + 1) ∧ 1 ≤ sStep D.1 (j + 1) := by
          by_cases hr : 0 < rStep D.1 (j + 1) <;> by_cases hs : 0 < sStep D.1 (j + 1) <;>
            simp [hr, hs] at hj_mem ⊢; omega
        exact two_le_choose_of_pos_comp hrs.1 hrs.2
      rcases list_prod_eq_six_of_two_le hge2 hl' with h1 | h2 | h2
      · have hlen1 : si.length = 1 := by have := congrArg List.length h1; simpa using this
        obtain ⟨j, hsi_eq⟩ := List.length_eq_one_iff.mp hlen1
        have hcnt1 : (starMotzkinOfDyck hn D).1.count .star = 1 := by
          rw [← starIndices_length]; exact hlen1
        rw [hsi_eq, List.map_singleton, List.cons.injEq] at h1
        have hj_mem : (starMotzkinOfDyck hn D).1[j]? = some .star :=
          (mem_starIndices_iff _ j).mp (by simp [si, hsi_eq])
        have hj_lt : j < n - 1 := by
          rw [← (starMotzkinOfDyck hn D).2.1]; exact (List.getElem?_eq_some_iff.mp hj_mem).1
        rw [starMotzkinOfDyck_getElem? hn D j hj_lt] at hj_mem
        have hrs : 1 ≤ rStep D.1 (j + 1) ∧ 1 ≤ sStep D.1 (j + 1) := by
          by_cases hr : 0 < rStep D.1 (j + 1) <;> by_cases hs : 0 < sStep D.1 (j + 1) <;>
            simp [hr, hs] at hj_mem ⊢; omega
        rcases (choose_eq_six_iff hrs.1 hrs.2).mp h1.1 with
          ⟨hr_v, hs_v⟩ | ⟨hr_v, hs_v⟩ | ⟨hr_v, hs_v⟩
        · exact Or.inl ((isDyckSingleStar_iff n 1 5 D).mpr
            ⟨hn, hcnt1, j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hrs.1, hrs.2, hr_v, hs_v⟩)
        · exact Or.inr (Or.inl ((isDyckSingleStar_iff n 5 1 D).mpr
            ⟨hn, hcnt1, j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hrs.1, hrs.2, hr_v, hs_v⟩))
        · exact Or.inr (Or.inr (Or.inl ((isDyckSingleStar_iff n 2 2 D).mpr
            ⟨hn, hcnt1, j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hrs.1, hrs.2, hr_v, hs_v⟩)))
      · have hlen2 : si.length = 2 := by have := congrArg List.length h2; simpa using this
        exact Or.inr (Or.inr (Or.inr ((isDyckTwoStarSix_iff n D).mpr
          ⟨hl, hn, by rw [← starIndices_length]; exact hlen2⟩)))
      · have hlen2 : si.length = 2 := by have := congrArg List.length h2; simpa using this
        exact Or.inr (Or.inr (Or.inr ((isDyckTwoStarSix_iff n D).mpr
          ⟨hl, hn, by rw [← starIndices_length]; exact hlen2⟩)))
    · rintro (h | h | h | h)
      · rw [h.lStat_eq]; decide
      · rw [h.lStat_eq]; decide
      · rw [h.lStat_eq]; decide
      · exact ((isDyckTwoStarSix_iff n D).mp h).1
  · have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨fun hl ↦ ?_, fun h ↦ ?_⟩
    · rw [lStat_def, D.2] at hl; simp at hl
    · rcases h with h | h | h | h
      · exact absurd h.one_le_n (by decide)
      · exact absurd h.one_le_n (by decide)
      · exact absurd h.one_le_n (by decide)
      · obtain ⟨_, hn', _⟩ := (isDyckTwoStarSix_iff 0 D).mp h; exact absurd hn' (by decide)

/-- Characterization of two-star paths with $L(D) = 6$: at the two star positions
$1 \le k_1 < k_2 \le n - 1$, exactly one of $\{r_{k_1}, s_{k_1}, r_{k_2}, s_{k_2}\}$ equals $2$
and the other three equal $1$. -/
theorem isDyckTwoStarSix_iff_rs {n : ℕ} (D : DyckPathN n) :
    IsDyckTwoStarSix n D ↔
      ∃ hn : 1 ≤ n, (starMotzkinOfDyck hn D).1.count .star = 2 ∧
        ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ k₁ < k₂ ∧ k₂ ≤ n - 1 ∧
          starIndices (starMotzkinOfDyck hn D).1 = [k₁ - 1, k₂ - 1] ∧
          ((rStep D.1 k₁, sStep D.1 k₁, rStep D.1 k₂, sStep D.1 k₂) = (2, 1, 1, 1) ∨
           (rStep D.1 k₁, sStep D.1 k₁, rStep D.1 k₂, sStep D.1 k₂) = (1, 2, 1, 1) ∨
           (rStep D.1 k₁, sStep D.1 k₁, rStep D.1 k₂, sStep D.1 k₂) = (1, 1, 2, 1) ∨
           (rStep D.1 k₁, sStep D.1 k₁, rStep D.1 k₂, sStep D.1 k₂) = (1, 1, 1, 2)) := by
  rw [isDyckTwoStarSix_iff]
  constructor
  · rintro ⟨hl, hn, hcnt2⟩
    obtain ⟨j₁, j₂, hj12, hj2_lt, hsi, hm1, hm2, _, _⟩ := starIndices_eq_two hcnt2
    rw [lStat_eq_prod_star_positions hn D, hsi, List.map_cons, List.map_singleton,
      List.prod_cons, List.prod_singleton] at hl
    have hj1_lt : j₁ < n - 1 := by rw [← (starMotzkinOfDyck hn D).2.1]; omega
    have hj2_lt' : j₂ < n - 1 := by rwa [← (starMotzkinOfDyck hn D).2.1]
    rw [starMotzkinOfDyck_getElem? hn D j₁ hj1_lt] at hm1
    rw [starMotzkinOfDyck_getElem? hn D j₂ hj2_lt'] at hm2
    have hrs1 : 1 ≤ rStep D.1 (j₁ + 1) ∧ 1 ≤ sStep D.1 (j₁ + 1) := by
      by_cases hr : 0 < rStep D.1 (j₁ + 1) <;> by_cases hs : 0 < sStep D.1 (j₁ + 1) <;>
        simp [hr, hs] at hm1 ⊢; omega
    have hrs2 : 1 ≤ rStep D.1 (j₂ + 1) ∧ 1 ≤ sStep D.1 (j₂ + 1) := by
      by_cases hr : 0 < rStep D.1 (j₂ + 1) <;> by_cases hs : 0 < sStep D.1 (j₂ + 1) <;>
        simp [hr, hs] at hm2 ⊢; omega
    have hc1 := two_le_choose_of_pos_comp hrs1.1 hrs1.2
    have hc2 := two_le_choose_of_pos_comp hrs2.1 hrs2.2
    have hlist : [(rStep D.1 (j₁ + 1) + sStep D.1 (j₁ + 1)).choose (rStep D.1 (j₁ + 1)),
        (rStep D.1 (j₂ + 1) + sStep D.1 (j₂ + 1)).choose (rStep D.1 (j₂ + 1))].prod = 6 := by
      simpa using hl
    have hge : ∀ x ∈ [(rStep D.1 (j₁ + 1) + sStep D.1 (j₁ + 1)).choose (rStep D.1 (j₁ + 1)),
        (rStep D.1 (j₂ + 1) + sStep D.1 (j₂ + 1)).choose (rStep D.1 (j₂ + 1))], 2 ≤ x := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
    refine ⟨hn, hcnt2, j₁ + 1, j₂ + 1, by omega, by omega, by omega, by simpa using hsi, ?_⟩
    rcases list_prod_eq_six_of_two_le hge hlist with hbad | h23 | h32
    · simp at hbad
    · simp only [List.cons.injEq, and_true] at h23
      have hp1 := (choose_eq_prime_iff hrs1.1 hrs1.2 Nat.prime_two).mp h23.1
      have hp2 := (choose_eq_prime_iff hrs2.1 hrs2.2 Nat.prime_three).mp h23.2
      rcases hp1 with ⟨hr1, hs1⟩ | ⟨hr1, hs1⟩ <;> rcases hp2 with ⟨hr2, hs2⟩ | ⟨hr2, hs2⟩ <;>
        simp [hr1, hs1, hr2, hs2]
    · simp only [List.cons.injEq, and_true] at h32
      have hp1 := (choose_eq_prime_iff hrs1.1 hrs1.2 Nat.prime_three).mp h32.1
      have hp2 := (choose_eq_prime_iff hrs2.1 hrs2.2 Nat.prime_two).mp h32.2
      rcases hp1 with ⟨hr1, hs1⟩ | ⟨hr1, hs1⟩ <;> rcases hp2 with ⟨hr2, hs2⟩ | ⟨hr2, hs2⟩ <;>
        simp [hr1, hs1, hr2, hs2]
  · rintro ⟨hn, hcnt2, k₁, k₂, hk1, hk12, hk2, hsi, hquad⟩
    refine ⟨?_, hn, hcnt2⟩
    rw [lStat_eq_prod_star_positions hn D, hsi, List.map_cons, List.map_singleton,
      List.prod_cons, List.prod_singleton, show k₁ - 1 + 1 = k₁ by omega,
      show k₂ - 1 + 1 = k₂ by omega]
    rcases hquad with h | h | h | h <;>
      (simp only [Prod.mk.injEq] at h; rcases h with ⟨hr1, hs1, hr2, hs2⟩;
       rw [hr1, hs1, hr2, hs2]; decide)

/-- Disjoint decomposition $\mathcal{D}_n^6 \simeq \mathcal{D}_n^{1,5} \oplus
\mathcal{D}_n^{5,1} \oplus \mathcal{D}_n^{2,2} \oplus \text{dyckTwoStarSix } n$. -/
def dyckWithLSixEquiv (n : ℕ) :
    dyckWithL n 6 ≃
      dyckSingleStar n 1 5 ⊕ dyckSingleStar n 5 1 ⊕ dyckSingleStar n 2 2 ⊕ dyckTwoStarSix n where
  toFun D :=
    if h15 : IsDyckSingleStar n 1 5 D.1 then Sum.inl ⟨D.1, h15⟩
    else if h51 : IsDyckSingleStar n 5 1 D.1 then Sum.inr (Sum.inl ⟨D.1, h51⟩)
    else if h22 : IsDyckSingleStar n 2 2 D.1 then Sum.inr (Sum.inr (Sum.inl ⟨D.1, h22⟩))
    else Sum.inr (Sum.inr (Sum.inr ⟨D.1,
      ((((lStat_eq_six_iff D.1).mp D.2).resolve_left h15).resolve_left h51).resolve_left h22⟩))
  invFun
    | Sum.inl D => ⟨D.1, (lStat_eq_six_iff D.1).mpr (Or.inl D.2)⟩
    | Sum.inr (Sum.inl D) => ⟨D.1, (lStat_eq_six_iff D.1).mpr (Or.inr (Or.inl D.2))⟩
    | Sum.inr (Sum.inr (Sum.inl D)) =>
      ⟨D.1, (lStat_eq_six_iff D.1).mpr (Or.inr (Or.inr (Or.inl D.2)))⟩
    | Sum.inr (Sum.inr (Sum.inr D)) =>
      ⟨D.1, (lStat_eq_six_iff D.1).mpr (Or.inr (Or.inr (Or.inr D.2)))⟩
  left_inv D := by dsimp only; split_ifs <;> rfl
  right_inv
    | Sum.inl ⟨D, h15⟩ => by dsimp only; simp [h15]
    | Sum.inr (Sum.inl ⟨D, h51⟩) => by
      dsimp only
      have hnot15 : ¬ IsDyckSingleStar n 1 5 D := fun h15 ↦ by
        have := (singleStar_disjoint_rs h15 h51).1; omega
      simp [hnot15, h51]
    | Sum.inr (Sum.inr (Sum.inl ⟨D, h22⟩)) => by
      dsimp only
      have hnot15 : ¬ IsDyckSingleStar n 1 5 D := fun h15 ↦ by
        have := (singleStar_disjoint_rs h15 h22).1; omega
      have hnot51 : ¬ IsDyckSingleStar n 5 1 D := fun h51 ↦ by
        have := (singleStar_disjoint_rs h51 h22).1; omega
      simp [hnot15, hnot51, h22]
    | Sum.inr (Sum.inr (Sum.inr ⟨D, h2s⟩)) => by
      dsimp only
      have hnot15 : ¬ IsDyckSingleStar n 1 5 D := fun h ↦ by
        obtain ⟨_, hc1, _⟩ := (isDyckSingleStar_iff n 1 5 D).mp h
        obtain ⟨_, _, hc2⟩ := (isDyckTwoStarSix_iff n D).mp h2s; omega
      have hnot51 : ¬ IsDyckSingleStar n 5 1 D := fun h ↦ by
        obtain ⟨_, hc1, _⟩ := (isDyckSingleStar_iff n 5 1 D).mp h
        obtain ⟨_, _, hc2⟩ := (isDyckTwoStarSix_iff n D).mp h2s; omega
      have hnot22 : ¬ IsDyckSingleStar n 2 2 D := fun h ↦ by
        obtain ⟨_, hc1, _⟩ := (isDyckSingleStar_iff n 2 2 D).mp h
        obtain ⟨_, _, hc2⟩ := (isDyckTwoStarSix_iff n D).mp h2s; omega
      simp [hnot15, hnot51, hnot22]

/-- Single-star enumeration for $L = 6$ (`(r, s) = (1, 5)` and `(5, 1)` for $n \ge 8$):
$|\mathcal{D}_n^{1,5}| = |\mathcal{D}_n^{5,1}| = T_{n-2, 5} +
\sum_{i=0}^{n-8} (i + 1) M_i T_{n-4-i, 5}$. -/
theorem card_dyckSingleStar_one_five {n : ℕ} (hn : 8 ≤ n) :
    Fintype.card (dyckSingleStar n 1 5) = Fintype.card (dyckSingleStar n 5 1) ∧
    Fintype.card (dyckSingleStar n 1 5) =
      motzkinBallot (n - 2) 5 +
        ∑ i ∈ Finset.Icc 0 (n - 8), (i + 1) * Nat.motzkin i * motzkinBallot (n - 4 - i) 5 := by
  refine ⟨card_dyckSingleStar_eq_of_add_eq n (r₁ := 1) (s₁ := 5) (r₂ := 5) (s₂ := 1)
    le_rfl (by decide) (by decide) le_rfl rfl, ?_⟩
  simpa [show n - 2 - 5 - 1 = n - 8 by omega] using
    oneterm_of_add_two_le (n := n) (r := 1) (s := 5) le_rfl (by decide) (by omega)

/-- Single-star enumeration for $L = 6$ (`(r, s) = (2, 2)` for $n \ge 6$):
$|\mathcal{D}_n^{2,2}| = T_{n-2, 3} + \sum_{i=0}^{n-6} (i + 1) M_i T_{n-4-i, 3}$. -/
theorem card_dyckSingleStar_two_two {n : ℕ} (hn : 6 ≤ n) :
    Fintype.card (dyckSingleStar n 2 2) =
      motzkinBallot (n - 2) 3 +
        ∑ i ∈ Finset.Icc 0 (n - 6), (i + 1) * Nat.motzkin i * motzkinBallot (n - 4 - i) 3 := by
  simpa [show n - 2 - 2 - 2 = n - 6 by omega] using
    oneterm_of_add_two_le (n := n) (r := 2) (s := 2) (by decide) (by decide) (by omega)

/-! ### Summary Table, Return-Weighted Sums, and End-to-End Witness -/

/-- Return-weighted statistic sum $\sum_{D \in \mathcal{D}_n} L(D) \cdot 2^{h(D)}$ across all
Dyck paths of semilength $n$. -/
def returnWeightedLStatSum (n : ℕ) : ℕ :=
  ∑ D : DyckPathN n, lStat D.1 * 2 ^ returnsCount D

theorem returnWeightedLStatSum_def (n : ℕ) :
    returnWeightedLStatSum n = ∑ D : DyckPathN n, lStat D.1 * 2 ^ returnsCount D := by
  unfold returnWeightedLStatSum; rfl

private def mkDyckPathNComp (n : ℕ) (l : List DyckStep) (hlen : l.length = 2 * n)
    (heq : l.count .U = l.count .D)
    (hpre : ∀ i : Fin (l.length + 1), (l.take i.1).count .D ≤ (l.take i.1).count .U) :
    DyckPathN n :=
  let D : DyckWord := ⟨l, heq, fun i ↦ by
    by_cases hi : i ≤ l.length
    · exact hpre ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [List.take_of_length_le (Nat.le_of_not_ge hi), heq]⟩
  ⟨D, by
    have h2 := D.two_mul_semilength_eq_length; change 2 * D.semilength = l.length at h2; omega⟩

private lemma eval_rStep_eq_comp {n : ℕ} (D : DyckPathN n) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < n) :
    rStep D.1 k = countBetweenSteps .U .D D.1.toList k := by
  rw [rStep_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk1, by rw [D.2]; exact hk2⟩ h]

private lemma eval_sStep_eq_comp {n : ℕ} (D : DyckPathN n) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k < n) :
    sStep D.1 k = countBetweenSteps .D .U D.1.toList k := by
  rw [sStep_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hk1, by rw [D.2]; exact hk2⟩ h]

/-- Small-semilength values of $\sum_{D \in \mathcal{D}_n} L(D) \cdot 2^{h(D)}$ for
$n \in \{1, 2, 3\}$: $2$, $10$, and $60$. -/
theorem returnWeightedLStatSum_small :
    returnWeightedLStatSum 1 = 2 ∧
    returnWeightedLStatSum 2 = 10 ∧
    returnWeightedLStatSum 3 = 60 := by
  refine ⟨?_, ?_, ?_⟩
  · let d1 : DyckPathN 1 := mkDyckPathNComp 1 [.U, .D] rfl rfl (by decide)
    have huniv : (Finset.univ : Finset (DyckPathN 1)) = {d1} :=
      (Finset.eq_univ_of_card {d1}
        ((Finset.card_singleton d1).trans catalan_one.symm |>.trans (card_dyckPathN 1).symm)).symm
    rw [returnWeightedLStatSum_def, huniv, Finset.sum_singleton, lStat_def, d1.2, returnsCount_def]
    have hl1 : d1.1.toList = [.U, .D] := rfl
    rw [hl1]; decide
  · let d1 : DyckPathN 2 := mkDyckPathNComp 2 [.U, .U, .D, .D] rfl rfl (by decide)
    let d2 : DyckPathN 2 := mkDyckPathNComp 2 [.U, .D, .U, .D] rfl rfl (by decide)
    have hne : d1 ≠ d2 := by decide
    have huniv : (Finset.univ : Finset (DyckPathN 2)) = {d1, d2} :=
      (Finset.eq_univ_of_card {d1, d2}
        ((Finset.card_pair hne).trans catalan_two.symm |>.trans (card_dyckPathN 2).symm)).symm
    have hev : ∀ (d : DyckPathN 2) (l : List DyckStep) (_ : d.1.toList = l),
        lStat d.1 * 2 ^ returnsCount d =
          (countBetweenSteps .U .D l 1 + countBetweenSteps .D .U l 1).choose
            (countBetweenSteps .U .D l 1) *
          2 ^ ((Finset.Icc 1 2).filter (fun k ↦
            (l.take (2 * k)).count DyckStep.U = (l.take (2 * k)).count DyckStep.D)).card :=
      fun d l hl ↦ by
        rw [lStat_def, d.2, show Finset.Icc 1 (2 - 1) = {1} by decide, Finset.prod_singleton,
          eval_rStep_eq_comp d 1 (by decide) (by decide),
          eval_sStep_eq_comp d 1 (by decide) (by decide), returnsCount_def, hl]
    rw [returnWeightedLStatSum_def, huniv, Finset.sum_pair hne,
      hev d1 [.U, .U, .D, .D] rfl, hev d2 [.U, .D, .U, .D] rfl]
    simp only [countBetweenSteps_cons_succ, countBetweenSteps_nil, countBeforeFirst_cons,
      countBeforeFirst_nil]
    decide
  · let d1 : DyckPathN 3 := mkDyckPathNComp 3 [.U, .U, .U, .D, .D, .D] rfl rfl (by decide)
    let d2 : DyckPathN 3 := mkDyckPathNComp 3 [.U, .U, .D, .U, .D, .D] rfl rfl (by decide)
    let d3 : DyckPathN 3 := mkDyckPathNComp 3 [.U, .U, .D, .D, .U, .D] rfl rfl (by decide)
    let d4 : DyckPathN 3 := mkDyckPathNComp 3 [.U, .D, .U, .U, .D, .D] rfl rfl (by decide)
    let d5 : DyckPathN 3 := mkDyckPathNComp 3 [.U, .D, .U, .D, .U, .D] rfl rfl (by decide)
    have hS : ({d1, d2, d3, d4, d5} : Finset (DyckPathN 3)).card = 5 := by decide
    have huniv : (Finset.univ : Finset (DyckPathN 3)) = {d1, d2, d3, d4, d5} :=
      (Finset.eq_univ_of_card {d1, d2, d3, d4, d5}
        (hS.trans catalan_three.symm |>.trans (card_dyckPathN 3).symm)).symm
    have hd : d1 ∉ ({d2, d3, d4, d5} : Finset _) ∧ d2 ∉ ({d3, d4, d5} : Finset _) ∧
        d3 ∉ ({d4, d5} : Finset _) ∧ d4 ≠ d5 := by decide
    have hev : ∀ (d : DyckPathN 3) (l : List DyckStep) (_ : d.1.toList = l),
        lStat d.1 * 2 ^ returnsCount d =
          ((countBetweenSteps .U .D l 1 + countBetweenSteps .D .U l 1).choose
            (countBetweenSteps .U .D l 1) *
           (countBetweenSteps .U .D l 2 + countBetweenSteps .D .U l 2).choose
            (countBetweenSteps .U .D l 2)) *
          2 ^ ((Finset.Icc 1 3).filter (fun k ↦
            (l.take (2 * k)).count DyckStep.U = (l.take (2 * k)).count DyckStep.D)).card :=
      fun d l hl ↦ by
        rw [lStat_def, d.2, show Finset.Icc 1 (3 - 1) = {1, 2} by decide,
          Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
          eval_rStep_eq_comp d 1 (by decide) (by decide),
          eval_sStep_eq_comp d 1 (by decide) (by decide),
          eval_rStep_eq_comp d 2 (by decide) (by decide),
          eval_sStep_eq_comp d 2 (by decide) (by decide), returnsCount_def, hl]
    rw [returnWeightedLStatSum_def, huniv, Finset.sum_insert hd.1,
      Finset.sum_insert hd.2.1, Finset.sum_insert hd.2.2.1, Finset.sum_pair hd.2.2.2,
      hev d1 [.U, .U, .U, .D, .D, .D] rfl, hev d2 [.U, .U, .D, .U, .D, .D] rfl,
      hev d3 [.U, .U, .D, .D, .U, .D] rfl, hev d4 [.U, .D, .U, .U, .D, .D] rfl,
      hev d5 [.U, .D, .U, .D, .U, .D] rfl]
    simp only [countBetweenSteps_cons_succ, countBetweenSteps_nil, countBeforeFirst_cons,
      countBeforeFirst_nil]
    decide

private def sumRangeFast (m : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range m).map f).sum

private lemma sum_range_eq_fast (m : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range m, f i = sumRangeFast m f := by
  unfold sumRangeFast
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

private def motzkinTab : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 9 | 5 => 21
  | 6 => 51 | 7 => 127 | 8 => 323 | 9 => 835 | 10 => 2188 | _ => 0

private lemma nat_motzkin_eq_tab : ∀ {n : ℕ}, n ≤ 10 → Nat.motzkin n = motzkinTab n
  | 0, _ => Nat.motzkin_zero
  | 1, _ => Nat.motzkin_one
  | 2, _ => Nat.motzkin_two
  | 3, _ => Nat.motzkin_three
  | 4, _ => Nat.motzkin_four
  | 5, _ => Nat.motzkin_five
  | 6, _ => Nat.motzkin_six
  | 7, _ => by
    rw [show (7 : ℕ) = 5 + 2 from rfl, Nat.motzkin_add_two,
      nat_motzkin_eq_tab (by decide : 6 ≤ 10), sum_range_eq_fast]
    unfold sumRangeFast
    have hm : (List.range 6).map (fun k ↦ Nat.motzkin k * Nat.motzkin (5 - k)) =
        (List.range 6).map (fun k ↦ motzkinTab k * motzkinTab (5 - k)) :=
      List.map_congr_left fun k hk ↦ by
        have := List.mem_range.mp hk
        rw [nat_motzkin_eq_tab (by omega), nat_motzkin_eq_tab (by omega)]
    rw [hm]; decide
  | 8, _ => by
    rw [show (8 : ℕ) = 6 + 2 from rfl, Nat.motzkin_add_two,
      nat_motzkin_eq_tab (by decide : 7 ≤ 10), sum_range_eq_fast]
    unfold sumRangeFast
    have hm : (List.range 7).map (fun k ↦ Nat.motzkin k * Nat.motzkin (6 - k)) =
        (List.range 7).map (fun k ↦ motzkinTab k * motzkinTab (6 - k)) :=
      List.map_congr_left fun k hk ↦ by
        have := List.mem_range.mp hk
        rw [nat_motzkin_eq_tab (by omega), nat_motzkin_eq_tab (by omega)]
    rw [hm]; decide
  | 9, _ => by
    rw [show (9 : ℕ) = 7 + 2 from rfl, Nat.motzkin_add_two,
      nat_motzkin_eq_tab (by decide : 8 ≤ 10), sum_range_eq_fast]
    unfold sumRangeFast
    have hm : (List.range 8).map (fun k ↦ Nat.motzkin k * Nat.motzkin (7 - k)) =
        (List.range 8).map (fun k ↦ motzkinTab k * motzkinTab (7 - k)) :=
      List.map_congr_left fun k hk ↦ by
        have := List.mem_range.mp hk
        rw [nat_motzkin_eq_tab (by omega), nat_motzkin_eq_tab (by omega)]
    rw [hm]; decide
  | 10, _ => by
    rw [show (10 : ℕ) = 8 + 2 from rfl, Nat.motzkin_add_two,
      nat_motzkin_eq_tab (by decide : 9 ≤ 10), sum_range_eq_fast]
    unfold sumRangeFast
    have hm : (List.range 9).map (fun k ↦ Nat.motzkin k * Nat.motzkin (8 - k)) =
        (List.range 9).map (fun k ↦ motzkinTab k * motzkinTab (8 - k)) :=
      List.map_congr_left fun k hk ↦ by
        have := List.mem_range.mp hk
        rw [nat_motzkin_eq_tab (by omega), nat_motzkin_eq_tab (by omega)]
    rw [hm]; decide
  | n + 11, h => absurd h (by omega)

private def nextBallotRow (prev : List ℕ) : List ℕ :=
  0 :: (List.range 12).map fun m ↦
    prev.getD m 0 +
      ((List.range m).map fun i ↦ prev.getD i 0 * motzkinTab (m - 1 - i)).sum

private def ballotRow : ℕ → List ℕ
  | 0 => List.replicate 13 0
  | 1 => 1 :: List.replicate 12 0
  | k + 2 => nextBallotRow (ballotRow (k + 1))

private lemma length_nextBallotRow (l : List ℕ) : (nextBallotRow l).length = 13 := by
  unfold nextBallotRow; simp

private lemma length_ballotRow : ∀ k : ℕ, (ballotRow k).length = 13
  | 0 => by unfold ballotRow; simp
  | 1 => by unfold ballotRow; simp
  | k + 2 => by unfold ballotRow; exact length_nextBallotRow _

private lemma motzkinBallot_eq_row :
    ∀ (k n : ℕ), n ≤ 12 → motzkinBallot n k = (ballotRow k).getD n 0
  | 0, n, hn => by
    unfold ballotRow
    rw [motzkinBallot_zero_eq_zero, List.getD_eq_getElem?_getD,
      List.getElem?_replicate_of_lt (by omega)]; rfl
  | 1, 0, _ => by unfold ballotRow; simp [motzkinBallot_one]
  | 1, n + 1, hn => by
    unfold ballotRow
    rw [motzkinBallot_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
      List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_replicate_of_lt (by omega)]; rfl
  | k + 2, 0, _ => by unfold ballotRow nextBallotRow; simp [motzkinBallot_zero_of_two_le]
  | k + 2, m + 1, hm => by
    have hm12 : m < 12 := by omega
    unfold ballotRow nextBallotRow
    rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
      List.getElem?_range hm12, Option.map_some, Option.getD_some,
      motzkinBallot_succ_succ m (k + 1) (by omega),
      motzkinBallot_eq_row (k + 1) m (by omega), sum_range_eq_fast]
    unfold sumRangeFast; congr 2
    refine List.map_congr_left fun i hi ↦ ?_
    have him : i < m := List.mem_range.mp hi
    rw [motzkinBallot_eq_row (k + 1) i (by omega), nat_motzkin_eq_tab (by omega)]

private def motzkinFast2 (n : ℕ) : ℕ :=
  if n ≤ 10 then motzkinTab n else Nat.motzkin n

private lemma nat_motzkin_eq_fast2 (n : ℕ) : Nat.motzkin n = motzkinFast2 n := by
  unfold motzkinFast2; split_ifs with h
  · exact nat_motzkin_eq_tab h
  · rfl

private def mbFast2 (n k : ℕ) : ℕ :=
  if n ≤ 12 then (ballotRow k).getD n 0 else motzkinBallot n k

private lemma motzkinBallot_eq_fast2 (n k : ℕ) : motzkinBallot n k = mbFast2 n k := by
  unfold mbFast2; split_ifs with h
  · exact motzkinBallot_eq_row k n h
  · rfl

private lemma isStarMotzkinList_of_single_level {w : List StarMotzkinStep}
    (he : eraseStars w = [.level]) : IsStarMotzkinList w := by
  rw [isStarMotzkinList_iff, he, isMotzkinStepList_iff]
  refine ⟨fun k _ ↦ ?_, rfl⟩
  rcases k with _ | _ | k <;> simp

private lemma rStep_of_seq3 {D : DyckWord} {a₀ a₁ a₂ d₀ d₁ d₂ : ℕ}
    (ha : ascentSeq D = [a₀, a₁, a₂]) (hd : descentSeq D = [d₀, d₁, d₂]) :
    rStep D a₀ = d₀ ∧ rStep D a₁ = d₁ - d₀ ∧
    sStep D d₀ = a₁ - a₀ ∧ sStep D d₁ = a₂ - a₁ := by
  have hr0 := rStep_eq_sub_of_mem_ascentSeq (D := D) (i := 0) (by rw [ha]; simp)
  have hr1 := rStep_eq_sub_of_mem_ascentSeq (D := D) (i := 1) (by rw [ha]; simp)
  have hs0 := sStep_eq_sub_of_mem_descentSeq (D := D) (i := 0) (by rw [hd]; simp)
  have hs1 := sStep_eq_sub_of_mem_descentSeq (D := D) (i := 1) (by rw [hd]; simp)
  simp only [ha, hd, List.getElem_cons_zero, List.getElem_cons_succ,
    Nat.sub_zero] at hr0 hr1 hs0 hs1
  exact ⟨hr0, hr1, hs0, hs1⟩

/-- Initial counts of two-star paths with $L(D) = 6$ and total $|\mathcal{D}_n^6|$ at $n = 4$:
$|\text{dyckTwoStarSix } 4| = 2$ and $|\mathcal{D}_4^6| = 3$. -/
theorem card_dyckWithLSix_four :
    Fintype.card (dyckTwoStarSix 4) = 2 ∧ Fintype.card (dyckWithL 4 6) = 3 := by
  have h2s : Fintype.card (dyckTwoStarSix 4) = 2 := by
    let ma : StarMotzkinWord 3 := ⟨[.star, .star, .level], rfl,
      isStarMotzkinList_of_single_level (by rw [eraseStars_def]; simp)⟩
    let mb : StarMotzkinWord 3 := ⟨[.level, .star, .star], rfl,
      isStarMotzkinList_of_single_level (by rw [eraseStars_def]; simp)⟩
    let da : DyckPathN 4 := dyckOfStarMotzkin (by decide) ma
    let db : DyckPathN 4 := dyckOfStarMotzkin (by decide) mb
    have hsm_a : starMotzkinOfDyck (by decide) da = ma := by
      simpa [da] using (starMotzkinEquivDyck 4 (by decide)).symm_apply_apply ma
    have hsm_b : starMotzkinOfDyck (by decide) db = mb := by
      simpa [db] using (starMotzkinEquivDyck 4 (by decide)).symm_apply_apply mb
    have hla : lStat da.1 = 6 := by
      have ha : ascentSeq da.1 = [1, 2, 4] := by
        refine pairwise_lt_eq_of_mem_iff (pairwise_lt_ascentSeq _) (by decide) fun k ↦ ?_
        dsimp only [da]; rw [ascentSeq_dyckOfStarMotzkin (n := 4) (by decide) ma]
        rcases k with _ | _ | _ | _ | _ | k <;> simp [ma]
      have hd : descentSeq da.1 = [1, 2, 4] := by
        refine pairwise_lt_eq_of_mem_iff (pairwise_lt_descentSeq _) (by decide) fun k ↦ ?_
        dsimp only [da]; rw [descentSeq_dyckOfStarMotzkin (n := 4) (by decide) ma]
        rcases k with _ | _ | _ | _ | _ | k <;> simp [ma]
      obtain ⟨hr0, hr1, hs0, hs1⟩ := rStep_of_seq3 ha hd
      rw [lStat_eq_prod_star_positions (by decide) da, hsm_a]
      have hsi : starIndices ma.1 = [0, 1] := by
        simp [ma, starIndices_cons, starIndices_nil]
      rw [hsi, List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton,
        hr0, hs0, hr1, hs1]; decide
    have hlb : lStat db.1 = 6 := by
      have ha : ascentSeq db.1 = [2, 3, 4] := by
        refine pairwise_lt_eq_of_mem_iff (pairwise_lt_ascentSeq _) (by decide) fun k ↦ ?_
        dsimp only [db]; rw [ascentSeq_dyckOfStarMotzkin (n := 4) (by decide) mb]
        rcases k with _ | _ | _ | _ | _ | k <;> simp [mb]
      have hd : descentSeq db.1 = [2, 3, 4] := by
        refine pairwise_lt_eq_of_mem_iff (pairwise_lt_descentSeq _) (by decide) fun k ↦ ?_
        dsimp only [db]; rw [descentSeq_dyckOfStarMotzkin (n := 4) (by decide) mb]
        rcases k with _ | _ | _ | _ | _ | k <;> simp [mb]
      obtain ⟨hr0, hr1, hs0, hs1⟩ := rStep_of_seq3 ha hd
      rw [lStat_eq_prod_star_positions (by decide) db, hsm_b]
      have hsi : starIndices mb.1 = [1, 2] := by
        simp [mb, starIndices_cons, starIndices_nil]
      rw [hsi, List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton,
        hr0, hs0, hr1, hs1]; decide
    have h6a : IsDyckTwoStarSix 4 da :=
      (isDyckTwoStarSix_iff 4 da).mpr ⟨hla, by decide, by rw [hsm_a]; decide⟩
    have h6b : IsDyckTwoStarSix 4 db :=
      (isDyckTwoStarSix_iff 4 db).mpr ⟨hlb, by decide, by rw [hsm_b]; decide⟩
    have hne : (⟨da, h6a⟩ : dyckTwoStarSix 4) ≠ ⟨db, h6b⟩ := fun h ↦ by
      have h1 : da = db := congrArg Subtype.val h
      have h2 := congrArg (fun x ↦ (starMotzkinOfDyck (by decide) x).1) h1
      rw [hsm_a, hsm_b] at h2; simp [ma, mb] at h2
    have huniv : (Finset.univ : Finset (dyckTwoStarSix 4)) = {⟨da, h6a⟩, ⟨db, h6b⟩} := by
      ext ⟨D, hD⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      obtain ⟨hl6, _, hcnt2⟩ := (isDyckTwoStarSix_iff 4 D).mp hD
      set M := starMotzkinOfDyck (by decide) D
      have hMlen : M.1.length = 3 := M.2.1
      have hMsm : IsMotzkinStepList (eraseStars M.1) := (isStarMotzkinList_iff M.1).mp M.2.2
      have hD_eq : D = dyckOfStarMotzkin (by decide) M := by
        simpa [M] using ((starMotzkinEquivDyck 4 (by decide)).apply_symm_apply D).symm
      rcases hm : M.1 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
      · simp [hm] at hMlen
      · simp [hm] at hMlen
      · simp [hm] at hMlen
      · cases a <;> cases b <;> cases c
        all_goals simp [hm] at hcnt2
        all_goals rw [hm, eraseStars_def, isMotzkinStepList_iff] at hMsm
        · exfalso; simp at hMsm
        · right; apply Subtype.ext; dsimp only [db]; rw [hD_eq]; congr 1; exact Subtype.ext hm
        · exfalso; simp at hMsm
        · exfalso; simp at hMsm
        · exfalso
          let mc : StarMotzkinWord 3 := ⟨[.star, .level, .star], rfl,
            isStarMotzkinList_of_single_level (by rw [eraseStars_def]; simp)⟩
          have hMc : M = mc := Subtype.ext hm
          have hDc : D = dyckOfStarMotzkin (by decide) mc := hD_eq.trans (congrArg _ hMc)
          have ha : ascentSeq D.1 = [1, 3, 4] := by
            rw [hDc]
            refine pairwise_lt_eq_of_mem_iff (pairwise_lt_ascentSeq _) (by decide) fun k ↦ ?_
            rw [ascentSeq_dyckOfStarMotzkin (n := 4) (by decide) mc]
            rcases k with _ | _ | _ | _ | _ | k <;> simp [mc]
          have hd : descentSeq D.1 = [1, 3, 4] := by
            rw [hDc]
            refine pairwise_lt_eq_of_mem_iff (pairwise_lt_descentSeq _) (by decide) fun k ↦ ?_
            rw [descentSeq_dyckOfStarMotzkin (n := 4) (by decide) mc]
            rcases k with _ | _ | _ | _ | _ | k <;> simp [mc]
          obtain ⟨hr0, hr1, hs0, hs1⟩ := rStep_of_seq3 ha hd
          rw [lStat_eq_prod_star_positions (by decide) D,
            show starMotzkinOfDyck (by decide) D = mc from hMc] at hl6
          have hsi : starIndices mc.1 = [0, 2] := by
            simp [mc, starIndices_cons, starIndices_nil]
          rw [hsi, List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton,
            hr0, hs0, hr1, hs1] at hl6
          revert hl6; decide
        · exfalso; simp at hMsm
        · exfalso; simp at hMsm
        · left; apply Subtype.ext; dsimp only [da]; rw [hD_eq]; congr 1; exact Subtype.ext hm
        · exfalso; simp at hMsm
      · simp [hm] at hMlen
    rw [← Finset.card_univ, huniv, Finset.card_pair hne]
  refine ⟨h2s, ?_⟩
  rw [Fintype.card_congr (dyckWithLSixEquiv 4), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum, oneterm_lt (by decide), oneterm_lt (by decide),
    oneterm (by decide) (by decide) (by decide), h2s]
  simp only [nat_motzkin_eq_fast2, motzkinBallot_eq_fast2, sum_range_eq_fast]
  decide

/-- Verification of the closed-form rows of the summary table of $|\mathcal{D}_n^k|$ starting at
$n = k$ for $k \in \{1, 2, 3, 4, 5, 7\}$. -/
theorem figure_tableL_rows :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9].map (fun n ↦ Fintype.card (dyckWithL n 1)) =
      [1, 1, 2, 4, 9, 21, 51, 127, 323]) ∧
    ([2, 3, 4, 5, 6, 7, 8, 9, 10].map (fun n ↦ Fintype.card (dyckWithL n 2)) =
      [1, 0, 1, 2, 6, 16, 45, 126, 357]) ∧
    ([3, 4, 5, 6, 7, 8, 9, 10].map (fun n ↦ Fintype.card (dyckWithL n 3)) =
      [2, 2, 4, 10, 26, 70, 192, 534]) ∧
    ([4, 5, 6, 7, 8, 9, 10, 11].map (fun n ↦ Fintype.card (dyckWithL n 4)) =
      [2, 5, 9, 25, 65, 181, 505, 1434]) ∧
    ([5, 6, 7, 8, 9, 10, 11, 12].map (fun n ↦ Fintype.card (dyckWithL n 5)) =
      [2, 6, 14, 36, 96, 262, 726, 2034]) ∧
    ([7, 8, 9, 10, 11, 12, 13, 14].map (fun n ↦ Fintype.card (dyckWithL n 7)) =
      [2, 10, 32, 94, 272, 784, 2260, 6524]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil]
    repeat' rw [theoremL1 (by decide)]
    simp only [nat_motzkin_eq_fast2]; decide
  · simp only [List.map_cons, List.map_nil, card_dyckWithL_two_two, card_dyckWithL_three_two]
    repeat' rw [theoremL2 (by decide)]
    simp only [nat_motzkin_eq_fast2]; decide
  · simp only [List.map_cons, List.map_nil]
    repeat' rw [theoremLp Nat.prime_three (by decide) (by decide)]
    simp only [nat_motzkin_eq_fast2, motzkinBallot_eq_fast2, sum_range_eq_fast]; decide
  · simp only [List.map_cons, List.map_nil]
    repeat' rw [thm_L4 (by decide)]
    simp only [nat_motzkin_eq_fast2, motzkinBallot_eq_fast2, sum_range_eq_fast]; decide
  · simp only [List.map_cons, List.map_nil]
    repeat' rw [theoremLp Nat.prime_five (by decide) (by decide)]
    simp only [nat_motzkin_eq_fast2, motzkinBallot_eq_fast2, sum_range_eq_fast]; decide
  · have hp7 : Nat.Prime 7 := by decide
    simp only [List.map_cons, List.map_nil]
    repeat' rw [theoremLp hp7 (by decide) (by decide)]
    simp only [nat_motzkin_eq_fast2, motzkinBallot_eq_fast2, sum_range_eq_fast]; decide

/-- Non-degenerate end-to-end witness theorem connecting 3-dimensional Catalan words, Dyck paths,
modified Motzkin words, and the level sets $\mathcal{D}_n^k$ across $k \in \{1, 2, 3, 4, 6\}$. -/
theorem paper_end_to_end_witness :
    ∃ (D₁ : dyckWithL 3 1) (D₂ : dyckWithL 4 2) (D₃ : dyckWithL 3 3)
      (D₄ : dyckWithL 4 4) (D₄hat : dyckTwoStarFour 5) (D₆ : dyckTwoStarSix 4),
      Fintype.card { C : CatalanWord3 3 // subwordXY C = D₁.1 ∧ subwordYZ C = D₁.1 } = 1 ∧
      Fintype.card { C : CatalanWord3 4 // subwordXY C = D₂.1 ∧ subwordYZ C = D₂.1 } = 2 ∧
      Fintype.card { C : CatalanWord3 3 // subwordXY C = D₃.1 ∧ subwordYZ C = D₃.1 } = 3 ∧
      Fintype.card { C : CatalanWord3 4 // subwordXY C = D₄.1 ∧ subwordYZ C = D₄.1 } = 4 ∧
      Fintype.card { C : CatalanWord3 5 //
        subwordXY C = D₄hat.1 ∧ subwordYZ C = D₄hat.1 } = 4 ∧
      Fintype.card { C : CatalanWord3 4 // subwordXY C = D₆.1 ∧ subwordYZ C = D₆.1 } = 6 := by
  have h1 : 0 < Fintype.card (dyckWithL 3 1) := by
    rw [theoremL1 (by decide), nat_motzkin_eq_fast2]; decide
  have h2 : 0 < Fintype.card (dyckWithL 4 2) := by
    rw [theoremL2 (by decide), nat_motzkin_eq_fast2]; decide
  have h3 : 0 < Fintype.card (dyckWithL 3 3) := by
    rw [theoremLp Nat.prime_three (by decide) (by decide)]
    simp only [nat_motzkin_eq_fast2, motzkinBallot_eq_fast2, sum_range_eq_fast]; decide
  have h4 : 0 < Fintype.card (dyckWithL 4 4) := by
    rw [thm_L4 (by decide)]
    simp only [nat_motzkin_eq_fast2, motzkinBallot_eq_fast2, sum_range_eq_fast]; decide
  have h4h : 0 < Fintype.card (dyckTwoStarFour 5) := by
    rw [card_dyckTwoStarFour_of_four_le (by decide)]
    simp only [nat_motzkin_eq_fast2, sum_range_eq_fast]; decide
  have h6 : 0 < Fintype.card (dyckTwoStarSix 4) := by
    rw [card_dyckWithLSix_four.1]; decide
  obtain ⟨D₁⟩ := Fintype.card_pos_iff.mp h1
  obtain ⟨D₂⟩ := Fintype.card_pos_iff.mp h2
  obtain ⟨D₃⟩ := Fintype.card_pos_iff.mp h3
  obtain ⟨D₄⟩ := Fintype.card_pos_iff.mp h4
  obtain ⟨D₄hat⟩ := Fintype.card_pos_iff.mp h4h
  obtain ⟨D₆⟩ := Fintype.card_pos_iff.mp h6
  refine ⟨D₁, D₂, D₃, D₄, D₄hat, D₆, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_catalanWord3_subword_eq_lStat, D₁.2]
  · rw [card_catalanWord3_subword_eq_lStat, D₂.2]
  · rw [card_catalanWord3_subword_eq_lStat, D₃.2]
  · rw [card_catalanWord3_subword_eq_lStat, D₄.2]
  · rw [card_catalanWord3_subword_eq_lStat, D₄hat.2.lStat_eq]
  · rw [card_catalanWord3_subword_eq_lStat, ((isDyckTwoStarSix_iff 4 D₆.1).mp D₆.2).1]

end Papers.arxiv_2205_09686
