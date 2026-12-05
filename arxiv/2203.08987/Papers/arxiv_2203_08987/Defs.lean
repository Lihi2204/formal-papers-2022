module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Alberts, Olivia Beckwith, Irfan
   Demetoglu, Robert Dicks, John H. Smith, Jasmine Wang, "Integer partitions with large Dyson
   rank", arXiv:2203.08987, https://arxiv.org/abs/2203.08987. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq

import PaperLib.Combinatorics.Enumerative.Partition

/-!
# Basic Definitions, Union, Conjugate Symmetry, and Fine–Dyson Symmetry

Core definitions and elementary symmetries for *Integer partitions with large Dyson rank*
(`arXiv:2203.08987`, Sections 1 and 2):

1. Integer partition sets `partSet n` ($P(n)$) and extended partition count `partCount x` ($p(x)$),
   vanishing for nonpositive / non-nonnegative-integer arguments respectively.
2. Dyson's rank `dysonRank` ($\mathrm{rk}(\lambda) = \lambda_1 - k$) and rank counting functions
   `rankCount` ($N(m, n)$), `rankModCount` ($N(r, m, n)$), `largeRankModCount` ($N^+(r, m, n)$),
   and `rankAtMostCount` ($h(n, r)$).
3. Partition union `partitionUnion` ($\lambda \cup \mu$) with concrete worked examples
   `dysonRank_example_6332` and `partitionUnion_example`.
4. Conjugate rank anti-symmetry (`dysonRank_conjugate`) and symmetry `rankCount_neg`
   ($N(m, n) = N(-m, n)$), plus the cumulative rank relation
   `rankAtMostCount_eq_sum_rankCount` and `rankCount_eq_sub_rankAtMostCount`.
5. Fine–Dyson symmetry `fine_dyson_symmetry` ($h(n, r) = h(n + r - 1, 2 - r)$ for $1 \le n$ and
   $2 - n \le r$) proved combinatorially by adding $r - 1$ boxes via an explicit column-to-top-row
   bijection composed with conjugation, together with its concrete non-vacuity check.

## Main declarations

- `Papers.arxiv_2203_08987.partSet`, `Papers.arxiv_2203_08987.partCount`,
  `Papers.arxiv_2203_08987.dysonRank`, `Papers.arxiv_2203_08987.rankCount`,
  `Papers.arxiv_2203_08987.rankModCount`, `Papers.arxiv_2203_08987.largeRankModCount`,
  `Papers.arxiv_2203_08987.rankAtMostCount`, `Papers.arxiv_2203_08987.partitionUnion`
- `Papers.arxiv_2203_08987.dysonRank_example_6332`,
  `Papers.arxiv_2203_08987.partitionUnion_example`
- `Papers.arxiv_2203_08987.dysonRank_conjugate`,
  `Papers.arxiv_2203_08987.rankCount_neg`
- `Papers.arxiv_2203_08987.rankAtMostCount_eq_sum_rankCount`,
  `Papers.arxiv_2203_08987.rankCount_eq_sub_rankAtMostCount`
- `Papers.arxiv_2203_08987.fine_dyson_symmetry`

## Source correspondence

- `main.tex` (Sections 1–2):
  - Sec. 1 (p(n), P(n), rank, example `(6,3,3,2)`, `N(r,m,n)`, `N^+(r,m,n)`, `N(m,n)`):
    `partCount`, `partSet`, `dysonRank`, `dysonRank_example_6332`, `rankModCount`,
    `largeRankModCount`, `rankCount`.
  - Sec. 2 (partition union, example `(4,2,2,1) ∪ (7,4,2)`, `rk(λ') = -rk(λ)`, `N(m,n) = N(-m,n)`,
    `h(n,r)`): `partitionUnion`, `partitionUnion_example`, `dysonRank_conjugate`, `rankCount_neg`,
    `rankAtMostCount`, `rankAtMostCount_eq_sum_rankCount`, `rankCount_eq_sub_rankAtMostCount`.
  - : `fine_dyson_symmetry`.

## Formalization Notes

None for the declarations in this module (see `README.md#formalization-notes` for global notes).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2203_08987

/-! ### Partition sets, counts, Dyson rank, and rank-counting functions -/

/-- The set $P(n)$ of integer partitions of $n$, defined as `Set.univ` of `Nat.Partition n.toNat`
for $n \ge 1$ and empty when $n \le 0$. -/
def partSet (n : ℤ) : Finset (Nat.Partition n.toNat) :=
  if 0 < n then Finset.univ else ∅

theorem partSet_def (n : ℤ) :
    partSet n = if 0 < n then Finset.univ else ∅ := rfl

@[simp]
theorem partSet_of_pos {n : ℤ} (hn : 0 < n) : partSet n = Finset.univ := by
  simp [partSet_def, hn]

@[simp]
theorem partSet_of_nonpos {n : ℤ} (hn : n ≤ 0) : partSet n = ∅ := by
  simp [partSet_def, hn]

@[simp, grind =]
theorem mem_partSet {n : ℤ} {lam : Nat.Partition n.toNat} :
    lam ∈ partSet n ↔ 0 < n := by
  by_cases hn : 0 < n
  · simp [hn]
  · simp [partSet_of_nonpos (not_lt.mp hn), hn]

/-- The extended integer partition function $p(x)$ on $\mathbb{Z}$: $p(n) = |\mathrm{Partition}(n)|$
for $n \ge 0$ (so $p(0) = 1$) and $p(x) = 0$ for $x < 0$. -/
def partCount (x : ℤ) : ℕ :=
  if 0 ≤ x then Fintype.card (Nat.Partition x.toNat) else 0

theorem partCount_def (x : ℤ) :
    partCount x = if 0 ≤ x then Fintype.card (Nat.Partition x.toNat) else 0 := rfl

@[simp]
theorem partCount_ofNat (n : ℕ) : partCount (n : ℤ) = Fintype.card (Nat.Partition n) := by
  simp [partCount_def]

@[simp]
theorem partCount_zero : partCount 0 = 1 := by
  simp [partCount_def]

@[simp]
theorem partCount_of_neg {x : ℤ} (hx : x < 0) : partCount x = 0 := by
  simp [partCount_def, hx]

theorem partCount_pos_iff {x : ℤ} : 0 < partCount x ↔ 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · have h : partCount x = Fintype.card (Nat.Partition x.toNat) := by simp [partCount_def, hx]
    rw [h, Fintype.card_pos_iff]
    exact ⟨fun _ ↦ hx, fun _ ↦ ⟨Nat.Partition.indiscrete x.toNat⟩⟩
  · have hx' : x < 0 := lt_of_not_ge hx
    simp [partCount_of_neg hx', hx]

theorem card_partSet {n : ℤ} (hn : 1 ≤ n) : (partSet n).card = partCount n := by
  rw [partSet_of_pos (by omega), Finset.card_univ, partCount_def]
  simp [show 0 ≤ n by omega]

/-- The Dyson rank $\mathrm{rk}(\lambda) = \lambda_1 - k$ of a partition $\lambda$, where
$\lambda_1$ is the largest part (`Nat.Partition.largestPart`) and $k$ is the number of parts. -/
def dysonRank {n : ℕ} (lam : Nat.Partition n) : ℤ :=
  (lam.largestPart : ℤ) - (lam.parts.card : ℤ)

theorem dysonRank_def {n : ℕ} (lam : Nat.Partition n) :
    dysonRank lam = (lam.largestPart : ℤ) - (lam.parts.card : ℤ) := rfl

@[simp]
theorem dysonRank_zero (lam : Nat.Partition 0) : dysonRank lam = 0 := by
  simp [dysonRank_def]

@[simp]
theorem dysonRank_indiscrete {n : ℕ} (hn : 1 ≤ n) :
    dysonRank (Nat.Partition.indiscrete n) = (n : ℤ) - 1 := by
  rw [dysonRank_def, Nat.Partition.largestPart_indiscrete,
    Nat.Partition.indiscrete_parts (by omega), Multiset.card_singleton]
  norm_num

/-- Example from Section 1: $\mathrm{rk}((6, 3, 3, 2)) = 6 - 4 = 2$. -/
theorem dysonRank_example_6332 :
    dysonRank (Nat.Partition.ofSums 14 {6, 3, 3, 2} rfl) = 2 := by
  let lam := Nat.Partition.ofSums 14 {6, 3, 3, 2} rfl
  have hparts : lam.parts = {6, 3, 3, 2} := by
    simp [lam, Nat.Partition.ofSums, Multiset.filter_eq_self]
  have hmax : lam.largestPart = 6 := by
    rw [Nat.Partition.largestPart_eq_iff (by omega), hparts]
    refine ⟨by simp, fun a ha ↦ ?_⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> omega
  have hcard : lam.parts.card = 4 := by
    rw [hparts]
    simp
  rw [dysonRank_def, hmax, hcard]
  norm_num

/-- Bounds on Dyson rank: for a partition $\lambda$ of $n \ge 1$,
$-(n - 1) \le \mathrm{rk}(\lambda) \le n - 1$. -/
theorem dysonRank_bounds {n : ℕ} (hn : 1 ≤ n) (lam : Nat.Partition n) :
    -((n : ℤ) - 1) ≤ dysonRank lam ∧ dysonRank lam ≤ (n : ℤ) - 1 := by
  have hmax_pos : 1 ≤ lam.largestPart := Nat.Partition.largestPart_pos hn lam
  have hmax_le : lam.largestPart ≤ n := Nat.Partition.largestPart_le lam
  have hcard_pos : 1 ≤ lam.parts.card := by
    rw [← Nat.Partition.largestPart_conjugate]
    exact Nat.Partition.largestPart_pos hn lam.conjugate
  have hcard_le : lam.parts.card ≤ n := by
    rw [← Nat.Partition.largestPart_conjugate]
    exact Nat.Partition.largestPart_le lam.conjugate
  rw [dysonRank_def]
  omega

/-- $N(m, n)$: the number of partitions of $n$ with Dyson rank equal to $m$. -/
def rankCount (m n : ℤ) : ℕ :=
  ((partSet n).filter fun lam ↦ dysonRank lam = m).card

theorem rankCount_def (m n : ℤ) :
    rankCount m n = ((partSet n).filter fun lam ↦ dysonRank lam = m).card := rfl

@[simp]
theorem rankCount_of_nonpos (m : ℤ) {n : ℤ} (hn : n ≤ 0) : rankCount m n = 0 := by
  simp [rankCount_def, hn]

theorem rankCount_eq_zero_of_abs_gt {m n : ℤ} (hn : 1 ≤ n) (hm : n ≤ |m|) :
    rankCount m n = 0 := by
  rw [rankCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro lam _
  have hpos : 1 ≤ n.toNat := by omega
  have hb := dysonRank_bounds hpos lam
  have hn_cast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
  rw [hn_cast] at hb
  intro heq
  rw [heq] at hb
  rcases le_or_gt 0 m with hm0 | hm0
  · rw [abs_of_nonneg hm0] at hm
    omega
  · rw [abs_of_neg hm0] at hm
    omega

/-- $N(r, m, n)$: the number of partitions of $n$ whose Dyson rank is congruent to $r \pmod m$. -/
def rankModCount (r m n : ℤ) : ℕ :=
  ((partSet n).filter fun lam ↦ dysonRank lam ≡ r [ZMOD m]).card

theorem rankModCount_def (r m n : ℤ) :
    rankModCount r m n = ((partSet n).filter fun lam ↦ dysonRank lam ≡ r [ZMOD m]).card := rfl

/-- $N^+(r, m, n)$: the number of partitions $\lambda \in P(n)$ with
$\mathrm{rk}(\lambda) \equiv r \pmod m$ and $|\mathrm{rk}(\lambda)| \ge n / 2$
(equivalently $n \le 2 |\mathrm{rk}(\lambda)|$). -/
def largeRankModCount (r m n : ℤ) : ℕ :=
  ((partSet n).filter fun lam ↦
    dysonRank lam ≡ r [ZMOD m] ∧ n ≤ 2 * |dysonRank lam|).card

theorem largeRankModCount_def (r m n : ℤ) :
    largeRankModCount r m n = ((partSet n).filter fun lam ↦
      dysonRank lam ≡ r [ZMOD m] ∧ n ≤ 2 * |dysonRank lam|).card := rfl

@[simp]
theorem largeRankModCount_of_nonpos (r m : ℤ) {n : ℤ} (hn : n ≤ 0) :
    largeRankModCount r m n = 0 := by
  simp [largeRankModCount_def, hn]

/-- $h(n, r)$: the number of partitions in $P(n)$ with Dyson rank at most $r$. -/
def rankAtMostCount (n r : ℤ) : ℕ :=
  ((partSet n).filter fun lam ↦ dysonRank lam ≤ r).card

theorem rankAtMostCount_def (n r : ℤ) :
    rankAtMostCount n r = ((partSet n).filter fun lam ↦ dysonRank lam ≤ r).card := rfl

@[simp]
theorem rankAtMostCount_of_nonpos {n : ℤ} (hn : n ≤ 0) (r : ℤ) :
    rankAtMostCount n r = 0 := by
  simp [rankAtMostCount_def, hn]

/-- Relation between $h(n, r)$ and $\sum_{m = -(n - 1)}^{r} N(m, n)$. -/
theorem rankAtMostCount_eq_sum_rankCount (n r : ℤ) :
    rankAtMostCount n r = ∑ m ∈ Finset.Icc (-(n - 1)) r, rankCount m n := by
  by_cases hn : n ≤ 0
  · have hzero : ∀ m ∈ Finset.Icc (-(n - 1)) r, rankCount m n = 0 :=
      fun m _ ↦ rankCount_of_nonpos m hn
    rw [rankAtMostCount_of_nonpos hn, Finset.sum_eq_zero hzero]
  · have hn1 : 1 ≤ n := by omega
    have hpos : 1 ≤ n.toNat := by omega
    have hn_cast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [rankAtMostCount_def]
    have hbij : Finset.card ((partSet n).filter fun lam ↦ dysonRank lam ≤ r) =
        ∑ m ∈ Finset.Icc (-(n - 1)) r,
          (((partSet n).filter fun lam ↦ dysonRank lam ≤ r).filter
            fun lam ↦ dysonRank lam = m).card := by
      refine Finset.card_eq_sum_card_fiberwise (fun lam hlam ↦ ?_)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hlam ⊢
      have hb := dysonRank_bounds hpos lam
      rw [hn_cast] at hb
      exact ⟨by omega, hlam.2⟩
    rw [hbij]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [rankCount_def]
    congr 1
    ext lam
    simp only [Finset.mem_filter, mem_partSet]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2 ▸ hm.2⟩, h2⟩

/-- Difference identity $N(m, n) = h(n, m) - h(n, m - 1)$. -/
theorem rankCount_eq_sub_rankAtMostCount (m n : ℤ) :
    (rankCount m n : ℤ) = (rankAtMostCount n m : ℤ) - (rankAtMostCount n (m - 1) : ℤ) := by
  by_cases hn : n ≤ 0
  · simp [hn]
  · have hdisj : Disjoint
        ((partSet n).filter fun lam ↦ dysonRank lam ≤ m - 1)
        ((partSet n).filter fun lam ↦ dysonRank lam = m) := by
      rw [Finset.disjoint_filter]
      intro lam _ h1 h2
      omega
    have hunion : (partSet n).filter (fun lam ↦ dysonRank lam ≤ m) =
        ((partSet n).filter fun lam ↦ dysonRank lam ≤ m - 1) ∪
          ((partSet n).filter fun lam ↦ dysonRank lam = m) := by
      ext lam
      simp only [Finset.mem_filter, Finset.mem_union, mem_partSet]
      omega
    rw [rankAtMostCount_def, rankAtMostCount_def, rankCount_def, hunion,
      Finset.card_union_of_disjoint hdisj]
    push_cast
    omega

/-! ### Partition union and conjugate symmetry -/

/-- Union $\lambda \cup \mu$ of two integer partitions $\lambda$ of $a$ and $\mu$ of $b$,
yielding a partition of $a + b$ whose parts multiset is `lam.parts + mu.parts`. -/
def partitionUnion {a b : ℕ} (lam : Nat.Partition a) (mu : Nat.Partition b) :
    Nat.Partition (a + b) where
  parts := lam.parts + mu.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.mp hi with hi | hi
    · exact lam.parts_pos hi
    · exact mu.parts_pos hi
  parts_sum := by
    rw [Multiset.sum_add, lam.parts_sum, mu.parts_sum]

theorem partitionUnion_def {a b : ℕ} (lam : Nat.Partition a) (mu : Nat.Partition b) :
    partitionUnion lam mu =
      { parts := lam.parts + mu.parts
        parts_pos := fun hi ↦
          (Multiset.mem_add.mp hi).elim lam.parts_pos mu.parts_pos
        parts_sum := by rw [Multiset.sum_add, lam.parts_sum, mu.parts_sum] } := rfl

@[simp, grind =]
theorem partitionUnion_parts {a b : ℕ} (lam : Nat.Partition a) (mu : Nat.Partition b) :
    (partitionUnion lam mu).parts = lam.parts + mu.parts := rfl

/-- Example from Section 2: $(4, 2, 2, 1) \cup (7, 4, 2) = (7, 4, 4, 2, 2, 2, 1)$. -/
theorem partitionUnion_example :
    partitionUnion (Nat.Partition.ofSums 9 {4, 2, 2, 1} rfl)
      (Nat.Partition.ofSums 13 {7, 4, 2} rfl) =
      Nat.Partition.ofSums (9 + 13) {7, 4, 4, 2, 2, 2, 1} rfl := by
  apply Nat.Partition.ext
  rw [partitionUnion_parts]
  decide

/-- Conjugate symmetry of the Dyson rank: $\mathrm{rk}(\lambda') = -\mathrm{rk}(\lambda)$. -/
@[simp]
theorem dysonRank_conjugate {n : ℕ} (lam : Nat.Partition n) :
    dysonRank lam.conjugate = -dysonRank lam := by
  rw [dysonRank_def, dysonRank_def, Nat.Partition.largestPart_conjugate,
    Nat.Partition.card_conjugate_parts]
  ring

/-- Conjugate bijection symmetry for rank counts: $N(m, n) = N(-m, n)$. -/
theorem rankCount_neg (m n : ℤ) : rankCount (-m) n = rankCount m n := by
  by_cases hn : n ≤ 0
  · simp [hn]
  · have hn1 : 0 < n := lt_of_not_ge hn
    rw [rankCount_def, rankCount_def, partSet_of_pos hn1]
    refine Finset.card_bij (fun lam _ ↦ lam.conjugate) ?_ ?_ ?_
    · intro lam hlam
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dysonRank_conjugate] at hlam ⊢
      omega
    · intro lam₁ _ lam₂ _ h
      have h' := congrArg Nat.Partition.conjugate h
      simpa using h'
    · intro lam hlam
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlam
      refine ⟨lam.conjugate, ?_, Nat.Partition.conjugate_conjugate lam⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dysonRank_conjugate]
      omega

/-! ### Fine–Dyson symmetry (Equation `eq:FineDyson`) -/

private lemma sum_map_sub_one {l : Multiset ℕ} :
    (l.map (· - 1)).sum + (l.filter (0 < ·)).card = l.sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    by_cases ha : 0 < a
    · have hflt : (a ::ₘ s).filter (0 < ·) = a ::ₘ s.filter (0 < ·) :=
        Multiset.filter_cons_of_pos s ha
      rw [Multiset.map_cons, Multiset.sum_cons, hflt, Multiset.card_cons, Multiset.sum_cons]
      omega
    · have ha0 : a = 0 := by omega
      subst ha0
      have hflt : (0 ::ₘ s).filter (0 < ·) = s.filter (0 < ·) :=
        Multiset.filter_cons_of_neg s ha
      rw [Multiset.map_cons, Multiset.sum_cons, hflt, Multiset.sum_cons]
      omega

private lemma sum_map_sub_one_pos {l : Multiset ℕ} (hpos : ∀ a ∈ l, 0 < a) :
    (l.map (· - 1)).sum + l.card = l.sum := by
  have hfilt : l.filter (0 < ·) = l := Multiset.filter_eq_self.mpr hpos
  have h := sum_map_sub_one (l := l)
  rwa [hfilt] at h

private lemma filter_pos_map_sub_one {l : Multiset ℕ} :
    (l.map (· - 1)).filter (0 < ·) = (l.filter (2 ≤ ·)).map (· - 1) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    by_cases ha : 2 ≤ a
    · have ha1 : 0 < a - 1 := by omega
      simp only [Multiset.map_cons, Multiset.filter_cons_of_pos _ ha1,
        Multiset.filter_cons_of_pos _ ha, ih]
    · have ha1 : ¬ (0 < a - 1) := by omega
      simp only [Multiset.map_cons, Multiset.filter_cons_of_neg _ ha1,
        Multiset.filter_cons_of_neg _ ha, ih]

private lemma sum_filter_pos_map_sub_one {l : Multiset ℕ} (hpos : ∀ a ∈ l, 0 < a) :
    ((l.map (· - 1)).filter (0 < ·)).sum + l.card = l.sum := by
  have hzero : ((l.map (· - 1)).filter (fun x ↦ ¬ (0 < x))).sum = 0 := by
    rw [Multiset.sum_eq_zero_iff]
    intro x hx
    have hx' := (Multiset.mem_filter.mp hx).2
    omega
  have hsplit := Multiset.filter_add_not (0 < ·) (l.map (· - 1))
  have hsum_split : ((l.map (· - 1)).filter (0 < ·)).sum +
      ((l.map (· - 1)).filter (fun x ↦ ¬ (0 < x))).sum = (l.map (· - 1)).sum := by
    rw [← Multiset.sum_add, hsplit]
  rw [hzero, add_zero] at hsum_split
  rw [hsum_split]
  exact sum_map_sub_one_pos hpos

private lemma sum_map_add_one {l : Multiset ℕ} :
    (l.map (· + 1)).sum = l.sum + l.card := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    omega

private lemma map_add_one_map_sub_one_of_ge_two {l : Multiset ℕ} :
    ((l.filter (2 ≤ ·)).map (· - 1)).map (· + 1) = l.filter (2 ≤ ·) := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' (l.filter (2 ≤ ·))]
  refine Multiset.map_congr rfl fun x hx ↦ ?_
  have hx2 : 2 ≤ x := (Multiset.mem_filter.mp hx).2
  dsimp
  omega

private lemma filter_ge_two_add_replicate_one {l : Multiset ℕ} (hpos : ∀ a ∈ l, 0 < a) :
    l.filter (2 ≤ ·) + Multiset.replicate (l.filter (· = 1)).card 1 = l := by
  have hsplit := Multiset.filter_add_not (2 ≤ ·) l
  have hnot : l.filter (fun x ↦ ¬ (2 ≤ x)) = l.filter (· = 1) := by
    refine Multiset.filter_congr fun x hx ↦ ?_
    have := hpos x hx
    omega
  have hrep : l.filter (· = 1) = Multiset.replicate (l.filter (· = 1)).card 1 :=
    Multiset.eq_replicate_card.mpr fun x hx ↦ (Multiset.mem_filter.mp hx).2
  conv_rhs => rw [← hsplit, hnot, hrep]

private lemma card_filter_two_le_add_one_eq {l : Multiset ℕ} (hpos : ∀ a ∈ l, 0 < a) :
    (l.filter (2 ≤ ·)).card + (l.filter (· = 1)).card = l.card := by
  have h := congrArg Multiset.card (filter_ge_two_add_replicate_one hpos)
  simpa using h

/-- Fine–Dyson symmetry: for all integers $n \ge 1$ and $r \ge 2 - n$,
$h(n, r) = h(n + r - 1, 2 - r)$, where $h(n, r)$ counts partitions of $n$ of Dyson rank at most
$r$. -/
theorem fine_dyson_symmetry {n r : ℤ} (hn : 1 ≤ n) (hr : 2 - n ≤ r) :
    rankAtMostCount n r = rankAtMostCount (n + r - 1) (2 - r) := by
  have hm_pos : 1 ≤ n + r - 1 := by omega
  let N : ℕ := n.toNat
  let M : ℕ := (n + r - 1).toNat
  have hN1 : 1 ≤ N := by omega
  have hM1 : 1 ≤ M := by omega
  have hN_cast : (N : ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hM_cast : (M : ℤ) = n + r - 1 := Int.toNat_of_nonneg (by omega)
  have hconj : rankAtMostCount (n + r - 1) (2 - r) =
      ((partSet (n + r - 1)).filter fun mu ↦ r - 2 ≤ dysonRank mu).card := by
    rw [rankAtMostCount_def, partSet_of_pos (by omega)]
    refine Finset.card_bij (fun mu _ ↦ mu.conjugate) ?_ ?_ ?_
    · intro mu hmu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dysonRank_conjugate] at hmu ⊢
      omega
    · intro mu₁ _ mu₂ _ h
      have h' := congrArg Nat.Partition.conjugate h
      simpa using h'
    · intro mu hmu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmu
      refine ⟨mu.conjugate, ?_, Nat.Partition.conjugate_conjugate mu⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, dysonRank_conjugate]
      omega
  rw [hconj, rankAtMostCount_def, partSet_of_pos (by omega), partSet_of_pos (by omega)]
  change ((Finset.univ : Finset (Nat.Partition N)).filter fun lam ↦ dysonRank lam ≤ r).card =
    ((Finset.univ : Finset (Nat.Partition M)).filter fun mu ↦ r - 2 ≤ dysonRank mu).card
  let fwd : ∀ lam : Nat.Partition N, dysonRank lam ≤ r → Nat.Partition M := fun lam hlam ↦
    let top : ℕ := ((lam.parts.card : ℤ) + r - 1).toNat
    have hrk : (lam.largestPart : ℤ) - (lam.parts.card : ℤ) ≤ r := by
      simpa [dysonRank_def] using hlam
    have htop_pos : 1 ≤ top := by
      have hcard_le : lam.parts.card ≤ N := by
        rw [← Nat.Partition.largestPart_conjugate]
        exact Nat.Partition.largestPart_le lam.conjugate
      have hmax_pos : 1 ≤ lam.largestPart := Nat.Partition.largestPart_pos hN1 lam
      rcases Nat.eq_or_lt_of_le hmax_pos with hmax1 | hmax2
      · have hall1 : ∀ a ∈ lam.parts, a = 1 := fun a ha ↦
          le_antisymm (hmax1 ▸ Nat.Partition.le_largestPart_of_mem ha) (lam.parts_pos ha)
        have hsum1 : lam.parts.card = N := by
          have hrep : lam.parts = Multiset.replicate lam.parts.card 1 :=
            Multiset.eq_replicate_card.mpr hall1
          have := congrArg Multiset.sum hrep
          simpa [lam.parts_sum] using this.symm
        omega
      · omega
    { parts := top ::ₘ (lam.parts.map (· - 1)).filter (0 < ·)
      parts_pos := by
        intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · omega
        · exact (Multiset.mem_filter.mp hx).2
      parts_sum := by
        set tailSum : ℕ := ((lam.parts.map (· - 1)).filter (0 < ·)).sum
        have hsum : tailSum + lam.parts.card = N :=
          (sum_filter_pos_map_sub_one (fun _ h ↦ lam.parts_pos h)).trans lam.parts_sum
        have htop_eq : (top : ℤ) = (lam.parts.card : ℤ) + r - 1 := Int.toNat_of_nonneg (by omega)
        rw [Multiset.sum_cons]
        change top + tailSum = M
        have hsum_z : (tailSum : ℤ) + (lam.parts.card : ℤ) = (N : ℤ) := by
          exact_mod_cast hsum
        have htail_z : (top : ℤ) + (tailSum : ℤ) = (M : ℤ) := by omega
        exact_mod_cast htail_z }
  have hfwd_largest : ∀ (lam : Nat.Partition N) (hlam : dysonRank lam ≤ r),
      (fwd lam hlam).largestPart = ((lam.parts.card : ℤ) + r - 1).toNat := by
    intro lam hlam
    have hrk : (lam.largestPart : ℤ) - (lam.parts.card : ℤ) ≤ r := by
      simpa [dysonRank_def] using hlam
    have hcard_le : lam.parts.card ≤ N := by
      rw [← Nat.Partition.largestPart_conjugate]
      exact Nat.Partition.largestPart_le lam.conjugate
    have hmax_pos : 1 ≤ lam.largestPart := Nat.Partition.largestPart_pos hN1 lam
    have htop_pos : 1 ≤ ((lam.parts.card : ℤ) + r - 1).toNat := by
      rcases Nat.eq_or_lt_of_le hmax_pos with hmax1 | hmax2
      · have hall1 : ∀ a ∈ lam.parts, a = 1 := fun a ha ↦
          le_antisymm (hmax1 ▸ Nat.Partition.le_largestPart_of_mem ha) (lam.parts_pos ha)
        have hsum1 : lam.parts.card = N := by
          have hrep : lam.parts = Multiset.replicate lam.parts.card 1 :=
            Multiset.eq_replicate_card.mpr hall1
          have := congrArg Multiset.sum hrep
          simpa [lam.parts_sum] using this.symm
        omega
      · omega
    rw [Nat.Partition.largestPart_eq_iff htop_pos]
    refine ⟨Multiset.mem_cons_self _ _, fun a ha ↦ ?_⟩
    rcases Multiset.mem_cons.mp ha with rfl | ha
    · exact le_rfl
    · rw [filter_pos_map_sub_one, Multiset.mem_map] at ha
      obtain ⟨y, hy, rfl⟩ := ha
      have hy_le : y ≤ lam.largestPart :=
        Nat.Partition.le_largestPart_of_mem (Multiset.mem_filter.mp hy).1
      have hy2 : 2 ≤ y := (Multiset.mem_filter.mp hy).2
      omega
  refine Finset.card_bij
    (fun lam hlam ↦ fwd lam (Finset.mem_filter.mp hlam).2) ?_ ?_ ?_
  · intro lam hlam
    have hlam' : dysonRank lam ≤ r := (Finset.mem_filter.mp hlam).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [dysonRank_def, hfwd_largest lam hlam']
    have hcard_fwd : (fwd lam hlam').parts.card = 1 + (lam.parts.filter (2 ≤ ·)).card := by
      change ((((lam.parts.card : ℤ) + r - 1).toNat ::ₘ
        (lam.parts.map (· - 1)).filter (0 < ·)).card) = 1 + (lam.parts.filter (2 ≤ ·)).card
      rw [Multiset.card_cons, filter_pos_map_sub_one, Multiset.card_map, add_comm]
    have hcard_sum := card_filter_two_le_add_one_eq (fun _ h ↦ lam.parts_pos h)
    have htop_nonneg : 0 ≤ (lam.parts.card : ℤ) + r - 1 := by
      have hmax1 := Nat.Partition.largestPart_pos hN1 lam
      rw [dysonRank_def] at hlam'
      omega
    have htop_eq : (((lam.parts.card : ℤ) + r - 1).toNat : ℤ) = (lam.parts.card : ℤ) + r - 1 :=
      Int.toNat_of_nonneg htop_nonneg
    rw [hcard_fwd, htop_eq]
    omega
  · intro lam₁ hlam₁ lam₂ hlam₂ heq
    have hlam₁' := (Finset.mem_filter.mp hlam₁).2
    have hlam₂' := (Finset.mem_filter.mp hlam₂).2
    have htop_eq := congrArg Nat.Partition.largestPart heq
    rw [hfwd_largest lam₁ hlam₁', hfwd_largest lam₂ hlam₂'] at htop_eq
    have htop₁_pos : 1 ≤ ((lam₁.parts.card : ℤ) + r - 1).toNat := by
      rw [← hfwd_largest lam₁ hlam₁']
      exact Nat.Partition.largestPart_pos hM1 _
    have htop₂_pos : 1 ≤ ((lam₂.parts.card : ℤ) + r - 1).toNat := by
      rw [← hfwd_largest lam₂ hlam₂']
      exact Nat.Partition.largestPart_pos hM1 _
    have hcard_eq : lam₁.parts.card = lam₂.parts.card := by omega
    have hparts_eq := congrArg Nat.Partition.parts heq
    change ((lam₁.parts.card : ℤ) + r - 1).toNat ::ₘ
        (lam₁.parts.map (· - 1)).filter (0 < ·) =
      ((lam₂.parts.card : ℤ) + r - 1).toNat ::ₘ
        (lam₂.parts.map (· - 1)).filter (0 < ·) at hparts_eq
    rw [hcard_eq] at hparts_eq
    have htail : (lam₁.parts.map (· - 1)).filter (0 < ·) =
        (lam₂.parts.map (· - 1)).filter (0 < ·) :=
      Multiset.cons_inj_right _ |>.mp hparts_eq
    rw [filter_pos_map_sub_one, filter_pos_map_sub_one] at htail
    have hfilt2 : lam₁.parts.filter (2 ≤ ·) = lam₂.parts.filter (2 ≤ ·) := by
      have hmap := congrArg (Multiset.map (· + 1)) htail
      rwa [map_add_one_map_sub_one_of_ge_two, map_add_one_map_sub_one_of_ge_two] at hmap
    have hcard1 := card_filter_two_le_add_one_eq (fun _ h ↦ lam₁.parts_pos h)
    have hcard2 := card_filter_two_le_add_one_eq (fun _ h ↦ lam₂.parts_pos h)
    have hones : (lam₁.parts.filter (· = 1)).card = (lam₂.parts.filter (· = 1)).card := by
      rw [hfilt2] at hcard1
      omega
    ext x
    rw [← filter_ge_two_add_replicate_one (fun _ h ↦ lam₁.parts_pos h),
      ← filter_ge_two_add_replicate_one (fun _ h ↦ lam₂.parts_pos h), hfilt2, hones]
  · intro mu hmu
    have hmu' : r - 2 ≤ dysonRank mu := (Finset.mem_filter.mp hmu).2
    rw [dysonRank_def] at hmu'
    have hm1_mem : mu.largestPart ∈ mu.parts := Nat.Partition.largestPart_mem_parts hM1 mu
    have hc_pos : 1 ≤ mu.parts.card := Multiset.card_pos_iff_exists_mem.mpr ⟨_, hm1_mem⟩
    let rem : Multiset ℕ := mu.parts.erase mu.largestPart
    have hc1_nonneg : 0 ≤ (mu.largestPart : ℤ) - (mu.parts.card : ℤ) - r + 2 := by omega
    let c1 : ℕ := ((mu.largestPart : ℤ) - (mu.parts.card : ℤ) - r + 2).toNat
    have hc1_eq : (c1 : ℤ) = (mu.largestPart : ℤ) - (mu.parts.card : ℤ) - r + 2 :=
      Int.toNat_of_nonneg hc1_nonneg
    have hrem_sum : rem.sum + mu.largestPart = M := by
      have h := congrArg Multiset.sum (Multiset.cons_erase hm1_mem)
      rw [Multiset.sum_cons, mu.parts_sum, add_comm] at h
      exact h
    have hrem_card : rem.card + 1 = mu.parts.card := Multiset.card_erase_add_one hm1_mem
    have hrem_pos : ∀ b ∈ rem, 0 < b := fun b hb ↦ mu.parts_pos (Multiset.mem_of_mem_erase hb)
    let lam : Nat.Partition N :=
      { parts := rem.map (· + 1) + Multiset.replicate c1 1
        parts_pos := by
          intro x hx
          rcases Multiset.mem_add.mp hx with hx | hx
          · obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hx
            omega
          · rw [(Multiset.mem_replicate.mp hx).2]
            omega
        parts_sum := by
          rw [Multiset.sum_add, sum_map_add_one, Multiset.sum_replicate, smul_eq_mul, mul_one]
          have hsum_z : (rem.sum : ℤ) + (rem.card : ℤ) + (c1 : ℤ) = (N : ℤ) := by
            have hrem_sum_z : (rem.sum : ℤ) + (mu.largestPart : ℤ) = (M : ℤ) := by
              exact_mod_cast hrem_sum
            have hrem_card_z : (rem.card : ℤ) + 1 = (mu.parts.card : ℤ) := by
              exact_mod_cast hrem_card
            omega
          exact_mod_cast hsum_z }
    have hlam_card : (lam.parts.card : ℤ) = (mu.largestPart : ℤ) - r + 1 := by
      change ((rem.map (· + 1) + Multiset.replicate c1 1).card : ℤ) = _
      rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
      omega
    have hlam_rk : dysonRank lam ≤ r := by
      rw [dysonRank_def, hlam_card]
      have hlam_max : lam.largestPart ≤ mu.largestPart + 1 := by
        rcases Nat.eq_zero_or_pos lam.largestPart with h0 | hpos
        · omega
        · have hmem := Nat.Partition.largestPart_mem_parts hN1 lam
          change lam.largestPart ∈ rem.map (· + 1) + Multiset.replicate c1 1 at hmem
          rcases Multiset.mem_add.mp hmem with hmem | hmem
          · obtain ⟨b, hb, hbeq⟩ := Multiset.mem_map.mp hmem
            have hb_le : b ≤ mu.largestPart :=
              Nat.Partition.le_largestPart_of_mem (Multiset.mem_of_mem_erase hb)
            omega
          · have h1 := (Multiset.mem_replicate.mp hmem).2
            have hm1_pos : 1 ≤ mu.largestPart := Nat.Partition.largestPart_pos hM1 mu
            omega
      omega
    refine ⟨lam, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam_rk⟩, ?_⟩
    apply Nat.Partition.ext
    change ((lam.parts.card : ℤ) + r - 1).toNat ::ₘ
      (lam.parts.map (· - 1)).filter (0 < ·) = mu.parts
    have htop_eq : ((lam.parts.card : ℤ) + r - 1).toNat = mu.largestPart := by
      rw [hlam_card]
      omega
    have hfilt_lam : (lam.parts.map (· - 1)).filter (0 < ·) = rem := by
      have hlam_parts : lam.parts = rem.map (· + 1) + Multiset.replicate c1 1 := rfl
      rw [hlam_parts, Multiset.map_add, Multiset.filter_add, Multiset.map_replicate]
      have h0 : (Multiset.replicate c1 (1 - 1)).filter (0 < ·) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro y hy
        rw [(Multiset.mem_replicate.mp hy).2]
        omega
      have h1 : ((rem.map (· + 1)).map (· - 1)).filter (0 < ·) = rem := by
        have hid : (rem.map (· + 1)).map (· - 1) = rem := by
          rw [Multiset.map_map]
          conv_rhs => rw [← Multiset.map_id' rem]
          exact Multiset.map_congr rfl fun b _ ↦ Nat.add_sub_cancel b 1
        rw [hid, Multiset.filter_eq_self]
        exact fun b hb ↦ hrem_pos b hb
      rw [h0, h1, add_zero]
    rw [htop_eq, hfilt_lam, Multiset.cons_erase hm1_mem]

/-- Concrete non-vacuity check for `fine_dyson_symmetry`: at $n = 3, r = 0$,
$h(3, 0) = h(2, 2) = 2$. -/
theorem fine_dyson_symmetry_witness :
    rankAtMostCount 3 0 = 2 ∧ rankAtMostCount 2 2 = 2 := by
  have h22 : rankAtMostCount 2 2 = 2 := by
    rw [rankAtMostCount_def, partSet_of_pos (by omega)]
    have hfilt : ((Finset.univ : Finset (Nat.Partition (2 : ℤ).toNat)).filter
        fun lam ↦ dysonRank lam ≤ 2) = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro lam _
      have hb := (dysonRank_bounds (n := (2 : ℤ).toNat) (by omega) lam).2
      omega
    rw [hfilt, Finset.card_univ]
    change Fintype.card (Nat.Partition 2) = 2
    let p1 : Nat.Partition 2 := Nat.Partition.indiscrete 2
    let p2 : Nat.Partition 2 := Nat.Partition.ofSums 2 {1, 1} rfl
    have hne : p1 ≠ p2 := by
      intro h
      have hparts := congrArg Nat.Partition.parts h
      simp [p1, p2, Nat.Partition.indiscrete_parts, Nat.Partition.ofSums] at hparts
    have huniv : (Finset.univ : Finset (Nat.Partition 2)) = {p1, p2} := by
      ext lam
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hsum := lam.parts_sum
      have hpos : ∀ x ∈ lam.parts, 0 < x := fun x hx ↦ lam.parts_pos hx
      have hs : lam.parts.sort (· ≥ ·) = [2] ∨ lam.parts.sort (· ≥ ·) = [1, 1] := by
        have hsort_sum : (lam.parts.sort (· ≥ ·)).sum = 2 := by
          rw [← Multiset.sum_coe, Multiset.sort_eq, hsum]
        have hsort_pos : ∀ x ∈ lam.parts.sort (· ≥ ·), 0 < x :=
          fun x hx ↦ hpos x ((Multiset.mem_sort (· ≥ ·)).mp hx)
        have hpair := Multiset.pairwise_sort lam.parts (· ≥ ·)
        generalize lam.parts.sort (· ≥ ·) = w at hsort_sum hsort_pos hpair
        rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
        · simp at hsort_sum
        · left; simp only [List.sum_cons, List.sum_nil, add_zero] at hsort_sum; subst hsort_sum; rfl
        · right
          simp only [List.sum_cons, List.sum_nil, add_zero] at hsort_sum
          have ha := hsort_pos a (by simp)
          have hb := hsort_pos b (by simp)
          have ha1 : a = 1 := by omega
          have hb1 : b = 1 := by omega
          subst ha1 hb1; rfl
        · have ha := hsort_pos a (by simp)
          have hb := hsort_pos b (by simp)
          have hc := hsort_pos c (by simp)
          simp only [List.sum_cons] at hsort_sum
          omega
      rcases hs with hs | hs
      · left
        apply Nat.Partition.ext
        have h1 : lam.parts = ({2} : Multiset ℕ) := by
          simpa using congrArg ((↑) : List ℕ → Multiset ℕ) hs
        rw [h1]
        simp [p1, Nat.Partition.indiscrete_parts]
      · right
        apply Nat.Partition.ext
        have h1 : lam.parts = ({1, 1} : Multiset ℕ) := by
          have h0 : lam.parts = (([1, 1] : List ℕ) : Multiset ℕ) := by
            simpa using congrArg ((↑) : List ℕ → Multiset ℕ) hs
          exact h0
        rw [h1]
        dsimp [p2, Nat.Partition.ofSums]
        decide
    rw [← Finset.card_univ, huniv, Finset.card_pair hne]
  have h30 : rankAtMostCount 3 0 = 2 := by
    have h := fine_dyson_symmetry (n := 3) (r := 0) (by omega) (by omega)
    norm_num at h
    omega
  exact ⟨h30, h22⟩

end Papers.arxiv_2203_08987
