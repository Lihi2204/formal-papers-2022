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

public import Papers.arxiv_2203_08987.Symmetry
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Combinatorics.Enumerative.Partition
import PaperLib.Combinatorics.Enumerative.HardyRamanujan.Asymptotic

/-!
# Large-Rank Partition Counts, Interval Formulas, and Hardy–Ramanujan Asymptotics

Formalizes the large-rank counting formulas, concrete numerical example at $n = 40$,
Hardy–Ramanujan asymptotic ratio, and Section 4 interval rank count identity from *Integer
partitions with large Dyson rank* (`arXiv:2203.08987`, Sections 1 and 4):

1. `largePosRankCount n` ($\#\{\lambda \in P(n) : \mathrm{rk}(\lambda) \ge n / 2\}$) and its
   exact evaluation `largePosRankCount_eq_partCount` ($p(\lfloor n / 2 \rfloor - 1)$) for all
   $n \in \mathbb{Z}$, together with floor formulations in $\mathbb{Q}$ and $\mathbb{R}$.
2. `rankIntervalCount n a b` ($\#\{\lambda \in P(n) : \mathrm{rk}(\lambda) \in [a, b]\}$) and
   the Section 4 telescoping formula `rankIntervalCount_eq_sub_partCount`: for $n \ge 1$ and
   $b \ge a \ge n / 2 - 2$,
   $\#\{\lambda \in P(n) : \mathrm{rk}(\lambda) \in [a, b]\} =
     p(n - \lceil a \rceil - 1) - p(n - \lfloor b \rfloor - 2)$.
   Also records `rankIntervalCount_zero_counterexample` at $n = 0, a = -2, b = -1$.
3. Exact Euler pentagonal dynamic-programming evaluation `partCount_40` ($p(40) = 37338$) and
   `largePosRankCount_40` ($\#\{\lambda \in P(40) : \mathrm{rk}(\lambda) \ge 20\} = 490$).
4. Hardy–Ramanujan asymptotic ratio `largePosRankCount_div_partCount_isEquivalent`:
   $$\#\{\lambda \in P(n) : \mathrm{rk}(\lambda) \ge n / 2\} / p(n) \sim
     2 \exp\bigl(\pi (1 - \sqrt{2}) \sqrt{n / 3}\bigr) \qquad (n \to \infty).$$

## Main declarations

- `Papers.arxiv_2203_08987.largePosRankCount`,
  `Papers.arxiv_2203_08987.rankIntervalCount`
- `Papers.arxiv_2203_08987.rankIntervalCount_eq_sub_partCount`,
  `Papers.arxiv_2203_08987.card_filter_rank_mem_Icc_eq_sub_partCount`,
  `Papers.arxiv_2203_08987.rankIntervalCount_zero_counterexample`
- `Papers.arxiv_2203_08987.largePosRankCount_eq_partCount`,
  `Papers.arxiv_2203_08987.largePosRankCount_eq_partCount_floor_real`,
  `Papers.arxiv_2203_08987.largePosRankCount_eq_partCount_floor_rat`
- `Papers.arxiv_2203_08987.partCount_40`,
  `Papers.arxiv_2203_08987.largePosRankCount_40`
- `Papers.arxiv_2203_08987.largePosRankCount_div_partCount_isEquivalent`,
  `Papers.arxiv_2203_08987.partCount_floor_half_sub_one_div_partCount_isEquivalent`

## Source correspondence

- `main.tex`:
  - Section 1 (unnumbered display for $\#\{\lambda \in P(n) : \mathrm{rk}(\lambda) \ge n/2\}
    = p(\lfloor n/2 \rfloor - 1)$ and asymptotic ratio):
    `largePosRankCount`, `largePosRankCount_eq_partCount`,
    `largePosRankCount_eq_partCount_floor_real`, `largePosRankCount_div_partCount_isEquivalent`,
    `partCount_floor_half_sub_one_div_partCount_isEquivalent`.
  - Section 1 ($n = 40$ numerical example): `partCount_40`, `largePosRankCount_40`.
  - Section 4 (interval rank count identity for $b \ge a \ge n / 2 - 2$):
    `rankIntervalCount`, `rankIntervalCount_eq_sub_partCount`,
    `card_filter_rank_mem_Icc_eq_sub_partCount`.

## Formalization notes

None for the declarations in this module (see `README.md#formalization-notes`). Note that the
Section 4 interval rank count formula (`rankIntervalCount_eq_sub_partCount`) makes explicit the
standing $n \ge 1$ domain assumption from Section 1 (whereas `rankIntervalCount_zero_counterexample`
documents the boundary behavior at $n = 0, a = -2, b = -1$).
-/

@[expose] public section

open Filter Asymptotics
open scoped Finset Topology

namespace Papers.arxiv_2203_08987

/-! ### Counting definitions for large rank and interval rank -/

/-- Number of partitions $\lambda \in P(n)$ with Dyson rank at least $n / 2$, expressed on
integers via $n \le 2\,\mathrm{rk}(\lambda)$. -/
def largePosRankCount (n : ℤ) : ℕ :=
  ((partSet n).filter fun lam ↦ n ≤ 2 * dysonRank lam).card

theorem largePosRankCount_def (n : ℤ) :
    largePosRankCount n = ((partSet n).filter fun lam ↦ n ≤ 2 * dysonRank lam).card := rfl

@[simp]
theorem largePosRankCount_of_nonpos {n : ℤ} (hn : n ≤ 0) : largePosRankCount n = 0 := by
  simp [largePosRankCount_def, hn]

private lemma half_le_intCast_iff (n m : ℤ) : (n : ℝ) / 2 ≤ (m : ℝ) ↔ n ≤ 2 * m := by
  constructor <;> intro h
  · have h' : (n : ℝ) ≤ ((2 * m : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h'
  · have h' : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h
    linarith

private lemma rat_half_le_intCast_iff (n m : ℤ) : (n : ℚ) / 2 ≤ (m : ℚ) ↔ n ≤ 2 * m := by
  constructor <;> intro h
  · have h' : (n : ℚ) ≤ ((2 * m : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h'
  · have h' : (n : ℚ) ≤ 2 * (m : ℚ) := by exact_mod_cast h
    linarith

/-- `largePosRankCount` expressed as the cardinality of partitions in `partSet n` whose real
Dyson rank is at least $n / 2$. -/
theorem largePosRankCount_eq_card_filter_real (n : ℤ)
    [DecidablePred fun lam : Nat.Partition n.toNat ↦ (n : ℝ) / 2 ≤ (dysonRank lam : ℝ)] :
    largePosRankCount n =
      ((partSet n).filter fun lam ↦ (n : ℝ) / 2 ≤ (dysonRank lam : ℝ)).card := by
  rw [largePosRankCount_def]
  congr 1
  ext lam
  simp [half_le_intCast_iff]

/-- `largePosRankCount` expressed as the cardinality of partitions in `partSet n` whose rational
Dyson rank is at least $n / 2$. -/
theorem largePosRankCount_eq_card_filter_rat (n : ℤ) :
    largePosRankCount n =
      ((partSet n).filter fun lam ↦ (n : ℚ) / 2 ≤ (dysonRank lam : ℚ)).card := by
  rw [largePosRankCount_def]
  congr 1
  ext lam
  simp [rat_half_le_intCast_iff]

/-- Number of partitions $\lambda \in P(n)$ whose Dyson rank lies in the real interval $[a, b]$,
represented via the equivalent integer bounds $\lceil a \rceil \le \mathrm{rk}(\lambda) \le
\lfloor b \rfloor$. -/
noncomputable def rankIntervalCount (n : ℤ) (a b : ℝ) : ℕ :=
  ((partSet n).filter fun lam ↦ ⌈a⌉ ≤ dysonRank lam ∧ dysonRank lam ≤ ⌊b⌋).card

theorem rankIntervalCount_def (n : ℤ) (a b : ℝ) :
    rankIntervalCount n a b =
      ((partSet n).filter fun lam ↦ ⌈a⌉ ≤ dysonRank lam ∧ dysonRank lam ≤ ⌊b⌋).card := rfl

@[simp]
theorem rankIntervalCount_of_nonpos {n : ℤ} (hn : n ≤ 0) (a b : ℝ) :
    rankIntervalCount n a b = 0 := by
  simp [rankIntervalCount_def, hn]

private lemma intCast_mem_Icc_iff (m : ℤ) (a b : ℝ) :
    (a ≤ (m : ℝ) ∧ (m : ℝ) ≤ b) ↔ ⌈a⌉ ≤ m ∧ m ≤ ⌊b⌋ := by
  rw [Int.ceil_le, Int.le_floor]

/-- `rankIntervalCount n a b` equals the cardinality of the filter over $[a, b]$ in $\mathbb{R}$. -/
theorem rankIntervalCount_eq_card_filter (n : ℤ) (a b : ℝ)
    [DecidablePred fun lam : Nat.Partition n.toNat ↦
      a ≤ (dysonRank lam : ℝ) ∧ (dysonRank lam : ℝ) ≤ b] :
    rankIntervalCount n a b =
      ((partSet n).filter fun lam ↦ a ≤ (dysonRank lam : ℝ) ∧ (dysonRank lam : ℝ) ≤ b).card := by
  rw [rankIntervalCount_def]
  congr 1
  ext lam
  simp [intCast_mem_Icc_iff]

/-- Decomposes `rankIntervalCount n a b` as the sum of `rankCount m n` over
$m \in [\lceil a \rceil, \lfloor b \rfloor]$. -/
theorem rankIntervalCount_eq_sum_rankCount (n : ℤ) (a b : ℝ) :
    rankIntervalCount n a b = ∑ m ∈ Finset.Icc ⌈a⌉ ⌊b⌋, rankCount m n := by
  rw [rankIntervalCount_def]
  have hbij :
      ((partSet n).filter fun lam ↦ ⌈a⌉ ≤ dysonRank lam ∧ dysonRank lam ≤ ⌊b⌋).card =
        ∑ m ∈ Finset.Icc ⌈a⌉ ⌊b⌋,
          (((partSet n).filter fun lam ↦ ⌈a⌉ ≤ dysonRank lam ∧ dysonRank lam ≤ ⌊b⌋).filter
            fun lam ↦ dysonRank lam = m).card := by
    refine Finset.card_eq_sum_card_fiberwise (fun lam hlam ↦ ?_)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hlam ⊢
    exact hlam.2
  rw [hbij]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [rankCount_def]
  congr 1
  ext lam
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2 ▸ hm⟩, h2⟩

/-! ### Exact Euler pentagonal dynamic-programming evaluation of `partCount` -/

private def pentSumFuel : ℕ → ℕ → List ℕ → ℕ → ℤ
  | 0, _, _, _ => 0
  | d + 1, m, prev, j =>
    let p1 := j * (3 * j - 1) / 2
    if p1 ≤ m then
      let p2 := j * (3 * j + 1) / 2
      let t1 : ℤ := prev.getD (p1 - 1) 0
      let t2 : ℤ := if p2 ≤ m then (prev.getD (p2 - 1) 0 : ℤ) else 0
      let sgn : ℤ := if j % 2 = 1 then 1 else -1
      sgn * (t1 + t2) + pentSumFuel d m prev (j + 1)
    else
      0

private def partList : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => (pentSumFuel (n + 1) (n + 1) (partList n) 1).toNat :: partList n

private lemma pentagonal_natCast_eq {j : ℕ} (hj : 1 ≤ j) :
    pentagonal (j : ℤ) = j * (3 * j - 1) / 2 := by
  rw [pentagonal_def]
  have h3 : ((3 * j - 1 : ℕ) : ℤ) = 3 * (j : ℤ) - 1 := by omega
  have hdiv : ((j * (3 * j - 1) / 2 : ℕ) : ℤ) = (j : ℤ) * (3 * (j : ℤ) - 1) / 2 := by
    rw [← h3]
    push_cast
    rfl
  rw [← hdiv]
  exact Int.toNat_natCast _

private lemma pentagonal_neg_natCast_eq (j : ℕ) :
    pentagonal (-(j : ℤ)) = j * (3 * j + 1) / 2 := by
  rw [pentagonal_neg]
  have hdiv : ((j * (3 * j + 1) / 2 : ℕ) : ℤ) = (j : ℤ) * (3 * (j : ℤ) + 1) / 2 := by
    push_cast
    rfl
  rw [← hdiv]
  exact Int.toNat_natCast _

private lemma pentagonal_natAbs_le (k : ℤ) : pentagonal (k.natAbs : ℤ) ≤ pentagonal k := by
  rcases le_or_gt 0 k with hk | hk
  · have h : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
    rw [h]
  · have h : k = -(k.natAbs : ℤ) := Int.eq_neg_natAbs_of_nonpos hk.le
    have hpos : (0 : ℤ) < (k.natAbs : ℤ) := by omega
    conv_rhs => rw [h]
    exact (pentagonal_lt_pentagonal_neg hpos).le

private lemma negOnePow_natCast_sub_one (j : ℕ) :
    (Int.negOnePow ((j : ℤ) - 1) : ℤ) = if j % 2 = 1 then 1 else -1 := by
  by_cases hj : j % 2 = 1
  · have hev : Even ((j : ℤ) - 1) := ⟨((j / 2 : ℕ) : ℤ), by omega⟩
    rw [Int.negOnePow_even _ hev, Units.val_one, ite_eq_left hj]
  · have hodd : Odd ((j : ℤ) - 1) := ⟨((j / 2 : ℕ) : ℤ) - 1, by omega⟩
    rw [Int.negOnePow_odd _ hodd, Units.val_neg, Units.val_one, ite_eq_right hj]

private lemma negOnePow_neg_natCast_sub_one (j : ℕ) :
    (Int.negOnePow (-(j : ℤ) - 1) : ℤ) = if j % 2 = 1 then 1 else -1 := by
  have heq : Int.negOnePow (-(j : ℤ) - 1) = Int.negOnePow ((j : ℤ) - 1) := by
    rw [Int.negOnePow_eq_iff]
    exact ⟨-(j : ℤ), by ring⟩
  rw [heq, negOnePow_natCast_sub_one]

private lemma nat_le_pent_mul {j : ℕ} (hj : 1 ≤ j) : j ≤ j * (3 * j - 1) / 2 := by
  have h1 : 2 ≤ 3 * j - 1 := by omega
  have h2 : 2 * j ≤ j * (3 * j - 1) := by nlinarith
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

private lemma pentSumFuel_eq_sum (m : ℕ) (prev : List ℕ) (f : ℕ → ℕ)
    (hprev : ∀ p, 1 ≤ p → p ≤ m → prev.getD (p - 1) 0 = f (m - p)) :
    ∀ d j : ℕ, 1 ≤ j → m + 1 - j ≤ d →
      pentSumFuel d m prev j =
        ∑ k ∈ (Finset.Icc (-(m : ℤ)) m).filter (fun k ↦ j ≤ k.natAbs ∧ pentagonal k ≤ m),
          (Int.negOnePow (k - 1) : ℤ) * (f (m - pentagonal k) : ℤ) := by
  intro d
  induction d with
  | zero =>
    intro j hj hd
    have hj_gt : m < j := by omega
    rw [pentSumFuel]
    symm
    rw [Finset.sum_eq_zero]
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    have hle1 : k.natAbs ≤ pentagonal (k.natAbs : ℤ) := by
      rw [pentagonal_natCast_eq (by omega)]
      exact nat_le_pent_mul (by omega)
    have hle := hle1.trans (pentagonal_natAbs_le k)
    omega
  | succ d ih =>
    intro j hj hd
    rw [pentSumFuel]
    by_cases hcond : j * (3 * j - 1) / 2 ≤ m
    · simp only [hcond, ↓reduceIte]
      have hp1_eq : j * (3 * j - 1) / 2 = pentagonal (j : ℤ) :=
        (pentagonal_natCast_eq hj).symm
      have hp2_eq : j * (3 * j + 1) / 2 = pentagonal (-(j : ℤ)) :=
        (pentagonal_neg_natCast_eq j).symm
      have hp1_pos : 1 ≤ pentagonal (j : ℤ) := by
        rw [← hp1_eq]
        exact hj.trans (nat_le_pent_mul hj)
      have hp1_le : pentagonal (j : ℤ) ≤ m := by rw [← hp1_eq]; exact hcond
      have hj_le_m : j ≤ m := (nat_le_pent_mul hj).trans hcond
      have hp2_pos : 1 ≤ pentagonal (-(j : ℤ)) := by
        have := pentagonal_lt_pentagonal_neg (by omega : (0 : ℤ) < (j : ℤ))
        omega
      have ht1 : prev.getD (j * (3 * j - 1) / 2 - 1) 0 = f (m - pentagonal (j : ℤ)) := by
        rw [hp1_eq]
        exact hprev _ hp1_pos hp1_le
      have hpart :
          (Finset.Icc (-(m : ℤ)) m).filter (fun k ↦ j ≤ k.natAbs ∧ pentagonal k ≤ m) =
            ((Finset.Icc (-(m : ℤ)) m).filter (fun k ↦ k.natAbs = j ∧ pentagonal k ≤ m)) ∪
              ((Finset.Icc (-(m : ℤ)) m).filter
                (fun k ↦ j + 1 ≤ k.natAbs ∧ pentagonal k ≤ m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint
          ((Finset.Icc (-(m : ℤ)) m).filter (fun k ↦ k.natAbs = j ∧ pentagonal k ≤ m))
          ((Finset.Icc (-(m : ℤ)) m).filter (fun k ↦ j + 1 ≤ k.natAbs ∧ pentagonal k ≤ m)) := by
        rw [Finset.disjoint_filter]
        intro k _ h1 h2
        omega
      rw [hpart, Finset.sum_union hdisj]
      have hih := ih (j + 1) (by omega) (by omega)
      have hj_lt_neg : (j : ℤ) ≠ -(j : ℤ) := by omega
      have hhead :
          (∑ k ∈ (Finset.Icc (-(m : ℤ)) m).filter (fun k ↦ k.natAbs = j ∧ pentagonal k ≤ m),
            (Int.negOnePow (k - 1) : ℤ) * (f (m - pentagonal k) : ℤ)) =
          (if j % 2 = 1 then (1 : ℤ) else -1) *
            ((prev.getD (j * (3 * j - 1) / 2 - 1) 0 : ℤ) +
              if j * (3 * j + 1) / 2 ≤ m then
                (prev.getD (j * (3 * j + 1) / 2 - 1) 0 : ℤ)
              else 0) := by
        by_cases hp2_le : pentagonal (-(j : ℤ)) ≤ m
        · have hset : (Finset.Icc (-(m : ℤ)) m).filter
              (fun k ↦ k.natAbs = j ∧ pentagonal k ≤ m) = {(j : ℤ), -(j : ℤ)} := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨_, hka, _⟩
              omega
            · rintro (rfl | rfl)
              · exact ⟨⟨by omega, by omega⟩, by simp, hp1_le⟩
              · exact ⟨⟨by omega, by omega⟩, by simp, hp2_le⟩
          rw [hset, Finset.sum_pair hj_lt_neg, ht1, hp2_eq,
            hprev _ hp2_pos hp2_le, negOnePow_natCast_sub_one, negOnePow_neg_natCast_sub_one]
          simp only [hp2_le, ↓reduceIte]
          ring
        · have hset : (Finset.Icc (-(m : ℤ)) m).filter
              (fun k ↦ k.natAbs = j ∧ pentagonal k ≤ m) = {(j : ℤ)} := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hka, hkpent⟩
              rcases show k = (j : ℤ) ∨ k = -(j : ℤ) by omega with rfl | rfl
              · rfl
              · exact absurd hkpent hp2_le
            · rintro rfl
              exact ⟨⟨by omega, by omega⟩, by simp, hp1_le⟩
          rw [hset, Finset.sum_singleton, ht1, hp2_eq, negOnePow_natCast_sub_one]
          simp only [hp2_le, ↓reduceIte]
          ring
      rw [hhead, ← hih]
    · simp only [hcond, ↓reduceIte]
      have hm_lt : m < pentagonal (j : ℤ) := by
        rw [pentagonal_natCast_eq hj]
        omega
      symm
      rw [Finset.sum_eq_zero]
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      have hmono := pentagonal_strictMonoOn.monotoneOn
        (show (0 : ℤ) ≤ (j : ℤ) by omega) (show (0 : ℤ) ≤ (k.natAbs : ℤ) by omega)
        (by exact_mod_cast hk.2.1)
      have hle := hmono.trans (pentagonal_natAbs_le k)
      omega

private lemma partList_spec (n : ℕ) :
    (partList n).length = n + 1 ∧
      ∀ i ≤ n, (partList n).getD i 0 = Fintype.card (Nat.Partition (n - i)) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simp [partList]
  | succ n ih =>
    rcases ih with ⟨hlen, hget⟩
    have hprev : ∀ p, 1 ≤ p → p ≤ n + 1 →
        (partList n).getD (p - 1) 0 = Fintype.card (Nat.Partition (n + 1 - p)) := by
      intro p hp1 hpm
      have hp' := hget (p - 1) (by omega)
      rwa [show n - (p - 1) = n + 1 - p by omega] at hp'
    have hsum := pentSumFuel_eq_sum (n + 1) (partList n)
      (fun k ↦ Fintype.card (Nat.Partition k)) hprev (n + 1) 1 le_rfl (by omega)
    have hfilt : (Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)).filter
          (fun k ↦ 1 ≤ k.natAbs ∧ pentagonal k ≤ n + 1) =
        (Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)).filter
          (fun k ↦ k ≠ 0 ∧ pentagonal k ≤ n + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt] at hsum
    have hcard := Nat.Partition.card_partition_eq_sum_pentagonal (n := n + 1) (by omega)
    have hhead : (pentSumFuel (n + 1) (n + 1) (partList n) 1).toNat =
        Fintype.card (Nat.Partition (n + 1)) := by
      rw [hsum, ← hcard, Int.toNat_natCast]
    refine ⟨by simp [partList, hlen], fun i hi ↦ ?_⟩
    rcases i with _ | i
    · simpa [partList] using hhead
    · have hi' : i ≤ n := by omega
      have hg := hget i hi'
      simpa [partList] using hg

private lemma partCount_ofNat_eq_getD_partList (n : ℕ) :
    partCount (n : ℤ) = (partList n).getD 0 0 := by
  rw [partCount_ofNat]
  have h := (partList_spec n).2 0 (Nat.zero_le n)
  simpa using h.symm

private lemma partCount_one : partCount 1 = 1 := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, partCount_ofNat_eq_getD_partList 1]
  rfl

private lemma partCount_two : partCount 2 = 2 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, partCount_ofNat_eq_getD_partList 2]
  rfl

private lemma partCount_nineteen : partCount 19 = 490 := by
  rw [show (19 : ℤ) = ((19 : ℕ) : ℤ) from rfl, partCount_ofNat_eq_getD_partList 19]
  rfl

/-- Concrete benchmark value from Section 1: $p(40) = 37338$. -/
theorem partCount_40 : partCount 40 = 37338 := by
  rw [show (40 : ℤ) = ((40 : ℕ) : ℤ) from rfl, partCount_ofNat_eq_getD_partList 40]
  rfl

/-! ### Section 4 interval rank count identity -/

private lemma rankCount_eq_sub_partCount_noAbs {m n : ℤ} (hn : 1 ≤ n) (hm : n - 4 ≤ 2 * m) :
    (rankCount m n : ℤ) = (partCount (n - 1 - m) : ℤ) - (partCount (n - 2 - m) : ℤ) := by
  rcases le_or_gt 0 m with hm0 | hm0
  · have heq := rankCount_eq_sub_partCount (m := m) (n := n) (by rw [abs_of_nonneg hm0]; exact hm)
    rwa [abs_of_nonneg hm0] at heq
  · have hm1 : m = -1 := by omega
    subst hm1
    have hn2 : n = 1 ∨ n = 2 := by omega
    rcases hn2 with rfl | rfl
    · have hrc : rankCount (-1) 1 = 0 :=
        rankCount_eq_zero_of_abs_gt (by omega) (by norm_num)
      rw [hrc, show (1 : ℤ) - 1 - -1 = 1 by ring, show (1 : ℤ) - 2 - -1 = 0 by ring,
        partCount_one, partCount_zero]
      norm_num
    · have hrc := rankCount_eq_sub_partCount (m := -1) (n := 2) (by norm_num)
      rw [abs_of_neg (by norm_num : (-1 : ℤ) < 0)] at hrc
      norm_num at hrc
      rw [show (2 : ℤ) - 1 - -1 = 2 by ring, show (2 : ℤ) - 2 - -1 = 1 by ring,
        partCount_two, partCount_one]
      omega

private lemma sum_Icc_sub_partCount (n c d : ℤ) (hcd : c ≤ d) :
    ∑ m ∈ Finset.Icc c d, ((partCount (n - 1 - m) : ℤ) - (partCount (n - 2 - m) : ℤ)) =
      (partCount (n - c - 1) : ℤ) - (partCount (n - d - 2) : ℤ) := by
  let k : ℕ := (d + 1 - c).toNat
  have hk : (k : ℤ) = d + 1 - c := Int.toNat_of_nonneg (by omega)
  let g : ℕ → ℤ := fun i ↦ (partCount (n - 1 - (c + (i : ℤ))) : ℤ)
  have hbij :
      ∑ m ∈ Finset.Icc c d, ((partCount (n - 1 - m) : ℤ) - (partCount (n - 2 - m) : ℤ)) =
        ∑ i ∈ Finset.range k, (g i - g (i + 1)) := by
    refine Finset.sum_bij (fun m _ ↦ (m - c).toNat) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    · intro m₁ hm₁ m₂ hm₂ heq
      rw [Finset.mem_Icc] at hm₁ hm₂
      omega
    · intro i hi
      rw [Finset.mem_range] at hi
      refine ⟨c + (i : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hm_eq : c + ((m - c).toNat : ℤ) = m := by omega
      dsimp only [g]
      have h1 : n - 1 - m = n - 1 - (c + ((m - c).toNat : ℤ)) := by rw [hm_eq]
      have h2 : n - 2 - m = n - 1 - (c + (((m - c).toNat + 1 : ℕ) : ℤ)) := by
        push_cast
        linarith [hm_eq]
      rw [h1, h2]
  rw [hbij, Finset.sum_range_sub']
  dsimp only [g]
  rw [hk]
  have h1 : n - 1 - (c + ((0 : ℕ) : ℤ)) = n - c - 1 := by
    push_cast
    ring
  have h2 : n - 1 - (c + (d + 1 - c)) = n - d - 2 := by ring
  rw [h1, h2]

/-- Section 4 interval rank count identity: for all integers $n \ge 1$ and reals $a \le b$ with
$a \ge n / 2 - 2$,
$$\#\{\lambda \in P(n) : \mathrm{rk}(\lambda) \in [a, b]\} =
  p(n - \lceil a \rceil - 1) - p(n - \lfloor b \rfloor - 2).$$ -/
theorem rankIntervalCount_eq_sub_partCount {n : ℤ} {a b : ℝ} (hn : 1 ≤ n)
    (ha : (n : ℝ) / 2 - 2 ≤ a) (hab : a ≤ b) :
    (rankIntervalCount n a b : ℤ) =
      (partCount (n - ⌈a⌉ - 1) : ℤ) - (partCount (n - ⌊b⌋ - 2) : ℤ) := by
  rw [rankIntervalCount_eq_sum_rankCount]
  by_cases hcb : ⌊b⌋ < ⌈a⌉
  · have hbot : ⌈a⌉ - 1 ≤ ⌊b⌋ := by
      rw [Int.le_floor]
      have hlt : ((⌈a⌉ - 1 : ℤ) : ℝ) < a := by
        push_cast
        linarith [Int.ceil_lt_add_one a]
      linarith
    have hfl : ⌊b⌋ = ⌈a⌉ - 1 := by omega
    have hemp : Finset.Icc ⌈a⌉ ⌊b⌋ = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, hfl]
    simp [show n - (⌈a⌉ - 1) - 2 = n - ⌈a⌉ - 1 by ring]
  · have hle : ⌈a⌉ ≤ ⌊b⌋ := not_lt.mp hcb
    have hca : n - 4 ≤ 2 * ⌈a⌉ := by
      have h1 : (n : ℝ) / 2 - 2 ≤ (⌈a⌉ : ℝ) := ha.trans (Int.le_ceil a)
      have h2 : ((n - 4 : ℤ) : ℝ) ≤ ((2 * ⌈a⌉ : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h2
    have hsum : (∑ m ∈ Finset.Icc ⌈a⌉ ⌊b⌋, (rankCount m n : ℤ)) =
        ∑ m ∈ Finset.Icc ⌈a⌉ ⌊b⌋,
          ((partCount (n - 1 - m) : ℤ) - (partCount (n - 2 - m) : ℤ)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      exact rankCount_eq_sub_partCount_noAbs hn (by omega)
    push_cast
    rw [hsum, sum_Icc_sub_partCount n ⌈a⌉ ⌊b⌋ hle]

/-- `Finset.filter` variant of `rankIntervalCount_eq_sub_partCount` directly using the real
interval predicate $a \le \mathrm{rk}(\lambda) \le b$. -/
theorem card_filter_rank_mem_Icc_eq_sub_partCount {n : ℤ} {a b : ℝ}
    [DecidablePred fun lam : Nat.Partition n.toNat ↦
      a ≤ (dysonRank lam : ℝ) ∧ (dysonRank lam : ℝ) ≤ b]
    (hn : 1 ≤ n) (ha : (n : ℝ) / 2 - 2 ≤ a) (hab : a ≤ b) :
    (((partSet n).filter fun lam ↦
        a ≤ (dysonRank lam : ℝ) ∧ (dysonRank lam : ℝ) ≤ b).card : ℤ) =
      (partCount (n - ⌈a⌉ - 1) : ℤ) - (partCount (n - ⌊b⌋ - 2) : ℤ) := by
  rw [← rankIntervalCount_eq_card_filter]
  exact rankIntervalCount_eq_sub_partCount hn ha hab

/-- For $n \le 0$ and $0 \le a \le b$, the Section 4 interval identity still holds because both
sides vanish. -/
theorem rankIntervalCount_of_nonpos_of_nonneg {n : ℤ} {a b : ℝ} (hn : n ≤ 0) (ha : 0 ≤ a)
    (hab : a ≤ b) :
    (rankIntervalCount n a b : ℤ) =
      (partCount (n - ⌈a⌉ - 1) : ℤ) - (partCount (n - ⌊b⌋ - 2) : ℤ) := by
  have hceil : 0 ≤ ⌈a⌉ := Int.ceil_nonneg ha
  have hfl : 0 ≤ ⌊b⌋ := Int.floor_nonneg.mpr (ha.trans hab)
  rw [rankIntervalCount_of_nonpos hn, partCount_of_neg (by omega), partCount_of_neg (by omega)]
  norm_num

/-- Sharpness of $1 \le n$ in `rankIntervalCount_eq_sub_partCount`: at $n = 0, a = -2, b = -1$,
$b \ge a \ge n / 2 - 2$ holds, the interval rank count is $0$, and the difference
$p(0 - \lceil -2 \rceil - 1) - p(0 - \lfloor -1 \rfloor - 2)$ equals $1$. -/
theorem rankIntervalCount_zero_counterexample :
    ((0 : ℝ) / 2 - 2 ≤ (-2 : ℝ) ∧ (-2 : ℝ) ≤ (-1 : ℝ)) ∧
      (rankIntervalCount 0 (-2) (-1) : ℤ) = 0 ∧
      (partCount (0 - ⌈(-2 : ℝ)⌉ - 1) : ℤ) - (partCount (0 - ⌊(-1 : ℝ)⌋ - 2) : ℤ) = 1 := by
  have hceil : ⌈(-2 : ℝ)⌉ = (-2 : ℤ) := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Int.ceil_intCast]
  have hfl : ⌊(-1 : ℝ)⌋ = (-1 : ℤ) := by
    rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Int.floor_intCast]
  refine ⟨by constructor <;> norm_num, by simp, ?_⟩
  rw [hceil, hfl]
  norm_num [partCount_one]

/-! ### Exact count of partitions with rank at least `n / 2` -/

private lemma int_ediv_two_eq_floor_real (n : ℤ) : n / 2 = ⌊(n : ℝ) / 2⌋ := by
  symm
  rw [Int.floor_eq_iff]
  have hmod_nonneg : (0 : ℤ) ≤ n % 2 := Int.emod_nonneg n (by norm_num)
  have hmod_lt : n % 2 < 2 := Int.emod_lt_of_pos n (by norm_num)
  have hdiv : 2 * (n / 2) + n % 2 = n := Int.mul_ediv_add_emod n 2
  have h1 : (2 * (n / 2) : ℤ) ≤ n := by omega
  have h2 : n < (2 * (n / 2) + 2 : ℤ) := by omega
  have h1r : (2 * ((n / 2 : ℤ) : ℝ)) ≤ (n : ℝ) := by exact_mod_cast h1
  have h2r : (n : ℝ) < 2 * ((n / 2 : ℤ) : ℝ) + 2 := by exact_mod_cast h2
  constructor <;> linarith

private lemma int_ediv_two_eq_floor_rat (n : ℤ) : n / 2 = ⌊(n : ℚ) / 2⌋ := by
  symm
  rw [Int.floor_eq_iff]
  have hmod_nonneg : (0 : ℤ) ≤ n % 2 := Int.emod_nonneg n (by norm_num)
  have hmod_lt : n % 2 < 2 := Int.emod_lt_of_pos n (by norm_num)
  have hdiv : 2 * (n / 2) + n % 2 = n := Int.mul_ediv_add_emod n 2
  have h1 : (2 * (n / 2) : ℤ) ≤ n := by omega
  have h2 : n < (2 * (n / 2) + 2 : ℤ) := by omega
  have h1q : (2 * ((n / 2 : ℤ) : ℚ)) ≤ (n : ℚ) := by exact_mod_cast h1
  have h2q : (n : ℚ) < 2 * ((n / 2 : ℤ) : ℚ) + 2 := by exact_mod_cast h2
  constructor <;> linarith

private lemma sub_ceil_half_eq_ediv_two (n : ℤ) : n - ⌈(n : ℝ) / 2⌉ = n / 2 := by
  rw [int_ediv_two_eq_floor_real]
  symm
  rw [Int.floor_eq_iff]
  have hle : (n : ℝ) / 2 ≤ (⌈(n : ℝ) / 2⌉ : ℝ) := Int.le_ceil _
  have hlt : (⌈(n : ℝ) / 2⌉ : ℝ) < (n : ℝ) / 2 + 1 := Int.ceil_lt_add_one _
  push_cast
  constructor <;> linarith

/-- Exact Section 1 formula for the number of partitions with rank at least $n / 2$:
for all $n \in \mathbb{Z}$,
$$\#\{\lambda \in P(n) : \mathrm{rk}(\lambda) \ge n / 2\} = p(\lfloor n / 2 \rfloor - 1).$$ -/
theorem largePosRankCount_eq_partCount (n : ℤ) :
    largePosRankCount n = partCount (n / 2 - 1) := by
  by_cases hn : n ≤ 0
  · have hdiv : n / 2 ≤ 0 := by omega
    rw [largePosRankCount_of_nonpos hn, partCount_of_neg (by omega)]
  · have hn1 : 1 ≤ n := by omega
    have hn_pos : 1 ≤ n.toNat := by omega
    have hn_cast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    have hid : largePosRankCount n = rankIntervalCount n ((n : ℝ) / 2) (n : ℝ) := by
      rw [largePosRankCount_def, rankIntervalCount_def]
      congr 1
      ext lam
      simp only [Finset.mem_filter, mem_partSet]
      constructor
      · rintro ⟨hmem, hrk⟩
        refine ⟨hmem, Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
        · exact (half_le_intCast_iff n (dysonRank lam)).mpr hrk
        · have hb := (dysonRank_bounds hn_pos lam).2
          rw [hn_cast] at hb
          have hb' : (dysonRank lam : ℝ) ≤ (n : ℝ) :=
            by exact_mod_cast (by omega : dysonRank lam ≤ n)
          exact hb'
      · rintro ⟨hmem, hceil, _⟩
        exact ⟨hmem, (half_le_intCast_iff n (dysonRank lam)).mp (Int.ceil_le.mp hceil)⟩
    have hn_real : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 0 ≤ n)
    have hsec4 := rankIntervalCount_eq_sub_partCount (n := n) (a := (n : ℝ) / 2) (b := (n : ℝ))
      hn1 (by linarith) (by linarith)
    have hfl : ⌊(n : ℝ)⌋ = n := Int.floor_intCast n
    have hneg2 : partCount (-2) = 0 := partCount_of_neg (by norm_num)
    rw [hfl, show n - n - 2 = (-2 : ℤ) by ring, hneg2, sub_ceil_half_eq_ediv_two] at hsec4
    omega

/-- Real-floor formulation of `largePosRankCount_eq_partCount`. -/
theorem largePosRankCount_eq_partCount_floor_real (n : ℤ) :
    largePosRankCount n = partCount (⌊(n : ℝ) / 2⌋ - 1) := by
  rw [← int_ediv_two_eq_floor_real]
  exact largePosRankCount_eq_partCount n

/-- Rational-floor formulation of `largePosRankCount_eq_partCount`. -/
theorem largePosRankCount_eq_partCount_floor_rat (n : ℤ) :
    largePosRankCount n = partCount (⌊(n : ℚ) / 2⌋ - 1) := by
  rw [← int_ediv_two_eq_floor_rat]
  exact largePosRankCount_eq_partCount n

/-- Concrete benchmark value from Section 1: exactly $490$ partitions of $40$ have Dyson rank at
least $20$. -/
theorem largePosRankCount_40 : largePosRankCount 40 = 490 := by
  rw [largePosRankCount_eq_partCount 40]
  norm_num [partCount_nineteen]

/-! ### Hardy–Ramanujan asymptotic ratio for large ranks -/

private lemma nat_half_sub_one_bounds {n : ℕ} (hn : 4 ≤ n) :
    1 ≤ n / 2 - 1 ∧ n - 3 ≤ 2 * (n / 2 - 1) ∧ 2 * (n / 2 - 1) ≤ n := by
  omega

private lemma tendsto_half_sub_one_atTop :
    Tendsto (fun n : ℕ ↦ n / 2 - 1) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨2 * (b + 1), fun n hn ↦ ?_⟩
  omega

private lemma tendsto_nat_div_two_mul_half_sub_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * ((n / 2 - 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
  have h_inv : Tendsto (fun n : ℕ ↦ (3 : ℝ) / (2 * ((n / 2 - 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ 2 * ((n / 2 - 1 : ℕ) : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        (tendsto_natCast_atTop_atTop.comp tendsto_half_sub_one_atTop)
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := (3 : ℝ))).mul (tendsto_inv_atTop_zero.comp hden)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have h3 := (Metric.tendsto_nhds.mp h_inv) ε hε
  filter_upwards [h3, eventually_ge_atTop 4] with n hn3 hn4
  obtain ⟨hm1, hlo, hhi⟩ := nat_half_sub_one_bounds hn4
  have hm_pos : (0 : ℝ) < 2 * ((n / 2 - 1 : ℕ) : ℝ) :=
    by exact_mod_cast (by omega : 0 < 2 * (n / 2 - 1))
  have hle : (2 * ((n / 2 - 1 : ℕ) : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hhi
  have hsub : (n : ℝ) - 2 * ((n / 2 - 1 : ℕ) : ℝ) ≤ 3 := by
    have : (n : ℝ) ≤ 2 * ((n / 2 - 1 : ℕ) : ℝ) + 3 :=
      by exact_mod_cast (by omega : n ≤ 2 * (n / 2 - 1) + 3)
    linarith
  have hge1 : 1 ≤ (n : ℝ) / (2 * ((n / 2 - 1 : ℕ) : ℝ)) := (one_le_div hm_pos).mpr hle
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  have hdiff_eq : (n : ℝ) / (2 * ((n / 2 - 1 : ℕ) : ℝ)) - 1 =
      ((n : ℝ) - 2 * ((n / 2 - 1 : ℕ) : ℝ)) / (2 * ((n / 2 - 1 : ℕ) : ℝ)) := by
    field_simp [hm_pos.ne']
  have hdiff : (n : ℝ) / (2 * ((n / 2 - 1 : ℕ) : ℝ)) - 1 ≤
      3 / (2 * ((n / 2 - 1 : ℕ) : ℝ)) := by
    rw [hdiff_eq]
    exact div_le_div_of_nonneg_right hsub hm_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn3
  linarith

private lemma tendsto_sqrt_half_sub_one_sub_sqrt_third :
    Tendsto (fun n : ℕ ↦
      Real.sqrt (2 * ((n / 2 - 1 : ℕ) : ℝ) / 3) - Real.sqrt ((n : ℝ) / 3)) atTop (𝓝 0) := by
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / 3)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 3))
  have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt ((n : ℝ) / 3))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_atTop
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hinv_ev := (Metric.tendsto_nhds.mp hinv) ε hε
  filter_upwards [hinv_ev, eventually_ge_atTop 4] with n hn_inv hn4
  obtain ⟨hm1, hlo, hhi⟩ := nat_half_sub_one_bounds hn4
  set a : ℝ := Real.sqrt (2 * ((n / 2 - 1 : ℕ) : ℝ) / 3)
  set b : ℝ := Real.sqrt ((n : ℝ) / 3)
  have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hab_pos : 0 < a + b := by linarith
  have hsq : a ^ 2 - b ^ 2 = (2 * ((n / 2 - 1 : ℕ) : ℝ) - (n : ℝ)) / 3 := by
    dsimp [a, b]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have hprod : a - b = (a ^ 2 - b ^ 2) / (a + b) := by
    field_simp [hab_pos.ne']
    ring
  have hnum : |2 * ((n / 2 - 1 : ℕ) : ℝ) - (n : ℝ)| ≤ 3 := by
    have h1 : (n : ℝ) ≤ 2 * ((n / 2 - 1 : ℕ) : ℝ) + 3 :=
      by exact_mod_cast (by omega : n ≤ 2 * (n / 2 - 1) + 3)
    have h2 : 2 * ((n / 2 - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhi
    rw [abs_le]
    constructor <;> linarith
  rw [Real.dist_eq, sub_zero, hprod, hsq, abs_div, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hab_pos]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn_inv
  calc |2 * ((n / 2 - 1 : ℕ) : ℝ) - (n : ℝ)| / 3 / (a + b)
      ≤ 3 / 3 / (a + b) := by gcongr
    _ = (a + b)⁻¹ := by norm_num
    _ ≤ b⁻¹ := inv_anti₀ hb_pos (by linarith)
    _ < ε := hn_inv

/-- Section 1 Hardy–Ramanujan asymptotic ratio for partitions with rank at least $n / 2$:
$$\#\{\lambda \in P(n) : \mathrm{rk}(\lambda) \ge n / 2\} / p(n) \sim
  2 \exp\bigl(\pi (1 - \sqrt{2}) \sqrt{n / 3}\bigr) \qquad (n \to \infty).$$ -/
theorem largePosRankCount_div_partCount_isEquivalent :
    (fun n : ℕ ↦ (largePosRankCount n : ℝ) / (partCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ 2 * Real.exp (Real.pi * (1 - Real.sqrt 2) * Real.sqrt ((n : ℝ) / 3))) := by
  let L : ℕ → ℝ := fun n ↦
    (1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))
  let R : ℕ → ℝ := fun n ↦
    2 * Real.exp (Real.pi * (1 - Real.sqrt 2) * Real.sqrt ((n : ℝ) / 3))
  have hHR : (fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : ℝ)) ~[atTop] L :=
    PaperLib.Nat.Partition.isEquivalent_card_partition_hardyRamanujan
  have hHR_half : (fun n : ℕ ↦ (Fintype.card (Nat.Partition (n / 2 - 1)) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ L (n / 2 - 1)) :=
    hHR.comp_tendsto tendsto_half_sub_one_atTop
  have hdiv_card :
      (fun n : ℕ ↦ (Fintype.card (Nat.Partition (n / 2 - 1)) : ℝ) /
        (Fintype.card (Nat.Partition n) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ L (n / 2 - 1) / L n) :=
    hHR_half.div hHR
  have hev : (fun n : ℕ ↦ (largePosRankCount (n : ℤ) : ℝ) / (partCount (n : ℤ) : ℝ)) =ᶠ[atTop]
      (fun n : ℕ ↦ (Fintype.card (Nat.Partition (n / 2 - 1)) : ℝ) /
        (Fintype.card (Nat.Partition n) : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hdiv_eq : (n : ℤ) / 2 - 1 = ((n / 2 - 1 : ℕ) : ℤ) := by omega
    rw [largePosRankCount_eq_partCount, hdiv_eq, partCount_ofNat, partCount_ofNat]
  have hL_ratio : (fun n : ℕ ↦ L (n / 2 - 1) / L n) ~[atTop] R := by
    refine isEquivalent_of_tendsto_one ?_
    have hexp_lim : Tendsto (fun n : ℕ ↦
        Real.exp (Real.pi * (Real.sqrt (2 * ((n / 2 - 1 : ℕ) : ℝ) / 3) -
          Real.sqrt ((n : ℝ) / 3)))) atTop (𝓝 1) := by
      rw [← Real.exp_zero]
      refine Real.continuous_exp.continuousAt.tendsto.comp ?_
      simpa using (tendsto_const_nhds (x := Real.pi)).mul
        tendsto_sqrt_half_sub_one_sub_sqrt_third
    have hprod_lim : Tendsto (fun n : ℕ ↦
        ((n : ℝ) / (2 * ((n / 2 - 1 : ℕ) : ℝ))) *
          Real.exp (Real.pi * (Real.sqrt (2 * ((n / 2 - 1 : ℕ) : ℝ) / 3) -
            Real.sqrt ((n : ℝ) / 3)))) atTop (𝓝 (1 * 1)) :=
      tendsto_nat_div_two_mul_half_sub_one.mul hexp_lim
    rw [mul_one] at hprod_lim
    refine hprod_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 4] with n hn4
    have hm1 : 1 ≤ n / 2 - 1 := (nat_half_sub_one_bounds hn4).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < ((n / 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
    have hsqrt3 : (Real.sqrt 3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsqrt_eq : Real.sqrt (2 * (n : ℝ) / 3) = Real.sqrt 2 * Real.sqrt ((n : ℝ) / 3) := by
      rw [show 2 * (n : ℝ) / 3 = 2 * ((n : ℝ) / 3) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp [L, R]
    have hpre :
        ((1 / (4 * ((n / 2 - 1 : ℕ) : ℝ) * Real.sqrt 3) *
            Real.exp (Real.pi * Real.sqrt (2 * ((n / 2 - 1 : ℕ) : ℝ) / 3))) /
          (1 / (4 * (n : ℝ) * Real.sqrt 3) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)))) /
          (2 * Real.exp (Real.pi * (1 - Real.sqrt 2) * Real.sqrt ((n : ℝ) / 3))) =
        ((n : ℝ) / (2 * ((n / 2 - 1 : ℕ) : ℝ))) *
          ((Real.exp (Real.pi * Real.sqrt (2 * ((n / 2 - 1 : ℕ) : ℝ) / 3)) /
            Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))) /
            Real.exp (Real.pi * (1 - Real.sqrt 2) * Real.sqrt ((n : ℝ) / 3))) := by
      field_simp [hm_pos.ne', hn_pos.ne', hsqrt3]
    rw [hpre, ← Real.exp_sub, ← Real.exp_sub, hsqrt_eq]
    congr 2
    ring
  exact hev.trans_isEquivalent (hdiv_card.trans hL_ratio)

/-- Floor formulation of the Section 1 Hardy–Ramanujan asymptotic ratio:
$$p(\lfloor n / 2 \rfloor - 1) / p(n) \sim 2 \exp\bigl(\pi (1 - \sqrt{2}) \sqrt{n / 3}\bigr)
  \qquad (n \to \infty).$$ -/
theorem partCount_floor_half_sub_one_div_partCount_isEquivalent :
    (fun n : ℕ ↦ (partCount (⌊(n : ℝ) / 2⌋ - 1) : ℝ) / (partCount n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ 2 * Real.exp (Real.pi * (1 - Real.sqrt 2) * Real.sqrt ((n : ℝ) / 3))) := by
  refine largePosRankCount_div_partCount_isEquivalent.congr_left ?_
  exact Eventually.of_forall fun n ↦ by
    dsimp only
    have h := largePosRankCount_eq_partCount_floor_real (n : ℤ)
    rw [Int.cast_natCast] at h
    rw [h]

end Papers.arxiv_2203_08987
