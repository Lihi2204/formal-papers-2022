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
public import Mathlib.Data.Rat.Floor

/-!
# Large-Rank Residue-Class Identities (Theorem 1 and Worked Examples)

Formalizes the main theorem, its worked examples, and its proof via
the auxiliary sums $S_j^-$ and $S_j^+$ from *Integer
partitions with large Dyson rank* (`arXiv:2203.08987`, Sections 1 and 3):

1. `resMinusSum r a m n` ($S_j^-$) and `resPlusSum r a m n` ($S_j^+$): finite-support sums of
   `partsCardMemCount` ($g$), with truncation-independence lemmas `resMinusSum_eq_sum_Icc` and
   `resPlusSum_eq_sum_Icc`.
2. `largeRankModCount_eq_resMinusSum_add_resPlusSum`: decomposition of $N^+(r, m, 2mn + a)$ into
   $S^-(r, a, m, n) + S^+(r, a, m, n)$ for $m, a > 0$ and $n \ge 0$ via Proposition 1
   (`rankCount_eq_partsCardMemCount`) and conjugate rank symmetry.
3. `resclasses_theorem`: Theorem 1 relating
   $N^+(r_1, m, 2mn + a_1) + N^+(r_2, m, 2mn + a_2)$ and
   $N^+(r_3, m, 2mn + a_3) + N^+(r_4, m, 2mn + a_4)$ under Equations  through
   .
4. `resclasses_example_19`, `resclasses_example_21`, `resclasses_example_23`, and
   `resclasses_example_19_nonempty_witness`: the three worked examples for $m \in \{19, 21, 23\}$
   together with explicit non-vacuity and exact evaluations at $m = 19, n = 0$.
5. Counterexamples and sharp repairs for the two compiled-source discrepancies in Sections 1 and 3.

## Main declarations

- `Papers.arxiv_2203_08987.resMinusSum`, `Papers.arxiv_2203_08987.resPlusSum`
- `Papers.arxiv_2203_08987.resMinusSum_eq_sum_Icc`,
  `Papers.arxiv_2203_08987.resPlusSum_eq_sum_Icc`
- `Papers.arxiv_2203_08987.largeRankModCount_eq_resMinusSum_add_resPlusSum`,
  `Papers.arxiv_2203_08987.largeRankModCount_neg_res`,
  `Papers.arxiv_2203_08987.largeRankModCount_congr`
- `Papers.arxiv_2203_08987.resMinusSum_eq_of_eq`
- `Papers.arxiv_2203_08987.resclasses_theorem`
- `Papers.arxiv_2203_08987.resclasses_example_19`,
  `Papers.arxiv_2203_08987.resclasses_example_21`,
  `Papers.arxiv_2203_08987.resclasses_example_23`,
  `Papers.arxiv_2203_08987.resclasses_example_19_nonempty_witness`
- `Papers.arxiv_2203_08987.erratum_equal_a_congruence_counterexample`,
  `Papers.arxiv_2203_08987.equal_a_congruence_repaired`,
  `Papers.arxiv_2203_08987.equal_a_trivial_identity`
- `Papers.arxiv_2203_08987.erratum_shift_lower_bound_counterexample`,
  `Papers.arxiv_2203_08987.shift_lower_bound_repaired`,
  `Papers.arxiv_2203_08987.shift_lower_bound_repaired_symm`

## Source correspondence

- `main.tex` (Sections 1 and 3):
  -  and : `resMinusSum`, `resPlusSum`,
    `largeRankModCount_eq_resMinusSum_add_resPlusSum`.
  - , –:
    `resclasses_theorem` and the index-shift lemmas `resMinusSum_eq_of_eq`,
    `resMinusSum_eq_resMinusSum_of_cond`, `resPlusSum_eq_resMinusSum_of_cond`,
    `resMinusSum_eq_resPlusSum_of_cond`, `resPlusSum_eq_resPlusSum_of_cond`.
  - Sec. 1 Example ($m = 19, 21, 23$): `resclasses_example_19`, `resclasses_example_21`,
    `resclasses_example_23`.

## Formalization Notes

Two compiled-source discrepancies in `main.tex` (`arXiv:2203.08987`)
are formalized with counterexamples and sharp repairs:

1. `main.tex`, line 121: When $a_1 = a_2 = a_3 = a_4 = a > 0$, the text states that Equations
   – imply
   $r_1 \equiv r_3 \equiv -r_4 \equiv -r_2 \equiv -r_3 \pmod m$. In fact,
   and  yield $-r_4 \equiv r_2 \pmod m$ and $r_2 \equiv r_3 \pmod m$, so the
   implied congruence is $r_1 \equiv r_3 \equiv -r_4 \equiv r_2 \pmod m$ (whereas $-r_4 \equiv -r_2$
   and $r_3 \equiv -r_3$ fail in general, e.g. for $m = 3, a = 1, r = (1, 1, 1, 2)$). Formalized in
   `erratum_equal_a_congruence_counterexample`, `equal_a_congruence_repaired`, and
   `equal_a_trivial_identity`.
2. `main.tex`, line 309: In the index-shift condition matching $S_i^-$ with $S_j^+$, the text writes
   $\lceil (a_i - 2r_i)/(2m) \rceil - s_{ij} = n + \lceil (a_j + 2r_j)/(2m) \rceil$, omitting the
   summand $n +$ on the left-hand side (which fails whenever $n \neq 0$, e.g. for $m = 19, n = 1$
   in the $(a_2, r_2, a_4, r_4) = (22, 5, 29, 7)$ pair of the first example), and applies the
   resulting implication to $S_1^+ = S_4^-$ via  with $(1, 4)$ in reversed
   order. Formalized in `erratum_shift_lower_bound_counterexample`, `shift_lower_bound_repaired`,
   and `shift_lower_bound_repaired_symm`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2203_08987

/-! ### Auxiliary sums $S_j^-$ and $S_j^+$ ( and ) -/

/-- The finite-support sum $S^-(r, a, m, n) = \sum_{k \ge n + \lceil (a - 2r)/(2m) \rceil}
g(a - r + m(2n - k))$, truncated at $2n + |a| + |r| + 1$ beyond which every summand vanishes
when $m > 0$. -/
def resMinusSum (r a m n : ℤ) : ℕ :=
  ∑ k ∈ Finset.Icc (n + ⌈((a : ℚ) - 2 * r) / (2 * m)⌉)
      (2 * n + (a.natAbs : ℤ) + (r.natAbs : ℤ) + 1),
    partsCardMemCount (a - r + m * (2 * n - k))

theorem resMinusSum_def (r a m n : ℤ) :
    resMinusSum r a m n =
      ∑ k ∈ Finset.Icc (n + ⌈((a : ℚ) - 2 * r) / (2 * m)⌉)
          (2 * n + (a.natAbs : ℤ) + (r.natAbs : ℤ) + 1),
        partsCardMemCount (a - r + m * (2 * n - k)) := rfl

/-- The finite-support sum $S^+(r, a, m, n) = \sum_{k \ge n + \lceil (a + 2r)/(2m) \rceil}
g(a + r + m(2n - k))$, truncated at $2n + |a| + |r| + 1$ beyond which every summand vanishes
when $m > 0$. -/
def resPlusSum (r a m n : ℤ) : ℕ :=
  ∑ k ∈ Finset.Icc (n + ⌈((a : ℚ) + 2 * r) / (2 * m)⌉)
      (2 * n + (a.natAbs : ℤ) + (r.natAbs : ℤ) + 1),
    partsCardMemCount (a + r + m * (2 * n - k))

theorem resPlusSum_def (r a m n : ℤ) :
    resPlusSum r a m n =
      ∑ k ∈ Finset.Icc (n + ⌈((a : ℚ) + 2 * r) / (2 * m)⌉)
          (2 * n + (a.natAbs : ℤ) + (r.natAbs : ℤ) + 1),
        partsCardMemCount (a + r + m * (2 * n - k)) := rfl

/-- Symmetry relating $S^+(r, a, m, n)$ and $S^-(-r, a, m, n)$. -/
theorem resPlusSum_eq_resMinusSum_neg (r a m n : ℤ) :
    resPlusSum r a m n = resMinusSum (-r) a m n := by
  rw [resPlusSum_def, resMinusSum_def]
  have hceil : ((a : ℚ) + 2 * (r : ℚ)) / (2 * (m : ℚ)) =
      ((a : ℚ) - 2 * ((-r : ℤ) : ℚ)) / (2 * (m : ℚ)) := by
    push_cast
    ring
  have hnat : (r.natAbs : ℤ) = ((-r).natAbs : ℤ) := by
    rw [Int.natAbs_neg]
  rw [hceil, hnat]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show a + r + m * (2 * n - k) = a - -r + m * (2 * n - k) by ring]

private lemma resMinus_arg_nonpos {r a m n k : ℤ} (hm : 0 < m)
    (hk : 2 * n + (a.natAbs : ℤ) + (r.natAbs : ℤ) ≤ k) :
    a - r + m * (2 * n - k) ≤ 0 := by
  have ha : a ≤ (a.natAbs : ℤ) := Int.le_natAbs
  have hr : -r ≤ (r.natAbs : ℤ) := by
    simpa [Int.natAbs_neg] using (Int.le_natAbs : -r ≤ ((-r).natAbs : ℤ))
  have hle : 2 * n - k ≤ 0 := by omega
  have hm1 : 1 ≤ m := by omega
  have hmul : m * (2 * n - k) ≤ 1 * (2 * n - k) := Int.mul_le_mul_of_nonpos_right hm1 hle
  omega

private lemma sum_Icc_eq_of_zero_above_le {lb u₁ u₂ : ℤ} {f : ℤ → ℕ}
    (hle : u₁ ≤ u₂) (hu₁ : ∀ k, lb ≤ k → u₁ < k → f k = 0) :
    ∑ k ∈ Finset.Icc lb u₁, f k = ∑ k ∈ Finset.Icc lb u₂, f k := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hle) fun k hk hnot ↦ ?_
  rw [Finset.mem_Icc] at hk hnot
  exact hu₁ k hk.1 (by omega)

private lemma sum_Icc_eq_of_zero_above {lb u₁ u₂ : ℤ} {f : ℤ → ℕ}
    (hu₁ : ∀ k, lb ≤ k → u₁ < k → f k = 0)
    (hu₂ : ∀ k, lb ≤ k → u₂ < k → f k = 0) :
    ∑ k ∈ Finset.Icc lb u₁, f k = ∑ k ∈ Finset.Icc lb u₂, f k := by
  rcases le_total u₁ u₂ with h | h
  · exact sum_Icc_eq_of_zero_above_le h hu₁
  · exact (sum_Icc_eq_of_zero_above_le h hu₂).symm

/-- Truncation invariance of $S^-(r, a, m, n)$: for any upper bound $u \ge 2n + |a| + |r|$ and
$m > 0$, summing over $[n + \lceil (a - 2r)/(2m) \rceil, u]$ yields `resMinusSum r a m n`. -/
theorem resMinusSum_eq_sum_Icc {r a m n ub : ℤ} (hm : 0 < m)
    (hub : 2 * n + (a.natAbs : ℤ) + (r.natAbs : ℤ) ≤ ub) :
    resMinusSum r a m n =
      ∑ k ∈ Finset.Icc (n + ⌈((a : ℚ) - 2 * r) / (2 * m)⌉) ub,
        partsCardMemCount (a - r + m * (2 * n - k)) := by
  rw [resMinusSum_def]
  exact sum_Icc_eq_of_zero_above
    (fun k _ hk ↦ partsCardMemCount_of_nonpos (resMinus_arg_nonpos hm (by omega)))
    (fun k _ hk ↦ partsCardMemCount_of_nonpos (resMinus_arg_nonpos hm (by omega)))

/-- Truncation invariance of $S^+(r, a, m, n)$: for any upper bound $u \ge 2n + |a| + |r|$ and
$m > 0$, summing over $[n + \lceil (a + 2r)/(2m) \rceil, u]$ yields `resPlusSum r a m n`. -/
theorem resPlusSum_eq_sum_Icc {r a m n ub : ℤ} (hm : 0 < m)
    (hub : 2 * n + (a.natAbs : ℤ) + (r.natAbs : ℤ) ≤ ub) :
    resPlusSum r a m n =
      ∑ k ∈ Finset.Icc (n + ⌈((a : ℚ) + 2 * r) / (2 * m)⌉) ub,
        partsCardMemCount (a + r + m * (2 * n - k)) := by
  rw [resPlusSum_eq_resMinusSum_neg]
  have hub' : 2 * n + (a.natAbs : ℤ) + ((-r).natAbs : ℤ) ≤ ub := by
    simpa [Int.natAbs_neg] using hub
  rw [resMinusSum_eq_sum_Icc hm hub']
  have hceil : ((a : ℚ) - 2 * ((-r : ℤ) : ℚ)) / (2 * (m : ℚ)) =
      ((a : ℚ) + 2 * (r : ℚ)) / (2 * (m : ℚ)) := by
    push_cast
    ring
  rw [hceil]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show a - -r + m * (2 * n - k) = a + r + m * (2 * n - k) by ring]

/-! ### Decomposition of $N^+(r, m, 2mn + a)$ into $S^- + S^+$ -/

private lemma le_two_mul_add_mul_iff_ceil {r a m n k : ℤ} (hm : 0 < m) :
    2 * m * n + a ≤ 2 * (r + m * k) ↔
      n + ⌈((a : ℚ) - 2 * r) / (2 * m)⌉ ≤ k := by
  have hm_q : (0 : ℚ) < 2 * (m : ℚ) := by
    exact_mod_cast (by omega : (0 : ℤ) < 2 * m)
  have hsub : n + ⌈((a : ℚ) - 2 * r) / (2 * m)⌉ ≤ k ↔
      ⌈((a : ℚ) - 2 * r) / (2 * m)⌉ ≤ k - n := by
    omega
  rw [hsub, Int.ceil_le, div_le_iff₀ hm_q]
  have h1 : (a : ℚ) - 2 * (r : ℚ) = ((a - 2 * r : ℤ) : ℚ) := by
    push_cast
    ring
  have h2 : ((k - n : ℤ) : ℚ) * (2 * (m : ℚ)) = (((k - n) * (2 * m) : ℤ) : ℚ) := by
    push_cast
    ring
  rw [h1, h2, Int.cast_le]
  have hlin : (k - n) * (2 * m) = 2 * (m * k) - 2 * m * n := by ring
  rw [hlin]
  omega

private lemma pos_two_mul_add {a m n : ℤ} (hm : 0 < m) (ha : 0 < a) (hn : 0 ≤ n) :
    0 < 2 * m * n + a := by
  have h2mn : 0 ≤ 2 * m * n := by
    rw [mul_assoc]
    exact Int.mul_nonneg (by omega) (Int.mul_nonneg hm.le hn)
  omega

private lemma largeRankModCount_pos_part {r a m n : ℤ} (hm : 0 < m) (ha : 0 < a) (hn : 0 ≤ n) :
    ((partSet (2 * m * n + a)).filter fun lam ↦
        dysonRank lam ≡ r [ZMOD m] ∧ 2 * m * n + a ≤ 2 * dysonRank lam).card =
      resMinusSum r a m n := by
  let N : ℤ := 2 * m * n + a
  have hN : 0 < N := pos_two_mul_add hm ha hn
  let S : Finset (Nat.Partition N.toNat) :=
    (partSet N).filter fun lam ↦ dysonRank lam ≡ r [ZMOD m] ∧ N ≤ 2 * dysonRank lam
  let lb : ℤ := n + ⌈((a : ℚ) - 2 * r) / (2 * m)⌉
  let ub : ℤ := 2 * n + (a.natAbs : ℤ) + (r.natAbs : ℤ) + 1
  have hbij : S.card = ∑ k ∈ Finset.Icc lb ub,
      (S.filter fun lam ↦ (dysonRank lam - r) / m = k).card := by
    refine Finset.card_eq_sum_card_fiberwise fun lam hlam ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_filter, mem_partSet, S] at hlam
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have hdvd : m ∣ dysonRank lam - r := Int.modEq_iff_dvd.mp hlam.2.1.symm
    let k : ℤ := (dysonRank lam - r) / m
    have hmul : m * k = dysonRank lam - r := Int.mul_ediv_cancel' hdvd
    have hrk : dysonRank lam = r + m * k := by omega
    have hlo : lb ≤ k := by
      apply (le_two_mul_add_mul_iff_ceil hm).mp
      simpa [N, hrk] using hlam.2.2
    have hhi : k ≤ ub := by
      have hN1 : 1 ≤ N.toNat := by omega
      have hbd := (dysonRank_bounds hN1 lam).2
      have hcast : (N.toNat : ℤ) = N := Int.toNat_of_nonneg (by omega)
      rw [hcast] at hbd
      have hlt : m * (k - 2 * n) < a - r := by
        have hlin : m * (k - 2 * n) = (r + m * k) - (2 * m * n + r) := by ring
        have hlt1 : r + m * k ≤ N - 1 := by omega
        dsimp [N] at hlt1
        omega
      have ha_abs : a ≤ (a.natAbs : ℤ) := Int.le_natAbs
      have hr_abs : -r ≤ (r.natAbs : ℤ) := by
        simpa [Int.natAbs_neg] using (Int.le_natAbs : -r ≤ ((-r).natAbs : ℤ))
      rcases le_or_gt (k - 2 * n) 0 with hkn | hkn
      · dsimp [ub]; omega
      · have hm1 : 1 ≤ m := by omega
        have hmul1 : k - 2 * n ≤ m * (k - 2 * n) := by
          simpa using Int.mul_le_mul_of_nonneg_right hm1 (by omega : 0 ≤ k - 2 * n)
        dsimp [ub]
        omega
    exact ⟨hlo, hhi⟩
  rw [hbij, resMinusSum_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hflt : (S.filter fun lam ↦ (dysonRank lam - r) / m = k) =
      (partSet N).filter fun lam ↦ dysonRank lam = r + m * k := by
    ext lam
    simp only [Finset.mem_filter, mem_partSet, S]
    constructor
    · rintro ⟨⟨hmem, hmod, _⟩, hdiv⟩
      have hdvd : m ∣ dysonRank lam - r := Int.modEq_iff_dvd.mp hmod.symm
      have hmul : m * ((dysonRank lam - r) / m) = dysonRank lam - r :=
        Int.mul_ediv_cancel' hdvd
      rw [hdiv] at hmul
      exact ⟨hmem, by omega⟩
    · rintro ⟨hmem, heq⟩
      have hmod : dysonRank lam ≡ r [ZMOD m] := by
        rw [heq, Int.modEq_iff_dvd]
        exact ⟨-k, by ring⟩
      have hle : N ≤ 2 * dysonRank lam := by
        rw [heq]
        exact (le_two_mul_add_mul_iff_ceil hm).mpr hk.1
      have hdiv : (dysonRank lam - r) / m = k := by
        rw [heq, show r + m * k - r = m * k by ring, Int.mul_ediv_cancel_left k hm.ne']
      exact ⟨⟨hmem, hmod, hle⟩, hdiv⟩
  rw [hflt, ← rankCount_def]
  have hN_le : N ≤ 2 * (r + m * k) := (le_two_mul_add_mul_iff_ceil hm).mpr hk.1
  have hrk_pos : 0 < r + m * k := by omega
  have hge : N - 4 ≤ 2 * |r + m * k| := by
    rw [abs_of_pos hrk_pos]
    omega
  rw [rankCount_eq_partsCardMemCount hge, abs_of_pos hrk_pos]
  congr 1
  dsimp [N]
  ring

private lemma largeRankModCount_neg_part {r a m n : ℤ} (hm : 0 < m) (ha : 0 < a) (hn : 0 ≤ n) :
    ((partSet (2 * m * n + a)).filter fun lam ↦
        dysonRank lam ≡ r [ZMOD m] ∧ 2 * dysonRank lam ≤ -(2 * m * n + a)).card =
      resPlusSum r a m n := by
  let N : ℤ := 2 * m * n + a
  have hN : 0 < N := pos_two_mul_add hm ha hn
  have hconj : ((partSet N).filter fun lam ↦
        dysonRank lam ≡ r [ZMOD m] ∧ 2 * dysonRank lam ≤ -N).card =
      ((partSet N).filter fun lam ↦
        dysonRank lam ≡ -r [ZMOD m] ∧ N ≤ 2 * dysonRank lam).card := by
    refine Finset.card_bij (fun lam _ ↦ lam.conjugate) ?_ ?_ ?_
    · intro lam hlam
      simp only [Finset.mem_filter, mem_partSet] at hlam ⊢
      refine ⟨hlam.1, ?_, ?_⟩
      · rw [dysonRank_conjugate]
        exact hlam.2.1.neg
      · rw [dysonRank_conjugate]
        omega
    · intro lam₁ _ lam₂ _ heq
      have h := congrArg Nat.Partition.conjugate heq
      simpa using h
    · intro mu hmu
      simp only [Finset.mem_filter, mem_partSet] at hmu
      refine ⟨mu.conjugate, ?_, Nat.Partition.conjugate_conjugate mu⟩
      simp only [Finset.mem_filter, mem_partSet, dysonRank_conjugate]
      refine ⟨hmu.1, ?_, by omega⟩
      simpa using hmu.2.1.neg
  rw [hconj, largeRankModCount_pos_part hm ha hn, resPlusSum_eq_resMinusSum_neg]

/-- Decomposition of $N^+(r, m, 2mn + a)$ into $S^-(r, a, m, n) + S^+(r, a, m, n)$ for positive
$m, a$ and $n \ge 0$. -/
theorem largeRankModCount_eq_resMinusSum_add_resPlusSum
    {r a m n : ℤ} (hm : 0 < m) (ha : 0 < a) (hn : 0 ≤ n) :
    largeRankModCount r m (2 * m * n + a) = resMinusSum r a m n + resPlusSum r a m n := by
  let N : ℤ := 2 * m * n + a
  have hN : 0 < N := pos_two_mul_add hm ha hn
  rw [largeRankModCount_def]
  let Spos := (partSet N).filter fun lam ↦
    dysonRank lam ≡ r [ZMOD m] ∧ N ≤ 2 * dysonRank lam
  let Sneg := (partSet N).filter fun lam ↦
    dysonRank lam ≡ r [ZMOD m] ∧ 2 * dysonRank lam ≤ -N
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_filter]
    intro lam _ h1 h2
    omega
  have hunion : ((partSet N).filter fun lam ↦
      dysonRank lam ≡ r [ZMOD m] ∧ N ≤ 2 * |dysonRank lam|) = Spos ∪ Sneg := by
    ext lam
    simp only [Finset.mem_filter, Finset.mem_union, mem_partSet, Spos, Sneg]
    rcases le_or_gt 0 (dysonRank lam) with hrk | hrk
    · rw [abs_of_nonneg hrk]
      have : ¬(2 * dysonRank lam ≤ -N) := by omega
      tauto
    · rw [abs_of_neg hrk]
      have : ¬(N ≤ 2 * dysonRank lam) := by omega
      have heqv : N ≤ 2 * -dysonRank lam ↔ 2 * dysonRank lam ≤ -N := by omega
      tauto
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  exact congrArg₂ (· + ·) (largeRankModCount_pos_part hm ha hn)
    (largeRankModCount_neg_part hm ha hn)

/-- Residue-sign invariance of $N^+$: $N^+(-r, m, n) = N^+(r, m, n)$, proved by partition
conjugation. -/
theorem largeRankModCount_neg_res (r m n : ℤ) :
    largeRankModCount (-r) m n = largeRankModCount r m n := by
  by_cases hn : n ≤ 0
  · simp [hn]
  · rw [largeRankModCount_def, largeRankModCount_def]
    refine Finset.card_bij (fun lam _ ↦ lam.conjugate) ?_ ?_ ?_
    · intro lam hlam
      simp only [Finset.mem_filter, mem_partSet, dysonRank_conjugate, abs_neg] at hlam ⊢
      exact ⟨hlam.1, by simpa using hlam.2.1.neg, hlam.2.2⟩
    · intro lam₁ _ lam₂ _ heq
      have h := congrArg Nat.Partition.conjugate heq
      simpa using h
    · intro mu hmu
      simp only [Finset.mem_filter, mem_partSet] at hmu
      refine ⟨mu.conjugate, ?_, Nat.Partition.conjugate_conjugate mu⟩
      simp only [Finset.mem_filter, mem_partSet, dysonRank_conjugate, abs_neg]
      exact ⟨hmu.1, hmu.2.1.neg, hmu.2.2⟩

/-- Residue-class congruence invariance of $N^+$: if $r_1 \equiv r_2 \pmod m$, then
$N^+(r_1, m, n) = N^+(r_2, m, n)$. -/
theorem largeRankModCount_congr {r₁ r₂ m n : ℤ} (h : r₁ ≡ r₂ [ZMOD m]) :
    largeRankModCount r₁ m n = largeRankModCount r₂ m n := by
  rw [largeRankModCount_def, largeRankModCount_def]
  congr 1
  ext lam
  simp only [Finset.mem_filter, mem_partSet]
  exact ⟨fun hlam ↦ ⟨hlam.1, hlam.2.1.trans h, hlam.2.2⟩,
    fun hlam ↦ ⟨hlam.1, hlam.2.1.trans h.symm, hlam.2.2⟩⟩

/-! ### Index-shift lemmas and Main Theorem -/

/-- General index-shift equality for $S^-$: if $m > 0$ and
$a_1 - r_1 - m \lceil (a_1 - 2r_1)/(2m) \rceil = a_2 - r_2 - m \lceil (a_2 - 2r_2)/(2m) \rceil$,
then $S^-(r_1, a_1, m, n) = S^-(r_2, a_2, m, n)$ for every $n \in \mathbb{Z}$. -/
theorem resMinusSum_eq_of_eq {r₁ a₁ r₂ a₂ m n : ℤ} (hm : 0 < m)
    (h : a₁ - r₁ - m * ⌈((a₁ : ℚ) - 2 * r₁) / (2 * m)⌉ =
      a₂ - r₂ - m * ⌈((a₂ : ℚ) - 2 * r₂) / (2 * m)⌉) :
    resMinusSum r₁ a₁ m n = resMinusSum r₂ a₂ m n := by
  let c₁ : ℤ := ⌈((a₁ : ℚ) - 2 * r₁) / (2 * m)⌉
  let c₂ : ℤ := ⌈((a₂ : ℚ) - 2 * r₂) / (2 * m)⌉
  let t : ℤ := c₁ - c₂
  have hshift : a₁ - r₁ - (a₂ - r₂) = m * t := by
    have hc : a₁ - r₁ - m * c₁ = a₂ - r₂ - m * c₂ := h
    dsimp [t]
    ring_nf at hc ⊢
    linarith
  let U : ℤ := max (2 * n + (a₁.natAbs : ℤ) + (r₁.natAbs : ℤ) + 1)
    (2 * n + (a₂.natAbs : ℤ) + (r₂.natAbs : ℤ) + 1 + t)
  have hU₁ : 2 * n + (a₁.natAbs : ℤ) + (r₁.natAbs : ℤ) ≤ U := by
    have h1 := le_max_left (2 * n + (a₁.natAbs : ℤ) + (r₁.natAbs : ℤ) + 1)
      (2 * n + (a₂.natAbs : ℤ) + (r₂.natAbs : ℤ) + 1 + t)
    dsimp [U]
    omega
  have hU₂ : 2 * n + (a₂.natAbs : ℤ) + (r₂.natAbs : ℤ) ≤ U - t := by
    have h2 := le_max_right (2 * n + (a₁.natAbs : ℤ) + (r₁.natAbs : ℤ) + 1)
      (2 * n + (a₂.natAbs : ℤ) + (r₂.natAbs : ℤ) + 1 + t)
    dsimp [U]
    omega
  rw [resMinusSum_eq_sum_Icc hm hU₁, resMinusSum_eq_sum_Icc hm hU₂]
  refine Finset.sum_bij (fun k _ ↦ k - t) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    change n + c₁ ≤ k ∧ k ≤ U at hk
    change n + c₂ ≤ k - t ∧ k - t ≤ U - t
    dsimp [t] at hk ⊢
    omega
  · intro k₁ _ k₂ _ heq
    omega
  · intro v hv
    rw [Finset.mem_Icc] at hv
    change n + c₂ ≤ v ∧ v ≤ U - t at hv
    refine ⟨v + t, Finset.mem_Icc.mpr ?_, by omega⟩
    change n + c₁ ≤ v + t ∧ v + t ≤ U
    dsimp [t] at hv ⊢
    omega
  · intro k _
    congr 1
    have heq : a₁ - r₁ + m * (2 * n - k) - (a₂ - r₂ + m * (2 * n - (k - t))) =
        (a₁ - r₁ - (a₂ - r₂)) - m * t := by ring
    rw [hshift, sub_self] at heq
    omega

/-- Equality $S^-(r_1, a_1, m, n) = S^-(r_3, a_3, m, n)$ under the first ceiling-shifted
condition. -/
theorem resMinusSum_eq_resMinusSum_of_cond {r₁ a₁ r₃ a₃ m n : ℤ} (hm : 0 < m)
    (hc : a₁ - r₁ - m * ⌈((a₁ : ℚ) - 2 * r₁) / (2 * m)⌉ =
      a₃ - r₃ - m * ⌈((a₃ : ℚ) - 2 * r₃) / (2 * m)⌉) :
    resMinusSum r₁ a₁ m n = resMinusSum r₃ a₃ m n :=
  resMinusSum_eq_of_eq hm hc

/-- Equality $S^+(r_1, a_1, m, n) = S^-(r_4, a_4, m, n)$ under the second ceiling-shifted
condition. -/
theorem resPlusSum_eq_resMinusSum_of_cond {r₁ a₁ r₄ a₄ m n : ℤ} (hm : 0 < m)
    (hc : a₁ + r₁ - m * ⌈((a₁ : ℚ) + 2 * r₁) / (2 * m)⌉ =
      a₄ - r₄ - m * ⌈((a₄ : ℚ) - 2 * r₄) / (2 * m)⌉) :
    resPlusSum r₁ a₁ m n = resMinusSum r₄ a₄ m n := by
  rw [resPlusSum_eq_resMinusSum_neg]
  refine resMinusSum_eq_of_eq hm ?_
  have hcast : ((a₁ : ℚ) - 2 * ((-r₁ : ℤ) : ℚ)) / (2 * (m : ℚ)) =
      ((a₁ : ℚ) + 2 * (r₁ : ℚ)) / (2 * (m : ℚ)) := by
    push_cast
    ring
  rw [hcast]
  simpa [sub_neg_eq_add] using hc

/-- Equality $S^-(r_2, a_2, m, n) = S^+(r_4, a_4, m, n)$ under the third ceiling-shifted
condition. -/
theorem resMinusSum_eq_resPlusSum_of_cond {r₂ a₂ r₄ a₄ m n : ℤ} (hm : 0 < m)
    (hc : a₂ - r₂ - m * ⌈((a₂ : ℚ) - 2 * r₂) / (2 * m)⌉ =
      a₄ + r₄ - m * ⌈((a₄ : ℚ) + 2 * r₄) / (2 * m)⌉) :
    resMinusSum r₂ a₂ m n = resPlusSum r₄ a₄ m n := by
  rw [resPlusSum_eq_resMinusSum_neg]
  refine resMinusSum_eq_of_eq hm ?_
  have hcast : ((a₄ : ℚ) - 2 * ((-r₄ : ℤ) : ℚ)) / (2 * (m : ℚ)) =
      ((a₄ : ℚ) + 2 * (r₄ : ℚ)) / (2 * (m : ℚ)) := by
    push_cast
    ring
  rw [hcast]
  simpa [sub_neg_eq_add] using hc

/-- Equality $S^+(r_2, a_2, m, n) = S^+(r_3, a_3, m, n)$ under the fourth ceiling-shifted
condition. -/
theorem resPlusSum_eq_resPlusSum_of_cond {r₂ a₂ r₃ a₃ m n : ℤ} (hm : 0 < m)
    (hc : a₂ + r₂ - m * ⌈((a₂ : ℚ) + 2 * r₂) / (2 * m)⌉ =
      a₃ + r₃ - m * ⌈((a₃ : ℚ) + 2 * r₃) / (2 * m)⌉) :
    resPlusSum r₂ a₂ m n = resPlusSum r₃ a₃ m n := by
  rw [resPlusSum_eq_resMinusSum_neg, resPlusSum_eq_resMinusSum_neg]
  refine resMinusSum_eq_of_eq hm ?_
  have hcast₂ : ((a₂ : ℚ) - 2 * ((-r₂ : ℤ) : ℚ)) / (2 * (m : ℚ)) =
      ((a₂ : ℚ) + 2 * (r₂ : ℚ)) / (2 * (m : ℚ)) := by
    push_cast
    ring
  have hcast₃ : ((a₃ : ℚ) - 2 * ((-r₃ : ℤ) : ℚ)) / (2 * (m : ℚ)) =
      ((a₃ : ℚ) + 2 * (r₃ : ℚ)) / (2 * (m : ℚ)) := by
    push_cast
    ring
  rw [hcast₂, hcast₃]
  simpa [sub_neg_eq_add] using hc

/-- Residue-class identity for large Dyson ranks: under positivity of $m, a_1, \dots, a_4$ and
the four ceiling-shifted congruence conditions,
$N^+(r_1, m, 2mn + a_1) + N^+(r_2, m, 2mn + a_2) =
N^+(r_3, m, 2mn + a_3) + N^+(r_4, m, 2mn + a_4)$ for all integers $n \ge 0$. -/
theorem resclasses_theorem {r₁ r₂ r₃ r₄ a₁ a₂ a₃ a₄ m : ℤ}
    (hm : 0 < m) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄)
    (hc₁ : a₁ - r₁ - m * ⌈((a₁ : ℚ) - 2 * r₁) / (2 * m)⌉ =
      a₃ - r₃ - m * ⌈((a₃ : ℚ) - 2 * r₃) / (2 * m)⌉)
    (hc₂ : a₁ + r₁ - m * ⌈((a₁ : ℚ) + 2 * r₁) / (2 * m)⌉ =
      a₄ - r₄ - m * ⌈((a₄ : ℚ) - 2 * r₄) / (2 * m)⌉)
    (hc₃ : a₂ - r₂ - m * ⌈((a₂ : ℚ) - 2 * r₂) / (2 * m)⌉ =
      a₄ + r₄ - m * ⌈((a₄ : ℚ) + 2 * r₄) / (2 * m)⌉)
    (hc₄ : a₂ + r₂ - m * ⌈((a₂ : ℚ) + 2 * r₂) / (2 * m)⌉ =
      a₃ + r₃ - m * ⌈((a₃ : ℚ) + 2 * r₃) / (2 * m)⌉)
    {n : ℤ} (hn : 0 ≤ n) :
    largeRankModCount r₁ m (2 * m * n + a₁) + largeRankModCount r₂ m (2 * m * n + a₂) =
      largeRankModCount r₃ m (2 * m * n + a₃) + largeRankModCount r₄ m (2 * m * n + a₄) := by
  rw [largeRankModCount_eq_resMinusSum_add_resPlusSum hm ha₁ hn,
    largeRankModCount_eq_resMinusSum_add_resPlusSum hm ha₂ hn,
    largeRankModCount_eq_resMinusSum_add_resPlusSum hm ha₃ hn,
    largeRankModCount_eq_resMinusSum_add_resPlusSum hm ha₄ hn]
  have h13 : resMinusSum r₁ a₁ m n = resMinusSum r₃ a₃ m n :=
    resMinusSum_eq_resMinusSum_of_cond hm hc₁
  have h14 : resPlusSum r₁ a₁ m n = resMinusSum r₄ a₄ m n :=
    resPlusSum_eq_resMinusSum_of_cond hm hc₂
  have h24 : resMinusSum r₂ a₂ m n = resPlusSum r₄ a₄ m n :=
    resMinusSum_eq_resPlusSum_of_cond hm hc₃
  have h23 : resPlusSum r₂ a₂ m n = resPlusSum r₃ a₃ m n :=
    resPlusSum_eq_resPlusSum_of_cond hm hc₄
  omega

/-! ### Worked Examples ($m \in \{19, 21, 23\}$) and Concrete Non-Vacuity -/

/-- Worked example for modulus $m = 19$: for all $n \ge 0$,
$N^+(2, 19, 38n + 20) + N^+(5, 19, 38n + 22) = N^+(14, 19, 38n + 32) + N^+(7, 19, 38n + 29)$. -/
theorem resclasses_example_19 {n : ℤ} (hn : 0 ≤ n) :
    largeRankModCount 2 19 (38 * n + 20) + largeRankModCount 5 19 (38 * n + 22) =
      largeRankModCount 14 19 (38 * n + 32) + largeRankModCount 7 19 (38 * n + 29) := by
  have h := resclasses_theorem (r₁ := 2) (r₂ := 5) (r₃ := 14) (r₄ := 7)
    (a₁ := 20) (a₂ := 22) (a₃ := 32) (a₄ := 29) (m := 19)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn
  simpa [show 2 * (19 : ℤ) * n = 38 * n by ring] using h

/-- Worked example for modulus $m = 21$: for all $n \ge 0$,
$N^+(1, 21, 42n + 43) + N^+(19, 21, 42n + 50) = N^+(3, 21, 42n + 45) + N^+(4, 21, 42n + 27)$. -/
theorem resclasses_example_21 {n : ℤ} (hn : 0 ≤ n) :
    largeRankModCount 1 21 (42 * n + 43) + largeRankModCount 19 21 (42 * n + 50) =
      largeRankModCount 3 21 (42 * n + 45) + largeRankModCount 4 21 (42 * n + 27) := by
  have h := resclasses_theorem (r₁ := 1) (r₂ := 19) (r₃ := 3) (r₄ := 4)
    (a₁ := 43) (a₂ := 50) (a₃ := 45) (a₄ := 27) (m := 21)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn
  simpa [show 2 * (21 : ℤ) * n = 42 * n by ring] using h

/-- Worked example for modulus $m = 23$: for all $n \ge 0$,
$N^+(1, 23, 46n + 47) + N^+(-2, 23, 46n + 54) = N^+(3, 23, 46n + 49) + N^+(4, 23, 46n + 29)$. -/
theorem resclasses_example_23 {n : ℤ} (hn : 0 ≤ n) :
    largeRankModCount 1 23 (46 * n + 47) + largeRankModCount (-2) 23 (46 * n + 54) =
      largeRankModCount 3 23 (46 * n + 49) + largeRankModCount 4 23 (46 * n + 29) := by
  have h := resclasses_theorem (r₁ := 1) (r₂ := -2) (r₃ := 3) (r₄ := 4)
    (a₁ := 47) (a₂ := 54) (a₃ := 49) (a₄ := 29) (m := 23)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hn
  simpa [show 2 * (23 : ℤ) * n = 46 * n by ring] using h

private lemma partsCardMemCount_three : partsCardMemCount 3 = 1 := by
  have hp2 : partCount 2 = 2 := by
    have hw := fine_dyson_symmetry_witness.2
    rw [rankAtMostCount_def, partSet_of_pos (by omega)] at hw
    have hflt : ((Finset.univ : Finset (Nat.Partition (2 : ℤ).toNat)).filter
        fun lam ↦ dysonRank lam ≤ 2) = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro lam _
      have hb := (dysonRank_bounds (n := (2 : ℤ).toNat) (by omega) lam).2
      omega
    rw [hflt, Finset.card_univ] at hw
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, partCount_ofNat]
    exact hw
  have hp1 : partCount 1 = 1 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, partCount_ofNat, ← Finset.card_univ]
    have huniv : (Finset.univ : Finset (Nat.Partition 1)) = {Nat.Partition.indiscrete 1} := by
      ext lam
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Nat.Partition.ext
      rw [Nat.Partition.partition_one_parts lam, Nat.Partition.indiscrete_parts (by omega)]
    rw [huniv, Finset.card_singleton]
  have hg := partsCardMemCount_eq_sub_partCount 3
  norm_num at hg
  rw [hp2, hp1] at hg
  omega

private def twoOnePartition (k c : ℕ) : Nat.Partition (2 * k + c) where
  parts := Multiset.replicate k 2 + Multiset.replicate c 1
  parts_pos := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · rw [(Multiset.mem_replicate.mp hx).2]; omega
    · rw [(Multiset.mem_replicate.mp hx).2]; omega
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul,
      smul_eq_mul]
    ring

private lemma dysonRank_twoOnePartition {k c : ℕ} (hk : 1 ≤ k) :
    dysonRank (twoOnePartition k c) = 2 - ((k : ℤ) + (c : ℤ)) := by
  have hparts : (twoOnePartition k c).parts =
      Multiset.replicate k 2 + Multiset.replicate c 1 := rfl
  have hcard : (twoOnePartition k c).parts.card = k + c := by
    rw [hparts, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]
  have hmax : (twoOnePartition k c).largestPart = 2 := by
    rw [Nat.Partition.largestPart_eq_iff (by omega)]
    refine ⟨?_, fun a ha ↦ ?_⟩
    · rw [hparts]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    · rw [hparts] at ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · rw [(Multiset.mem_replicate.mp ha).2]
      · rw [(Multiset.mem_replicate.mp ha).2]; omega
  rw [dysonRank_def, hmax, hcard]
  omega

/-- Concrete non-vacuity check on the $m = 19, n = 0$ identity: all four sizes $(20, 22, 32, 29)$
are distinct, $N^+(2, 19, 20) = 1$, $N^+(7, 19, 29) = 1$, every term is at least $1$ (witnessed by
explicit partitions), and $N^+(2, 19, 20) + N^+(5, 19, 22) = N^+(14, 19, 32) + N^+(7, 19, 29)$. -/
theorem resclasses_example_19_nonempty_witness :
    ([20, 22, 32, 29] : List ℤ).Nodup ∧
      largeRankModCount 2 19 20 = 1 ∧
      largeRankModCount 7 19 29 = 1 ∧
      1 ≤ largeRankModCount 5 19 22 ∧
      1 ≤ largeRankModCount 14 19 32 ∧
      largeRankModCount 2 19 20 + largeRankModCount 5 19 22 =
        largeRankModCount 14 19 32 + largeRankModCount 7 19 29 := by
  have h20_eq : largeRankModCount 2 19 20 = 1 := by
    have hd := largeRankModCount_eq_resMinusSum_add_resPlusSum
      (r := 2) (a := 20) (m := 19) (n := 0) (by omega) (by omega) (by omega)
    norm_num at hd
    have hminus : resMinusSum 2 20 19 0 = 0 := by
      rw [resMinusSum_def]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      norm_num at hk
      exact partsCardMemCount_of_nonpos (by omega)
    have hplus : resPlusSum 2 20 19 0 = 1 := by
      rw [resPlusSum_def]
      have hlb : (0 : ℤ) + ⌈(((20 : ℤ) : ℚ) + 2 * (2 : ℤ)) / (2 * (19 : ℤ))⌉ = 1 := by
        norm_num
      have hub : 2 * (0 : ℤ) + ((20 : ℤ).natAbs : ℤ) + ((2 : ℤ).natAbs : ℤ) + 1 = 23 := by
        norm_num
      rw [hlb, hub, Finset.sum_eq_single (1 : ℤ)]
      · norm_num [partsCardMemCount_three]
      · intro k hk hne
        rw [Finset.mem_Icc] at hk
        exact partsCardMemCount_of_nonpos (by omega)
      · intro hnot
        exfalso
        exact hnot (by decide)
    rw [hminus, hplus] at hd
    exact hd
  have h29_eq : largeRankModCount 7 19 29 = 1 := by
    have hd := largeRankModCount_eq_resMinusSum_add_resPlusSum
      (r := 7) (a := 29) (m := 19) (n := 0) (by omega) (by omega) (by omega)
    norm_num at hd
    have hminus : resMinusSum 7 29 19 0 = 1 := by
      rw [resMinusSum_def]
      have hlb : (0 : ℤ) + ⌈(((29 : ℤ) : ℚ) - 2 * (7 : ℤ)) / (2 * (19 : ℤ))⌉ = 1 := by
        norm_num
      have hub : 2 * (0 : ℤ) + ((29 : ℤ).natAbs : ℤ) + ((7 : ℤ).natAbs : ℤ) + 1 = 37 := by
        norm_num
      rw [hlb, hub, Finset.sum_eq_single (1 : ℤ)]
      · norm_num [partsCardMemCount_three]
      · intro k hk hne
        rw [Finset.mem_Icc] at hk
        exact partsCardMemCount_of_nonpos (by omega)
      · intro hnot
        exfalso
        exact hnot (by decide)
    have hplus : resPlusSum 7 29 19 0 = 0 := by
      rw [resPlusSum_def]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      norm_num at hk
      exact partsCardMemCount_of_nonpos (by omega)
    rw [hminus, hplus] at hd
    exact hd
  have h22_pos : 1 ≤ largeRankModCount 5 19 22 := by
    let p2 : Nat.Partition (22 : ℤ).toNat := twoOnePartition 6 10
    have hrk : dysonRank p2 = -14 := by
      dsimp [p2]
      rw [dysonRank_twoOnePartition (by omega)]
      norm_num
    rw [largeRankModCount_def]
    refine Finset.card_pos.mpr ⟨p2, Finset.mem_filter.mpr ⟨mem_partSet.mpr (by omega), ?_, ?_⟩⟩
    · rw [hrk, Int.modEq_iff_dvd]; norm_num
    · rw [hrk]; norm_num
  have h32_pos : 1 ≤ largeRankModCount 14 19 32 := by
    let p3 : Nat.Partition (32 : ℤ).toNat := twoOnePartition 6 20
    have hrk : dysonRank p3 = -24 := by
      dsimp [p3]
      rw [dysonRank_twoOnePartition (by omega)]
      norm_num
    rw [largeRankModCount_def]
    refine Finset.card_pos.mpr ⟨p3, Finset.mem_filter.mpr ⟨mem_partSet.mpr (by omega), ?_, ?_⟩⟩
    · rw [hrk, Int.modEq_iff_dvd]; norm_num
    · rw [hrk]; norm_num
  have heq := resclasses_example_19 (n := 0) (by omega)
  norm_num at heq
  exact ⟨by decide, h20_eq, h29_eq, h22_pos, h32_pos, heq⟩

/-! ### Source Discrepancy Counterexamples and Sharp Repairs -/

/-- Counterexample for the equal-$a$ congruence assertion: for $m = 3$, $a = 1$, and
$(r_1, r_2, r_3, r_4) = (1, 1, 1, 2)$, all four ceiling-shifted congruence hypotheses hold with
$a_1 = a_2 = a_3 = a_4 = a$, yet $-r_4 \not\equiv -r_2 \pmod{m}$ and
$r_3 \not\equiv -r_3 \pmod{m}$. -/
theorem erratum_equal_a_congruence_counterexample :
    ∃ m a r₁ r₂ r₃ r₄ : ℤ, 0 < m ∧ 0 < a ∧
      (a - r₁ - m * ⌈((a : ℚ) - 2 * r₁) / (2 * m)⌉ =
        a - r₃ - m * ⌈((a : ℚ) - 2 * r₃) / (2 * m)⌉) ∧
      (a + r₁ - m * ⌈((a : ℚ) + 2 * r₁) / (2 * m)⌉ =
        a - r₄ - m * ⌈((a : ℚ) - 2 * r₄) / (2 * m)⌉) ∧
      (a - r₂ - m * ⌈((a : ℚ) - 2 * r₂) / (2 * m)⌉ =
        a + r₄ - m * ⌈((a : ℚ) + 2 * r₄) / (2 * m)⌉) ∧
      (a + r₂ - m * ⌈((a : ℚ) + 2 * r₂) / (2 * m)⌉ =
        a + r₃ - m * ⌈((a : ℚ) + 2 * r₃) / (2 * m)⌉) ∧
      ¬ (-r₄ ≡ -r₂ [ZMOD m]) ∧ ¬ (r₃ ≡ -r₃ [ZMOD m]) := by
  refine ⟨3, 1, 1, 1, 1, 2, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro h
    rw [Int.modEq_iff_dvd] at h
    norm_num at h
  · intro h
    rw [Int.modEq_iff_dvd] at h
    norm_num at h

/-- Sharp repaired congruence when $a_1 = a_2 = a_3 = a_4 = a$: the four ceiling-shifted
conditions imply $r_1 \equiv r_3 \equiv -r_4 \equiv r_2 \pmod{m}$. -/
theorem equal_a_congruence_repaired {r₁ r₂ r₃ r₄ a m : ℤ}
    (hc₁ : a - r₁ - m * ⌈((a : ℚ) - 2 * r₁) / (2 * m)⌉ =
      a - r₃ - m * ⌈((a : ℚ) - 2 * r₃) / (2 * m)⌉)
    (hc₂ : a + r₁ - m * ⌈((a : ℚ) + 2 * r₁) / (2 * m)⌉ =
      a - r₄ - m * ⌈((a : ℚ) - 2 * r₄) / (2 * m)⌉)
    (hc₃ : a - r₂ - m * ⌈((a : ℚ) - 2 * r₂) / (2 * m)⌉ =
      a + r₄ - m * ⌈((a : ℚ) + 2 * r₄) / (2 * m)⌉)
    (hc₄ : a + r₂ - m * ⌈((a : ℚ) + 2 * r₂) / (2 * m)⌉ =
      a + r₃ - m * ⌈((a : ℚ) + 2 * r₃) / (2 * m)⌉) :
    r₁ ≡ r₃ [ZMOD m] ∧ r₃ ≡ -r₄ [ZMOD m] ∧ -r₄ ≡ r₂ [ZMOD m] ∧ r₂ ≡ r₃ [ZMOD m] := by
  have h13 : r₁ ≡ r₃ [ZMOD m] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨⌈((a : ℚ) - 2 * r₁) / (2 * m)⌉ - ⌈((a : ℚ) - 2 * r₃) / (2 * m)⌉, ?_⟩
    linarith
  have h14 : r₁ ≡ -r₄ [ZMOD m] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨⌈((a : ℚ) - 2 * r₄) / (2 * m)⌉ - ⌈((a : ℚ) + 2 * r₁) / (2 * m)⌉, ?_⟩
    linarith
  have h42 : -r₄ ≡ r₂ [ZMOD m] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨⌈((a : ℚ) + 2 * r₄) / (2 * m)⌉ - ⌈((a : ℚ) - 2 * r₂) / (2 * m)⌉, ?_⟩
    linarith
  have h23 : r₂ ≡ r₃ [ZMOD m] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨⌈((a : ℚ) + 2 * r₃) / (2 * m)⌉ - ⌈((a : ℚ) + 2 * r₂) / (2 * m)⌉, ?_⟩
    linarith
  exact ⟨h13, h13.symm.trans h14, h42, h23⟩

/-- Consequence of the equal-$a$ congruences: when $a_1 = a_2 = a_3 = a_4 = a$, the summands
pair off termwise as $N^+(r_1, m, 2mn + a) = N^+(r_3, m, 2mn + a)$ and
$N^+(r_2, m, 2mn + a) = N^+(r_4, m, 2mn + a)$. -/
theorem equal_a_trivial_identity {r₁ r₂ r₃ r₄ a m : ℤ} (n : ℤ)
    (hc₁ : a - r₁ - m * ⌈((a : ℚ) - 2 * r₁) / (2 * m)⌉ =
      a - r₃ - m * ⌈((a : ℚ) - 2 * r₃) / (2 * m)⌉)
    (hc₂ : a + r₁ - m * ⌈((a : ℚ) + 2 * r₁) / (2 * m)⌉ =
      a - r₄ - m * ⌈((a : ℚ) - 2 * r₄) / (2 * m)⌉)
    (hc₃ : a - r₂ - m * ⌈((a : ℚ) - 2 * r₂) / (2 * m)⌉ =
      a + r₄ - m * ⌈((a : ℚ) + 2 * r₄) / (2 * m)⌉)
    (hc₄ : a + r₂ - m * ⌈((a : ℚ) + 2 * r₂) / (2 * m)⌉ =
      a + r₃ - m * ⌈((a : ℚ) + 2 * r₃) / (2 * m)⌉) :
    largeRankModCount r₁ m (2 * m * n + a) = largeRankModCount r₃ m (2 * m * n + a) ∧
      largeRankModCount r₂ m (2 * m * n + a) = largeRankModCount r₄ m (2 * m * n + a) := by
  obtain ⟨h13, _, h42, _⟩ := equal_a_congruence_repaired hc₁ hc₂ hc₃ hc₄
  refine ⟨largeRankModCount_congr h13, ?_⟩
  rw [← largeRankModCount_neg_res r₄ m (2 * m * n + a)]
  exact largeRankModCount_congr h42.symm

/-- Counterexample for the omitted $n +$ on the left-hand side of the shift-matching equation:
using the $(a_2, r_2, a_4, r_4) = (22, 5, 29, 7)$ pair of the $m = 19$ example at $n = 1$, the
third ceiling-shifted condition holds, yet
$\lceil (a_i - 2r_i)/(2m) \rceil - s_{ij} \neq n + \lceil (a_j + 2r_j)/(2m) \rceil$. -/
theorem erratum_shift_lower_bound_counterexample :
    ∃ m aᵢ rᵢ aⱼ rⱼ n : ℤ, 0 < m ∧ 0 < aᵢ ∧ 0 < aⱼ ∧ 0 ≤ n ∧
      (aᵢ - rᵢ - m * ⌈((aᵢ : ℚ) - 2 * rᵢ) / (2 * m)⌉ =
        aⱼ + rⱼ - m * ⌈((aⱼ : ℚ) + 2 * rⱼ) / (2 * m)⌉) ∧
      ⌈((aᵢ : ℚ) - 2 * rᵢ) / (2 * m)⌉ - (aᵢ - rᵢ - (aⱼ + rⱼ)) / m ≠
        n + ⌈((aⱼ : ℚ) + 2 * rⱼ) / (2 * m)⌉ := by
  refine ⟨19, 22, 5, 29, 7, 1, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · norm_num
  · norm_num

/-- Sharp repaired index-shift equation for $S_i^- = S_j^+$ (used for $S_2^- = S_4^+$): under
$m > 0$ and $a_i - r_i - m \lceil (a_i - 2r_i)/(2m) \rceil =
a_j + r_j - m \lceil (a_j + 2r_j)/(2m) \rceil$, setting $s_{ij} = (a_i - r_i - (a_j + r_j))/m$
yields $m \mid a_i - r_i - (a_j + r_j)$ and
$n + \lceil (a_i - 2r_i)/(2m) \rceil - s_{ij} = n + \lceil (a_j + 2r_j)/(2m) \rceil$ for all
$n \in \mathbb{Z}$. -/
theorem shift_lower_bound_repaired {m aᵢ rᵢ aⱼ rⱼ n : ℤ} (hm : 0 < m)
    (hc : aᵢ - rᵢ - m * ⌈((aᵢ : ℚ) - 2 * rᵢ) / (2 * m)⌉ =
      aⱼ + rⱼ - m * ⌈((aⱼ : ℚ) + 2 * rⱼ) / (2 * m)⌉) :
    let s : ℤ := (aᵢ - rᵢ - (aⱼ + rⱼ)) / m
    m ∣ aᵢ - rᵢ - (aⱼ + rⱼ) ∧
      n + ⌈((aᵢ : ℚ) - 2 * rᵢ) / (2 * m)⌉ - s = n + ⌈((aⱼ : ℚ) + 2 * rⱼ) / (2 * m)⌉ := by
  dsimp only
  have hmul : aᵢ - rᵢ - (aⱼ + rⱼ) =
      m * (⌈((aᵢ : ℚ) - 2 * rᵢ) / (2 * m)⌉ - ⌈((aⱼ : ℚ) + 2 * rⱼ) / (2 * m)⌉) := by
    linarith
  refine ⟨⟨_, hmul⟩, ?_⟩
  rw [hmul, Int.mul_ediv_cancel_left _ hm.ne']
  ring

/-- Companion index-shift equation for $S_1^+ = S_4^-$ (viewed as $S_4^- = S_1^+$): under
$m > 0$ and $a_1 + r_1 - m \lceil (a_1 + 2r_1)/(2m) \rceil =
a_4 - r_4 - m \lceil (a_4 - 2r_4)/(2m) \rceil$, setting $s_{41} = (a_4 - r_4 - (a_1 + r_1))/m$
yields $m \mid a_4 - r_4 - (a_1 + r_1)$ and
$n + \lceil (a_4 - 2r_4)/(2m) \rceil - s_{41} = n + \lceil (a_1 + 2r_1)/(2m) \rceil$ for all
$n \in \mathbb{Z}$. -/
theorem shift_lower_bound_repaired_symm {m a₁ r₁ a₄ r₄ n : ℤ} (hm : 0 < m)
    (hc : a₁ + r₁ - m * ⌈((a₁ : ℚ) + 2 * r₁) / (2 * m)⌉ =
      a₄ - r₄ - m * ⌈((a₄ : ℚ) - 2 * r₄) / (2 * m)⌉) :
    let s : ℤ := (a₄ - r₄ - (a₁ + r₁)) / m
    m ∣ a₄ - r₄ - (a₁ + r₁) ∧
      n + ⌈((a₄ : ℚ) - 2 * r₄) / (2 * m)⌉ - s = n + ⌈((a₁ : ℚ) + 2 * r₁) / (2 * m)⌉ :=
  shift_lower_bound_repaired hm hc.symm

end Papers.arxiv_2203_08987
