module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, Mircea Merca, "Dyson's
   crank and unimodal compositions", arXiv:2203.02061 (v1), https://arxiv.org/abs/2203.02061.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02061.Defs

/-!
# Combinatorial Proof of the Xia–Zhao Truncated Pentagonal Number Theorem

This module formalizes Section 6 of Cristina Ballantine and Mircea Merca, *Dyson's crank and
unimodal compositions* (`arXiv:2203.02061v1`), giving the complete combinatorial bijective proof
of Theorem 6.1 (the Xia–Zhao truncated pentagonal number theorem) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_02061.bothOneTwoSet`, `noOneTwoSet`, `IsStarOneTwoPartition`,
  `starOneTwoSet`: auxiliary partition sets $p_{1,2}(n)$, $p_{\overline{1,2}}(n)$, and
  $\mathcal{P}^*_{1,2}(n)$ for the $k = 1$ step (`main.tex` lines 530–536).
* `Papers.arxiv_2203_02061.noOneTwoEquivBothComplStar`, `starOneTwoEquivXiaZhaoOne`: explicit
  bijections establishing $p_{1,2}(n) - p_{\overline{1,2}}(n) = |\mathcal{P}^*_{1,2}(n)|$ and
  $f : \mathcal{P}^*_{1,2}(n) \simeq \widetilde{\mathcal{P}}_1(n)$ (`main.tex` lines 532–545).
* `Papers.arxiv_2203_02061.xiaZhaoCount_one_eq`: base identity
  $p(n - 1) + p(n - 2) - p(n) = \widetilde{P}_1(n)$ for $n \ge 1$ (`main.tex` Eq. ).
* `Papers.arxiv_2203_02061.xiaZhaoCaseIIaEquiv`, `xiaZhaoCaseOneTwoEquiv`,
  `xiaZhaoDisjointUnionEquiv`: explicit component and disjoint-union bijections
  $g : \mathcal{P}(n - k(3k-1)/2) \sqcup \mathcal{P}(n - k(3k+1)/2) \simeq
  \widetilde{\mathcal{P}}_{k-1}(n) \sqcup \widetilde{\mathcal{P}}_k(n)$ for $k \ge 2$
  (`main.tex` lines 547–570).
* `Papers.arxiv_2203_02061.xiaZhaoCount_add_pred`: two-term recurrence
  $p(n - k(3k-1)/2) + p(n - k(3k+1)/2) = \widetilde{P}_{k-1}(n) + \widetilde{P}_k(n)$ for
  $k \ge 2$ (`main.tex` Eq. ).
* `Papers.arxiv_2203_02061.xia_zhao_truncated_pentagonal`,
  `xia_zhao_truncated_pentagonal_sub`, `xia_zhao_truncated_pentagonal_pentagonal`: Theorem 6.1
  (`main.tex` , Eq. ) in both $j(3j+1)/2$ and $j(3j-1)/2$ (`pentagonal j`)
  forms.

## Source correspondence

* `main.tex` lines 522, 527: `xia_zhao_truncated_pentagonal`, `xiaZhaoCount_one_eq`,
  `xiaZhaoCount_add_pred`.
* `main.tex` lines 530–545: `bothOneTwoSet`, `noOneTwoSet`, `starOneTwoSet`,
  `noOneTwoEquivBothComplStar`, `starOneTwoEquivXiaZhaoOne`, `section_six_concrete_witnesses`.
* `main.tex` lines 547–571: `xiaZhaoCaseIIaEquiv`, `xiaZhaoCaseOneTwoEquiv`,
  `xiaZhaoDisjointUnionEquiv`.

## Formalization Notes

* In `main.tex` line 544 (`arXiv:2203.02061v1`), at the end of the second inverse branch
  ($2 \notin \lambda$), the text prints "satisfying (i)" as a minor slip for "satisfying (ii)"
  (since $1$ occurs $1$ or $2$ times in $\mu$); in `main.tex` line 547, the displayed domain of
  $g$ prints $k(3k-1)/2$ twice where the second summand is $k(3k+1)/2$ as used in line 553.
-/

public section

namespace Papers.arxiv_2203_02061

open Finset

/-! ### Partition surgery, threshold minima, and pentagonal staircase helpers -/

private abbrev partCountExt (z : ℤ) : ℤ :=
  Int.extendZero (fun r ↦ (Fintype.card r.Partition : ℤ)) z

private def mkPartition {m : ℕ} (s : Multiset ℕ) (hpos : ∀ x ∈ s, 0 < x)
    (hsum : s.sum = m) : m.Partition :=
  ⟨s, fun hx ↦ hpos _ hx, hsum⟩

@[simp]
private theorem mkPartition_parts {m : ℕ} (s : Multiset ℕ) (hpos : ∀ x ∈ s, 0 < x)
    (hsum : s.sum = m) : (mkPartition s hpos hsum).parts = s := rfl

private def minPartGt (c : ℕ) {n : ℕ} (p : n.Partition) : ℕ :=
  if h : (p.parts.toFinset.filter (c < ·)).Nonempty then
    (p.parts.toFinset.filter (c < ·)).min' h
  else 0

private theorem minPartGt_gt_of_mem {c n z : ℕ} {p : n.Partition}
    (hz : z ∈ p.parts) (hcz : c < z) :
    c < minPartGt c p ∧ minPartGt c p ∈ p.parts ∧ minPartGt c p ≤ z := by
  have hne : (p.parts.toFinset.filter (c < ·)).Nonempty :=
    ⟨z, by simp [hz, hcz]⟩
  simp only [minPartGt, hne, ↓reduceDIte]
  have hmem := Finset.min'_mem (p.parts.toFinset.filter (c < ·)) hne
  rw [Finset.mem_filter, Multiset.mem_toFinset] at hmem
  exact ⟨hmem.2, hmem.1, Finset.min'_le _ _ (by simp [hz, hcz])⟩

private theorem minPartGt_eq_iff {c n b : ℕ} {p : n.Partition} (hcb : c < b) :
    minPartGt c p = b ↔ b ∈ p.parts ∧ ∀ z ∈ p.parts, c < z → b ≤ z := by
  constructor
  · intro heq
    by_cases hne : (p.parts.toFinset.filter (c < ·)).Nonempty
    · simp only [minPartGt, hne, ↓reduceDIte] at heq; subst heq
      have hmem := Finset.min'_mem (p.parts.toFinset.filter (c < ·)) hne
      rw [Finset.mem_filter, Multiset.mem_toFinset] at hmem
      exact ⟨hmem.1, fun z hz hcz ↦ Finset.min'_le _ _ (by simp [hz, hcz])⟩
    · simp only [minPartGt, hne, ↓reduceDIte] at heq; omega
  · rintro ⟨hb, hmin⟩
    obtain ⟨hgt, hm, hle⟩ := minPartGt_gt_of_mem hb hcb
    exact le_antisymm hle (hmin _ hm hgt)

private theorem isXiaZhaoPartition_iff_minPartGt {k n : ℕ} {p : n.Partition} :
    IsXiaZhaoPartition k p ↔
      (∀ i, 1 ≤ i → i ≤ k → i ∈ p.parts) ∧
        k < minPartGt k p ∧ k + 1 ≤ p.parts.count (minPartGt k p) := by
  rw [isXiaZhaoPartition_iff]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨y, hy, hky, hmin, hcnt⟩
    have heq := (minPartGt_eq_iff hky).mpr ⟨hy, hmin⟩
    exact ⟨heq ▸ hky, heq ▸ hcnt⟩
  · rintro ⟨hgt, hcnt⟩
    obtain ⟨hy, hmin⟩ := (minPartGt_eq_iff hgt).mp rfl
    exact ⟨minPartGt k p, hy, hgt, hmin, hcnt⟩

private def packOneTwo (a b : ℕ) (t : Multiset ℕ) : Multiset ℕ :=
  Multiset.replicate a 1 + Multiset.replicate b 2 + t

private theorem packOneTwo_pos {a b : ℕ} {t : Multiset ℕ} (ht : ∀ x ∈ t, 2 < x) :
    ∀ x ∈ packOneTwo a b t, 0 < x := by
  intro x hx
  simp only [packOneTwo, Multiset.mem_add, Multiset.mem_replicate] at hx
  rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | hx' <;> [omega; omega; exact by have := ht x hx'; omega]

private theorem packOneTwo_sum (a b : ℕ) (t : Multiset ℕ) :
    (packOneTwo a b t).sum = a + 2 * b + t.sum := by
  simp only [packOneTwo, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; ring

private theorem packOneTwo_count_one {a b : ℕ} {t : Multiset ℕ} (ht : ∀ x ∈ t, 2 < x) :
    (packOneTwo a b t).count 1 = a := by
  have h0 : t.count 1 = 0 := Multiset.count_eq_zero.mpr fun h ↦ by have := ht 1 h; omega
  simp [packOneTwo, h0, Multiset.count_replicate]

private theorem packOneTwo_count_two {a b : ℕ} {t : Multiset ℕ} (ht : ∀ x ∈ t, 2 < x) :
    (packOneTwo a b t).count 2 = b := by
  have h0 : t.count 2 = 0 := Multiset.count_eq_zero.mpr fun h ↦ by have := ht 2 h; omega
  simp [packOneTwo, h0, Multiset.count_replicate]

private theorem packOneTwo_filter_gt_two (a b : ℕ) {t : Multiset ℕ} (ht : ∀ x ∈ t, 2 < x) :
    (packOneTwo a b t).filter (2 < ·) = t := by
  ext x; simp only [packOneTwo, Multiset.count_filter, Multiset.count_add, Multiset.count_replicate]
  by_cases hgt : 2 < x
  · simp [hgt, show (1 : ℕ) ≠ x by omega, show (2 : ℕ) ≠ x by omega]
  · simp [hgt, Multiset.count_eq_zero.mpr fun hx ↦ hgt (ht x hx)]

private theorem mem_packOneTwo_gt_two {a b z : ℕ} {t : Multiset ℕ} (hz : 2 < z) :
    z ∈ packOneTwo a b t ↔ z ∈ t := by
  simp only [packOneTwo, Multiset.mem_add, Multiset.mem_replicate]
  exact ⟨by rintro ((⟨_, rfl⟩ | ⟨_, rfl⟩) | h) <;> [omega; omega; exact h], Or.inr⟩

private theorem packOneTwo_self {n : ℕ} (p : n.Partition) :
    packOneTwo (p.parts.count 1) (p.parts.count 2) (p.parts.filter (2 < ·)) = p.parts := by
  ext x; simp only [packOneTwo, Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [Multiset.count_eq_zero.mpr fun h ↦ (p.parts_pos h).ne' rfl]
  · rcases eq_or_ne x 1 with rfl | hx1
    · simp
    · rcases eq_or_ne x 2 with rfl | hx2
      · simp
      · have hgt : 2 < x := by omega
        simp [hx1.symm, hx2.symm, hgt]

private theorem sum_ones_twos_gt_two {n : ℕ} (p : n.Partition) :
    p.parts.count 1 + 2 * p.parts.count 2 + (p.parts.filter (2 < ·)).sum = n := by
  simpa [packOneTwo_sum, p.parts_sum] using congrArg Multiset.sum (packOneTwo_self p)

private def staircase (m : ℕ) : Multiset ℕ :=
  (Multiset.range m).map (· + 1)

@[simp]
private theorem mem_staircase {m x : ℕ} : x ∈ staircase m ↔ 1 ≤ x ∧ x ≤ m := by
  simp only [staircase, Multiset.mem_map, Multiset.mem_range]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ by omega, fun ⟨h1, hm⟩ ↦ ⟨x - 1, by omega, by omega⟩⟩

private theorem count_staircase (m x : ℕ) :
    (staircase m).count x = if 1 ≤ x ∧ x ≤ m then 1 else 0 := by
  have hnodup : (staircase m).Nodup := (Multiset.nodup_range m).map fun _ _ h ↦ by omega
  split_ifs with h
  · exact Multiset.count_eq_one_of_mem hnodup (mem_staircase.mpr h)
  · exact Multiset.count_eq_zero.mpr (mt mem_staircase.mp h)

private theorem sum_staircase (m : ℕ) : (staircase m).sum = m * (m + 1) / 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show (staircase (m + 1)).sum = (m + 1) + (staircase m).sum by
      simp [staircase, Multiset.range_succ], ih]
    have h1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
    have : 2 * (m + 1 + m * (m + 1) / 2) = 2 * ((m + 1) * (m + 1 + 1) / 2) := by linarith
    omega

private theorem two_mul_pent_sub (k : ℕ) : 2 * (k * (3 * k - 1) / 2) = k * (3 * k - 1) := by
  have hdvd : 2 ∣ k * (3 * k - 1) := by
    rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨q * (3 * (q + q) - 1), by ring⟩
    · refine ⟨(2 * q + 1) * (3 * q + 1), ?_⟩
      have hsub : 3 * (2 * q + 1) - 1 = 6 * q + 2 := by omega
      rw [hsub]; ring
  exact Nat.mul_div_cancel' hdvd

private theorem two_mul_pent_add (k : ℕ) : 2 * (k * (3 * k + 1) / 2) = k * (3 * k + 1) := by
  have hdvd : 2 ∣ k * (3 * k + 1) := by
    rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨q * (6 * q + 1), by ring⟩
    · exact ⟨(2 * q + 1) * (3 * q + 2), by ring⟩
  exact Nat.mul_div_cancel' hdvd

private theorem natCast_pent_sub {k : ℕ} (hk : 1 ≤ k) :
    ((k * (3 * k - 1) / 2 : ℕ) : ℤ) = (k : ℤ) * (3 * (k : ℤ) - 1) / 2 := by
  have h1 : (k : ℤ) * (3 * (k : ℤ) - 1) = 2 * ((k * (3 * k - 1) / 2 : ℕ) : ℤ) := by
    have h3 : 1 ≤ 3 * k := by omega
    calc (k : ℤ) * (3 * (k : ℤ) - 1) = ((k * (3 * k - 1) : ℕ) : ℤ) := by push_cast [h3]; rfl
      _ = ((2 * (k * (3 * k - 1) / 2) : ℕ) : ℤ) := by rw [two_mul_pent_sub k]
      _ = 2 * ((k * (3 * k - 1) / 2 : ℕ) : ℤ) := by push_cast; rfl
  rw [h1, Int.mul_ediv_cancel_left _ (by decide)]

private theorem natCast_pent_add (k : ℕ) :
    ((k * (3 * k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * (3 * (k : ℤ) + 1) / 2 := by
  have h1 : (k : ℤ) * (3 * (k : ℤ) + 1) = 2 * ((k * (3 * k + 1) / 2 : ℕ) : ℤ) := by
    calc (k : ℤ) * (3 * (k : ℤ) + 1) = ((k * (3 * k + 1) : ℕ) : ℤ) := by push_cast; rfl
      _ = ((2 * (k * (3 * k + 1) / 2) : ℕ) : ℤ) := by rw [two_mul_pent_add k]
      _ = 2 * ((k * (3 * k + 1) / 2 : ℕ) : ℤ) := by push_cast; rfl
  rw [h1, Int.mul_ediv_cancel_left _ (by decide)]

private theorem sum_staircase_pred_add_sq {k : ℕ} (hk : 1 ≤ k) :
    (staircase (k - 1)).sum + k * k = k * (3 * k - 1) / 2 := by
  rw [sum_staircase, Nat.sub_add_cancel hk]
  have h2a := Nat.mul_div_cancel' (by
    simpa [Nat.sub_add_cancel hk] using (Nat.even_mul_succ_self (k - 1)).two_dvd)
  have h2b := two_mul_pent_sub k
  have h3 : 1 ≤ 3 * k := by omega
  have : 2 * ((k - 1) * k / 2 + k * k) = 2 * (k * (3 * k - 1) / 2) := by
    zify [hk, h3] at h2a h2b ⊢; linarith
  omega

private theorem sum_staircase_pred_add_mul_succ {k : ℕ} (hk : 1 ≤ k) :
    (staircase (k - 1)).sum + k * (k + 1) = k * (3 * k + 1) / 2 := by
  rw [sum_staircase, Nat.sub_add_cancel hk]
  have h2a := Nat.mul_div_cancel' (by
    simpa [Nat.sub_add_cancel hk] using (Nat.even_mul_succ_self (k - 1)).two_dvd)
  have h2b := two_mul_pent_add k
  have : 2 * ((k - 1) * k / 2 + k * (k + 1)) = 2 * (k * (3 * k + 1) / 2) := by
    zify [hk] at h2a h2b ⊢; linarith
  omega

private theorem card_filter_add_not {α : Type*} (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    #{x ∈ s | P x} + #{x ∈ s | ¬ P x} = #s := by
  classical
  have hdisj : Disjoint (s.filter P) (s.filter (fun x ↦ ¬ P x)) := by
    rw [Finset.disjoint_filter]; exact fun _ _ hp hnp ↦ hnp hp
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext x; by_cases h : P x <;> simp [h]

private theorem card_subtype_mem_filter {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    Fintype.card {x : α // x ∈ s ∧ P x} = #{x ∈ s | P x} := by
  rw [Fintype.card_subtype]; congr 1; ext x; simp

/-! ### Base step $k = 1$: bijection $f$ and Eq.  -/

/-- Finite set of partitions of $n$ containing both $1$ and $2$ as parts, counted by
$p_{1,2}(n)$. -/
def bothOneTwoSet (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ 1 ∈ p.parts ∧ 2 ∈ p.parts

/-- Definitional unfolding of `bothOneTwoSet`. -/
theorem bothOneTwoSet_def (n : ℕ) :
    bothOneTwoSet n = Finset.univ.filter fun p ↦ 1 ∈ p.parts ∧ 2 ∈ p.parts := by rfl

@[simp, grind =]
theorem mem_bothOneTwoSet_iff {n : ℕ} {p : n.Partition} :
    p ∈ bothOneTwoSet n ↔ 1 ∈ p.parts ∧ 2 ∈ p.parts := by simp [bothOneTwoSet_def]

/-- Finite set of partitions of $n$ containing neither $1$ nor $2$ as a part, counted by
$p_{\overline{1,2}}(n)$. -/
def noOneTwoSet (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ 1 ∉ p.parts ∧ 2 ∉ p.parts

/-- Definitional unfolding of `noOneTwoSet`. -/
theorem noOneTwoSet_def (n : ℕ) :
    noOneTwoSet n = Finset.univ.filter fun p ↦ 1 ∉ p.parts ∧ 2 ∉ p.parts := by rfl

@[simp, grind =]
theorem mem_noOneTwoSet_iff {n : ℕ} {p : n.Partition} :
    p ∈ noOneTwoSet n ↔ 1 ∉ p.parts ∧ 2 ∉ p.parts := by simp [noOneTwoSet_def]

/-- Predicate characterizing $\mathcal{P}^*_{1,2}(n)$: partitions $\mu$ of $n$ with $2 \in \mu$
satisfying either (i) at least three parts equal to $1$, or (ii) one or two parts equal to $1$, at
least one part $> 2$, and smallest part $> 2$ strictly less than the sum of all parts equal to $1$
or $2$. -/
def IsStarOneTwoPartition {n : ℕ} (μ : n.Partition) : Prop :=
  2 ∈ μ.parts ∧
    (3 ≤ μ.parts.count 1 ∨
      ((μ.parts.count 1 = 1 ∨ μ.parts.count 1 = 2) ∧
        ∃ b ∈ μ.parts, 2 < b ∧ (∀ z ∈ μ.parts, 2 < z → b ≤ z) ∧
          b < μ.parts.count 1 + 2 * μ.parts.count 2))

/-- Definitional unfolding of `IsStarOneTwoPartition`. -/
theorem isStarOneTwoPartition_def {n : ℕ} (μ : n.Partition) :
    IsStarOneTwoPartition μ =
      (2 ∈ μ.parts ∧
        (3 ≤ μ.parts.count 1 ∨
          ((μ.parts.count 1 = 1 ∨ μ.parts.count 1 = 2) ∧
            ∃ b ∈ μ.parts, 2 < b ∧ (∀ z ∈ μ.parts, 2 < z → b ≤ z) ∧
              b < μ.parts.count 1 + 2 * μ.parts.count 2))) := by rfl

@[simp, grind =]
theorem isStarOneTwoPartition_iff {n : ℕ} {μ : n.Partition} :
    IsStarOneTwoPartition μ ↔
      2 ∈ μ.parts ∧
        (3 ≤ μ.parts.count 1 ∨
          ((μ.parts.count 1 = 1 ∨ μ.parts.count 1 = 2) ∧
            ∃ b ∈ μ.parts, 2 < b ∧ (∀ z ∈ μ.parts, 2 < z → b ≤ z) ∧
              b < μ.parts.count 1 + 2 * μ.parts.count 2)) := by
  rw [isStarOneTwoPartition_def]

private theorem isStarOneTwoPartition_iff_minPartGt {n : ℕ} {μ : n.Partition} :
    IsStarOneTwoPartition μ ↔
      2 ∈ μ.parts ∧
        (3 ≤ μ.parts.count 1 ∨
          ((μ.parts.count 1 = 1 ∨ μ.parts.count 1 = 2) ∧
            2 < minPartGt 2 μ ∧
            minPartGt 2 μ < μ.parts.count 1 + 2 * μ.parts.count 2)) := by
  rw [isStarOneTwoPartition_iff]
  refine and_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩))
  · rintro ⟨b, hb, h2b, hmin, hlt⟩
    have heq := (minPartGt_eq_iff h2b).mpr ⟨hb, hmin⟩
    exact ⟨heq ▸ h2b, heq ▸ hlt⟩
  · rintro ⟨hgt, hlt⟩
    obtain ⟨hb, hmin⟩ := (minPartGt_eq_iff hgt).mp rfl
    exact ⟨minPartGt 2 μ, hb, hgt, hmin, hlt⟩

/-- Computable decidability of `IsStarOneTwoPartition`. -/
scoped instance instDecidableIsStarOneTwoPartition {n : ℕ} (μ : n.Partition) :
    Decidable (IsStarOneTwoPartition μ) :=
  decidable_of_iff
    (2 ∈ μ.parts ∧
      (3 ≤ μ.parts.count 1 ∨
        ((μ.parts.count 1 = 1 ∨ μ.parts.count 1 = 2) ∧
          ∃ b ∈ μ.parts.toFinset, 2 < b ∧ (∀ z ∈ μ.parts.toFinset, 2 < z → b ≤ z) ∧
            b < μ.parts.count 1 + 2 * μ.parts.count 2)))
    (by simp [isStarOneTwoPartition_iff])

/-- Finite set $\mathcal{P}^*_{1,2}(n)$ of partitions of $n$ satisfying `IsStarOneTwoPartition`. -/
def starOneTwoSet (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter IsStarOneTwoPartition

/-- Definitional unfolding of `starOneTwoSet`. -/
theorem starOneTwoSet_def (n : ℕ) :
    starOneTwoSet n = Finset.univ.filter IsStarOneTwoPartition := by rfl

@[simp, grind =]
theorem mem_starOneTwoSet_iff {n : ℕ} {μ : n.Partition} :
    μ ∈ starOneTwoSet n ↔ IsStarOneTwoPartition μ := by simp [starOneTwoSet_def]

/-- Inclusion–exclusion identity $p(n - 1) + p(n - 2) - p(n) = p_{1,2}(n) - p_{\overline{1,2}}(n)$
for all $n \ge 2$. -/
theorem bothOneTwo_sub_noOneTwo_eq {n : ℕ} (hn : 2 ≤ n) :
    Int.extendZero (fun r ↦ (Fintype.card r.Partition : ℤ)) ((n : ℤ) - 1) +
      Int.extendZero (fun r ↦ (Fintype.card r.Partition : ℤ)) ((n : ℤ) - 2) -
      (Fintype.card n.Partition : ℤ) =
      (#(bothOneTwoSet n) : ℤ) - (#(noOneTwoSet n) : ℤ) := by
  rw [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega,
    show ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) by omega,
    Int.extendZero_natCast, Int.extendZero_natCast,
    ← Fintype.card_congr (Nat.Partition.partitionWithPartEquiv le_rfl (by omega : 1 ≤ n)),
    ← Fintype.card_congr (Nat.Partition.partitionWithPartEquiv (by omega) hn),
    Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_univ,
    bothOneTwoSet_def, noOneTwoSet_def]
  have hsum :
      ∑ p ∈ (Finset.univ : Finset n.Partition),
        ((if 1 ∈ p.parts then (1 : ℤ) else 0) + (if 2 ∈ p.parts then 1 else 0) - 1) =
      ∑ p ∈ (Finset.univ : Finset n.Partition),
        ((if 1 ∈ p.parts ∧ 2 ∈ p.parts then (1 : ℤ) else 0) -
          (if 1 ∉ p.parts ∧ 2 ∉ p.parts then 1 else 0)) :=
    Finset.sum_congr rfl fun p _ ↦ by
      by_cases h1 : 1 ∈ p.parts <;> by_cases h2 : 2 ∈ p.parts <;> simp [h1, h2]
  simpa [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole] using hsum

private def noOneTwoFwdParts {n : ℕ} (p : n.Partition) : Multiset ℕ :=
  let a := p.smallestPart
  let r := 2 - a % 2
  packOneTwo r ((a - r) / 2) (p.parts.erase a)

private def noOneTwoInvParts {n : ℕ} (μ : n.Partition) : Multiset ℕ :=
  (μ.parts.count 1 + 2 * μ.parts.count 2) ::ₘ μ.parts.filter (2 < ·)

private theorem smallestPart_ge_three_of_noOneTwo {n : ℕ} (hn : 1 ≤ n) {p : n.Partition}
    (hp : p ∈ noOneTwoSet n) :
    3 ≤ p.smallestPart ∧ p.smallestPart ∈ p.parts ∧
      ∀ z ∈ p.parts.erase p.smallestPart, p.smallestPart ≤ z ∧ 2 < z := by
  rw [mem_noOneTwoSet_iff] at hp
  have ha_mem : p.smallestPart ∈ p.parts := p.smallestPart_mem_parts (by omega)
  have ha_pos : 0 < p.smallestPart := p.parts_pos ha_mem
  have ha3 : 3 ≤ p.smallestPart := by
    have : p.smallestPart ≠ 1 := fun h ↦ hp.1 (h ▸ ha_mem)
    have : p.smallestPart ≠ 2 := fun h ↦ hp.2 (h ▸ ha_mem)
    omega
  exact ⟨ha3, ha_mem, fun z hz ↦
    have hle := p.smallestPart_le_of_mem (Multiset.mem_of_le (Multiset.erase_le _ _) hz)
    ⟨hle, by omega⟩⟩

/-- Bijection from `noOneTwoSet n` onto `{μ ∈ bothOneTwoSet n | μ ∉ starOneTwoSet n}` for
$n \ge 1$, splitting the smallest part $a \ge 3$ into $(2 - a \bmod 2)$ ones and
$(a - (2 - a \bmod 2)) / 2$ twos, with inverse collapsing all ones and twos into their sum. -/
def noOneTwoEquivBothComplStar {n : ℕ} (hn : 1 ≤ n) :
    noOneTwoSet n ≃ {μ : n.Partition // μ ∈ bothOneTwoSet n ∧ μ ∉ starOneTwoSet n} where
  toFun p := by
    have ⟨ha3, ha_mem, hgt⟩ := smallestPart_ge_three_of_noOneTwo hn p.2
    have hgt2 : ∀ z ∈ p.1.parts.erase p.1.smallestPart, 2 < z := fun z hz ↦ (hgt z hz).2
    have hsum : (noOneTwoFwdParts p.1).sum = n := by
      have her : p.1.smallestPart + (p.1.parts.erase p.1.smallestPart).sum = n := by
        simpa [p.1.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase ha_mem)
      rw [noOneTwoFwdParts, packOneTwo_sum]; omega
    exact ⟨mkPartition (noOneTwoFwdParts p.1) (packOneTwo_pos hgt2) hsum, by
      rw [mem_bothOneTwoSet_iff, mem_starOneTwoSet_iff, isStarOneTwoPartition_iff]
      simp only [mkPartition_parts, ← Multiset.count_pos, noOneTwoFwdParts,
        packOneTwo_count_one hgt2, packOneTwo_count_two hgt2]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rintro ⟨_, h3 | ⟨_, b, hb, h2b, _, hblt⟩⟩
      · omega
      · rw [Multiset.count_pos, mem_packOneTwo_gt_two h2b] at hb
        have := (hgt b hb).1; omega⟩
  invFun μ := by
    have hμ := mem_bothOneTwoSet_iff.mp μ.2.1
    have hc1 : 1 ≤ μ.1.parts.count 1 := Multiset.count_pos.mpr hμ.1
    have hc2 : 1 ≤ μ.1.parts.count 2 := Multiset.count_pos.mpr hμ.2
    have hpos : ∀ x ∈ noOneTwoInvParts μ.1, 0 < x := fun x hx ↦ by
      simp only [noOneTwoInvParts, Multiset.mem_cons, Multiset.mem_filter] at hx
      rcases hx with rfl | ⟨hx', _⟩ <;> [omega; exact μ.1.parts_pos hx']
    have hsum : (noOneTwoInvParts μ.1).sum = n := by
      rw [noOneTwoInvParts, Multiset.sum_cons]; have := sum_ones_twos_gt_two μ.1; omega
    exact ⟨mkPartition (noOneTwoInvParts μ.1) hpos hsum, by
      simp [mem_noOneTwoSet_iff, noOneTwoInvParts]; omega⟩
  left_inv p := by
    ext1; apply Nat.Partition.ext
    obtain ⟨ha3, ha_mem, hgt⟩ := smallestPart_ge_three_of_noOneTwo hn p.2
    have hgt2 : ∀ z ∈ p.1.parts.erase p.1.smallestPart, 2 < z := fun z hz ↦ (hgt z hz).2
    simp only [mkPartition_parts, noOneTwoInvParts, noOneTwoFwdParts,
      packOneTwo_count_one hgt2, packOneTwo_count_two hgt2, packOneTwo_filter_gt_two _ _ hgt2]
    rw [show 2 - p.1.smallestPart % 2 +
        2 * ((p.1.smallestPart - (2 - p.1.smallestPart % 2)) / 2) = p.1.smallestPart by omega,
      Multiset.cons_erase ha_mem]
  right_inv μ := by
    ext1; apply Nat.Partition.ext
    have hμ := mem_bothOneTwoSet_iff.mp μ.2.1
    have hnot := mt (isStarOneTwoPartition_iff_minPartGt.mpr) (mt mem_starOneTwoSet_iff.mpr μ.2.2)
    have hc1 : 1 ≤ μ.1.parts.count 1 := Multiset.count_pos.mpr hμ.1
    have hc2 : 1 ≤ μ.1.parts.count 2 := Multiset.count_pos.mpr hμ.2
    have hc12 : μ.1.parts.count 1 = 1 ∨ μ.1.parts.count 1 = 2 := by
      by_contra h; exact hnot ⟨hμ.2, Or.inl (by omega)⟩
    set a := μ.1.parts.count 1 + 2 * μ.1.parts.count 2
    have hsm : ∀ (hpos : ∀ x ∈ noOneTwoInvParts μ.1, 0 < x)
        (hsum : (noOneTwoInvParts μ.1).sum = n),
        (mkPartition (noOneTwoInvParts μ.1) hpos hsum).smallestPart = a := by
      intro hpos hsum
      rw [Nat.Partition.smallestPart_eq_iff (by omega : 0 < a)]
      simp only [mkPartition_parts, noOneTwoInvParts, Multiset.mem_cons, Multiset.mem_filter,
        a, true_or, true_and]
      rintro z (rfl | ⟨hz, h2z⟩)
      · exact le_rfl
      · obtain ⟨hgt, _, hle⟩ := minPartGt_gt_of_mem hz h2z
        have : ¬ minPartGt 2 μ.1 < a := fun hlt ↦ hnot ⟨hμ.2, Or.inr ⟨hc12, hgt, hlt⟩⟩
        omega
    change noOneTwoFwdParts (mkPartition (noOneTwoInvParts μ.1) _ _) = μ.1.parts
    rw [noOneTwoFwdParts, hsm, mkPartition_parts]
    simp only [noOneTwoInvParts, a, Multiset.erase_cons_head]
    rw [show 2 - a % 2 = μ.1.parts.count 1 by omega,
      show (a - μ.1.parts.count 1) / 2 = μ.1.parts.count 2 by omega, packOneTwo_self]

private theorem card_bothOneTwoSet_sub_noOneTwoSet {n : ℕ} (hn : 1 ≤ n) :
    (#(bothOneTwoSet n) : ℤ) - (#(noOneTwoSet n) : ℤ) = (#(starOneTwoSet n) : ℤ) := by
  have hsub : starOneTwoSet n ⊆ bothOneTwoSet n := fun μ hμ ↦ by
    rw [mem_starOneTwoSet_iff, isStarOneTwoPartition_iff] at hμ
    rw [mem_bothOneTwoSet_iff, ← Multiset.count_pos]
    rcases hμ with ⟨h2, h3 | ⟨hc1, _⟩⟩ <;> exact ⟨by omega, h2⟩
  have hcard : #(noOneTwoSet n) = #{μ ∈ bothOneTwoSet n | μ ∉ starOneTwoSet n} := by
    rw [← Fintype.card_coe, Fintype.card_congr (noOneTwoEquivBothComplStar hn),
      card_subtype_mem_filter]
  have hflt : ({μ ∈ bothOneTwoSet n | μ ∈ starOneTwoSet n} : Finset n.Partition) =
      starOneTwoSet n := by ext μ; simpa using fun h ↦ hsub h
  have hsplit := card_filter_add_not (bothOneTwoSet n) (· ∈ starOneTwoSet n)
  rw [hflt, ← hcard] at hsplit; omega

private def starFwdParts {n : ℕ} (μ : n.Partition) : Multiset ℕ :=
  if 3 ≤ μ.parts.count 1 then
    packOneTwo (μ.parts.count 1 - 2) (μ.parts.count 2 + 1) (μ.parts.filter (2 < ·))
  else
    let b := minPartGt 2 μ
    packOneTwo (μ.parts.count 1 + 2 * μ.parts.count 2 - b) 0 (b ::ₘ μ.parts.filter (2 < ·))

private def starInvParts {n : ℕ} (p : n.Partition) : Multiset ℕ :=
  if 2 ∈ p.parts then
    packOneTwo (p.parts.count 1 + 2) (p.parts.count 2 - 1) (p.parts.filter (2 < ·))
  else
    let b := minPartGt 1 p
    let s := p.parts.count 1 + b
    let r := 2 - s % 2
    packOneTwo r ((s - r) / 2) ((p.parts.filter (2 < ·)).erase b)

private theorem starFwd_valid {n : ℕ} {μ : n.Partition} (hμ : μ ∈ starOneTwoSet n) :
    (∀ x ∈ starFwdParts μ, 0 < x) ∧ (starFwdParts μ).sum = n ∧
      ∀ hpos hsum, mkPartition (starFwdParts μ) hpos hsum ∈ xiaZhaoSet 1 n := by
  rw [mem_starOneTwoSet_iff, isStarOneTwoPartition_iff_minPartGt] at hμ
  have hc2 : 1 ≤ μ.parts.count 2 := Multiset.count_pos.mpr hμ.1
  have htot := sum_ones_twos_gt_two μ
  have hflt_gt : ∀ x ∈ μ.parts.filter (2 < ·), 2 < x := fun _ hx ↦ (Multiset.mem_filter.mp hx).2
  by_cases h3 : 3 ≤ μ.parts.count 1
  · refine ⟨by simp only [starFwdParts, h3, ↓reduceIte]; exact packOneTwo_pos hflt_gt,
      by simp only [starFwdParts, h3, ↓reduceIte, packOneTwo_sum]; omega, fun hpos hsum ↦ ?_⟩
    rw [mem_xiaZhaoSet_iff, isXiaZhaoPartition_iff]
    simp only [mkPartition_parts, starFwdParts, h3, ↓reduceIte]
    refine ⟨fun i hi1 hile ↦ ?_, 2, ?_, by omega, fun _ _ h1z ↦ by omega, ?_⟩
    · have : i = 1 := by omega
      subst this; rw [← Multiset.count_pos, packOneTwo_count_one hflt_gt]; omega
    · rw [← Multiset.count_pos, packOneTwo_count_two hflt_gt]; omega
    · rw [packOneTwo_count_two hflt_gt]; omega
  · obtain ⟨hc12, h2b, hblt⟩ := hμ.2.resolve_left h3
    obtain ⟨hb_mem, hb_min⟩ := (minPartGt_eq_iff h2b).mp rfl
    have hcons_gt : ∀ x ∈ minPartGt 2 μ ::ₘ μ.parts.filter (2 < ·), 2 < x := fun x hx ↦ by
      rcases Multiset.mem_cons.mp hx with rfl | hx' <;> [exact h2b; exact hflt_gt x hx']
    refine ⟨by simp only [starFwdParts, h3, ↓reduceIte]; exact packOneTwo_pos hcons_gt,
      by simp only [starFwdParts, h3, ↓reduceIte, packOneTwo_sum, Multiset.sum_cons]; omega,
      fun hpos hsum ↦ ?_⟩
    rw [mem_xiaZhaoSet_iff, isXiaZhaoPartition_iff]
    simp only [mkPartition_parts, starFwdParts, h3, ↓reduceIte]
    refine ⟨fun i hi1 hile ↦ ?_, minPartGt 2 μ,
      (mem_packOneTwo_gt_two h2b).mpr (Multiset.mem_cons_self _ _), by omega,
      fun z hz h1z ↦ ?_, ?_⟩
    · have : i = 1 := by omega
      subst this; rw [← Multiset.count_pos, packOneTwo_count_one hcons_gt]; omega
    · have hne2 : z ≠ 2 := fun h ↦ by
        have := Multiset.count_pos.mpr (h ▸ hz); rw [packOneTwo_count_two hcons_gt] at this; omega
      rw [mem_packOneTwo_gt_two (by omega : 2 < z), Multiset.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact le_rfl
      · exact hb_min z (Multiset.mem_of_mem_filter hz') (by omega)
    · have hbcnt : 1 ≤ μ.parts.count (minPartGt 2 μ) := Multiset.count_pos.mpr hb_mem
      have hb1 : (1 : ℕ) ≠ minPartGt 2 μ := by omega
      have hb2 : (2 : ℕ) ≠ minPartGt 2 μ := by omega
      simp only [packOneTwo, Multiset.count_add, Multiset.count_replicate, hb1, hb2, ↓reduceIte,
        Multiset.count_cons_self, Multiset.count_filter, h2b]
      omega

private theorem starInv_valid {n : ℕ} {p : n.Partition} (hp : p ∈ xiaZhaoSet 1 n) :
    (∀ x ∈ starInvParts p, 0 < x) ∧ (starInvParts p).sum = n ∧
      ∀ hpos hsum, mkPartition (starInvParts p) hpos hsum ∈ starOneTwoSet n := by
  obtain ⟨h1mem, h1gt, hcnt⟩ := isXiaZhaoPartition_iff_minPartGt.mp (mem_xiaZhaoSet_iff.mp hp)
  have hc1 : 1 ≤ p.parts.count 1 := Multiset.count_pos.mpr (h1mem 1 le_rfl le_rfl)
  have htot := sum_ones_twos_gt_two p
  have hflt_gt : ∀ x ∈ p.parts.filter (2 < ·), 2 < x := fun _ hx ↦ (Multiset.mem_filter.mp hx).2
  by_cases h2 : 2 ∈ p.parts
  · have hc2 : 2 ≤ p.parts.count 2 := by
      have hmin2 : minPartGt 1 p = 2 :=
        (minPartGt_eq_iff (by omega)).mpr ⟨h2, fun _ _ h1z ↦ by omega⟩
      rwa [hmin2] at hcnt
    refine ⟨by simp only [starInvParts, h2, ↓reduceIte]; exact packOneTwo_pos hflt_gt,
      by simp only [starInvParts, h2, ↓reduceIte, packOneTwo_sum]; omega, fun hpos hsum ↦ ?_⟩
    rw [mem_starOneTwoSet_iff, isStarOneTwoPartition_iff]
    simp only [mkPartition_parts, starInvParts, h2, ↓reduceIte, ← Multiset.count_pos,
      packOneTwo_count_one hflt_gt, packOneTwo_count_two hflt_gt]
    exact ⟨by omega, Or.inl (by omega)⟩
  · obtain ⟨hb_mem, hb_min⟩ := (minPartGt_eq_iff h1gt).mp rfl
    have h2b : 2 < minPartGt 1 p := by
      have : minPartGt 1 p ≠ 2 := fun heq ↦ h2 (heq ▸ hb_mem); omega
    have hc2_zero : p.parts.count 2 = 0 := Multiset.count_eq_zero.mpr h2
    have hb_flt : minPartGt 1 p ∈ p.parts.filter (2 < ·) := Multiset.mem_filter.mpr ⟨hb_mem, h2b⟩
    have her_gt : ∀ x ∈ (p.parts.filter (2 < ·)).erase (minPartGt 1 p), 2 < x :=
      fun x hx ↦ hflt_gt x (Multiset.mem_of_le (Multiset.erase_le _ _) hx)
    have her_sum : minPartGt 1 p + ((p.parts.filter (2 < ·)).erase (minPartGt 1 p)).sum =
        (p.parts.filter (2 < ·)).sum := by
      simpa using congrArg Multiset.sum (Multiset.cons_erase hb_flt)
    refine ⟨by simp only [starInvParts, h2, ↓reduceIte]; exact packOneTwo_pos her_gt,
      by simp only [starInvParts, h2, ↓reduceIte, packOneTwo_sum]; omega, fun hpos hsum ↦ ?_⟩
    rw [mem_starOneTwoSet_iff, isStarOneTwoPartition_iff]
    simp only [mkPartition_parts, starInvParts, h2, ↓reduceIte]
    have hc1' := packOneTwo_count_one (a := 2 - (p.parts.count 1 + minPartGt 1 p) % 2)
      (b := (p.parts.count 1 + minPartGt 1 p - (2 - (p.parts.count 1 + minPartGt 1 p) % 2)) / 2)
      her_gt
    have hc2' := packOneTwo_count_two (a := 2 - (p.parts.count 1 + minPartGt 1 p) % 2)
      (b := (p.parts.count 1 + minPartGt 1 p - (2 - (p.parts.count 1 + minPartGt 1 p) % 2)) / 2)
      her_gt
    refine ⟨by rw [← Multiset.count_pos, hc2']; omega,
      Or.inr ⟨by rw [hc1']; omega, minPartGt 1 p, ?_, h2b, fun z hz h2z ↦ ?_,
        by rw [hc1', hc2']; omega⟩⟩
    · simp only [mem_packOneTwo_gt_two h2b, ← Multiset.count_pos, Multiset.count_erase_self,
        Multiset.count_filter, h2b, ↓reduceIte]; omega
    · rw [mem_packOneTwo_gt_two h2z] at hz
      exact hb_min z (Multiset.mem_of_mem_filter (Multiset.mem_of_le (Multiset.erase_le _ _) hz))
        (by omega)

/-- Explicit bijection $f : \mathcal{P}^*_{1,2}(n) \simeq \widetilde{\mathcal{P}}_1(n)$: in
case (i) ($3 \le \mu_1$), two ones become one two; in case (ii), all ones and twos (sum $s > b$)
become one copy of the smallest part $b > 2$ and $s - b$ ones. -/
def starOneTwoEquivXiaZhaoOne (n : ℕ) : starOneTwoSet n ≃ xiaZhaoSet 1 n where
  toFun μ :=
    ⟨mkPartition (starFwdParts μ.1) (starFwd_valid μ.2).1 (starFwd_valid μ.2).2.1,
      (starFwd_valid μ.2).2.2 _ _⟩
  invFun p :=
    ⟨mkPartition (starInvParts p.1) (starInv_valid p.2).1 (starInv_valid p.2).2.1,
      (starInv_valid p.2).2.2 _ _⟩
  left_inv μ := by
    ext1; apply Nat.Partition.ext
    have hμ := isStarOneTwoPartition_iff_minPartGt.mp (mem_starOneTwoSet_iff.mp μ.2)
    have hc2 : 1 ≤ μ.1.parts.count 2 := Multiset.count_pos.mpr hμ.1
    have hflt_gt : ∀ x ∈ μ.1.parts.filter (2 < ·), 2 < x := fun _ hx ↦ (Multiset.mem_filter.mp hx).2
    by_cases h3 : 3 ≤ μ.1.parts.count 1
    · have h2_in : 2 ∈ starFwdParts μ.1 := by
        simp only [starFwdParts, h3, ↓reduceIte, ← Multiset.count_pos,
          packOneTwo_count_two hflt_gt]; omega
      simp only [mkPartition_parts, starInvParts, h2_in, ↓reduceIte]
      simp only [starFwdParts, h3, ↓reduceIte, packOneTwo_count_one hflt_gt,
        packOneTwo_count_two hflt_gt, packOneTwo_filter_gt_two _ _ hflt_gt, Nat.add_sub_cancel,
        Nat.sub_add_cancel (by omega : 2 ≤ μ.1.parts.count 1), packOneTwo_self]
    · obtain ⟨hc12, h2b, hblt⟩ := hμ.2.resolve_left h3
      obtain ⟨_, hb_min⟩ := (minPartGt_eq_iff h2b).mp rfl
      have hcons_gt : ∀ x ∈ minPartGt 2 μ.1 ::ₘ μ.1.parts.filter (2 < ·), 2 < x := fun x hx ↦ by
        rcases Multiset.mem_cons.mp hx with rfl | hx' <;> [exact h2b; exact hflt_gt x hx']
      have h2_not : 2 ∉ starFwdParts μ.1 := by
        simp only [starFwdParts, h3, ↓reduceIte, ← Multiset.count_pos]
        rw [packOneTwo_count_two hcons_gt]; omega
      have hmin_eq : ∀ (hpos : ∀ x ∈ starFwdParts μ.1, 0 < x) (hsum : (starFwdParts μ.1).sum = n),
          minPartGt 1 (mkPartition (starFwdParts μ.1) hpos hsum) = minPartGt 2 μ.1 := by
        intro hpos hsum
        rw [minPartGt_eq_iff (by omega : 1 < minPartGt 2 μ.1)]
        refine ⟨by simp [starFwdParts, h3, mem_packOneTwo_gt_two h2b], fun z hz h1z ↦ ?_⟩
        rw [mkPartition_parts] at hz
        have h2z : 2 < z := by have : z ≠ 2 := fun h ↦ h2_not (h ▸ hz); omega
        simp only [starFwdParts, h3, ↓reduceIte, mem_packOneTwo_gt_two h2z, Multiset.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact le_rfl
        · exact hb_min z (Multiset.mem_of_mem_filter hz') h2z
      simp only [mkPartition_parts, starInvParts, h2_not, ↓reduceIte, hmin_eq]
      simp only [starFwdParts, h3, ↓reduceIte, packOneTwo_count_one hcons_gt,
        packOneTwo_filter_gt_two _ _ hcons_gt, Multiset.erase_cons_head]
      rw [show μ.1.parts.count 1 + 2 * μ.1.parts.count 2 - minPartGt 2 μ.1 + minPartGt 2 μ.1 =
          μ.1.parts.count 1 + 2 * μ.1.parts.count 2 by omega,
        show 2 - (μ.1.parts.count 1 + 2 * μ.1.parts.count 2) % 2 = μ.1.parts.count 1 by omega,
        show (μ.1.parts.count 1 + 2 * μ.1.parts.count 2 - μ.1.parts.count 1) / 2 =
          μ.1.parts.count 2 by omega, packOneTwo_self]
  right_inv p := by
    ext1; apply Nat.Partition.ext
    obtain ⟨h1mem, h1gt, hcnt⟩ := isXiaZhaoPartition_iff_minPartGt.mp (mem_xiaZhaoSet_iff.mp p.2)
    have hc1 : 1 ≤ p.1.parts.count 1 := Multiset.count_pos.mpr (h1mem 1 le_rfl le_rfl)
    have hflt_gt : ∀ x ∈ p.1.parts.filter (2 < ·), 2 < x := fun _ hx ↦ (Multiset.mem_filter.mp hx).2
    by_cases h2 : 2 ∈ p.1.parts
    · have hc2 : 2 ≤ p.1.parts.count 2 := by
        have hmin2 : minPartGt 1 p.1 = 2 :=
          (minPartGt_eq_iff (by omega)).mpr ⟨h2, fun _ _ h1z ↦ by omega⟩
        rwa [hmin2] at hcnt
      have h3 : 3 ≤ (starInvParts p.1).count 1 := by
        simp only [starInvParts, h2, ↓reduceIte, packOneTwo_count_one hflt_gt]; omega
      simp only [mkPartition_parts, starFwdParts, h3, ↓reduceIte]
      simp only [starInvParts, h2, ↓reduceIte, packOneTwo_count_one hflt_gt,
        packOneTwo_count_two hflt_gt, packOneTwo_filter_gt_two _ _ hflt_gt, Nat.add_sub_cancel,
        Nat.sub_add_cancel (by omega : 1 ≤ p.1.parts.count 2), packOneTwo_self]
    · obtain ⟨hb_mem, hb_min⟩ := (minPartGt_eq_iff h1gt).mp rfl
      have h2b : 2 < minPartGt 1 p.1 := by
        have : minPartGt 1 p.1 ≠ 2 := fun heq ↦ h2 (heq ▸ hb_mem); omega
      have hc2_zero : p.1.parts.count 2 = 0 := Multiset.count_eq_zero.mpr h2
      have hb_flt : minPartGt 1 p.1 ∈ p.1.parts.filter (2 < ·) :=
        Multiset.mem_filter.mpr ⟨hb_mem, h2b⟩
      have her_gt : ∀ x ∈ (p.1.parts.filter (2 < ·)).erase (minPartGt 1 p.1), 2 < x :=
        fun x hx ↦ hflt_gt x (Multiset.mem_of_le (Multiset.erase_le _ _) hx)
      have hn3 : ¬ 3 ≤ (starInvParts p.1).count 1 := by
        simp only [starInvParts, h2, ↓reduceIte]; rw [packOneTwo_count_one her_gt]; omega
      have hmin_eq : ∀ (hpos : ∀ x ∈ starInvParts p.1, 0 < x) (hsum : (starInvParts p.1).sum = n),
          minPartGt 2 (mkPartition (starInvParts p.1) hpos hsum) = minPartGt 1 p.1 := by
        intro hpos hsum; rw [minPartGt_eq_iff h2b]
        refine ⟨?_, fun z hz h2z ↦ ?_⟩
        · simp only [mkPartition_parts, starInvParts, h2, ↓reduceIte, mem_packOneTwo_gt_two h2b,
            ← Multiset.count_pos, Multiset.count_erase_self, Multiset.count_filter, h2b]; omega
        · simp only [mkPartition_parts, starInvParts, h2, ↓reduceIte,
            mem_packOneTwo_gt_two h2z] at hz
          exact hb_min z
            (Multiset.mem_of_mem_filter (Multiset.mem_of_le (Multiset.erase_le _ _) hz)) (by omega)
      simp only [mkPartition_parts, starFwdParts, hn3, ↓reduceIte, hmin_eq]
      simp only [starInvParts, h2, ↓reduceIte, packOneTwo_count_one her_gt,
        packOneTwo_count_two her_gt, packOneTwo_filter_gt_two _ _ her_gt,
        Multiset.cons_erase hb_flt]
      rw [show 2 - (p.1.parts.count 1 + minPartGt 1 p.1) % 2 +
            2 * ((p.1.parts.count 1 + minPartGt 1 p.1 -
              (2 - (p.1.parts.count 1 + minPartGt 1 p.1) % 2)) / 2) - minPartGt 1 p.1 =
          p.1.parts.count 1 by omega, ← hc2_zero, packOneTwo_self]

private theorem starOneTwoEquivXiaZhaoOne_apply_parts {n : ℕ} (μ : starOneTwoSet n) :
    (starOneTwoEquivXiaZhaoOne n μ).1.parts = starFwdParts μ.1 := rfl

/-- Base-case identity $p(n - 1) + p(n - 2) - p(n) = \widetilde{P}_1(n)$ for all $n \ge 1$. -/
theorem xiaZhaoCount_one_eq {n : ℕ} (hn : 1 ≤ n) :
    Int.extendZero (fun r ↦ (Fintype.card r.Partition : ℤ)) ((n : ℤ) - 1) +
      Int.extendZero (fun r ↦ (Fintype.card r.Partition : ℤ)) ((n : ℤ) - 2) -
      (Fintype.card n.Partition : ℤ) =
      (xiaZhaoCount 1 n : ℤ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [show ((1 : ℕ) : ℤ) - 1 = 0 by ring, Int.extendZero_zero,
      Int.extendZero_of_neg _ (by omega : ((1 : ℕ) : ℤ) - 2 < 0),
      Fintype.card_unique, Fintype.card_unique]
    have hx1 : xiaZhaoCount 1 1 = 0 := by
      rw [xiaZhaoCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases isXiaZhaoPartition_iff.mp (mem_xiaZhaoSet_iff.mp hp) with ⟨_, y, hy, _, _⟩
      have := p.le_of_mem_parts hy; omega
    simp [hx1]
  · rw [bothOneTwo_sub_noOneTwo_eq (by omega), card_bothOneTwoSet_sub_noOneTwoSet hn,
      xiaZhaoCount_def]
    exact_mod_cast (by
      rw [← Fintype.card_coe (starOneTwoSet n), ← Fintype.card_coe (xiaZhaoSet 1 n)]
      exact Fintype.card_congr (starOneTwoEquivXiaZhaoOne n) :
        #(starOneTwoSet n) = #(xiaZhaoSet 1 n))

/-! ### Inductive step $k \ge 2$: disjoint-union bijection $g$ and Eq.  -/

private theorem staircase_add_replicate_le_of_xiaZhao {m r y n : ℕ} {μ : n.Partition}
    (hall : ∀ i, 1 ≤ i → i ≤ m → i ∈ μ.parts) (hmy : m < y) (hcnt : r ≤ μ.parts.count y) :
    staircase m + Multiset.replicate r y ≤ μ.parts := by
  rw [Multiset.le_iff_count]; intro x
  rw [Multiset.count_add, count_staircase, Multiset.count_replicate]
  by_cases h1 : 1 ≤ x ∧ x ≤ m
  · have hne : y ≠ x := by omega
    simp only [h1, hne, ↓reduceIte, add_zero]; exact Multiset.count_pos.mpr (hall x h1.1 h1.2)
  · by_cases h2 : y = x
    · subst h2; simp [h1, hcnt]
    · simp [h1, h2]

private theorem mem_xiaZhaoSet_pred_and_mem_iff {k n : ℕ} (hk : 2 ≤ k) {μ : n.Partition} :
    μ ∈ xiaZhaoSet (k - 1) n ∧ k ∈ μ.parts ↔
      staircase (k - 1) + Multiset.replicate k k ≤ μ.parts := by
  rw [mem_xiaZhaoSet_iff, isXiaZhaoPartition_iff_minPartGt]
  constructor
  · rintro ⟨⟨hall, _, hcnt⟩, hkmem⟩
    have hmin : minPartGt (k - 1) μ = k :=
      (minPartGt_eq_iff (by omega)).mpr ⟨hkmem, fun _ _ hz ↦ by omega⟩
    exact staircase_add_replicate_le_of_xiaZhao hall (by omega) (by rw [← hmin]; omega)
  · intro hle
    rw [Multiset.le_iff_count] at hle
    have hall : ∀ i, 1 ≤ i → i ≤ k - 1 → i ∈ μ.parts := fun i hi1 hik ↦ by
      have h := hle i
      rw [Multiset.count_add, count_staircase] at h
      simp only [hi1, hik, and_self, ↓reduceIte] at h
      exact Multiset.count_pos.mp (by omega)
    have hkcnt : k ≤ μ.parts.count k := by
      have h := hle k
      rw [Multiset.count_add, count_staircase, Multiset.count_replicate] at h
      simp only [show ¬ (1 ≤ k ∧ k ≤ k - 1) by omega, ↓reduceIte, zero_add] at h
      exact h
    have hkmem : k ∈ μ.parts := Multiset.count_pos.mp (by omega)
    have hmin : minPartGt (k - 1) μ = k :=
      (minPartGt_eq_iff (by omega)).mpr ⟨hkmem, fun _ _ hz ↦ by omega⟩
    exact ⟨⟨hall, by omega, by rw [hmin]; omega⟩, hkmem⟩

/-- Below $k(3k - 1)/2$, no partition in $\widetilde{\mathcal{P}}_{k-1}(n)$ contains $k$ as a
part. -/
theorem filter_mem_xiaZhaoSet_pred_eq_empty {k n : ℕ} (hk : 2 ≤ k)
    (hn : n < k * (3 * k - 1) / 2) :
    ({μ ∈ xiaZhaoSet (k - 1) n | k ∈ μ.parts} : Finset n.Partition) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro μ hμ
  rw [Finset.mem_filter, mem_xiaZhaoSet_pred_and_mem_iff hk, Multiset.le_iff_exists_add] at hμ
  rcases hμ with ⟨t, ht⟩
  have hsum := congrArg Multiset.sum ht
  rw [μ.parts_sum, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
    sum_staircase_pred_add_sq (by omega)] at hsum
  omega

/-- Explicit bijection for $k \ge 2$ and $n \ge k(3k - 1)/2$: inserting parts $1, \ldots, k - 1$
and $k$ copies of $k$ gives $\mathcal{P}(n - k(3k - 1)/2) \simeq \{\mu \in
\widetilde{\mathcal{P}}_{k-1}(n) \mid k \in \mu\}$. -/
def xiaZhaoCaseIIaEquiv {k n : ℕ} (hk : 2 ≤ k) (hn : k * (3 * k - 1) / 2 ≤ n) :
    (n - k * (3 * k - 1) / 2).Partition ≃
      {μ : n.Partition // μ ∈ xiaZhaoSet (k - 1) n ∧ k ∈ μ.parts} where
  toFun p :=
    ⟨mkPartition (p.parts + (staircase (k - 1) + Multiset.replicate k k))
      (fun x hx ↦ by
        simp only [Multiset.mem_add, mem_staircase, Multiset.mem_replicate] at hx
        rcases hx with hx' | ⟨h1, _⟩ | ⟨_, rfl⟩ <;> [exact p.parts_pos hx'; omega; omega])
      (by
        rw [Multiset.sum_add, p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
          sum_staircase_pred_add_sq (by omega), Nat.sub_add_cancel hn]),
      (mem_xiaZhaoSet_pred_and_mem_iff hk).mpr (Multiset.le_add_left _ _)⟩
  invFun μ :=
    mkPartition (μ.1.parts - (staircase (k - 1) + Multiset.replicate k k))
      (fun x hx ↦ μ.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx))
      (by
        have hadd := congrArg Multiset.sum
          (Multiset.sub_add_cancel ((mem_xiaZhaoSet_pred_and_mem_iff hk).mp μ.2))
        rw [μ.1.parts_sum, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate,
          smul_eq_mul, sum_staircase_pred_add_sq (by omega)] at hadd
        omega)
  left_inv p := Nat.Partition.ext Multiset.add_sub_cancel_right
  right_inv μ := Subtype.ext (Nat.Partition.ext
    (Multiset.sub_add_cancel ((mem_xiaZhaoSet_pred_and_mem_iff hk).mp μ.2)))

/-- Below $k(3k + 1)/2$, no partition in $\widetilde{\mathcal{P}}_{k-1}(n)$ omits $k$. -/
theorem filter_notMem_xiaZhaoSet_pred_eq_empty {k n : ℕ} (hk : 2 ≤ k)
    (hn : n < k * (3 * k + 1) / 2) :
    ({μ ∈ xiaZhaoSet (k - 1) n | k ∉ μ.parts} : Finset n.Partition) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro μ hμ
  rw [Finset.mem_filter, mem_xiaZhaoSet_iff, isXiaZhaoPartition_iff_minPartGt] at hμ
  rcases hμ with ⟨⟨hall, hgt, hcnt⟩, hnotk⟩
  have hky : k + 1 ≤ minPartGt (k - 1) μ := by
    have : minPartGt (k - 1) μ ≠ k := fun heq ↦ hnotk (heq ▸ ((minPartGt_eq_iff hgt).mp rfl).1)
    omega
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp
    (staircase_add_replicate_le_of_xiaZhao hall hgt (by omega : k ≤ _))
  have hsum := congrArg Multiset.sum ht
  rw [μ.parts_sum, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hbase := sum_staircase_pred_add_mul_succ (by omega : 1 ≤ k)
  have hmul : k * (k + 1) ≤ k * minPartGt (k - 1) μ := Nat.mul_le_mul_left k hky
  omega

/-- Below $k(3k + 1)/2$, the Xia–Zhao partition set $\widetilde{\mathcal{P}}_k(n)$ is empty. -/
theorem xiaZhaoSet_eq_empty_of_lt {k n : ℕ} (hk : 1 ≤ k) (hn : n < k * (3 * k + 1) / 2) :
    xiaZhaoSet k n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro μ hμ
  obtain ⟨hall, hgt, hcnt⟩ := isXiaZhaoPartition_iff_minPartGt.mp (mem_xiaZhaoSet_iff.mp hμ)
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp
    (staircase_add_replicate_le_of_xiaZhao hall hgt hcnt)
  have hsum := congrArg Multiset.sum ht
  rw [μ.parts_sum, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
    sum_staircase] at hsum
  have h2A := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have h2Q := two_mul_pent_add k
  have hmul : (k + 1) * (k + 1) ≤ (k + 1) * minPartGt k μ :=
    Nat.mul_le_mul_left (k + 1) (by omega)
  have : k * (k + 1) + 2 * ((k + 1) * minPartGt k μ) ≤ 2 * n := by omega
  nlinarith

private def targetPart (k : ℕ) {m : ℕ} (p : m.Partition) : ℕ :=
  if k < minPartGt k p ∧ minPartGt k p ≤ k + p.parts.count k then
    minPartGt k p
  else
    k + p.parts.count k + 1

private def caseOneTwoFwdParts (k : ℕ) {m : ℕ} (p : m.Partition) : Multiset ℕ :=
  let x := targetPart k p
  p.parts.filter (· ≠ k) + staircase (k - 1) +
    Multiset.replicate (k + p.parts.count k + 1 - x) k + Multiset.replicate k x

private def caseOneTwoInvParts (k : ℕ) {n : ℕ} (μ : n.Partition) : Multiset ℕ :=
  let y := minPartGt k μ
  (μ.parts - (staircase (k - 1) + Multiset.replicate k y)) + Multiset.replicate (y - k - 1) k

private theorem targetPart_bounds {k m : ℕ} (p : m.Partition) :
    k < targetPart k p ∧ targetPart k p ≤ k + p.parts.count k + 1 ∧
      ∀ z ∈ p.parts, k < z → targetPart k p ≤ z := by
  by_cases h2 : k < minPartGt k p ∧ minPartGt k p ≤ k + p.parts.count k
  · rw [show targetPart k p = minPartGt k p by simp [targetPart, h2]]
    exact ⟨h2.1, by omega, ((minPartGt_eq_iff h2.1).mp rfl).2⟩
  · rw [show targetPart k p = k + p.parts.count k + 1 by simp [targetPart, h2]]
    refine ⟨by omega, le_rfl, fun z hz hkz ↦ ?_⟩
    obtain ⟨hgt, _, hle⟩ := minPartGt_gt_of_mem hz hkz
    have : ¬ minPartGt k p ≤ k + p.parts.count k := fun h ↦ h2 ⟨hgt, h⟩
    omega

private theorem caseOneTwoFwd_valid {k n : ℕ} (hk : 2 ≤ k) (hn : k * (3 * k + 1) / 2 ≤ n)
    (p : (n - k * (3 * k + 1) / 2).Partition) :
    (∀ z ∈ caseOneTwoFwdParts k p, 0 < z) ∧ (caseOneTwoFwdParts k p).sum = n := by
  obtain ⟨hkx, hxle, _⟩ := targetPart_bounds (k := k) p
  have hp_split : (p.parts.filter (· ≠ k)).sum + p.parts.count k * k =
      n - k * (3 * k + 1) / 2 := by
    have heq : p.parts.filter (· ≠ k) + Multiset.replicate (p.parts.count k) k = p.parts := by
      ext z; simp only [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
      by_cases hzk : z = k <;> simp [hzk, Ne.symm]
    simpa [p.parts_sum, Multiset.sum_add, smul_eq_mul] using congrArg Multiset.sum heq
  have hQ := sum_staircase_pred_add_mul_succ (by omega : 1 ≤ k)
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · simp only [caseOneTwoFwdParts, Multiset.mem_add, Multiset.mem_filter, mem_staircase,
      Multiset.mem_replicate] at hz
    rcases hz with ((⟨hz', _⟩ | ⟨h1, _⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;>
      [exact p.parts_pos hz'; omega; omega; omega]
  · have hmul : (k + p.parts.count k + 1 - targetPart k p) * k + k * targetPart k p =
        p.parts.count k * k + k * (k + 1) := by
      have := Nat.sub_add_cancel hxle; nlinarith
    simp only [caseOneTwoFwdParts, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    linarith [Nat.sub_add_cancel hn]

private theorem minPartGt_caseOneTwoFwd {k n : ℕ} (hk : 2 ≤ k)
    (p : (n - k * (3 * k + 1) / 2).Partition) (hpos : ∀ z ∈ caseOneTwoFwdParts k p, 0 < z)
    (hsum : (caseOneTwoFwdParts k p).sum = n) :
    minPartGt k (mkPartition (caseOneTwoFwdParts k p) hpos hsum) = targetPart k p := by
  obtain ⟨hkx, _, hxmin⟩ := targetPart_bounds (k := k) p
  rw [minPartGt_eq_iff hkx]
  refine ⟨by
    simp only [mkPartition_parts, caseOneTwoFwdParts, Multiset.mem_add, Multiset.mem_replicate]
    exact Or.inr ⟨by omega, trivial⟩, fun z hz hkz ↦ ?_⟩
  simp only [mkPartition_parts, caseOneTwoFwdParts, Multiset.mem_add, Multiset.mem_filter,
    mem_staircase, Multiset.mem_replicate] at hz
  rcases hz with ((⟨hz', _⟩ | ⟨_, _⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;>
    [exact hxmin z hz' hkz; omega; omega; exact le_rfl]

private theorem caseOneTwoInv_count (k : ℕ) {n : ℕ} (μ : n.Partition) (z : ℕ) :
    (caseOneTwoInvParts k μ).count z =
      (μ.parts.count z -
        ((if 1 ≤ z ∧ z ≤ k - 1 then 1 else 0) + (if minPartGt k μ = z then k else 0))) +
        if k = z then minPartGt k μ - k - 1 else 0 := by
  simp [caseOneTwoInvParts, Multiset.count_add, Multiset.count_sub, count_staircase,
    Multiset.count_replicate]

private theorem caseOneTwoInv_valid {k n : ℕ} (hk : 2 ≤ k) (μ : n.Partition)
    (hall : ∀ i, 1 ≤ i → i ≤ k - 1 → i ∈ μ.parts)
    (hgt : k < minPartGt k μ) (hcnt : k ≤ μ.parts.count (minPartGt k μ)) :
    (∀ x ∈ caseOneTwoInvParts k μ, 0 < x) ∧
      (caseOneTwoInvParts k μ).sum = n - k * (3 * k + 1) / 2 := by
  have hle := staircase_add_replicate_le_of_xiaZhao hall (by omega) hcnt
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · simp only [caseOneTwoInvParts, Multiset.mem_add, Multiset.mem_replicate] at hx
    rcases hx with hx' | ⟨_, rfl⟩ <;>
      [exact μ.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx'); omega]
  · have hsub : (μ.parts - (staircase (k - 1) + Multiset.replicate k (minPartGt k μ))).sum +
        ((staircase (k - 1)).sum + k * minPartGt k μ) = n := by
      simpa [μ.parts_sum, Multiset.sum_add, smul_eq_mul] using
        congrArg Multiset.sum (Multiset.sub_add_cancel hle)
    have hbase := sum_staircase_pred_add_mul_succ (by omega : 1 ≤ k)
    have hmul : (minPartGt k μ - k - 1) * k + k * (k + 1) = k * minPartGt k μ := by
      have : (minPartGt k μ - k - 1) + (k + 1) = minPartGt k μ := by omega
      nlinarith
    simp only [caseOneTwoInvParts, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    omega

private theorem caseOneTwo_inv_of_inl {k n : ℕ} (hk : 2 ≤ k) {μ : n.Partition}
    (hμ : μ ∈ xiaZhaoSet (k - 1) n) (hnotk : k ∉ μ.parts) :
    (∀ i, 1 ≤ i → i ≤ k - 1 → i ∈ μ.parts) ∧
      k < minPartGt k μ ∧ k ≤ μ.parts.count (minPartGt k μ) := by
  obtain ⟨hall, hgt, hcnt⟩ := isXiaZhaoPartition_iff_minPartGt.mp (mem_xiaZhaoSet_iff.mp hμ)
  obtain ⟨hy_mem, hy_min⟩ := (minPartGt_eq_iff hgt).mp rfl
  have hky : k < minPartGt (k - 1) μ := by
    have : minPartGt (k - 1) μ ≠ k := fun heq ↦ hnotk (heq ▸ hy_mem); omega
  have heq : minPartGt k μ = minPartGt (k - 1) μ :=
    (minPartGt_eq_iff hky).mpr ⟨hy_mem, fun z hz hkz ↦ hy_min z hz (by omega)⟩
  exact ⟨hall, heq ▸ hky, by rw [heq]; omega⟩

private theorem caseOneTwo_round_parts {k n : ℕ} (hk : 2 ≤ k) (μ : n.Partition)
    (hall : ∀ i, 1 ≤ i → i ≤ k - 1 → i ∈ μ.parts)
    (hgt : k < minPartGt k μ) (hcnt : k ≤ μ.parts.count (minPartGt k μ))
    (hpos : ∀ x ∈ caseOneTwoInvParts k μ, 0 < x)
    (hsum : (caseOneTwoInvParts k μ).sum = n - k * (3 * k + 1) / 2)
    (htgt : targetPart k (mkPartition (caseOneTwoInvParts k μ) hpos hsum) = minPartGt k μ) :
    caseOneTwoFwdParts k (mkPartition (caseOneTwoInvParts k μ) hpos hsum) = μ.parts := by
  ext z
  have hp_mk : (caseOneTwoInvParts k μ).count k = μ.parts.count k + (minPartGt k μ - k - 1) := by
    rw [caseOneTwoInv_count]
    simp [show ¬ (1 ≤ k ∧ k ≤ k - 1) by omega, show minPartGt k μ ≠ k by omega]
  simp only [caseOneTwoFwdParts, htgt, mkPartition_parts, Multiset.count_add,
    Multiset.count_filter, count_staircase, Multiset.count_replicate, hp_mk]
  rw [show k + (μ.parts.count k + (minPartGt k μ - k - 1)) + 1 - minPartGt k μ =
      μ.parts.count k by omega, caseOneTwoInv_count]
  by_cases h1 : 1 ≤ z ∧ z ≤ k - 1
  · have hc1 : 1 ≤ μ.parts.count z := Multiset.count_pos.mpr (hall z h1.1 h1.2)
    simp [h1, show z ≠ k by omega, show k ≠ z by omega, show minPartGt k μ ≠ z by omega]; omega
  · by_cases hzk : z = k
    · simp [hzk, show ¬ (1 ≤ k ∧ k ≤ k - 1) by omega, show minPartGt k μ ≠ k by omega]
    · by_cases hzy : minPartGt k μ = z
      · have hcnt' : k ≤ μ.parts.count z := hzy ▸ hcnt
        simp [h1, hzk, Ne.symm hzk, hzy]; omega
      · simp [h1, hzk, Ne.symm hzk, hzy]

private def caseOneTwoFwd {k n : ℕ} (hk : 2 ≤ k) (hn : k * (3 * k + 1) / 2 ≤ n)
    (p : (n - k * (3 * k + 1) / 2).Partition) :
    {μ : n.Partition // μ ∈ xiaZhaoSet (k - 1) n ∧ k ∉ μ.parts} ⊕ xiaZhaoSet k n :=
  if h2 : k < minPartGt k p ∧ minPartGt k p ≤ k + p.parts.count k then
    Sum.inr ⟨mkPartition (caseOneTwoFwdParts k p)
      (caseOneTwoFwd_valid hk hn p).1 (caseOneTwoFwd_valid hk hn p).2, by
      have htgt : targetPart k p = minPartGt k p := by simp [targetPart, h2]
      have hmin := (minPartGt_caseOneTwoFwd hk p
        (caseOneTwoFwd_valid hk hn p).1 (caseOneTwoFwd_valid hk hn p).2).trans htgt
      rw [mem_xiaZhaoSet_iff, isXiaZhaoPartition_iff_minPartGt, hmin]
      refine ⟨fun i hi1 hik ↦ ?_, h2.1, ?_⟩
      · simp only [mkPartition_parts, caseOneTwoFwdParts, htgt, Multiset.mem_add,
          mem_staircase, Multiset.mem_replicate]
        rcases eq_or_lt_of_le hik with hik_eq | hlt
        · exact Or.inl (Or.inr ⟨by omega, hik_eq⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hi1, by omega⟩))
      · have hxcnt : 1 ≤ p.parts.count (minPartGt k p) :=
          Multiset.count_pos.mpr ((minPartGt_eq_iff h2.1).mp rfl).1
        simp only [mkPartition_parts, caseOneTwoFwdParts, htgt, Multiset.count_add,
          Multiset.count_filter, count_staircase, Multiset.count_replicate]
        simp [show minPartGt k p ≠ k by omega, show k ≠ minPartGt k p by omega,
          show ¬ (1 ≤ minPartGt k p ∧ minPartGt k p ≤ k - 1) by omega]; omega⟩
  else
    Sum.inl ⟨mkPartition (caseOneTwoFwdParts k p)
      (caseOneTwoFwd_valid hk hn p).1 (caseOneTwoFwd_valid hk hn p).2, by
      have htgt : targetPart k p = k + p.parts.count k + 1 := by simp [targetPart, h2]
      have hmin := (minPartGt_caseOneTwoFwd hk p
        (caseOneTwoFwd_valid hk hn p).1 (caseOneTwoFwd_valid hk hn p).2).trans htgt
      have hnotk : k ∉ (mkPartition (caseOneTwoFwdParts k p)
          (caseOneTwoFwd_valid hk hn p).1 (caseOneTwoFwd_valid hk hn p).2).parts := by
        simp only [mkPartition_parts, caseOneTwoFwdParts, htgt, Nat.sub_self,
          Multiset.replicate_zero, add_zero, Multiset.mem_add, Multiset.mem_filter,
          mem_staircase, Multiset.mem_replicate]
        rintro ((⟨_, hne⟩ | ⟨_, _⟩) | ⟨_, _⟩) <;> [exact hne rfl; omega; omega]
      refine ⟨?_, hnotk⟩
      rw [mem_xiaZhaoSet_iff, isXiaZhaoPartition_iff]
      obtain ⟨hy_mem, hy_min⟩ :=
        (minPartGt_eq_iff (by omega : k < k + p.parts.count k + 1)).mp hmin
      refine ⟨fun i hi1 hik ↦ by simp [caseOneTwoFwdParts, hi1, hik],
        k + p.parts.count k + 1, hy_mem, by omega,
        fun z hz _ ↦ hy_min z hz (by have : z ≠ k := fun h ↦ hnotk (h ▸ hz); omega), ?_⟩
      simp only [mkPartition_parts, caseOneTwoFwdParts, htgt, Multiset.count_add,
        Multiset.count_replicate, ↓reduceIte]; omega⟩

private def caseOneTwoInv {k n : ℕ} (hk : 2 ≤ k) :
    {μ : n.Partition // μ ∈ xiaZhaoSet (k - 1) n ∧ k ∉ μ.parts} ⊕ xiaZhaoSet k n →
      (n - k * (3 * k + 1) / 2).Partition
  | Sum.inl μ =>
    let h := caseOneTwo_inv_of_inl hk μ.2.1 μ.2.2
    mkPartition (caseOneTwoInvParts k μ.1)
      (caseOneTwoInv_valid hk μ.1 h.1 h.2.1 h.2.2).1
      (caseOneTwoInv_valid hk μ.1 h.1 h.2.1 h.2.2).2
  | Sum.inr μ =>
    let h := isXiaZhaoPartition_iff_minPartGt.mp (mem_xiaZhaoSet_iff.mp μ.2)
    mkPartition (caseOneTwoInvParts k μ.1)
      (caseOneTwoInv_valid hk μ.1 (fun i hi1 hik ↦ h.1 i hi1 (by omega)) h.2.1 (by omega)).1
      (caseOneTwoInv_valid hk μ.1 (fun i hi1 hik ↦ h.1 i hi1 (by omega)) h.2.1 (by omega)).2

/-- Explicit bijection for $k \ge 2$ and $n \ge k(3k + 1)/2$: removing all $m_k$ copies of $k$
and inserting $1, \ldots, k - 1$ together with either $k$ copies of $k + m_k + 1$ or
$k + m_k + 1 - x$ copies of $k$ and $k$ copies of the smallest part $x > k$ gives
$\mathcal{P}(n - k(3k + 1)/2) \simeq \{\mu \in \widetilde{\mathcal{P}}_{k-1}(n) \mid k \notin \mu\}
\oplus \widetilde{\mathcal{P}}_k(n)$. -/
def xiaZhaoCaseOneTwoEquiv {k n : ℕ} (hk : 2 ≤ k) (hn : k * (3 * k + 1) / 2 ≤ n) :
    (n - k * (3 * k + 1) / 2).Partition ≃
      {μ : n.Partition // μ ∈ xiaZhaoSet (k - 1) n ∧ k ∉ μ.parts} ⊕ xiaZhaoSet k n where
  toFun := caseOneTwoFwd hk hn
  invFun := caseOneTwoInv hk
  left_inv p := by
    apply Nat.Partition.ext
    have hinv : (caseOneTwoInv hk (caseOneTwoFwd hk hn p)).parts =
        caseOneTwoInvParts k (mkPartition (caseOneTwoFwdParts k p)
          (caseOneTwoFwd_valid hk hn p).1 (caseOneTwoFwd_valid hk hn p).2) := by
      unfold caseOneTwoFwd
      by_cases h2 : k < minPartGt k p ∧ minPartGt k p ≤ k + p.parts.count k <;>
        simp [h2, caseOneTwoInv]
    rw [hinv]; ext z
    rw [caseOneTwoInv_count, minPartGt_caseOneTwoFwd hk p]
    obtain ⟨hkx, hxle, _⟩ := targetPart_bounds (k := k) p
    simp only [mkPartition_parts, caseOneTwoFwdParts, Multiset.count_add, Multiset.count_filter,
      count_staircase, Multiset.count_replicate]
    by_cases h1 : 1 ≤ z ∧ z ≤ k - 1
    · simp [h1, show z ≠ k by omega, show k ≠ z by omega, show targetPart k p ≠ z by omega]
    · by_cases hzk : z = k
      · simp [hzk, show ¬ (1 ≤ k ∧ k ≤ k - 1) by omega, show targetPart k p ≠ k by omega]; omega
      · by_cases hzx : targetPart k p = z <;> simp [h1, hzk, Ne.symm hzk, hzx]
  right_inv target := by
    rcases target with μ | μ
    · obtain ⟨hall, hky, hcnt⟩ := caseOneTwo_inv_of_inl hk μ.2.1 μ.2.2
      obtain ⟨_, hy_min⟩ := (minPartGt_eq_iff hky).mp rfl
      have hcnt_k : μ.1.parts.count k = 0 := Multiset.count_eq_zero.mpr μ.2.2
      have hp_mk : (caseOneTwoInvParts k μ.1).count k = minPartGt k μ.1 - k - 1 := by
        rw [caseOneTwoInv_count]
        simp [show ¬ (1 ≤ k ∧ k ≤ k - 1) by omega, show minPartGt k μ.1 ≠ k by omega, hcnt_k]
      set p := caseOneTwoInv hk (Sum.inl μ)
      have hp_parts : p.parts = caseOneTwoInvParts k μ.1 := rfl
      have hn_case2 : ¬ (k < minPartGt k p ∧ minPartGt k p ≤ k + p.parts.count k) := by
        rintro ⟨hpx, hple⟩
        have hpc : 1 ≤ (caseOneTwoInvParts k μ.1).count (minPartGt k p) :=
          Multiset.count_pos.mpr (hp_parts ▸ ((minPartGt_eq_iff hpx).mp rfl).1)
        rw [caseOneTwoInv_count] at hpc
        simp only [show ¬ (1 ≤ minPartGt k p ∧ minPartGt k p ≤ k - 1) by omega,
          show k ≠ minPartGt k p by omega, ↓reduceIte, zero_add, add_zero] at hpc
        have hyle := hy_min _ (Multiset.count_pos.mp (by omega)) hpx
        rw [hp_parts] at hple; omega
      change caseOneTwoFwd hk hn p = Sum.inl μ
      unfold caseOneTwoFwd; split_ifs
      congr 1; ext1; apply Nat.Partition.ext
      have htgt : targetPart k p = minPartGt k μ.1 := by
        unfold targetPart; split_ifs; rw [hp_parts, hp_mk]; omega
      exact caseOneTwo_round_parts hk μ.1 hall hky hcnt _ _ htgt
    · obtain ⟨hall, hgt, hcnt⟩ := isXiaZhaoPartition_iff_minPartGt.mp (mem_xiaZhaoSet_iff.mp μ.2)
      obtain ⟨_, hy_min⟩ := (minPartGt_eq_iff hgt).mp rfl
      have hc_k : 1 ≤ μ.1.parts.count k := Multiset.count_pos.mpr (hall k (by omega) le_rfl)
      have hp_mk : (caseOneTwoInvParts k μ.1).count k =
          μ.1.parts.count k + (minPartGt k μ.1 - k - 1) := by
        rw [caseOneTwoInv_count]
        simp [show ¬ (1 ≤ k ∧ k ≤ k - 1) by omega, show minPartGt k μ.1 ≠ k by omega]
      set p := caseOneTwoInv hk (Sum.inr μ)
      have hp_parts : p.parts = caseOneTwoInvParts k μ.1 := rfl
      have hp_min : minPartGt k p = minPartGt k μ.1 := by
        rw [minPartGt_eq_iff hgt]
        refine ⟨?_, fun z hz hkz ↦ ?_⟩
        · rw [hp_parts, ← Multiset.count_pos, caseOneTwoInv_count]
          simp only [show ¬ (1 ≤ minPartGt k μ.1 ∧ minPartGt k μ.1 ≤ k - 1) by omega,
            show k ≠ minPartGt k μ.1 by omega, ↓reduceIte, zero_add, add_zero]; omega
        · have hpc : 1 ≤ (caseOneTwoInvParts k μ.1).count z :=
            Multiset.count_pos.mpr (hp_parts ▸ hz)
          rw [caseOneTwoInv_count] at hpc
          simp only [show ¬ (1 ≤ z ∧ z ≤ k - 1) by omega, show k ≠ z by omega,
            ↓reduceIte, zero_add, add_zero] at hpc
          exact hy_min z (Multiset.count_pos.mp (by omega)) hkz
      have h_case2 : k < minPartGt k p ∧ minPartGt k p ≤ k + p.parts.count k := by
        rw [hp_min, hp_parts, hp_mk]; exact ⟨hgt, by omega⟩
      change caseOneTwoFwd hk hn p = Sum.inr μ
      unfold caseOneTwoFwd; split_ifs
      congr 1; ext1; apply Nat.Partition.ext
      have htgt : targetPart k p = minPartGt k μ.1 := by unfold targetPart; split_ifs; exact hp_min
      exact caseOneTwo_round_parts hk μ.1 (fun i hi1 hik ↦ hall i hi1 (by omega)) hgt (by omega)
        _ _ htgt

private def xiaZhaoSplitPredEquiv (k n : ℕ) :
    {μ : n.Partition // μ ∈ xiaZhaoSet (k - 1) n ∧ k ∈ μ.parts} ⊕
      {μ : n.Partition // μ ∈ xiaZhaoSet (k - 1) n ∧ k ∉ μ.parts} ≃
      xiaZhaoSet (k - 1) n where
  toFun
    | Sum.inl ⟨μ, hμ, _⟩ => ⟨μ, hμ⟩
    | Sum.inr ⟨μ, hμ, _⟩ => ⟨μ, hμ⟩
  invFun := fun ⟨μ, hμ⟩ ↦ if hk : k ∈ μ.parts then Sum.inl ⟨μ, hμ, hk⟩ else Sum.inr ⟨μ, hμ, hk⟩
  left_inv
    | Sum.inl ⟨_, _, hk⟩ => by simp [hk]
    | Sum.inr ⟨_, _, hk⟩ => by simp [hk]
  right_inv := fun ⟨μ, _⟩ ↦ by by_cases hk : k ∈ μ.parts <;> simp [hk]

/-- Disjoint-union bijection $g$ for $k \ge 2$ and $n \ge k(3k + 1)/2$:
$\mathcal{P}(n - k(3k - 1)/2) \oplus \mathcal{P}(n - k(3k + 1)/2) \simeq
\widetilde{\mathcal{P}}_{k-1}(n) \oplus \widetilde{\mathcal{P}}_k(n)$. -/
def xiaZhaoDisjointUnionEquiv {k n : ℕ} (hk : 2 ≤ k) (hn : k * (3 * k + 1) / 2 ≤ n) :
    (n - k * (3 * k - 1) / 2).Partition ⊕ (n - k * (3 * k + 1) / 2).Partition ≃
      xiaZhaoSet (k - 1) n ⊕ xiaZhaoSet k n :=
  have hn_sub : k * (3 * k - 1) / 2 ≤ n :=
    (Nat.div_le_div_right (Nat.mul_le_mul_left k (by omega))).trans hn
  ((xiaZhaoCaseIIaEquiv hk hn_sub).sumCongr (xiaZhaoCaseOneTwoEquiv hk hn)).trans
    ((Equiv.sumAssoc _ _ _).symm.trans ((xiaZhaoSplitPredEquiv k n).sumCongr (Equiv.refl _)))

/-- Two-term pentagonal recurrence
$p(n - k(3k - 1)/2) + p(n - k(3k + 1)/2) = \widetilde{P}_{k-1}(n) + \widetilde{P}_k(n)$ for all
$k \ge 2$ and $n \ge 0$. -/
theorem xiaZhaoCount_add_pred {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Int.extendZero (fun r ↦ (Fintype.card r.Partition : ℤ))
        ((n : ℤ) - (k : ℤ) * (3 * (k : ℤ) - 1) / 2) +
      Int.extendZero (fun r ↦ (Fintype.card r.Partition : ℤ))
        ((n : ℤ) - (k : ℤ) * (3 * (k : ℤ) + 1) / 2) =
      (xiaZhaoCount (k - 1) n : ℤ) + (xiaZhaoCount k n : ℤ) := by
  rw [← natCast_pent_sub (by omega : 1 ≤ k), ← natCast_pent_add k]
  set P := k * (3 * k - 1) / 2
  set Q := k * (3 * k + 1) / 2
  have hterm1 : partCountExt ((n : ℤ) - P) = (#{μ ∈ xiaZhaoSet (k - 1) n | k ∈ μ.parts} : ℤ) := by
    rcases lt_or_ge n P with hlt | hge
    · rw [partCountExt, Int.extendZero_of_neg _ (by omega),
        filter_mem_xiaZhaoSet_pred_eq_empty hk hlt, Finset.card_empty, Nat.cast_zero]
    · rw [partCountExt, show (n : ℤ) - P = ((n - P : ℕ) : ℤ) by omega, Int.extendZero_natCast,
        Fintype.card_congr (xiaZhaoCaseIIaEquiv hk hge),
        card_subtype_mem_filter (xiaZhaoSet (k - 1) n) (k ∈ ·.parts)]
  have hterm2 : partCountExt ((n : ℤ) - Q) =
      (#{μ ∈ xiaZhaoSet (k - 1) n | k ∉ μ.parts} : ℤ) + (xiaZhaoCount k n : ℤ) := by
    rcases lt_or_ge n Q with hlt | hge
    · rw [partCountExt, Int.extendZero_of_neg _ (by omega),
        filter_notMem_xiaZhaoSet_pred_eq_empty hk hlt, xiaZhaoCount_def,
        xiaZhaoSet_eq_empty_of_lt (by omega) hlt, Finset.card_empty, Nat.cast_zero, add_zero]
    · rw [partCountExt, show (n : ℤ) - Q = ((n - Q : ℕ) : ℤ) by omega, Int.extendZero_natCast,
        Fintype.card_congr (xiaZhaoCaseOneTwoEquiv hk hge), Fintype.card_sum,
        card_subtype_mem_filter (xiaZhaoSet (k - 1) n) (k ∉ ·.parts), Fintype.card_coe,
        xiaZhaoCount_def, Nat.cast_add]
  have hsplit := card_filter_add_not (xiaZhaoSet (k - 1) n) (k ∈ ·.parts)
  change partCountExt ((n : ℤ) - P) + partCountExt ((n : ℤ) - Q) = _
  rw [hterm1, hterm2, xiaZhaoCount_def, xiaZhaoCount_def]; omega

/-! ### Theorem 6.1: Xia–Zhao truncated pentagonal number theorem (`main.tex` ) -/

private theorem negOnePow_natCast_val (m : ℕ) : (((m : ℤ).negOnePow : ℤ)) = (-1 : ℤ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => push_cast; rw [Int.negOnePow_succ, Units.val_neg, ih, pow_succ]; ring

/-- Xia–Zhao truncated pentagonal number theorem: for all $n \ge 1$ and $k \ge 1$,
$(-1)^k \sum_{j = -k}^{k} (-1)^j p(n - j(3j + 1)/2) = \widetilde{P}_k(n)$. -/
theorem xia_zhao_truncated_pentagonal {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (-1 : ℤ) ^ k *
      ∑ j ∈ Finset.Icc (-(k : ℤ)) k,
        (j.negOnePow : ℤ) *
          Int.extendZero (fun r ↦ (Fintype.card r.Partition : ℤ))
            ((n : ℤ) - j * (3 * j + 1) / 2) =
      (xiaZhaoCount k n : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    rw [Nat.zero_add, Nat.cast_one, show Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} by decide]
    simp only [pow_one, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      (by decide : (-1 : ℤ) ≠ 0), (by decide : (-1 : ℤ) ≠ 1), (by decide : (0 : ℤ) ≠ 1),
      or_self, not_false_eq_true, Finset.sum_singleton,
      show ((-1 : ℤ) * (3 * (-1) + 1) / 2) = 1 by decide,
      show ((0 : ℤ) * (3 * 0 + 1) / 2) = 0 by decide,
      show ((1 : ℤ) * (3 * 1 + 1) / 2) = 2 by decide,
      show ((-1 : ℤ).negOnePow : ℤ) = -1 by decide,
      show ((0 : ℤ).negOnePow : ℤ) = 1 by decide,
      show ((1 : ℤ).negOnePow : ℤ) = -1 by decide, sub_zero, Int.extendZero_natCast]
    linarith [xiaZhaoCount_one_eq hn]
  | succ m ih =>
    set K := m + 1
    have hIcc : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert (-((K + 1 : ℕ) : ℤ))
          (insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) K)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [show m + 1 + 1 = K + 1 from rfl, hIcc,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      show (-((K + 1 : ℕ) : ℤ)) * (3 * (-((K + 1 : ℕ) : ℤ)) + 1) =
        ((K + 1 : ℕ) : ℤ) * (3 * ((K + 1 : ℕ) : ℤ) - 1) by ring,
      Int.negOnePow_neg, negOnePow_natCast_val (K + 1)]
    have hsq : (-1 : ℤ) ^ (K + 1) * (-1 : ℤ) ^ (K + 1) = 1 := by rw [← mul_pow]; simp
    have hrec := xiaZhaoCount_add_pred (k := K + 1) (by omega) n
    rw [Nat.add_sub_cancel] at hrec
    have hih := ih (by omega)
    have hstep : (-1 : ℤ) ^ (K + 1) = -((-1 : ℤ) ^ K) := by rw [pow_succ]; ring
    linear_combination hrec
      + (partCountExt ((n : ℤ) - ((K + 1 : ℕ) : ℤ) * (3 * ((K + 1 : ℕ) : ℤ) - 1) / 2) +
          partCountExt ((n : ℤ) - ((K + 1 : ℕ) : ℤ) * (3 * ((K + 1 : ℕ) : ℤ) + 1) / 2)) * hsq
      - hih
      + (∑ j ∈ Finset.Icc (-(K : ℤ)) K,
          (j.negOnePow : ℤ) * partCountExt ((n : ℤ) - j * (3 * j + 1) / 2)) * hstep

/-- Sign-reflected $j(3j - 1)/2$ form of the Xia–Zhao truncated pentagonal identity via
$j \mapsto -j$ on $[-k, k]$:
$(-1)^k \sum_{j = -k}^{k} (-1)^j p(n - j(3j - 1)/2) = \widetilde{P}_k(n)$. -/
theorem xia_zhao_truncated_pentagonal_sub {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (-1 : ℤ) ^ k *
      ∑ j ∈ Finset.Icc (-(k : ℤ)) k,
        (j.negOnePow : ℤ) *
          Int.extendZero (fun r ↦ (Fintype.card r.Partition : ℤ))
            ((n : ℤ) - j * (3 * j - 1) / 2) =
      (xiaZhaoCount k n : ℤ) := by
  rw [← xia_zhao_truncated_pentagonal hn hk]
  congr 1
  refine Finset.sum_equiv (Equiv.neg ℤ) (fun _ ↦ by simp [Finset.mem_Icc]; omega) fun j _ ↦ ?_
  rw [Equiv.neg_apply, Int.negOnePow_neg, show (-j) * (3 * (-j) + 1) = j * (3 * j - 1) by ring]

/-- `pentagonal`-indexed form of the Xia–Zhao truncated pentagonal identity: for all $n \ge 1$ and
$k \ge 1$, $(-1)^k \sum_{j = -k}^{k} (-1)^j p(n - \mathrm{pentagonal}(j)) = \widetilde{P}_k(n)$. -/
theorem xia_zhao_truncated_pentagonal_pentagonal {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (-1 : ℤ) ^ k *
      ∑ j ∈ Finset.Icc (-(k : ℤ)) k,
        (j.negOnePow : ℤ) *
          Int.extendZero (fun r ↦ (Fintype.card r.Partition : ℤ))
            ((n : ℤ) - (pentagonal j : ℤ)) =
      (xiaZhaoCount k n : ℤ) := by
  simpa only [natCast_pentagonal] using xia_zhao_truncated_pentagonal_sub hn hk

/-! ### Concrete paper witnesses (`main.tex` Section 6 examples) -/

/-- Concrete witnesses for the combinatorial bijections on $\mathcal{P}^*_{1,2}(n)$ and
$\widetilde{\mathcal{P}}_k(n)$:
* `(8, 8, 5, 3, 2, 2, 1, 1, 1, 1)` lies in $\mathcal{P}^*_{1,2}(32)$ (case (i)) and maps under
  `starOneTwoEquivXiaZhaoOne` to `(8, 8, 5, 3, 2, 2, 2, 1, 1)` in $\widetilde{\mathcal{P}}_1(32)$;
* `(8, 8, 5, 5, 2, 2, 2, 1, 1)` lies in $\mathcal{P}^*_{1,2}(34)$ (case (ii)) and maps under
  `starOneTwoEquivXiaZhaoOne` to `(8, 8, 5, 5, 5, 1, 1, 1)` in $\widetilde{\mathcal{P}}_1(34)$;
* at $k = 2, n = 7$, `xiaZhaoDisjointUnionEquiv` witnesses
  $\widetilde{P}_1(7) + \widetilde{P}_2(7) = p(2) + p(0) = 3$. -/
theorem section_six_concrete_witnesses :
    (∃ μ : starOneTwoSet 32,
      μ.1.parts = {8, 8, 5, 3, 2, 2, 1, 1, 1, 1} ∧
        (starOneTwoEquivXiaZhaoOne 32 μ).1.parts = {8, 8, 5, 3, 2, 2, 2, 1, 1}) ∧
    (∃ μ : starOneTwoSet 34,
      μ.1.parts = {8, 8, 5, 5, 2, 2, 2, 1, 1} ∧
        (starOneTwoEquivXiaZhaoOne 34 μ).1.parts = {8, 8, 5, 5, 5, 1, 1, 1}) ∧
    xiaZhaoCount 1 7 + xiaZhaoCount 2 7 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · let p : Nat.Partition 32 := ⟨{8, 8, 5, 3, 2, 2, 1, 1, 1, 1}, by decide, by decide⟩
    have hp : p ∈ starOneTwoSet 32 :=
      mem_starOneTwoSet_iff.mpr (isStarOneTwoPartition_iff.mpr ⟨by decide, Or.inl (by decide)⟩)
    have h3 : 3 ≤ p.parts.count 1 := by decide
    refine ⟨⟨p, hp⟩, rfl, ?_⟩
    rw [starOneTwoEquivXiaZhaoOne_apply_parts]
    simp only [starFwdParts, h3, ↓reduceIte, packOneTwo]; decide
  · let p : Nat.Partition 34 := ⟨{8, 8, 5, 5, 2, 2, 2, 1, 1}, by decide, by decide⟩
    have hmem : ∀ z ∈ p.parts, 2 < z → 5 ≤ z := fun z hz _ ↦ by
      have : z = 8 ∨ z = 5 ∨ z = 2 ∨ z = 1 := by simpa [p] using hz
      omega
    have hp : p ∈ starOneTwoSet 34 := mem_starOneTwoSet_iff.mpr
      (isStarOneTwoPartition_iff.mpr ⟨by decide, Or.inr ⟨by decide, 5, by decide, by omega, hmem,
        by decide⟩⟩)
    have hn3 : ¬ 3 ≤ p.parts.count 1 := by decide
    have hmin : minPartGt 2 p = 5 := (minPartGt_eq_iff (by omega)).mpr ⟨by decide, hmem⟩
    refine ⟨⟨p, hp⟩, rfl, ?_⟩
    rw [starOneTwoEquivXiaZhaoOne_apply_parts]
    simp only [starFwdParts, hn3, ↓reduceIte, hmin, packOneTwo]; decide
  · have h := xiaZhaoCount_add_pred (k := 2) (by omega) 7
    rw [show ((7 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) * (3 * ((2 : ℕ) : ℤ) - 1) / 2 = ((2 : ℕ) : ℤ) by
        decide,
      show ((7 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) * (3 * ((2 : ℕ) : ℤ) + 1) / 2 = ((0 : ℕ) : ℤ) by decide,
      Int.extendZero_natCast, Int.extendZero_natCast] at h
    have hc0 : Fintype.card (Nat.Partition 0) = 1 := Fintype.card_unique
    have hc1 : Fintype.card (Nat.Partition 1) = 1 := Fintype.card_unique
    have hc2 : Fintype.card (Nat.Partition 2) = 2 := by
      have h1 := xiaZhaoCount_one_eq (n := 2) (by omega)
      have hx2 : xiaZhaoCount 1 2 = 0 := by
        rw [xiaZhaoCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro q hq
        obtain ⟨hall, hgt, hcnt⟩ := isXiaZhaoPartition_iff_minPartGt.mp (mem_xiaZhaoSet_iff.mp hq)
        obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp
          (staircase_add_replicate_le_of_xiaZhao hall hgt hcnt)
        have hs := congrArg Multiset.sum ht
        rw [q.parts_sum, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
          sum_staircase] at hs
        omega
      rw [show ((2 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) by decide,
        show ((2 : ℕ) : ℤ) - 2 = ((0 : ℕ) : ℤ) by decide,
        Int.extendZero_natCast, Int.extendZero_natCast, hx2, hc0, hc1] at h1
      omega
    rw [hc0, hc2] at h; norm_num at h; omega

end Papers.arxiv_2203_02061
