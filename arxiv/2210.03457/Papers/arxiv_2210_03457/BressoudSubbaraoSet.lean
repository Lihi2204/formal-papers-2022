module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Subhash Chand Bhoria,
   Pramod Eyyunni, Bibekananda Maji, "Bressoud-Subbarao type weighted partition identities for a
   generalized divisor function", arXiv:2210.03457, https://arxiv.org/abs/2210.03457. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats

/-!
# Bressoud–Subbarao Interval Set and Signed Partition Cancellation

This module formalizes the Bressoud–Subbarao interval set $\mathcal{D}(n) \cap \mathcal{C}(N)$
of partitions of `n` into distinct parts and proves its signed cancellation identity
$\sum_{\pi \in \mathcal{D}(n) \cap \mathcal{C}(N)} (-1)^{\#(\pi) - 1} = \mathbf{1}_{N \mid n}$
for positive integers `n` and `N`, via the residue-fiber pairing proof of Agarwal, Bhoria,
Eyyunni, and Maji (`arXiv:2210.03457v1`).

## Main declarations

- `Papers.arxiv_2210_03457.bressoudSubbaraoSet` (with `_def` and `mem_*` characterizations):
  the Bressoud–Subbarao interval set $\mathcal{D}(n) \cap \mathcal{C}(N)$ and its shifted-interval
  bijection (`Papers.arxiv_2210_03457.image_largestPart_sub_smallestPart_add_Icc`).
- `Papers.arxiv_2210_03457.sum_bressoudSubbaraoSet_neg_one_pow`,
  `Papers.arxiv_2210_03457.bressoudSubbaraoSet_six_witness`:
  the signed divisibility-indicator identity over $\mathcal{D}(n) \cap \mathcal{C}(N)$ and
  multi-element witnesses at `n = 6`.

## Source correspondence

Source file: `main.tex` (`arXiv:2210.03457v1`):

- Equations  and :
  `Papers.arxiv_2210_03457.bressoudSubbaraoSet`,
  `Papers.arxiv_2210_03457.mem_bressoudSubbaraoSet_iff_exists_Icc`,
  `Papers.arxiv_2210_03457.mem_bressoudSubbaraoSet_iff_existsUnique_Icc`,
  `Papers.arxiv_2210_03457.image_largestPart_sub_smallestPart_add_Icc`, and
  `Papers.arxiv_2210_03457.sum_bressoudSubbaraoSet_neg_one_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_03457

open scoped Finset
open Nat.Partition

/-! ### Bressoud–Subbarao interval set and shifted-interval characterization -/

/-- The Bressoud–Subbarao interval finset $\mathcal{D}(n) \cap \mathcal{C}(N)$ of partitions `p` of
`n` into distinct parts satisfying $N \le \ell(p)$ and $\ell(p) < s(p) + N$. -/
def bressoudSubbaraoSet (n N : ℕ) : Finset n.Partition :=
  (distincts n).filter fun p ↦ N ≤ p.largestPart ∧ p.largestPart < p.smallestPart + N

/-- Definitional unfolding of `bressoudSubbaraoSet`. -/
theorem bressoudSubbaraoSet_def (n N : ℕ) :
    bressoudSubbaraoSet n N =
      (distincts n).filter fun p ↦ N ≤ p.largestPart ∧ p.largestPart < p.smallestPart + N := by
  rfl

/-- Membership characterization for `bressoudSubbaraoSet n N`. -/
@[simp, grind =]
theorem mem_bressoudSubbaraoSet {n N : ℕ} {p : n.Partition} :
    p ∈ bressoudSubbaraoSet n N ↔
      p ∈ distincts n ∧ N ≤ p.largestPart ∧ p.largestPart < p.smallestPart + N := by
  rw [bressoudSubbaraoSet_def, Finset.mem_filter]

/-- Because `p.smallestPart ≤ p.largestPart`, the additive bound
`p.largestPart < p.smallestPart + N` is equivalent to `p.largestPart - p.smallestPart < N`. -/
theorem largestPart_lt_smallestPart_add_iff {n N : ℕ} (p : n.Partition) :
    p.largestPart < p.smallestPart + N ↔ p.largestPart - p.smallestPart < N := by
  have hle := p.smallestPart_le_largestPart; omega

/-- Subtraction form of membership in `bressoudSubbaraoSet`. -/
theorem mem_bressoudSubbaraoSet_iff_sub {n N : ℕ} {p : n.Partition} :
    p ∈ bressoudSubbaraoSet n N ↔
      p ∈ distincts n ∧ N ≤ p.largestPart ∧ p.largestPart - p.smallestPart < N := by
  rw [mem_bressoudSubbaraoSet, largestPart_lt_smallestPart_add_iff]

/-- Interval characterization of `bressoudSubbaraoSet`: a distinct-parts partition `p` of `n`
belongs to `bressoudSubbaraoSet n N` if and only if `N = p.largestPart - p.smallestPart + j` for
some `j ∈ Finset.Icc 1 p.smallestPart`. -/
theorem mem_bressoudSubbaraoSet_iff_exists_Icc {n N : ℕ} {p : n.Partition} (hp : p ∈ distincts n) :
    p ∈ bressoudSubbaraoSet n N ↔
      ∃ j ∈ Finset.Icc 1 p.smallestPart, N = p.largestPart - p.smallestPart + j := by
  rw [mem_bressoudSubbaraoSet]
  have hle := p.smallestPart_le_largestPart
  refine ⟨fun ⟨_, hN_le, hlt⟩ ↦
    ⟨p.smallestPart + N - p.largestPart, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, ?_⟩
  rintro ⟨j, hj, rfl⟩
  rw [Finset.mem_Icc] at hj
  exact ⟨hp, by omega, by omega⟩

/-- Unique-witness form of `mem_bressoudSubbaraoSet_iff_exists_Icc`: for `p ∈ distincts n`,
`p ∈ bressoudSubbaraoSet n N` if and only if there exists a unique
`j ∈ Finset.Icc 1 p.smallestPart` such that `N = p.largestPart - p.smallestPart + j`. -/
theorem mem_bressoudSubbaraoSet_iff_existsUnique_Icc {n N : ℕ} {p : n.Partition}
    (hp : p ∈ distincts n) :
    p ∈ bressoudSubbaraoSet n N ↔
      ∃! j, j ∈ Finset.Icc 1 p.smallestPart ∧ N = p.largestPart - p.smallestPart + j := by
  rw [mem_bressoudSubbaraoSet_iff_exists_Icc hp]
  exact ⟨fun ⟨j, hj, hN⟩ ↦
    ⟨j, ⟨hj, hN⟩, fun j' ⟨_, hN'⟩ ↦ Nat.add_left_cancel (hN'.symm.trans hN)⟩,
    fun ⟨j, ⟨hj, hN⟩, _⟩ ↦ ⟨j, hj, hN⟩⟩

/-- For any distinct-parts partition `p ∈ distincts n`, shifting `Finset.Icc 1 p.smallestPart` by
`p.largestPart - p.smallestPart` yields the finset of integers `N ∈ Finset.Icc 1 n` for which
`p ∈ bressoudSubbaraoSet n N`. -/
theorem image_largestPart_sub_smallestPart_add_Icc {n : ℕ} {p : n.Partition}
    (hp : p ∈ distincts n) :
    (Finset.Icc 1 p.smallestPart).image (fun j ↦ p.largestPart - p.smallestPart + j) =
      (Finset.Icc 1 n).filter fun N ↦ p ∈ bressoudSubbaraoSet n N := by
  ext N
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc,
    mem_bressoudSubbaraoSet_iff_exists_Icc hp]
  have hs_le_l := p.smallestPart_le_largestPart
  have hl_le_n := p.largestPart_le
  exact ⟨fun ⟨j, ⟨hj1, hjs⟩, hN⟩ ↦ ⟨⟨by omega, by omega⟩, j, ⟨hj1, hjs⟩, hN.symm⟩,
    fun ⟨_, j, hj, hN⟩ ↦ ⟨j, hj, hN.symm⟩⟩

/-! ### Residue-fiber combinatorics for signed cancellation -/

private lemma eq_of_mod_eq_of_lt_add {N a b : ℕ} (hN : 0 < N) (hab : a ≤ b) (hlt : b < a + N)
    (hmod : a % N = b % N) : a = b := by
  have ha : N * (a / N) + a % N = a := Nat.div_add_mod a N
  have hb : N * (b / N) + a % N = b := hmod ▸ Nat.div_add_mod b N
  have hr : a % N < N := Nat.mod_lt a hN
  rcases lt_trichotomy (a / N) (b / N) with hq | hq | hq
  · exfalso
    have hmul : N * (a / N + 1) ≤ N * (b / N) := Nat.mul_le_mul_left N hq
    rw [mul_add, mul_one] at hmul; omega
  · rw [← ha, ← hb, hq]
  · exfalso
    have hmul : N * (b / N + 1) ≤ N * (a / N) := Nat.mul_le_mul_left N hq
    rw [mul_add, mul_one] at hmul; omega

private lemma injOn_mod_of_diam_lt {N : ℕ} (hN : 0 < N) {S : Finset ℕ}
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, b < a + N) : Set.InjOn (· % N) S := fun a ha b hb hmod ↦
  (le_total a b).elim (fun hab ↦ eq_of_mod_eq_of_lt_add hN hab (hdiam a ha b hb) hmod)
    fun hba ↦ (eq_of_mod_eq_of_lt_add hN hba (hdiam b hb a ha) hmod.symm).symm

private def ofFinset {n : ℕ} (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x)
    (hsum : ∑ x ∈ S, x = n) : n.Partition :=
  ⟨S.val, fun hx ↦ hpos _ hx, by simpa using hsum⟩

private lemma ofFinset_parts_toFinset {n : ℕ} (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x)
    (hsum : ∑ x ∈ S, x = n) : (ofFinset S hpos hsum).parts.toFinset = S := by simp [ofFinset]

private lemma ofFinset_mem_distincts {n : ℕ} (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x)
    (hsum : ∑ x ∈ S, x = n) : ofFinset S hpos hsum ∈ distincts n :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.nodup⟩

private lemma ofFinset_card {n : ℕ} (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x)
    (hsum : ∑ x ∈ S, x = n) : (ofFinset S hpos hsum).parts.card = S.card := rfl

private lemma nodup_of_mem_distincts {n : ℕ} {p : n.Partition} (hp : p ∈ distincts n) :
    p.parts.Nodup := (Finset.mem_filter.mp hp).2

private lemma parts_toFinset_sum_of_mem_distincts {n : ℕ} {p : n.Partition}
    (hp : p ∈ distincts n) : ∑ x ∈ p.parts.toFinset, x = n := by
  have hval : p.parts.toFinset.val = p.parts :=
    Multiset.dedup_eq_self.mpr (nodup_of_mem_distincts hp)
  have hsum_val : ∀ s : Finset ℕ, ∑ x ∈ s, x = s.val.sum := fun s ↦ by simp
  rw [hsum_val, hval, p.parts_sum]

private lemma eq_of_parts_toFinset_eq {n : ℕ} {p₁ p₂ : n.Partition}
    (hp₁ : p₁ ∈ distincts n) (hp₂ : p₂ ∈ distincts n)
    (h : p₁.parts.toFinset = p₂.parts.toFinset) : p₁ = p₂ := by
  apply Nat.Partition.ext
  rw [← Multiset.dedup_eq_self.mpr (nodup_of_mem_distincts hp₁),
    ← Multiset.dedup_eq_self.mpr (nodup_of_mem_distincts hp₂)]
  exact congrArg Finset.val h

private lemma smallestPart_eq_min'_of_nonempty {n : ℕ} {p : n.Partition}
    (hne : p.parts.toFinset.Nonempty) : p.smallestPart = p.parts.toFinset.min' hne := by
  have hmem := Multiset.mem_toFinset.mp (Finset.min'_mem _ hne)
  exact (smallestPart_eq_iff (p.parts_pos hmem)).mpr
    ⟨hmem, fun a ha ↦ Finset.min'_le _ a (Multiset.mem_toFinset.mpr ha)⟩

private lemma largestPart_eq_max'_of_nonempty {n : ℕ} {p : n.Partition}
    (hne : p.parts.toFinset.Nonempty) : p.largestPart = p.parts.toFinset.max' hne := by
  have hmem := Multiset.mem_toFinset.mp (Finset.max'_mem _ hne)
  exact (largestPart_eq_iff (p.parts_pos hmem)).mpr
    ⟨hmem, fun a ha ↦ Finset.le_max' _ a (Multiset.mem_toFinset.mpr ha)⟩

private lemma ofFinset_mem_bressoudSubbaraoSet {n N : ℕ} (S : Finset ℕ) (hne : S.Nonempty)
    (hpos : ∀ x ∈ S, 0 < x) (hsum : ∑ x ∈ S, x = n)
    (hN_le : N ≤ S.max' hne) (hdiam : S.max' hne < S.min' hne + N) :
    ofFinset S hpos hsum ∈ bressoudSubbaraoSet n N := by
  set p := ofFinset S hpos hsum
  have hp_ne : p.parts.toFinset.Nonempty := by rwa [ofFinset_parts_toFinset]
  rw [mem_bressoudSubbaraoSet, smallestPart_eq_min'_of_nonempty hp_ne,
    largestPart_eq_max'_of_nonempty hp_ne]
  have hmin : p.parts.toFinset.min' hp_ne = S.min' hne := by
    congr 1; exact ofFinset_parts_toFinset S hpos hsum
  have hmax : p.parts.toFinset.max' hp_ne = S.max' hne := by
    congr 1; exact ofFinset_parts_toFinset S hpos hsum
  rw [hmin, hmax]; exact ⟨ofFinset_mem_distincts S hpos hsum, hN_le, hdiam⟩

private lemma diam_lt_of_mem_bressoudSubbaraoSet {n N : ℕ} {p : n.Partition}
    (hp : p ∈ bressoudSubbaraoSet n N) {a b : ℕ}
    (ha : a ∈ p.parts.toFinset) (hb : b ∈ p.parts.toFinset) : b < a + N := by
  rw [mem_bressoudSubbaraoSet] at hp
  have hsa := smallestPart_le_of_mem (Multiset.mem_toFinset.mp ha)
  have hbl := le_largestPart_of_mem (Multiset.mem_toFinset.mp hb); omega

private def resSet (N : ℕ) {n : ℕ} (p : n.Partition) : Finset ℕ :=
  (p.parts.toFinset.image (· % N)).erase 0

private lemma resSet_mem_powerset {n N : ℕ} (hN : 0 < N) (p : n.Partition) :
    resSet N p ∈ (Finset.Icc 1 (N - 1)).powerset := Finset.mem_powerset.mpr fun r hr ↦ by
  have hr0 := (Finset.mem_erase.mp hr).1
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hr).2
  have hlt := Nat.mod_lt a hN; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma mod_eq_zero_of_resSet_empty {n N : ℕ} {p : n.Partition} (hres : resSet N p = ∅)
    {x : ℕ} (hx : x ∈ p.parts.toFinset) : x % N = 0 := by
  by_contra hx0
  have hmem : x % N ∈ resSet N p := Finset.mem_erase.mpr ⟨hx0, Finset.mem_image_of_mem _ hx⟩
  rw [hres] at hmem; exact Finset.notMem_empty _ hmem

private lemma filter_resSet_empty_eq {n N : ℕ} (hn : 0 < n) (hN : 0 < N) :
    (bressoudSubbaraoSet n N).filter (fun p ↦ resSet N p = ∅) =
      if N ∣ n then {indiscrete n} else ∅ := by
  ext p; simp only [Finset.mem_filter]
  have hind_dist : indiscrete n ∈ distincts n := by
    rw [distincts, Finset.mem_filter, indiscrete_parts hn.ne']
    exact ⟨Finset.mem_univ _, Multiset.nodup_singleton n⟩
  split_ifs with hdiv
  · simp only [Finset.mem_singleton]; refine ⟨fun ⟨hp, hres⟩ ↦ ?_, ?_⟩
    · have hinj := injOn_mod_of_diam_lt hN fun a ha b hb ↦
        diam_lt_of_mem_bressoudSubbaraoSet hp ha hb
      have hs_mem := Multiset.mem_toFinset.mpr (smallestPart_mem_parts hn p)
      have hsub : p.parts.toFinset = {p.smallestPart} := Finset.ext fun x ↦ by
        simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ hinj hx hs_mem ((mod_eq_zero_of_resSet_empty hres hx).trans
          (mod_eq_zero_of_resSet_empty hres hs_mem).symm), fun h ↦ h ▸ hs_mem⟩
      have hp_dist := (mem_bressoudSubbaraoSet.mp hp).1
      have hs_eq : p.smallestPart = n := by
        have hsum := parts_toFinset_sum_of_mem_distincts hp_dist
        rwa [hsub, Finset.sum_singleton] at hsum
      apply eq_of_parts_toFinset_eq hp_dist hind_dist
      rw [hsub, hs_eq, indiscrete_parts hn.ne']; simp
    · rintro rfl
      rw [mem_bressoudSubbaraoSet, smallestPart_indiscrete, largestPart_indiscrete, resSet,
        indiscrete_parts hn.ne']
      exact ⟨⟨hind_dist, Nat.le_of_dvd hn hdiv, by omega⟩, by simp [Nat.mod_eq_zero_of_dvd hdiv]⟩
  · simp only [Finset.notMem_empty, iff_false, not_and]
    intro hp hres; apply hdiv
    rw [← parts_toFinset_sum_of_mem_distincts (mem_bressoudSubbaraoSet.mp hp).1]
    exact Finset.dvd_sum fun x hx ↦ Nat.dvd_of_mod_eq_zero (mod_eq_zero_of_resSet_empty hres hx)

/-! ### Strictly increasing enumeration and sliding windows of residue classes -/

private def resSeq (R : Finset ℕ) (hr : 0 < R.card) (N m : ℕ) : ℕ :=
  (m / R.card) * N + R.orderEmbOfFin rfl ⟨m % R.card, Nat.mod_lt m hr⟩

private lemma resSeq_rem_bounds {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) (m : ℕ) :
    1 ≤ R.orderEmbOfFin rfl ⟨m % R.card, Nat.mod_lt m hr⟩ ∧
      R.orderEmbOfFin rfl ⟨m % R.card, Nat.mod_lt m hr⟩ < N := by
  have hmem := Finset.mem_Icc.mp (hR (Finset.orderEmbOfFin_mem R rfl ⟨m % R.card, Nat.mod_lt m hr⟩))
  omega

private lemma resSeq_pos {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) (m : ℕ) : 0 < resSeq R hr N m := by
  have hb := (resSeq_rem_bounds hN hR hr m).1; rw [resSeq]; omega

private lemma resSeq_mod {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) (m : ℕ) :
    resSeq R hr N m % N = R.orderEmbOfFin rfl ⟨m % R.card, Nat.mod_lt m hr⟩ := by
  rw [resSeq, Nat.mul_add_mod', Nat.mod_eq_of_lt (resSeq_rem_bounds hN hR hr m).2]

private lemma resSeq_mod_mem {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) (m : ℕ) : resSeq R hr N m % N ∈ R := by
  rw [resSeq_mod hN hR hr]; exact Finset.orderEmbOfFin_mem R rfl _

private lemma resSeq_mod_ne_zero {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) (m : ℕ) : resSeq R hr N m % N ≠ 0 := by
  rw [resSeq_mod hN hR hr]; have hb := (resSeq_rem_bounds hN hR hr m).1; omega

private lemma resSeq_add_card {R : Finset ℕ} (hr : 0 < R.card) (N m : ℕ) :
    resSeq R hr N (m + R.card) = resSeq R hr N m + N := by
  have hfin : (⟨(m + R.card) % R.card, Nat.mod_lt _ hr⟩ : Fin R.card) =
      ⟨m % R.card, Nat.mod_lt m hr⟩ := Fin.ext (Nat.add_mod_right m R.card)
  rw [resSeq, resSeq, Nat.add_div_right m hr, hfin]; ring

private lemma strictMono_resSeq {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) : StrictMono (resSeq R hr N) := by
  intro m₁ m₂ hlt
  have hdiv1 : R.card * (m₁ / R.card) + m₁ % R.card = m₁ := Nat.div_add_mod m₁ R.card
  have hdiv2 : R.card * (m₂ / R.card) + m₂ % R.card = m₂ := Nat.div_add_mod m₂ R.card
  have hr1 : m₁ % R.card < R.card := Nat.mod_lt m₁ hr
  have hr2 : m₂ % R.card < R.card := Nat.mod_lt m₂ hr
  rcases lt_trichotomy (m₁ / R.card) (m₂ / R.card) with hq | hq | hq
  · have hrem1 := (resSeq_rem_bounds hN hR hr m₁).2
    have hmul : (m₁ / R.card + 1) * N ≤ (m₂ / R.card) * N := Nat.mul_le_mul_right N hq
    rw [resSeq, resSeq]
    calc (m₁ / R.card) * N + R.orderEmbOfFin rfl ⟨m₁ % R.card, hr1⟩
        < (m₁ / R.card) * N + N := by omega
      _ = (m₁ / R.card + 1) * N := by ring
      _ ≤ (m₂ / R.card) * N := hmul
      _ ≤ (m₂ / R.card) * N + R.orderEmbOfFin rfl ⟨m₂ % R.card, hr2⟩ := Nat.le_add_right _ _
  · rw [hq] at hdiv1
    have hemb : R.orderEmbOfFin rfl ⟨m₁ % R.card, hr1⟩ < R.orderEmbOfFin rfl ⟨m₂ % R.card, hr2⟩ :=
      (R.orderEmbOfFin rfl).lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (by omega))
    rw [resSeq, resSeq, hq]; omega
  · exfalso
    have hmul : R.card * (m₂ / R.card + 1) ≤ R.card * (m₁ / R.card) :=
      Nat.mul_le_mul_left R.card hq
    rw [mul_add, mul_one] at hmul; omega

private lemma exists_resSeq_eq {N : ℕ} {R : Finset ℕ} (hr : 0 < R.card) {x : ℕ}
    (hx : x % N ∈ R) : ∃ m : ℕ, resSeq R hr N m = x := by
  have hx_range : x % N ∈ Set.range (R.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
  obtain ⟨i, hi⟩ := hx_range
  refine ⟨(x / N) * R.card + i.1, ?_⟩
  have hdiv : ((x / N) * R.card + i.1) / R.card = x / N := by
    rw [mul_comm (x / N) R.card, Nat.mul_add_div hr, Nat.div_eq_of_lt i.2, add_zero]
  have hmod : (⟨((x / N) * R.card + i.1) % R.card, Nat.mod_lt _ hr⟩ : Fin R.card) = i := by
    ext; simp [Nat.mod_eq_of_lt i.2]
  rw [resSeq, hdiv, hmod, hi, mul_comm, Nat.div_add_mod x N]

private def resWin (R : Finset ℕ) (hr : 0 < R.card) (N m : ℕ) : Finset ℕ :=
  (Finset.range R.card).image fun i ↦ resSeq R hr N (m + i)

private lemma resWin_card {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) (m : ℕ) :
    (resWin R hr N m).card = R.card := by
  rw [resWin, Finset.card_image_of_injective _ fun i₁ i₂ heq ↦
    Nat.add_left_cancel ((strictMono_resSeq hN hR hr).injective heq), Finset.card_range]

private lemma resWin_nonempty {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) (m : ℕ) : (resWin R hr N m).Nonempty := by
  rw [← Finset.card_pos, resWin_card hN hR hr]; exact hr

private lemma resWin_pos {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) (m : ℕ) :
    ∀ x ∈ resWin R hr N m, 0 < x := by
  intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact resSeq_pos hN hR hr (m + i)

private lemma resWin_min' {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) (m : ℕ) :
    (resWin R hr N m).min' (resWin_nonempty hN hR hr m) = resSeq R hr N m := by
  have hmono := (strictMono_resSeq hN hR hr).monotone
  refine le_antisymm (Finset.min'_le (resWin R hr N m) _
    (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hr, by rw [add_zero]⟩))
    (Finset.le_min' _ _ _ fun x hx ↦ ?_)
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hmono (Nat.le_add_right m i)

private lemma resWin_max' {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) (m : ℕ) :
    (resWin R hr N m).max' (resWin_nonempty hN hR hr m) = resSeq R hr N (m + (R.card - 1)) := by
  have hmono := (strictMono_resSeq hN hR hr).monotone
  refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_)
    (Finset.le_max' (resWin R hr N m) _ (Finset.mem_image.mpr
      ⟨R.card - 1, Finset.mem_range.mpr (Nat.sub_lt hr Nat.one_pos), rfl⟩))
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_range] at hi; exact hmono (by omega)

private lemma resWin_diam_lt {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) (m : ℕ) :
    (resWin R hr N m).max' (resWin_nonempty hN hR hr m) <
      (resWin R hr N m).min' (resWin_nonempty hN hR hr m) + N := by
  rw [resWin_max' hN hR hr, resWin_min' hN hR hr, ← resSeq_add_card hr N m]
  exact strictMono_resSeq hN hR hr (by omega)

private lemma resWin_image_mod {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) (m : ℕ) :
    (resWin R hr N m).image (· % N) = R := by
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact resSeq_mod_mem hN hR hr (m + i)
  · have hinj : Set.InjOn (· % N) (resWin R hr N m) := injOn_mod_of_diam_lt hN fun a ha b hb ↦ by
      have hmin := Finset.min'_le _ a ha
      have hmax := Finset.le_max' _ b hb
      have hdiam := resWin_diam_lt hN hR hr m
      omega
    rw [Finset.card_image_of_injOn hinj, resWin_card hN hR hr]

private lemma resWin_zero {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) : resWin R hr N 0 = R := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [resWin_card hN hR hr])
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_range] at hi
  rw [zero_add, resSeq, Nat.div_eq_of_lt hi, zero_mul, zero_add]
  exact Finset.orderEmbOfFin_mem R rfl _

private lemma resWin_sum {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) (m : ℕ) :
    ∑ x ∈ resWin R hr N m, x = (∑ u ∈ R, u) + m * N := by
  induction m with
  | zero => rw [resWin_zero hN hR hr, zero_mul, add_zero]
  | succ m ih =>
    have hinj : ∀ t : ℕ, Function.Injective (fun i ↦ resSeq R hr N (t + i)) :=
      fun t i₁ i₂ heq ↦ Nat.add_left_cancel ((strictMono_resSeq hN hR hr).injective heq)
    have hsum_m : ∑ x ∈ resWin R hr N m, x = ∑ i ∈ Finset.range R.card, resSeq R hr N (m + i) := by
      rw [resWin, Finset.sum_image fun i₁ _ i₂ _ h ↦ hinj m h]
    have hsum_succ : ∑ x ∈ resWin R hr N (m + 1), x =
        ∑ i ∈ Finset.range R.card, resSeq R hr N (m + 1 + i) := by
      rw [resWin, Finset.sum_image fun i₁ _ i₂ _ h ↦ hinj (m + 1) h]
    have hrc : R.card = (R.card - 1) + 1 := (Nat.sub_add_cancel hr).symm
    rw [hrc, Finset.sum_range_succ'] at hsum_m
    rw [hrc, Finset.sum_range_succ] at hsum_succ
    have hshift : ∑ i ∈ Finset.range (R.card - 1), resSeq R hr N (m + (i + 1)) =
        ∑ i ∈ Finset.range (R.card - 1), resSeq R hr N (m + 1 + i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [add_assoc, add_comm 1 i]
    have hlast : resSeq R hr N (m + 1 + (R.card - 1)) = resSeq R hr N m + N := by
      rw [show m + 1 + (R.card - 1) = m + R.card by omega, resSeq_add_card]
    rw [add_zero, hshift] at hsum_m
    rw [hlast] at hsum_succ
    calc ∑ x ∈ resWin R hr N (m + 1), x
        = (∑ i ∈ Finset.range (R.card - 1), resSeq R hr N (m + 1 + i) + resSeq R hr N m) + N := by
          rw [hsum_succ]; ring
      _ = (∑ u ∈ R, u) + (m + 1) * N := by rw [← hsum_m, ih]; ring

private lemma eq_resWin_of_image_mod_eq {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) {S₀ : Finset ℕ}
    (himg : S₀.image (· % N) = R) (hdiam : ∀ a ∈ S₀, ∀ b ∈ S₀, b < a + N) :
    ∃ m : ℕ, S₀ = resWin R hr N m := by
  have hcard : S₀.card = R.card := by
    rw [← himg, Finset.card_image_of_injOn (injOn_mod_of_diam_lt hN hdiam)]
  have hne : S₀.Nonempty := Finset.card_pos.mp (hcard ▸ hr)
  obtain ⟨m, hm⟩ := exists_resSeq_eq hr
    (himg ▸ Finset.mem_image_of_mem (· % N) (Finset.min'_mem S₀ hne))
  refine ⟨m, Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [resWin_card hN hR hr, hcard])⟩
  obtain ⟨t, rfl⟩ := exists_resSeq_eq hr (himg ▸ Finset.mem_image_of_mem (· % N) hx)
  have hmt : m ≤ t :=
    (strictMono_resSeq hN hR hr).le_iff_le.mp (hm ▸ Finset.min'_le S₀ _ hx)
  have htr : t < m + R.card := (strictMono_resSeq hN hR hr).lt_iff_lt.mp (by
    rw [resSeq_add_card, hm]; exact hdiam _ (Finset.min'_mem S₀ hne) _ hx)
  exact Finset.mem_image.mpr ⟨t - m, Finset.mem_range.mpr (by omega),
    by rw [Nat.add_sub_of_le hmt]⟩

/-! ### Case 1 and Case 2 fiber analysis for nonempty `R` -/

private lemma case1_diam_iff {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) {k m : ℕ} (hmk : m < k) :
    let S := insert ((k - m) * N) (resWin R hr N m)
    let hne : S.Nonempty := Finset.insert_nonempty _ _
    S.max' hne < S.min' hne + N ↔ (k - 1) * N < resSeq R hr N m + m * N ∧
      (m = 0 ∨ resSeq R hr N (m - 1) + (m - 1) * N < (k - 1) * N) := by
  intro S hne; set c := (k - m) * N
  have hw_ne := resWin_nonempty hN hR hr m
  rw [Finset.max'_insert _ _ hw_ne, Finset.min'_insert _ _ hw_ne,
    resWin_max' hN hR hr, resWin_min' hN hR hr]
  have hwin_lt : resSeq R hr N (m + (R.card - 1)) < resSeq R hr N m + N := by
    rw [← resSeq_add_card hr N m]; exact strictMono_resSeq hN hR hr (by omega)
  have hall_iff : max c (resSeq R hr N (m + (R.card - 1))) < min c (resSeq R hr N m) + N ↔
      c < resSeq R hr N m + N ∧ resSeq R hr N (m + (R.card - 1)) < c + N := by omega
  rw [hall_iff]
  have h1_iff : c < resSeq R hr N m + N ↔ (k - 1) * N < resSeq R hr N m + m * N := by
    have hkm : c + m * N = (k - 1) * N + N := by
      calc c + m * N = k * N := by rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hmk)]
        _ = ((k - 1) + 1) * N := by rw [Nat.sub_add_cancel (by omega)]
        _ = (k - 1) * N + N := by ring
    omega
  have h2_iff : resSeq R hr N (m + (R.card - 1)) < c + N ↔
      m = 0 ∨ resSeq R hr N (m - 1) + (m - 1) * N < (k - 1) * N := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [zero_add, true_or, iff_true]
      have hlt_N : resSeq R hr N (R.card - 1) < N := by
        rw [resSeq, Nat.div_eq_of_lt (by omega), zero_mul, zero_add]
        exact (resSeq_rem_bounds hN hR hr (R.card - 1)).2
      omega
    · simp only [hm_pos.ne', false_or]
      rw [show m + (R.card - 1) = (m - 1) + R.card by omega, resSeq_add_card hr N (m - 1)]
      have hkm : c + (m - 1) * N = (k - 1) * N := by
        rw [show k - 1 = (k - m) + (m - 1) by omega, add_mul]
      omega
  rw [h1_iff, h2_iff]

private lemma existsUnique_case1_index {N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) {k : ℕ} (hk : 1 ≤ k) :
    ∃! m : ℕ, m < k ∧ (k - 1) * N < resSeq R hr N m + m * N ∧
      (m = 0 ∨ resSeq R hr N (m - 1) + (m - 1) * N < (k - 1) * N) := by
  classical
  let g : ℕ → ℕ := fun m ↦ resSeq R hr N m + m * N
  have hg_mono : StrictMono g := fun m₁ m₂ hlt ↦
    Nat.add_lt_add (strictMono_resSeq hN hR hr hlt) (Nat.mul_lt_mul_of_pos_right hlt hN)
  have hg_ne : ∀ m : ℕ, g m ≠ (k - 1) * N := fun m heq ↦ by
    have hmod : g m % N = ((k - 1) * N) % N := congrArg (· % N) heq
    rw [Nat.mul_mod_left] at hmod
    have hgm : g m % N = resSeq R hr N m % N := Nat.add_mul_mod_self_right _ m N
    exact resSeq_mod_ne_zero hN hR hr m (hgm ▸ hmod)
  have hk_gt : (k - 1) * N < g (k - 1) := by
    have hpos := resSeq_pos hN hR hr (k - 1); dsimp [g]; omega
  have hex : ∃ m : ℕ, (k - 1) * N < g m := ⟨k - 1, hk_gt⟩
  let m₀ := Nat.find hex
  have hm₀_spec : (k - 1) * N < g m₀ := Nat.find_spec hex
  have hm₀_le : m₀ ≤ k - 1 := Nat.find_min' hex hk_gt
  have hm₀_prev : m₀ = 0 ∨ g (m₀ - 1) < (k - 1) * N := by
    rcases Nat.eq_zero_or_pos m₀ with h0 | hpos
    · exact Or.inl h0
    · have hnot : ¬ (k - 1) * N < g (m₀ - 1) := Nat.find_min hex (by omega)
      have hne := hg_ne (m₀ - 1); exact Or.inr (by omega)
  refine ⟨m₀, ⟨by omega, hm₀_spec, hm₀_prev⟩, fun m₁ ⟨_, hm₁_gt, hm₁_prev⟩ ↦ ?_⟩
  have hle : m₀ ≤ m₁ := Nat.find_min' hex hm₁_gt
  by_contra hne
  have hlt : m₀ < m₁ := lt_of_le_of_ne hle (Ne.symm hne)
  rcases hm₁_prev with rfl | hprev_lt
  · omega
  · have hmono_le : g m₀ ≤ g (m₁ - 1) := hg_mono.monotone (by omega)
    dsimp only [g] at hm₀_spec hmono_le; omega

private lemma decompose_mem_fiber {n N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) {p : n.Partition}
    (hp : p ∈ bressoudSubbaraoSet n N) (hres : resSet N p = R) :
    (0 ∉ p.parts.toFinset.image (· % N) ∧
        ∃ k ≥ 1, n = (∑ u ∈ R, u) + k * N ∧ p.parts.toFinset = resWin R hr N k) ∨
      (0 ∈ p.parts.toFinset.image (· % N) ∧
        ∃ k ≥ 1, ∃ m < k, n = (∑ u ∈ R, u) + k * N ∧
          p.parts.toFinset = insert ((k - m) * N) (resWin R hr N m)) := by
  set S := p.parts.toFinset
  have hp_dist : p ∈ distincts n := (mem_bressoudSubbaraoSet.mp hp).1
  have hN_le : N ≤ p.largestPart := (mem_bressoudSubbaraoSet.mp hp).2.1
  have hS_sum : ∑ x ∈ S, x = n := parts_toFinset_sum_of_mem_distincts hp_dist
  have hS_diam : ∀ a ∈ S, ∀ b ∈ S, b < a + N :=
    fun a ha b hb ↦ diam_lt_of_mem_bressoudSubbaraoSet hp ha hb
  have hS_inj : Set.InjOn (· % N) S := injOn_mod_of_diam_lt hN hS_diam
  let S₀ := S.filter fun x ↦ x % N ≠ 0
  have hS₀_img : S₀.image (· % N) = R := by
    rw [← hres, resSet]; ext y
    simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨x, ⟨hx, hx0⟩, hy⟩ ↦ ⟨hy ▸ hx0, x, hx, hy⟩,
      fun ⟨hy0, x, hx, hy⟩ ↦ ⟨x, ⟨hx, hy ▸ hy0⟩, hy⟩⟩
  obtain ⟨m, hm⟩ := eq_resWin_of_image_mod_eq hN hR hr hS₀_img
    (fun a ha b hb ↦ hS_diam a (Finset.mem_of_mem_filter a ha) b (Finset.mem_of_mem_filter b hb))
  by_cases h0 : 0 ∈ S.image (· % N)
  · right; refine ⟨h0, ?_⟩
    obtain ⟨c, hc_mem, hc_mod⟩ := Finset.mem_image.mp h0
    have hc_pos : 0 < c := p.parts_pos (Multiset.mem_toFinset.mp hc_mem)
    have hc_dvd : N ∣ c := Nat.dvd_of_mod_eq_zero hc_mod
    set q := c / N
    have hcq : q * N = c := Nat.div_mul_cancel hc_dvd
    have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hc_pos hc_dvd) hN
    have hS_eq : S = insert c S₀ := Finset.ext fun x ↦ by
      simp only [S₀, Finset.mem_insert, Finset.mem_filter]
      refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun hxc ↦ hxc ▸ hc_mem) fun h ↦ h.1⟩
      by_cases hx0 : x % N = 0
      · exact Or.inl (hS_inj hx hc_mem (hx0.trans hc_mod.symm))
      · exact Or.inr ⟨hx, hx0⟩
    have hc_notMem : c ∉ S₀ := by simp [S₀, hc_mod]
    have hsum_calc : n = (∑ u ∈ R, u) + (m + q) * N := by
      rw [← hS_sum, hS_eq, Finset.sum_insert hc_notMem, hm, resWin_sum hN hR hr, ← hcq]; ring
    refine ⟨m + q, by omega, m, by omega, hsum_calc, ?_⟩
    rw [hS_eq, hm, Nat.add_sub_cancel_left, hcq]
  · left; refine ⟨h0, ?_⟩
    have hS_eq : S = S₀ := Finset.ext fun x ↦ by
      simp only [S₀, Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨hx, fun hx0 ↦ h0 (hx0 ▸ Finset.mem_image_of_mem _ hx)⟩, fun h ↦ h.1⟩
    rw [hm] at hS_eq
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq; rw [resWin_zero hN hR hr] at hS_eq
      have hS_ne : p.parts.toFinset.Nonempty := by simpa [S, hS_eq] using Finset.card_pos.mp hr
      have hmax_lt : p.largestPart < N := by
        rw [largestPart_eq_max'_of_nonempty hS_ne]
        have hmem_R : p.parts.toFinset.max' hS_ne ∈ R := by
          have := Finset.max'_mem p.parts.toFinset hS_ne; rwa [← hS_eq]
        have := Finset.mem_Icc.mp (hR hmem_R); omega
      omega
    exact ⟨m, hm_pos, by rw [← hS_sum, hS_eq, resWin_sum hN hR hr], hS_eq⟩

private lemma card_fiber_noZero_eq {n N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) {k : ℕ} (hk : 1 ≤ k)
    (hnk : n = (∑ u ∈ R, u) + k * N) :
    ∃ p₂ : n.Partition, p₂.parts.card = R.card ∧
      ((bressoudSubbaraoSet n N).filter fun p ↦
        resSet N p = R ∧ 0 ∉ p.parts.toFinset.image (· % N)) = {p₂} := by
  have hp₂_sum : ∑ x ∈ resWin R hr N k, x = n := by rw [resWin_sum hN hR hr, hnk]
  let p₂ : n.Partition := ofFinset (resWin R hr N k) (resWin_pos hN hR hr k) hp₂_sum
  refine ⟨p₂, by rw [ofFinset_card, resWin_card hN hR hr], Finset.ext fun p ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hp_bs, hp_res, hp_no0⟩
    rcases decompose_mem_fiber hN hR hr hp_bs hp_res with
      ⟨_, k', _, hnk', hp_set⟩ | ⟨h0_in, _⟩
    · have hk_eq : k' = k := Nat.mul_right_cancel hN (by omega)
      subst k'
      exact eq_of_parts_toFinset_eq (mem_bressoudSubbaraoSet.mp hp_bs).1
        (ofFinset_mem_distincts _ _ _) (hp_set.trans (ofFinset_parts_toFinset _ _ _).symm)
    · exact absurd h0_in hp_no0
  · rintro rfl
    have hw_ne := resWin_nonempty hN hR hr k
    have hN_le_max : N ≤ (resWin R hr N k).max' hw_ne := by
      rw [resWin_max' hN hR hr]
      have hle_seq : resSeq R hr N (0 + R.card) ≤ resSeq R hr N (k + (R.card - 1)) :=
        (strictMono_resSeq hN hR hr).monotone (by omega)
      rw [resSeq_add_card] at hle_seq; have hpos0 := resSeq_pos hN hR hr 0; omega
    have hp₂_bs : p₂ ∈ bressoudSubbaraoSet n N :=
      ofFinset_mem_bressoudSubbaraoSet (resWin R hr N k) hw_ne _ hp₂_sum hN_le_max
        (resWin_diam_lt hN hR hr k)
    have hp₂_img : p₂.parts.toFinset.image (· % N) = R := by
      rw [ofFinset_parts_toFinset, resWin_image_mod hN hR hr]
    have h0_not_R : 0 ∉ R := fun h0 ↦ by have := Finset.mem_Icc.mp (hR h0); omega
    exact ⟨hp₂_bs, by rw [resSet, hp₂_img, Finset.erase_eq_of_notMem h0_not_R], by rwa [hp₂_img]⟩

private lemma card_fiber_hasZero_eq {n N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hr : 0 < R.card) {k : ℕ} (hk : 1 ≤ k)
    (hnk : n = (∑ u ∈ R, u) + k * N) :
    ∃ p₁ : n.Partition, p₁.parts.card = R.card + 1 ∧
      ((bressoudSubbaraoSet n N).filter fun p ↦
        resSet N p = R ∧ 0 ∈ p.parts.toFinset.image (· % N)) = {p₁} := by
  obtain ⟨m₀, ⟨hm₀_lt, hm₀_c1, hm₀_c2⟩, hm₀_uniq⟩ := existsUnique_case1_index hN hR hr hk
  set S₁ := insert ((k - m₀) * N) (resWin R hr N m₀)
  have hc₀_notMem : (k - m₀) * N ∉ resWin R hr N m₀ := fun hmem ↦ by
    have hmod := Finset.mem_image_of_mem (· % N) hmem
    rw [Nat.mul_mod_left, resWin_image_mod hN hR hr] at hmod
    have := Finset.mem_Icc.mp (hR hmod); omega
  have hS₁_pos : ∀ x ∈ S₁, 0 < x := fun x hx ↦
    (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ Nat.mul_pos (by omega) hN)
      (resWin_pos hN hR hr m₀ x)
  have hS₁_sum : ∑ x ∈ S₁, x = n := by
    rw [Finset.sum_insert hc₀_notMem, resWin_sum hN hR hr, hnk]
    have hk_split : (k - m₀) * N + m₀ * N = k * N := by
      rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hm₀_lt)]
    omega
  let p₁ : n.Partition := ofFinset S₁ hS₁_pos hS₁_sum
  refine ⟨p₁, by rw [ofFinset_card, Finset.card_insert_of_notMem hc₀_notMem, resWin_card hN hR hr],
    Finset.ext fun p ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hp_bs, hp_res, hp_has0⟩
    rcases decompose_mem_fiber hN hR hr hp_bs hp_res with
      ⟨hno0, _⟩ | ⟨_, k', _, m, hm_lt, hnk', hp_set⟩
    · exact absurd hp_has0 hno0
    · have hk_eq : k' = k := Nat.mul_right_cancel hN (by omega)
      subst k'
      have hp_ne : p.parts.toFinset.Nonempty := hp_set ▸ Finset.insert_nonempty _ _
      have hp_diam : p.parts.toFinset.max' hp_ne < p.parts.toFinset.min' hp_ne + N := by
        rw [← largestPart_eq_max'_of_nonempty hp_ne, ← smallestPart_eq_min'_of_nonempty hp_ne]
        exact (mem_bressoudSubbaraoSet.mp hp_bs).2.2
      have hm_cond := (case1_diam_iff hN hR hr hm_lt).mp (by simpa [hp_set] using hp_diam)
      have hm_eq : m = m₀ := hm₀_uniq m ⟨hm_lt, hm_cond.1, hm_cond.2⟩
      subst m
      exact eq_of_parts_toFinset_eq (mem_bressoudSubbaraoSet.mp hp_bs).1
        (ofFinset_mem_distincts _ _ _) (hp_set.trans (ofFinset_parts_toFinset _ _ _).symm)
  · rintro rfl
    have hS₁_ne : S₁.Nonempty := Finset.insert_nonempty _ _
    have hN_le_max : N ≤ S₁.max' hS₁_ne := by
      have hc_le := Finset.le_max' S₁ _ (Finset.mem_insert_self _ _)
      have hN_le_c : N ≤ (k - m₀) * N := by
        simpa using Nat.mul_le_mul_right N (show 1 ≤ k - m₀ by omega)
      exact hN_le_c.trans hc_le
    have hp₁_bs : p₁ ∈ bressoudSubbaraoSet n N :=
      ofFinset_mem_bressoudSubbaraoSet S₁ hS₁_ne hS₁_pos hS₁_sum hN_le_max
        ((case1_diam_iff hN hR hr hm₀_lt).mpr ⟨hm₀_c1, hm₀_c2⟩)
    have hp₁_img : p₁.parts.toFinset.image (· % N) = insert 0 R := by
      rw [ofFinset_parts_toFinset, Finset.image_insert, Nat.mul_mod_left,
        resWin_image_mod hN hR hr]
    have h0_not_R : 0 ∉ R := fun h0 ↦ by have := Finset.mem_Icc.mp (hR h0); omega
    exact ⟨hp₁_bs, by rw [resSet, hp₁_img, Finset.erase_insert h0_not_R],
      by rw [hp₁_img]; exact Finset.mem_insert_self 0 R⟩

private lemma sum_fiber_nonempty_eq_zero {n N : ℕ} (hN : 0 < N) {R : Finset ℕ}
    (hR : R ⊆ Finset.Icc 1 (N - 1)) (hR_ne : R.Nonempty) :
    ∑ p ∈ (bressoudSubbaraoSet n N).filter (fun p ↦ resSet N p = R),
      (-1 : ℤ) ^ (p.parts.card - 1) = 0 := by
  have hr : 0 < R.card := Finset.card_pos.mpr hR_ne
  by_cases hn_form : ∃ k ≥ 1, n = (∑ u ∈ R, u) + k * N
  · obtain ⟨k, hk, hnk⟩ := hn_form
    obtain ⟨p₂, hp₂_card, hp₂_fib⟩ := card_fiber_noZero_eq hN hR hr hk hnk
    obtain ⟨p₁, hp₁_card, hp₁_fib⟩ := card_fiber_hasZero_eq hN hR hr hk hnk
    have hsplit := Finset.sum_filter_add_sum_filter_not
      ((bressoudSubbaraoSet n N).filter fun p ↦ resSet N p = R)
      (fun p ↦ 0 ∈ p.parts.toFinset.image (· % N)) (fun p ↦ (-1 : ℤ) ^ (p.parts.card - 1))
    rw [Finset.filter_filter] at hsplit; rw [Finset.filter_filter] at hsplit
    rw [← hsplit, hp₁_fib, hp₂_fib, Finset.sum_singleton, Finset.sum_singleton,
      hp₁_card, hp₂_card, Nat.add_sub_cancel]
    have hrc : R.card = (R.card - 1) + 1 := (Nat.sub_add_cancel hr).symm
    conv_lhs => lhs; rw [hrc, pow_succ]
    ring
  · refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp; exfalso
    rcases decompose_mem_fiber hN hR hr hp.1 hp.2 with ⟨_, k, hk, hnk, _⟩ | ⟨_, k, hk, _, _, hnk, _⟩
    · exact hn_form ⟨k, hk, hnk⟩
    · exact hn_form ⟨k, hk, hnk⟩

/-- **Bressoud–Subbarao signed interval cancellation**: for positive integers `n` and `N`, the
signed sum of $(-1)^{\#(p) - 1}$ over `p ∈ bressoudSubbaraoSet n N` equals `1` if `N ∣ n` and `0`
otherwise. -/
theorem sum_bressoudSubbaraoSet_neg_one_pow {n N : ℕ} (hn : 0 < n) (hN : 0 < N) :
    ∑ p ∈ bressoudSubbaraoSet n N, (-1 : ℤ) ^ (p.parts.card - 1) =
      if N ∣ n then 1 else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := resSet N) (t := (Finset.Icc 1 (N - 1)).powerset)
    (fun p _ ↦ resSet_mem_powerset hN p), Finset.sum_eq_single ∅]
  · rw [filter_resSet_empty_eq hn hN]
    split_ifs with hdiv
    · rw [Finset.sum_singleton, indiscrete_parts hn.ne', Multiset.card_singleton]; simp
    · simp
  · intro R hR hR_ne
    exact sum_fiber_nonempty_eq_zero hN (Finset.mem_powerset.mp hR)
      (Finset.nonempty_iff_ne_empty.mpr hR_ne)
  · exact fun hnot ↦ absurd (Finset.empty_mem_powerset _) hnot

/-- Non-vacuity and multi-element cancellation witnesses at `n = 6` for `bressoudSubbaraoSet`:
at `N = 4` (`4 ∤ 6`) two partitions `{6}` and `{4, 2}` cancel to `0`, and at `N = 3` (`3 ∣ 6`)
three partitions `{6}`, `{4, 2}`, `{3, 2, 1}` sum to `1`. -/
theorem bressoudSubbaraoSet_six_witness :
    (bressoudSubbaraoSet 6 4).card = 2 ∧
      (∑ p ∈ bressoudSubbaraoSet 6 4, (-1 : ℤ) ^ (p.parts.card - 1) = 0) ∧
      (bressoudSubbaraoSet 6 3).card = 3 ∧
      (∑ p ∈ bressoudSubbaraoSet 6 3, (-1 : ℤ) ^ (p.parts.card - 1) = 1) := by
  let distinctSubsets : Finset (Finset ℕ) :=
    (Finset.Icc 1 6).powerset.filter fun S ↦ ∑ x ∈ S, x = 6
  have himg_dist : (distincts 6).image (fun p ↦ p.parts.toFinset) = distinctSubsets := by
    ext S
    simp only [distinctSubsets, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨fun x hx ↦ Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hx),
        p.le_of_mem_parts (Multiset.mem_toFinset.mp hx)⟩,
        parts_toFinset_sum_of_mem_distincts hp⟩
    · rintro ⟨hS, hsum⟩
      have hpos : ∀ x ∈ S, 0 < x := fun x hx ↦ (Finset.mem_Icc.mp (hS hx)).1
      exact ⟨ofFinset S hpos hsum, ofFinset_mem_distincts S hpos hsum,
        ofFinset_parts_toFinset S hpos hsum⟩
  have hbs_card : ∀ N : ℕ, (bressoudSubbaraoSet 6 N).card =
      (distinctSubsets.filter fun S ↦
        (∃ b ∈ S, N ≤ b) ∧ ∀ b ∈ S, ∀ a ∈ S, b < a + N).card := fun N ↦ by
    rw [← Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h ↦
      eq_of_parts_toFinset_eq (mem_bressoudSubbaraoSet.mp hp₁).1
        (mem_bressoudSubbaraoSet.mp hp₂).1 h]
    congr 1; rw [← himg_dist]; ext S; simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, (mem_bressoudSubbaraoSet.mp hp).1, rfl⟩,
        ⟨p.largestPart, Multiset.mem_toFinset.mpr (largestPart_mem_parts (by omega) p),
          (mem_bressoudSubbaraoSet.mp hp).2.1⟩,
        fun b hb a ha ↦ diam_lt_of_mem_bressoudSubbaraoSet hp ha hb⟩
    · rintro ⟨⟨p, hp, rfl⟩, ⟨b, hb, hNb⟩, hdiam⟩
      exact ⟨p, mem_bressoudSubbaraoSet.mpr ⟨hp,
        hNb.trans (le_largestPart_of_mem (Multiset.mem_toFinset.mp hb)),
        hdiam _ (Multiset.mem_toFinset.mpr (largestPart_mem_parts (by omega) p))
          _ (Multiset.mem_toFinset.mpr (smallestPart_mem_parts (by omega) p))⟩, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbs_card 4]; decide
  · simpa using sum_bressoudSubbaraoSet_neg_one_pow (n := 6) (N := 4) (by omega) (by omega)
  · rw [hbs_card 3]; decide
  · simpa using sum_bressoudSubbaraoSet_neg_one_pow (n := 6) (N := 3) (by omega) (by omega)

end Papers.arxiv_2210_03457
