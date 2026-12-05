module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Zoe
   Markman, Izah Tahir, Amanda Verga, "On Flattened Parking Functions", arXiv:2210.14206,
   https://arxiv.org/abs/2210.14206. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Bell
public import Papers.arxiv_2210_14206.InsertionDefs

import PaperLib.Combinatorics.Analytic.ImplicitTreeSeries
import Mathlib.Data.Fin.Tuple.Sort
import Papers.arxiv_2210_14206.WordOps

/-!
# Bell, Eulerian, and $(r, k)$-Bell Bijections for $\mathbf{1}_r$-Insertion Flattened Words

This module formalizes the set-partition cycling bijections and enumerative consequences in
Sections 4.1 and 4.2 of Elder, Harris, Markman, Tahir, and Verga,
*On Flattened Parking Functions* (`arXiv:2210.14206`), using standard Lean axioms.

## Main declarations

* **Beyene–Mantaci / Nabawanda block-cycling bijection**:
  * `augPermWord`, `IsRLMin`, `nextRLMin`, `permOfPartition`, `partitionOfPerm`,
    `finpartitionEquivCycledPerms`:
    explicit bijection between `Finpartition (Finset.univ : Finset (Fin M))` and permutations
    `σ : Equiv.Perm (Fin M)` whose zero-prepended word `0 :: (σ + 1)` is flattened, mapping blocks
    of size at least `2` to non-initial runs and block minima to right-to-left minima.
* **Master $(r, k)$-Bell and $r$-Bell bijections and counts**:
  * `IsPrefixIncreasing`, `rkBellPartitionsEquivPerm`, `rBellPartitionsEquiv`,
    `rkBellPartitionsEquiv`:
    explicit bijections between $r$-Bell / $(r, k)$-Bell set partitions of `Fin (n + r)` and
    $\mathrm{flat}(\mathcal{PF}_{n + 1}(\mathbf{1}_r))$ /
    $\mathrm{flat}_{k + 1}(\mathcal{PF}_{n + 1}(\mathbf{1}_r))$.
  * `flatInsCountRuns_oneMultiset_eq_rkBellCount`:
    $f(\mathbf{1}_r; n + 1, k + 1) = B_k(n, r)$.
  * `flatInsCount_oneMultiset_eq_rBellCount`:
    $f(\mathbf{1}_r; n + 1) = B(n, r)$.
* **Specializations to $T(n, k)$, Bell numbers, and Eulerian numbers**:
  * `setPartitionGeTwoCount_three_one`: $T(3, 1) = 4$.
  * `flatInsCountRuns_singleton_one_add_one_eq_setPartitionGeTwoCount`,
    `flatInsCountRuns_singleton_one_succ_eq_setPartitionGeTwoCount`:
    $f(\{1\}; n, k + 1) = T(n, k)$.
  * `flatInsCount_singleton_one_eq_bell`:
    $f(\{1\}; n) = B(n)$.
  * `flatInsertionPFOfRunsTwoEquiv`, `flatInsCountRuns_singleton_one_two_eq_eulerianNumber`:
    $f(\{1\}; n, 2) = A(n, 1)$.
* **Concrete $(r, k)$-Bell evaluations and Table 2 erratum**:
  * `rkBellCount_zero_zero_two`, `rkBellCount_zero_one_two`, `rkBellCount_one_one_two`,
    `rkBellCount_zero_two_two`, `rkBellCount_one_two_two`, `rkBellCount_two_two_two`,
    `rkBellCount_one_three_two`, `rkBellCount_two_three_two`, `rkBellCount_one_one_three`,
    `rkBellCount_one_two_three`, `rkBellCount_two_two_three`, `rkBellCount_zero_one_four`,
    `rkBellCount_one_one_four`, `rkBellCount_zero_zero_five`.
  * `rkBellCount_one_one_two_ne_one`, `rkBellCount_two_three_two_ne_seven`,
    `rkBellCount_two_two_three_ne_three`, `rkBellCount_one_one_four_ne_one`: compiling
    counterexamples to the unshifted Table 2 caption `"Table of values for B_k(n, r)"`.

## Source correspondence

* `main.tex`:
  * Section 4.1, lines 743–795 (`\label{thm:BellNumbers1Ins}`, and the example $T(3, 1) = 4$).
  * Section 4.2, lines 988–1094 (`\label{def:k_r_bell}`, the $r$-Bell
    summation corollary, and small-value evaluations from Table 2 / `\label{tab:my_label}`).

## Formalization Notes

* **Erratum #8 (`\label{tab:my_label}`, `main.tex` lines 1052–1094)**: Each subtable of Table 2 is
  captioned `"Table of values for B_k(n, r)"` (`2 ≤ r ≤ 5`, `1 ≤ n, k ≤ 5`), whereas row $n$ and
  column $k$ actually tabulate $f(\mathbf{1}_r; n, k) = B_{k - 1}(n - 1, r)$. Directly evaluating
  `rkBellCount` at the printed indices gives $B_1(1, 2) = 2 \neq 1$,
  $B_2(3, 2) = 18 \neq 7$, $B_2(2, 3) = 6 \neq 3$, and $B_1(1, 4) = 4 \neq 1$.
-/

namespace Papers.arxiv_2210_14206

public section

/-! ### Block minima, right-to-left minima, and the Beyene–Mantaci cycling bijection -/

private def blockMin {M : ℕ} (P : Finpartition (Finset.univ : Finset (Fin M))) (x : Fin M) :
    Fin M :=
  (P.part x).min' (P.part_nonempty.mpr (Finset.mem_univ x))

private lemma blockMin_mem {M : ℕ} (P : Finpartition (Finset.univ : Finset (Fin M)))
    (x : Fin M) : blockMin P x ∈ P.part x :=
  Finset.min'_mem _ _

private lemma blockMin_le_of_mem_part {M : ℕ} (P : Finpartition (Finset.univ : Finset (Fin M)))
    {x y : Fin M} (hy : y ∈ P.part x) : blockMin P x ≤ y :=
  Finset.min'_le _ y hy

private lemma blockMin_le {M : ℕ} (P : Finpartition (Finset.univ : Finset (Fin M))) (x : Fin M) :
    blockMin P x ≤ x :=
  blockMin_le_of_mem_part P (P.mem_part_self.mpr (Finset.mem_univ x))

private lemma part_blockMin {M : ℕ} (P : Finpartition (Finset.univ : Finset (Fin M)))
    (x : Fin M) : P.part (blockMin P x) = P.part x :=
  (P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)).mp (blockMin_mem P x)

private lemma blockMin_idem {M : ℕ} (P : Finpartition (Finset.univ : Finset (Fin M)))
    (x : Fin M) : blockMin P (blockMin P x) = blockMin P x := by
  have hp := part_blockMin P x
  exact le_antisymm
    (blockMin_le_of_mem_part P (hp.symm ▸ blockMin_mem P x))
    (blockMin_le_of_mem_part P (hp ▸ blockMin_mem P (blockMin P x)))

private lemma blockMin_eq_iff {M : ℕ} (P : Finpartition (Finset.univ : Finset (Fin M)))
    (x y : Fin M) : blockMin P x = blockMin P y ↔ P.part x = P.part y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← part_blockMin P x, h, part_blockMin P y]
  · exact le_antisymm
      (blockMin_le_of_mem_part P (h.symm ▸ blockMin_mem P y))
      (blockMin_le_of_mem_part P (h ▸ blockMin_mem P x))

private lemma mul_add_lt_iff {a b c d K : ℕ} (hc : c < K) (hd : d < K) :
    a * K + c < b * K + d ↔ a < b ∨ (a = b ∧ c < d) := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inl hab
    · exact Or.inr ⟨rfl, by omega⟩
    · have hle : (b + 1) * K ≤ a * K := Nat.mul_le_mul_right K hba
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega
  · rintro (hab | ⟨rfl, hcd⟩)
    · have hle : (a + 1) * K ≤ b * K := Nat.mul_le_mul_right K hab
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega
    · omega

private def partKey {M : ℕ} (P : Finpartition (Finset.univ : Finset (Fin M))) (x : Fin M) : ℕ :=
  ((blockMin P x).1 * 2 + if x = blockMin P x then 1 else 0) * (M + 1) + x.1

private lemma partKey_injective {M : ℕ} (P : Finpartition (Finset.univ : Finset (Fin M))) :
    Function.Injective (partKey P) := by
  intro x y hxy
  have hnlt₁ : ¬ partKey P x < partKey P y := by rw [hxy]; exact Nat.lt_irrefl _
  have hnlt₂ : ¬ partKey P y < partKey P x := by rw [hxy]; exact Nat.lt_irrefl _
  rw [partKey, partKey, mul_add_lt_iff (Nat.lt_succ_of_lt x.isLt) (Nat.lt_succ_of_lt y.isLt)]
    at hnlt₁
  rw [partKey, partKey, mul_add_lt_iff (Nat.lt_succ_of_lt y.isLt) (Nat.lt_succ_of_lt x.isLt)]
    at hnlt₂
  exact Fin.ext (by omega)

private lemma partKey_lt_iff {M : ℕ} (P : Finpartition (Finset.univ : Finset (Fin M)))
    (x y : Fin M) :
    partKey P x < partKey P y ↔
      blockMin P x < blockMin P y ∨
        (blockMin P x = blockMin P y ∧
          ((x ≠ blockMin P x ∧ y = blockMin P y) ∨
            ((x = blockMin P x ↔ y = blockMin P y) ∧ x < y))) := by
  rw [partKey, partKey, mul_add_lt_iff (Nat.lt_succ_of_lt x.isLt) (Nat.lt_succ_of_lt y.isLt)]
  split_ifs with hx hy hy <;> simp only [Fin.lt_def, Fin.ext_iff] <;> omega

/-- The zero-prepended word `0 :: (σ + 1)` on `Fin (M + 1)` associated to `σ : Equiv.Perm (Fin M)`.
-/
def augPermWord {M : ℕ} (σ : Equiv.Perm (Fin M)) : Fin (M + 1) → ℕ :=
  Fin.cons 0 (fun t : Fin M ↦ (σ t).1 + 1)

/-- Unapplied definitional equality for `augPermWord`. -/
theorem augPermWord_def {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    augPermWord σ = Fin.cons 0 (fun t : Fin M ↦ (σ t).1 + 1) := by rfl

/-- Evaluating `augPermWord σ` at `0` gives `0`. -/
@[simp]
theorem augPermWord_zero {M : ℕ} (σ : Equiv.Perm (Fin M)) : augPermWord σ 0 = 0 := by rfl

/-- Evaluating `augPermWord σ` at `t.succ` gives `(σ t).1 + 1`. -/
@[simp]
theorem augPermWord_succ {M : ℕ} (σ : Equiv.Perm (Fin M)) (t : Fin M) :
    augPermWord σ t.succ = (σ t).1 + 1 := by rfl

/-- Position `t : Fin M` is a right-to-left minimum of `σ : Equiv.Perm (Fin M)` if every strictly
later position carries a strictly larger value. -/
def IsRLMin {M : ℕ} (σ : Equiv.Perm (Fin M)) (t : Fin M) : Prop :=
  ∀ u : Fin M, t < u → σ t < σ u

/-- Decidability instance for `IsRLMin`. -/
instance instDecidablePredIsRLMin {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    DecidablePred (IsRLMin σ) :=
  fun t ↦ inferInstanceAs (Decidable (∀ u : Fin M, t < u → σ t < σ u))

/-- Unapplied definitional equality for `IsRLMin`. -/
theorem isRLMin_def {M : ℕ} (σ : Equiv.Perm (Fin M)) (t : Fin M) :
    IsRLMin σ t = ∀ u : Fin M, t < u → σ t < σ u := by rfl

/-- Membership characterization for `IsRLMin`. -/
theorem isRLMin_iff {M : ℕ} {σ : Equiv.Perm (Fin M)} {t : Fin M} :
    IsRLMin σ t ↔ ∀ u : Fin M, t < u → σ t < σ u := by rfl

/-- Map a set partition `P` of `Fin M` to a permutation on `Fin M` by ordering blocks by increasing
minimum element and cycling each block `{b₀ < b₁ < … < b_{m - 1}}` to `[b₁, …, b_{m - 1}, b₀]`. -/
def permOfPartition {M : ℕ} (P : Finpartition (Finset.univ : Finset (Fin M))) :
    Equiv.Perm (Fin M) :=
  Tuple.sort (partKey P)

private lemma strictMono_partKey_permOfPartition {M : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin M))) :
    StrictMono (partKey P ∘ permOfPartition P) :=
  (Tuple.monotone_sort (partKey P)).strictMono_of_injective
    ((partKey_injective P).comp (permOfPartition P).injective)

private lemma isRLMin_permOfPartition_iff {M : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin M))) (t : Fin M) :
    IsRLMin (permOfPartition P) t ↔
      permOfPartition P t = blockMin P (permOfPartition P t) := by
  let σ := permOfPartition P
  have hmono := strictMono_partKey_permOfPartition P
  constructor
  · intro hrl
    by_contra hne
    let b₀ := blockMin P (σ t)
    let u := σ.symm b₀
    have hσu : σ u = b₀ := σ.apply_symm_apply b₀
    have hb₀_min : blockMin P b₀ = b₀ := blockMin_idem P (σ t)
    have hkey : partKey P (σ t) < partKey P (σ u) := by
      rw [hσu, partKey_lt_iff]
      exact Or.inr ⟨hb₀_min.symm, Or.inl ⟨hne, hb₀_min.symm⟩⟩
    have htu : t < u := hmono.lt_iff_lt.mp hkey
    have hle : b₀ ≤ σ t := blockMin_le P (σ t)
    exact not_le_of_gt (hrl u htu) (hσu.symm ▸ hle)
  · intro heq u htu
    have hkey : partKey P (σ t) < partKey P (σ u) := hmono htu
    rw [partKey_lt_iff] at hkey
    rcases hkey with hlt | ⟨heq_min, (⟨hne, _⟩ | ⟨⟨hiff, _⟩, hlt⟩)⟩
    · rw [← heq] at hlt
      exact hlt.trans_le (blockMin_le P (σ u))
    · exact False.elim (hne heq)
    · have hu_eq : σ u = blockMin P (σ u) := hiff heq
      have htu_eq : σ t = σ u := heq.trans (heq_min.trans hu_eq.symm)
      exact False.elim (ne_of_lt hlt htu_eq)

private lemma isRunStart_augPermWord_succ_iff {M : ℕ} (σ : Equiv.Perm (Fin M)) (t : Fin M) :
    IsRunStart (augPermWord σ) t.succ ↔
      ∃ ht : 0 < t.1, σ t < σ ⟨t.1 - 1, (Nat.sub_lt ht Nat.one_pos).trans t.isLt⟩ := by
  rw [isRunStart_succ_iff, augPermWord_succ]
  rcases Nat.eq_zero_or_pos t.1 with ht0 | htpos
  · have hcs : t.castSucc = 0 := Fin.ext ht0
    rw [hcs, augPermWord_zero]
    simp [ht0]
  · have hcs : t.castSucc = (⟨t.1 - 1, (Nat.sub_lt htpos Nat.one_pos).trans t.isLt⟩ : Fin M).succ :=
      Fin.ext (by simp; omega)
    rw [hcs, augPermWord_succ]
    simp only [htpos, exists_true_left, Nat.add_lt_add_iff_right, Fin.lt_def]

private lemma isRunStart_augPermWord_permOfPartition_succ_iff {M : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin M))) (t : Fin M) :
    IsRunStart (augPermWord (permOfPartition P)) t.succ ↔
      permOfPartition P t = blockMin P (permOfPartition P t) ∧
        2 ≤ (P.part (permOfPartition P t)).card := by
  let σ := permOfPartition P
  have hmono := strictMono_partKey_permOfPartition P
  rw [isRunStart_augPermWord_succ_iff]
  constructor
  · rintro ⟨ht, hlt⟩
    let s : Fin M := ⟨t.1 - 1, (Nat.sub_lt ht Nat.one_pos).trans t.isLt⟩
    have hst : s < t := Fin.mk_lt_mk.mpr (Nat.sub_lt ht Nat.one_pos)
    have hkey : partKey P (σ s) < partKey P (σ t) := hmono hst
    rw [partKey_lt_iff] at hkey
    rcases hkey with hmin_lt | ⟨hmin_eq, (⟨_, ht_eq⟩ | ⟨_, hval_lt⟩)⟩
    · by_cases hs_eq : σ s = blockMin P (σ s)
      · rw [← hs_eq] at hmin_lt
        exact False.elim (not_lt_of_gt hlt (hmin_lt.trans_le (blockMin_le P (σ t))))
      · let b₀ := blockMin P (σ s)
        let u := σ.symm b₀
        have hσu : σ u = b₀ := σ.apply_symm_apply b₀
        have hb₀_min : blockMin P b₀ = b₀ := blockMin_idem P (σ s)
        have hk₁ : partKey P (σ s) < partKey P (σ u) := by
          rw [hσu, partKey_lt_iff]
          exact Or.inr ⟨hb₀_min.symm, Or.inl ⟨hs_eq, hb₀_min.symm⟩⟩
        have hk₂ : partKey P (σ u) < partKey P (σ t) := by
          rw [hσu, partKey_lt_iff]
          exact Or.inl (hb₀_min.symm ▸ hmin_lt)
        have hsu : t.1 - 1 < u.1 := hmono.lt_iff_lt.mp hk₁
        have hut : u.1 < t.1 := hmono.lt_iff_lt.mp hk₂
        exact False.elim (by omega)
    · have hpart : P.part (σ s) = P.part (σ t) := (blockMin_eq_iff P (σ s) (σ t)).mp hmin_eq
      have hcard : 2 ≤ (P.part (σ t)).card :=
        Finset.one_lt_card.mpr ⟨σ s, hpart ▸ P.mem_part_self.mpr (Finset.mem_univ _),
          σ t, P.mem_part_self.mpr (Finset.mem_univ _), σ.injective.ne (ne_of_lt hst)⟩
      exact ⟨ht_eq, hcard⟩
    · exact False.elim (not_lt_of_gt hlt hval_lt)
  · rintro ⟨ht_eq, hcard⟩
    obtain ⟨y, hy_mem, hy_ne⟩ := Finset.exists_mem_ne hcard (σ t)
    let u := σ.symm y
    have hσu : σ u = y := σ.apply_symm_apply y
    have hy_part : P.part y = P.part (σ t) :=
      (P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)).mp hy_mem
    have hy_min : blockMin P y = blockMin P (σ t) := (blockMin_eq_iff P y (σ t)).mpr hy_part
    have hkey_ut : partKey P (σ u) < partKey P (σ t) := by
      rw [hσu, partKey_lt_iff]
      exact Or.inr ⟨hy_min, Or.inl ⟨fun h ↦ hy_ne (h.trans (hy_min.trans ht_eq.symm)), ht_eq⟩⟩
    have hut : u < t := hmono.lt_iff_lt.mp hkey_ut
    have ht_pos : 0 < t.1 := Nat.lt_of_le_of_lt (Nat.zero_le u.1) hut
    refine ⟨ht_pos, ?_⟩
    let s : Fin M := ⟨t.1 - 1, (Nat.sub_lt ht_pos Nat.one_pos).trans t.isLt⟩
    have hus : u ≤ s := Fin.le_def.mpr (by have : u.1 < t.1 := hut; dsimp only [s]; omega)
    have hst : s < t := Fin.mk_lt_mk.mpr (Nat.sub_lt ht_pos Nat.one_pos)
    have hk_us : partKey P (σ u) ≤ partKey P (σ s) := hmono.monotone hus
    have hk_st : partKey P (σ s) < partKey P (σ t) := hmono hst
    have hmin_us : blockMin P (σ u) ≤ blockMin P (σ s) := by
      rcases eq_or_lt_of_le hk_us with heq | hlt
      · rw [partKey_injective P heq]
      · rw [partKey_lt_iff] at hlt
        rcases hlt with h1 | ⟨h2, _⟩
        · exact h1.le
        · exact h2.le
    have hmin_st : blockMin P (σ s) ≤ blockMin P (σ t) := by
      rw [partKey_lt_iff] at hk_st
      rcases hk_st with h1 | ⟨h2, _⟩
      · exact h1.le
      · exact h2.le
    have hs_min : blockMin P (σ s) = blockMin P (σ t) :=
      le_antisymm hmin_st ((hσu ▸ hy_min).symm.trans_le hmin_us)
    have hs_mem : σ s ∈ P.part (σ t) := by
      rw [← (blockMin_eq_iff P (σ s) (σ t)).mp hs_min]
      exact P.mem_part_self.mpr (Finset.mem_univ _)
    have hle : σ t ≤ σ s := ht_eq.symm ▸ blockMin_le_of_mem_part P hs_mem
    exact lt_of_le_of_ne hle (σ.injective.ne (ne_of_lt hst).symm)

/-- For every set partition `P` of `Fin M`, `augPermWord (permOfPartition P)` is flattened. -/
theorem isFlattened_augPermWord_permOfPartition {M : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin M))) :
    IsFlattened (augPermWord (permOfPartition P)) := by
  intro i j hi hj hij
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨s, rfl⟩
  · simp
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨t, rfl⟩
    · exact False.elim (Fin.succ_ne_zero s (Fin.le_zero_iff.mp hij))
    · rw [augPermWord_succ, augPermWord_succ]
      obtain ⟨hs_eq, _⟩ := (isRunStart_augPermWord_permOfPartition_succ_iff P s).mp hi
      obtain ⟨ht_eq, _⟩ := (isRunStart_augPermWord_permOfPartition_succ_iff P t).mp hj
      have hst : s ≤ t := Fin.succ_le_succ_iff.mp hij
      rcases eq_or_lt_of_le hst with rfl | hlt
      · exact le_rfl
      · have hk := (strictMono_partKey_permOfPartition P) hlt
        rw [Function.comp_apply, Function.comp_apply, partKey_lt_iff] at hk
        have hmin_le : blockMin P (permOfPartition P s) ≤ blockMin P (permOfPartition P t) := by
          rcases hk with h1 | ⟨h2, _⟩
          · exact h1.le
          · exact h2.le
        have hval_le : permOfPartition P s ≤ permOfPartition P t := by
          rw [hs_eq, ht_eq]; exact hmin_le
        exact Nat.succ_le_succ hval_le

/-- The number of runs of `augPermWord (permOfPartition P)` equals one plus the number of blocks of
`P` of cardinality at least `2`. -/
theorem runCount_augPermWord_permOfPartition {M : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin M))) :
    runCount (augPermWord (permOfPartition P)) =
      (P.parts.filter fun B ↦ 2 ≤ B.card).card + 1 := by
  let σ := permOfPartition P
  rw [runCount_succ_eq_add_one]
  congr 1
  have hfilter : (Finset.univ.filter fun t : Fin M ↦
      augPermWord σ t.succ < augPermWord σ t.castSucc) =
      Finset.univ.filter fun t : Fin M ↦
        σ t = blockMin P (σ t) ∧ 2 ≤ (P.part (σ t)).card := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← isRunStart_succ_iff]
    exact isRunStart_augPermWord_permOfPartition_succ_iff P t
  rw [hfilter]
  refine Finset.card_bij (fun t _ ↦ P.part (σ t))
    (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun B hB ↦ ?_)
  · obtain ⟨_, hcard⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨P.part_mem.mpr (Finset.mem_univ _), hcard⟩
  · obtain ⟨h₁, _⟩ := (Finset.mem_filter.mp ht₁).2
    obtain ⟨h₂, _⟩ := (Finset.mem_filter.mp ht₂).2
    have hm : blockMin P (σ t₁) = blockMin P (σ t₂) := (blockMin_eq_iff P _ _).mpr heq
    exact σ.injective (h₁.trans (hm.trans h₂.symm))
  · obtain ⟨hBp, hcard⟩ := Finset.mem_filter.mp hB
    let m := B.min' (P.nonempty_of_mem_parts hBp)
    have hmB : m ∈ B := Finset.min'_mem B (P.nonempty_of_mem_parts hBp)
    have hpart_m : P.part m = B := P.part_eq_of_mem hBp hmB
    refine ⟨σ.symm m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · simp only [σ.apply_symm_apply, blockMin, hpart_m, m]
    · simp only [σ.apply_symm_apply, hpart_m, hcard]
    · simp only [σ.apply_symm_apply, hpart_m]

private lemma rlMin_filter_nonempty {M : ℕ} (σ : Equiv.Perm (Fin M)) (t : Fin M) :
    (Finset.univ.filter fun u : Fin M ↦ t ≤ u ∧ IsRLMin σ u).Nonempty := by
  have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
  let last : Fin M := ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
  refine ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
  · exact Fin.le_def.mpr (by have := t.isLt; dsimp only [last]; omega)
  · intro u hu
    have hlt : last.1 < u.1 := hu
    exact False.elim (by have := u.isLt; dsimp only [last] at hlt; omega)

/-- The least right-to-left minimum position of `σ : Equiv.Perm (Fin M)` at or to the right of
`t : Fin M`. -/
def nextRLMin {M : ℕ} (σ : Equiv.Perm (Fin M)) (t : Fin M) : Fin M :=
  (Finset.univ.filter fun u : Fin M ↦ t ≤ u ∧ IsRLMin σ u).min' (rlMin_filter_nonempty σ t)

private lemma le_nextRLMin {M : ℕ} (σ : Equiv.Perm (Fin M)) (t : Fin M) :
    t ≤ nextRLMin σ t :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (rlMin_filter_nonempty σ t))).2.1

private lemma isRLMin_nextRLMin {M : ℕ} (σ : Equiv.Perm (Fin M)) (t : Fin M) :
    IsRLMin σ (nextRLMin σ t) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (rlMin_filter_nonempty σ t))).2.2

private lemma nextRLMin_le_of_isRLMin {M : ℕ} (σ : Equiv.Perm (Fin M)) {t u : Fin M}
    (htu : t ≤ u) (hu : IsRLMin σ u) : nextRLMin σ t ≤ u :=
  Finset.min'_le _ u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htu, hu⟩)

private lemma nextRLMin_eq_of_isRLMin {M : ℕ} (σ : Equiv.Perm (Fin M)) {t r : Fin M}
    (hr : IsRLMin σ r) (htr : t ≤ r) (hnone : ∀ u : Fin M, t ≤ u → u < r → ¬ IsRLMin σ u) :
    nextRLMin σ t = r := by
  have hle : nextRLMin σ t ≤ r := nextRLMin_le_of_isRLMin σ htr hr
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq
  · exact False.elim (hnone _ (le_nextRLMin σ t) hlt (isRLMin_nextRLMin σ t))

private lemma nextRLMin_eq_self_iff {M : ℕ} (σ : Equiv.Perm (Fin M)) (t : Fin M) :
    nextRLMin σ t = t ↔ IsRLMin σ t :=
  ⟨fun h ↦ h ▸ isRLMin_nextRLMin σ t,
    fun ht ↦ le_antisymm (nextRLMin_le_of_isRLMin σ le_rfl ht) (le_nextRLMin σ t)⟩

private lemma nextRLMin_idem {M : ℕ} (σ : Equiv.Perm (Fin M)) (t : Fin M) :
    nextRLMin σ (nextRLMin σ t) = nextRLMin σ t :=
  (nextRLMin_eq_self_iff σ _).mpr (isRLMin_nextRLMin σ t)

private lemma apply_nextRLMin_lt_of_lt {M : ℕ} (σ : Equiv.Perm (Fin M)) {t : Fin M}
    (hlt : t < nextRLMin σ t) : σ (nextRLMin σ t) < σ t := by
  let r := nextRLMin σ t
  by_contra hnot
  have hlt_val : σ t < σ r :=
    lt_of_le_of_ne (not_lt.mp hnot) (σ.injective.ne (ne_of_lt hlt))
  let A := Finset.univ.filter fun w : Fin M ↦ t ≤ w ∧ w < r ∧ σ w < σ r
  have hAne : A.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlt, hlt_val⟩⟩
  let w₀ := A.max' hAne
  obtain ⟨htw₀, hw₀r, hσw₀⟩ := (Finset.mem_filter.mp (Finset.max'_mem A hAne)).2
  have hrl_w₀ : IsRLMin σ w₀ := by
    intro z hw₀z
    rcases lt_trichotomy z r with hzr | rfl | hrz
    · by_contra hnot_z
      have hσz : σ z < σ r := (not_lt.mp hnot_z).trans_lt hσw₀
      have hzA : z ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, htw₀.trans hw₀z.le, hzr, hσz⟩
      exact not_le_of_gt hw₀z (Finset.le_max' A z hzA)
    · exact hσw₀
    · exact hσw₀.trans (isRLMin_nextRLMin σ t z hrz)
  exact not_le_of_gt hw₀r (nextRLMin_le_of_isRLMin σ htw₀ hrl_w₀)

private lemma apply_nextRLMin_le {M : ℕ} (σ : Equiv.Perm (Fin M)) (t : Fin M) :
    σ (nextRLMin σ t) ≤ σ t := by
  rcases eq_or_lt_of_le (le_nextRLMin σ t) with heq | hlt
  · rw [← heq]
  · exact (apply_nextRLMin_lt_of_lt σ hlt).le

private def kerRLMin {M : ℕ} (σ : Equiv.Perm (Fin M)) : Setoid (Fin M) :=
  Setoid.ker fun x : Fin M ↦ nextRLMin σ (σ.symm x)

private instance instDecidableRelKerRLMin {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    DecidableRel (kerRLMin σ).r :=
  fun x y ↦ inferInstanceAs (Decidable (nextRLMin σ (σ.symm x) = nextRLMin σ (σ.symm y)))

/-- Recover a set partition of `Fin M` from a permutation `σ : Equiv.Perm (Fin M)` by grouping
entries that share the same next right-to-left minimum position in `σ`. -/
def partitionOfPerm {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    Finpartition (Finset.univ : Finset (Fin M)) :=
  Finpartition.ofSetoid (kerRLMin σ)

/-- Two elements `x, y : Fin M` lie in the same block of `partitionOfPerm σ` iff their positions in
`σ` have the same `nextRLMin`. -/
theorem mem_part_partitionOfPerm_iff {M : ℕ} (σ : Equiv.Perm (Fin M)) (x y : Fin M) :
    y ∈ (partitionOfPerm σ).part x ↔ nextRLMin σ (σ.symm x) = nextRLMin σ (σ.symm y) := by
  exact Finpartition.mem_part_ofSetoid_iff_rel (s := kerRLMin σ)

private lemma finpartition_univ_ext {M : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin M))} (h : ∀ x : Fin M, P.part x = Q.part x) :
    P = Q := by
  ext B
  constructor
  · intro hB
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    rw [← P.part_eq_of_mem hB hx, h x]
    exact Q.part_mem.mpr (Finset.mem_univ x)
  · intro hB
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hB
    rw [← Q.part_eq_of_mem hB hx, ← h x]
    exact P.part_mem.mpr (Finset.mem_univ x)

private lemma nextRLMin_permOfPartition {M : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin M))) (s : Fin M) :
    nextRLMin (permOfPartition P) s =
      (permOfPartition P).symm (blockMin P (permOfPartition P s)) := by
  let σ := permOfPartition P
  have hmono := strictMono_partKey_permOfPartition P
  let b₀ := blockMin P (σ s)
  let r := σ.symm b₀
  have hσr : σ r = b₀ := σ.apply_symm_apply b₀
  have hb₀_min : blockMin P b₀ = b₀ := blockMin_idem P (σ s)
  have hrl_r : IsRLMin σ r :=
    (isRLMin_permOfPartition_iff P r).mpr (by rw [hσr, hb₀_min])
  have hsr : s ≤ r := by
    by_cases hs_eq : σ s = b₀
    · exact le_of_eq (σ.injective (hs_eq.trans hσr.symm))
    · have hk : partKey P (σ s) < partKey P (σ r) := by
        rw [hσr, partKey_lt_iff]
        exact Or.inr ⟨hb₀_min.symm, Or.inl ⟨hs_eq, hb₀_min.symm⟩⟩
      exact (hmono.lt_iff_lt.mp hk).le
  refine nextRLMin_eq_of_isRLMin σ hrl_r hsr fun u hsu hur hrl_u ↦ ?_
  have hu_eq : σ u = blockMin P (σ u) := (isRLMin_permOfPartition_iff P u).mp hrl_u
  have hk_su : partKey P (σ s) ≤ partKey P (σ u) := hmono.monotone hsu
  have hk_ur : partKey P (σ u) < partKey P (σ r) := hmono hur
  have hmin_su : b₀ ≤ blockMin P (σ u) := by
    change blockMin P (σ s) ≤ blockMin P (σ u)
    rcases eq_or_lt_of_le hk_su with heq | hlt
    · rw [partKey_injective P heq]
    · rw [partKey_lt_iff] at hlt
      rcases hlt with h1 | ⟨h2, _⟩
      · exact h1.le
      · exact h2.le
  have hmin_ur : blockMin P (σ u) ≤ b₀ := by
    rw [hσr, partKey_lt_iff] at hk_ur
    rcases hk_ur with h1 | ⟨h2, _⟩
    · exact (hb₀_min ▸ h1).le
    · exact (hb₀_min ▸ h2).le
  have hu_b₀ : σ u = b₀ := hu_eq.trans (le_antisymm hmin_ur hmin_su)
  exact ne_of_lt hur (σ.injective (hu_b₀.trans hσr.symm))

/-- Left inverse of the block-cycling map: `partitionOfPerm (permOfPartition P) = P`. -/
@[simp]
theorem partitionOfPerm_permOfPartition {M : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin M))) :
    partitionOfPerm (permOfPartition P) = P := by
  refine finpartition_univ_ext fun x ↦ ?_
  ext y
  rw [mem_part_partitionOfPerm_iff, nextRLMin_permOfPartition, nextRLMin_permOfPartition,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.symm_apply_eq,
    Equiv.apply_symm_apply, blockMin_eq_iff, eq_comm]
  exact (P.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x)).symm

private lemma blockMin_partitionOfPerm_apply {M : ℕ} (σ : Equiv.Perm (Fin M)) (u : Fin M) :
    blockMin (partitionOfPerm σ) (σ u) = σ (nextRLMin σ u) := by
  let P := partitionOfPerm σ
  let r := nextRLMin σ u
  have hr_mem : σ r ∈ P.part (σ u) := by
    rw [mem_part_partitionOfPerm_iff, σ.symm_apply_apply, σ.symm_apply_apply]
    exact (nextRLMin_idem σ u).symm
  refine le_antisymm (blockMin_le_of_mem_part P hr_mem) ?_
  have hmin_mem : blockMin P (σ u) ∈ P.part (σ u) := blockMin_mem P (σ u)
  rw [mem_part_partitionOfPerm_iff, σ.symm_apply_apply] at hmin_mem
  have hle := apply_nextRLMin_le σ (σ.symm (blockMin P (σ u)))
  rwa [← hmin_mem, σ.apply_symm_apply] at hle

private lemma strictMono_between_rlMin_of_isFlattened {M : ℕ} {σ : Equiv.Perm (Fin M)}
    (hflat : IsFlattened (augPermWord σ)) {s t : Fin M} (hst : s < t)
    (htr : t < nextRLMin σ s) : σ s < σ t := by
  let r := nextRLMin σ s
  obtain ⟨a, ha⟩ := s
  obtain ⟨b, hb⟩ := t
  have hab : a < b := hst
  have hstep : ∀ q : ℕ, a ≤ q → (hq1 : q + 1 < r.1) →
      σ ⟨q, Nat.lt_trans (Nat.lt_succ_self q) (hq1.trans r.isLt)⟩ <
        σ ⟨q + 1, hq1.trans r.isLt⟩ := by
    intro q haq hq1
    let u₀ : Fin M := ⟨q, Nat.lt_trans (Nat.lt_succ_self q) (hq1.trans r.isLt)⟩
    let u₁ : Fin M := ⟨q + 1, hq1.trans r.isLt⟩
    have hnext_u₁ : nextRLMin σ u₁ = r := by
      refine nextRLMin_eq_of_isRLMin σ (isRLMin_nextRLMin σ ⟨a, ha⟩)
        (Fin.le_def.mpr hq1.le) fun w hu₁w hwr hrl_w ↦ ?_
      have hsw : (⟨a, ha⟩ : Fin M) ≤ w :=
        Fin.le_def.mpr (Nat.le_trans haq (Nat.le_trans (Nat.le_succ q) hu₁w))
      exact not_le_of_gt hwr (nextRLMin_le_of_isRLMin σ hsw hrl_w)
    have hr_lt_u₁ : σ r < σ u₁ := by
      rw [← hnext_u₁]
      exact apply_nextRLMin_lt_of_lt σ (hnext_u₁.symm ▸ Fin.mk_lt_mk.mpr hq1)
    by_contra hnot
    have hu₁_lt_u₀ : σ u₁ < σ u₀ :=
      lt_of_le_of_ne (not_lt.mp hnot)
        (σ.injective.ne (Fin.ne_of_val_ne (Nat.succ_ne_self q)))
    have hrs : IsRunStart (augPermWord σ) u₁.succ :=
      (isRunStart_augPermWord_succ_iff σ u₁).mpr ⟨Nat.succ_pos q, hu₁_lt_u₀⟩
    have hle_aug := apply_le_of_isFlattened_of_isRunStart hflat hrs
      (Fin.succ_le_succ_iff.mpr (Fin.le_def.mpr hq1.le))
    rw [augPermWord_succ, augPermWord_succ] at hle_aug
    exact not_lt_of_ge (Fin.le_def.mpr (Nat.le_of_succ_le_succ hle_aug)) hr_lt_u₁
  have hrec : ∀ k : ℕ, (hk : a + 1 + k < r.1) →
      σ ⟨a, ha⟩ < σ ⟨a + 1 + k, hk.trans r.isLt⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact hstep a le_rfl hk
    | succ k ih =>
      intro hk
      have hk' : a + 1 + k < r.1 := by omega
      exact (ih hk').trans (hstep (a + 1 + k) (by omega) hk)
  have hb_eq : (⟨b, hb⟩ : Fin M) = ⟨a + 1 + (b - a - 1), by have : b < r.1 := htr; omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hb_eq]
  exact hrec (b - a - 1) (by have : b < r.1 := htr; omega)

private lemma perm_eq_of_strictMono_comp {M : ℕ} {f : Fin M → ℕ}
    (τ σ : Equiv.Perm (Fin M)) (hτ : StrictMono (f ∘ τ)) (hσ : StrictMono (f ∘ σ)) :
    τ = σ := by
  let δ : Equiv.Perm (Fin M) := σ.trans τ.symm
  have hδ_app : ∀ i : Fin M, τ (δ i) = σ i := fun i ↦ τ.apply_symm_apply (σ i)
  have hδ : StrictMono (δ : Fin M → Fin M) := fun i j hij ↦ by
    refine hτ.lt_iff_lt.mp ?_
    simp only [Function.comp_apply, hδ_app]
    exact hσ hij
  have hδ_inv : StrictMono (δ.symm : Fin M → Fin M) := fun i j hij ↦ by
    by_contra hge
    exact not_le_of_gt hij (by simpa using hδ.monotone (not_lt.mp hge))
  have hge_id : ∀ ρ : Equiv.Perm (Fin M), StrictMono (ρ : Fin M → Fin M) →
      ∀ i : Fin M, i ≤ ρ i := by
    intro ρ hρ ⟨k, hk⟩
    induction k with
    | zero => exact Fin.le_def.mpr (Nat.zero_le _)
    | succ m ih =>
      have hm : m < M := Nat.lt_of_succ_lt hk
      have hlt : ρ ⟨m, hm⟩ < ρ ⟨m + 1, hk⟩ := hρ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      exact Fin.le_def.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt (Fin.le_def.mp (ih hm)) hlt))
  ext i
  have hδi : δ i = i :=
    le_antisymm (by simpa using hge_id δ.symm hδ_inv (δ i)) (hge_id δ hδ i)
  exact congrArg Fin.val ((congrArg τ hδi).symm.trans (hδ_app i))

/-- Right inverse of the block-cycling map on flattened zero-augmented permutations:
`permOfPartition (partitionOfPerm σ) = σ`. -/
theorem permOfPartition_partitionOfPerm {M : ℕ} {σ : Equiv.Perm (Fin M)}
    (hflat : IsFlattened (augPermWord σ)) :
    permOfPartition (partitionOfPerm σ) = σ := by
  let P := partitionOfPerm σ
  refine perm_eq_of_strictMono_comp (permOfPartition P) σ
    (strictMono_partKey_permOfPartition P) fun s t hst ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, partKey_lt_iff,
    blockMin_partitionOfPerm_apply, blockMin_partitionOfPerm_apply]
  have hr_le : nextRLMin σ s ≤ nextRLMin σ t :=
    nextRLMin_le_of_isRLMin σ (hst.le.trans (le_nextRLMin σ t)) (isRLMin_nextRLMin σ t)
  rcases lt_or_eq_of_le hr_le with hr_lt | hr_eq
  · exact Or.inl (isRLMin_nextRLMin σ s _ hr_lt)
  · refine Or.inr ⟨congrArg σ hr_eq, ?_⟩
    have ht_le : t ≤ nextRLMin σ s := hr_eq ▸ le_nextRLMin σ t
    rcases eq_or_lt_of_le ht_le with ht_eq | ht_lt
    · refine Or.inl ⟨fun hs_eq ↦ ne_of_lt (hst.trans_eq ht_eq) (σ.injective hs_eq), ?_⟩
      rw [← hr_eq, ht_eq]
    · refine Or.inr ⟨⟨fun hs_eq ↦ False.elim (ne_of_lt (hst.trans ht_lt) (σ.injective hs_eq)),
          fun ht_eq ↦ False.elim (ne_of_lt ht_lt (σ.injective (hr_eq ▸ ht_eq)))⟩, ?_⟩
      exact strictMono_between_rlMin_of_isFlattened hflat hst ht_lt

/-- Explicit Beyene–Mantaci / Nabawanda bijection between set partitions of `Fin M` and
permutations `σ : Equiv.Perm (Fin M)` whose zero-augmented word `augPermWord σ` is flattened. -/
def finpartitionEquivCycledPerms (M : ℕ) :
    Finpartition (Finset.univ : Finset (Fin M)) ≃
      {σ : Equiv.Perm (Fin M) // IsFlattened (augPermWord σ)} where
  toFun P := ⟨permOfPartition P, isFlattened_augPermWord_permOfPartition P⟩
  invFun σ := partitionOfPerm σ.1
  left_inv P := partitionOfPerm_permOfPartition P
  right_inv σ := Subtype.ext (permOfPartition_partitionOfPerm σ.2)

/-! ### Prefix-increasing permutations and the $(r, k)$-Bell collapsing bijection -/

/-- A permutation `σ : Equiv.Perm (Fin M)` is *`r`-prefix-increasing* if all values strictly
smaller than `r` appear in strictly increasing order from left to right. -/
def IsPrefixIncreasing (r : ℕ) {M : ℕ} (σ : Equiv.Perm (Fin M)) : Prop :=
  ∀ s t : Fin M, (σ s).1 < r → (σ t).1 < r → s < t → σ s < σ t

/-- Decidability instance for `IsPrefixIncreasing`. -/
instance instDecidableIsPrefixIncreasing (r : ℕ) {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    Decidable (IsPrefixIncreasing r σ) :=
  inferInstanceAs (Decidable (∀ s t : Fin M, (σ s).1 < r → (σ t).1 < r → s < t → σ s < σ t))

/-- Unapplied definitional equality for `IsPrefixIncreasing`. -/
theorem isPrefixIncreasing_def (r : ℕ) {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    IsPrefixIncreasing r σ =
      ∀ s t : Fin M, (σ s).1 < r → (σ t).1 < r → s < t → σ s < σ t := by rfl

/-- Characterization of `IsPrefixIncreasing` via right-to-left minima: `0, …, r - 1` appear in
increasing order from left to right iff every position carrying a value `< r` is a right-to-left
minimum of `σ`. -/
theorem isPrefixIncreasing_iff_forall_lt_isRLMin (r : ℕ) {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    IsPrefixIncreasing r σ ↔ ∀ t : Fin M, (σ t).1 < r → IsRLMin σ t := by
  constructor
  · intro hinc t ht u htu
    by_cases hu : (σ u).1 < r
    · exact hinc t u ht hu htu
    · exact Fin.lt_def.mpr (lt_of_lt_of_le ht (not_lt.mp hu))
  · intro hrl s t hs _ hst
    exact hrl s hs t hst

private lemma mem_rBellPartitions_iff_blockMin_eq (n r : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin (n + r)))) :
    P ∈ rBellPartitions n r ↔ ∀ x : Fin (n + r), x.1 < r → blockMin P x = x := by
  rw [mem_rBellPartitions]
  constructor
  · intro hP x hx
    let m := blockMin P x
    have hm_le : m ≤ x := blockMin_le P x
    have hm_lt : m.1 < r := lt_of_le_of_lt hm_le hx
    by_contra hne
    have hfin_ne : (⟨m.1, hm_lt⟩ : Fin r) ≠ ⟨x.1, hx⟩ :=
      fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h))
    exact hP ⟨m.1, hm_lt⟩ ⟨x.1, hx⟩ hfin_ne (part_blockMin P x)
  · intro hmin i j hij hpart
    let i' : Fin (n + r) := ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left r n)⟩
    let j' : Fin (n + r) := ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_left r n)⟩
    have heq : i' = j' := by
      rw [← hmin i' i.isLt, ← hmin j' j.isLt]
      exact (blockMin_eq_iff P i' j').mpr hpart
    exact hij (Fin.ext (by simpa [i', j'] using congrArg Fin.val heq))

private lemma isPrefixIncreasing_permOfPartition_iff (n r : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin (n + r)))) :
    IsPrefixIncreasing r (permOfPartition P) ↔ P ∈ rBellPartitions n r := by
  rw [isPrefixIncreasing_iff_forall_lt_isRLMin, mem_rBellPartitions_iff_blockMin_eq]
  constructor
  · intro h x hx
    have hrl := h ((permOfPartition P).symm x) (by simpa using hx)
    rw [isRLMin_permOfPartition_iff, Equiv.apply_symm_apply] at hrl
    exact hrl.symm
  · intro h t ht
    exact (isRLMin_permOfPartition_iff P t).mpr (h _ ht).symm

/-- Bijection between `rkBellPartitions k n r` and `r`-prefix-increasing permutations on
`Fin (n + r)` whose zero-augmented word is flattened with `k + 1` runs. -/
def rkBellPartitionsEquivPerm (k n r : ℕ) :
    {P // P ∈ rkBellPartitions k n r} ≃
      {σ : Equiv.Perm (Fin (n + r)) //
        IsPrefixIncreasing r σ ∧ IsFlattened (augPermWord σ) ∧
          runCount (augPermWord σ) = k + 1} where
  toFun P :=
    ⟨permOfPartition P.1,
      (isPrefixIncreasing_permOfPartition_iff n r P.1).mpr (mem_rkBellPartitions.mp P.2).1,
      isFlattened_augPermWord_permOfPartition P.1,
      by rw [runCount_augPermWord_permOfPartition, (mem_rkBellPartitions.mp P.2).2]⟩
  invFun σ :=
    ⟨partitionOfPerm σ.1, mem_rkBellPartitions.mpr <| by
      have hperm : permOfPartition (partitionOfPerm σ.1) = σ.1 :=
        permOfPartition_partitionOfPerm σ.2.2.1
      refine ⟨(isPrefixIncreasing_permOfPartition_iff n r _).mp (hperm.symm ▸ σ.2.1), ?_⟩
      have hrun := runCount_augPermWord_permOfPartition (partitionOfPerm σ.1)
      rw [hperm, σ.2.2.2] at hrun
      omega⟩
  left_inv P := Subtype.ext (partitionOfPerm_permOfPartition P.1)
  right_inv σ := Subtype.ext (permOfPartition_partitionOfPerm σ.2.2.1)

/-- Permutation-side cardinality formula for `rkBellCount k n r`. -/
theorem rkBellCount_eq_card_perm (k n r : ℕ) :
    rkBellCount k n r =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + r)) ↦
        IsPrefixIncreasing r σ ∧ IsFlattened (augPermWord σ) ∧
          runCount (augPermWord σ) = k + 1).card := by
  rw [rkBellCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr ((rkBellPartitionsEquivPerm k n r).trans
    (Equiv.subtypeEquivRight fun _ ↦ by simp))

private def collapseStep (r y : ℕ) : ℕ :=
  if y ≤ r then 1 else y - r + 1

private lemma collapseStep_mono (r : ℕ) : Monotone (collapseStep r) := by
  intro a b hab
  simp only [collapseStep]
  split_ifs <;> omega

private lemma one_le_collapseStep (r y : ℕ) : 1 ≤ collapseStep r y := by
  simp only [collapseStep]; split_ifs <;> omega

private lemma isRunStart_collapse_augPermWord_iff {M : ℕ} (r : ℕ) {σ : Equiv.Perm (Fin M)}
    (hinc : IsPrefixIncreasing r σ) (i : Fin (M + 1)) :
    IsRunStart (collapseStep r ∘ augPermWord σ) i ↔ IsRunStart (augPermWord σ) i := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨t, rfl⟩
  · simp
  · rw [isRunStart_succ_iff, isRunStart_augPermWord_succ_iff]
    rcases Nat.eq_zero_or_pos t.1 with ht0 | htpos
    · have hcs : t.castSucc = 0 := Fin.ext ht0
      rw [hcs]
      refine iff_of_false ?_ (fun ⟨ht, _⟩ ↦ by omega)
      rw [Function.comp_apply, Function.comp_apply, augPermWord_zero]
      have h0 : collapseStep r 0 = 1 := by simp [collapseStep]
      rw [h0]
      exact not_lt_of_ge (one_le_collapseStep r _)
    · let s : Fin M := ⟨t.1 - 1, (Nat.sub_lt htpos Nat.one_pos).trans t.isLt⟩
      have hcs : t.castSucc = s.succ := Fin.ext (by simp [s]; omega)
      have hst : s < t := Fin.mk_lt_mk.mpr (Nat.sub_lt htpos Nat.one_pos)
      rw [hcs]
      simp only [Function.comp_apply, augPermWord_succ, htpos, exists_true_left]
      change collapseStep r ((σ t).1 + 1) < collapseStep r ((σ s).1 + 1) ↔ σ t < σ s
      simp only [collapseStep, Fin.lt_def]
      constructor
      · intro hlt
        split_ifs at hlt <;> omega
      · intro hlt
        have hrs : ¬ (σ s).1 < r := fun hs_lt ↦
          not_lt_of_gt (Fin.lt_def.mpr hlt) (hinc s t hs_lt (lt_trans hlt hs_lt) hst)
        split_ifs <;> omega

private lemma runCount_collapse_augPermWord {M : ℕ} (r : ℕ) {σ : Equiv.Perm (Fin M)}
    (hinc : IsPrefixIncreasing r σ) :
    runCount (collapseStep r ∘ augPermWord σ) = runCount (augPermWord σ) := by
  rw [runCount_def, runCount_def]
  congr 1
  ext i
  simp [isRunStart_collapse_augPermWord_iff r hinc i]

private lemma isFlattened_collapse_augPermWord_iff {M : ℕ} (r : ℕ) {σ : Equiv.Perm (Fin M)}
    (hinc : IsPrefixIncreasing r σ) :
    IsFlattened (collapseStep r ∘ augPermWord σ) ↔ IsFlattened (augPermWord σ) := by
  constructor
  · intro hflat i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨s, rfl⟩
      · simp
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨t, rfl⟩
        · exact False.elim (not_lt_of_ge (Fin.zero_le _) hlt)
        · have hs' := (isRunStart_collapse_augPermWord_iff r hinc s.succ).mpr hi
          have ht' := (isRunStart_collapse_augPermWord_iff r hinc t.succ).mpr hj
          have hle := hflat hs' ht' hij
          simp only [Function.comp_apply, augPermWord_succ, collapseStep] at hle ⊢
          have hst : s < t := Fin.succ_lt_succ_iff.mp hlt
          by_cases hs_lt : (σ s).1 < r <;> by_cases ht_lt : (σ t).1 < r
          · have hlt_val : (σ s).1 < (σ t).1 := hinc s t hs_lt ht_lt hst
            omega
          · omega
          · split_ifs at hle <;> omega
          · split_ifs at hle <;> omega
  · intro hflat i j hi hj hij
    have hi' := (isRunStart_collapse_augPermWord_iff r hinc i).mp hi
    have hj' := (isRunStart_collapse_augPermWord_iff r hinc j).mp hj
    exact collapseStep_mono r (hflat hi' hj' hij)

private lemma count_finset_val (s : Finset ℕ) (z : ℕ) :
    s.val.count z = if z ∈ s then 1 else 0 := by
  split_ifs with hz
  · exact le_antisymm (Multiset.nodup_iff_count_le_one.mp s.nodup z)
      (Multiset.one_le_count_iff_mem.mpr hz)
  · exact Multiset.count_eq_zero.mpr hz

private lemma wordMultiset_collapse_augPermWord (n r : ℕ) (σ : Equiv.Perm (Fin (n + r))) :
    wordMultiset (collapseStep r ∘ augPermWord σ) =
      (Finset.Icc 1 (n + 1)).val + oneMultiset r := by
  let τ : Equiv.Perm (Fin (n + r + 1)) := Equiv.Perm.decomposeFin.symm (0, σ)
  have hcomp : collapseStep r ∘ augPermWord σ =
      (fun i : Fin (n + r + 1) ↦ collapseStep r i.1) ∘ τ := by
    funext i
    refine Fin.cases ?_ (fun t ↦ ?_) i <;> simp [τ, augPermWord]
  rw [hcomp, wordMultiset_comp_equiv]
  ext z
  rw [count_wordMultiset, Multiset.count_add, count_finset_val, count_oneMultiset]
  by_cases hz1 : z = 1
  · subst hz1
    simp only [Finset.mem_Icc, le_refl, Nat.le_add_left, and_self, ↓reduceIte, collapseStep,
      ite_eq_left_iff]
    have hfilt : (Finset.univ.filter fun i : Fin (n + r + 1) ↦ ¬ i.1 ≤ r → i.1 - r + 1 = 1) =
        (Finset.univ : Finset (Fin (r + 1))).map (Fin.castLEEmb (by omega)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      constructor
      · intro hi
        have hle : i.1 ≤ r := by by_contra h; have := hi h; omega
        exact ⟨⟨i.1, Nat.lt_succ_of_le hle⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩ hnot
        exact False.elim (hnot (Nat.le_of_lt_succ j.isLt))
    rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  · simp only [hz1, ↓reduceIte, add_zero]
    by_cases hIcc : z ∈ Finset.Icc 1 (n + 1)
    · simp only [hIcc, ↓reduceIte]
      obtain ⟨h1z, hzn⟩ := Finset.mem_Icc.mp hIcc
      have h2z : 2 ≤ z := by omega
      have hfilt : (Finset.univ.filter fun i : Fin (n + r + 1) ↦ collapseStep r i.1 = z) =
          {⟨r + z - 1, by omega⟩} := by
        ext i
        rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
        simp only [Finset.mem_univ, true_and, collapseStep]
        split_ifs <;> omega
      rw [hfilt, Finset.card_singleton]
    · simp only [hIcc, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rw [Finset.mem_Icc, not_and_or] at hIcc
      intro i _
      have hi := i.isLt
      simp only [collapseStep]
      split_ifs <;> omega

private lemma runCount_comp_cast {m₁ m₂ : ℕ} {α : Type*} [LinearOrder α] (h : m₁ = m₂)
    (v : Fin m₂ → α) : runCount (v ∘ Fin.cast h) = runCount v := by
  subst h; rfl

private lemma isFlattened_comp_cast {m₁ m₂ : ℕ} {α : Type*} [LinearOrder α] (h : m₁ = m₂)
    (v : Fin m₂ → α) : IsFlattened (v ∘ Fin.cast h) ↔ IsFlattened v := by
  subst h; rfl

private lemma wordMultiset_comp_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (v : Fin m₂ → ℕ) :
    wordMultiset (v ∘ Fin.cast h) = wordMultiset v := by
  subst h; rfl

private lemma wordMultiset_cons {m : ℕ} (a : ℕ) (u : Fin m → ℕ) :
    wordMultiset (Fin.cons a u) = a ::ₘ wordMultiset u := by
  rw [wordMultiset_def, wordMultiset_def, Fin.univ_succ, Finset.cons_val, Multiset.map_cons,
    Fin.cons_zero, Finset.map_val, Multiset.map_map]
  rfl

private def onesBefore {M : ℕ} (u : Fin M → ℕ) (t : Fin M) : ℕ :=
  (Finset.univ.filter fun s : Fin M ↦ s < t ∧ u s = 1).card

private lemma onesBefore_collapse_augPermWord {n r : ℕ} {σ : Equiv.Perm (Fin (n + r))}
    (hinc : IsPrefixIncreasing r σ) {t : Fin (n + r)} (ht : (σ t).1 < r) :
    onesBefore (fun s : Fin (n + r) ↦ collapseStep r ((σ s).1 + 1)) t = (σ t).1 := by
  rw [onesBefore, ← Fin.card_Iio (σ t)]
  refine Finset.card_bij (fun s _ ↦ σ s) (fun s hs ↦ ?_)
    (fun _ _ _ _ h ↦ σ.injective h) (fun c hc ↦ ?_)
  · obtain ⟨hst, hus⟩ := (Finset.mem_filter.mp hs).2
    simp only [collapseStep] at hus
    have hs_lt : (σ s).1 < r := by split_ifs at hus <;> omega
    exact Finset.mem_Iio.mpr (hinc s t hs_lt ht hst)
  · have hc_lt : c < σ t := Finset.mem_Iio.mp hc
    have hcr : c.1 < r := lt_trans hc_lt ht
    refine ⟨σ.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, σ.apply_symm_apply c⟩
    · by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hgt
      · exact ne_of_lt hc_lt (by simpa using (congrArg σ heq).symm)
      · exact not_lt_of_gt hc_lt
          (by simpa using hinc t (σ.symm c) ht (by simpa using hcr) hgt)
    · simp only [σ.apply_symm_apply, collapseStep, show c.1 + 1 ≤ r by omega, ↓reduceIte]

private lemma count_tail_of_flat_oneMultiset {n r : ℕ} {v : Fin (n + r + 1) → ℕ}
    (hms : wordMultiset v = (Finset.Icc 1 (n + 1)).val + oneMultiset r)
    (hflat : IsFlattened v) :
    v 0 = 1 ∧ (wordMultiset (Fin.tail v)).count 1 = r ∧
      (∀ z, z ≠ 1 → (wordMultiset (Fin.tail v)).count z =
        if z ∈ Finset.Icc 2 (n + 1) then 1 else 0) ∧
      ∀ t : Fin (n + r), 1 ≤ Fin.tail v t ∧ Fin.tail v t ≤ n + 1 := by
  have h1_mem : 1 ∈ wordMultiset v := by
    rw [hms, Multiset.mem_add]
    exact Or.inl (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 n⟩))
  obtain ⟨i₁, hi₁⟩ := mem_wordMultiset.mp h1_mem
  have hv_bounds : ∀ i : Fin (n + r + 1), 1 ≤ v i ∧ v i ≤ n + 1 := by
    intro i
    have hm : v i ∈ (Finset.Icc 1 (n + 1)).val + oneMultiset r :=
      hms ▸ mem_wordMultiset.mpr ⟨i, rfl⟩
    rcases Multiset.mem_add.mp hm with hI | hone
    · exact Finset.mem_Icc.mp (Finset.mem_val.mp hI)
    · obtain ⟨_, heq⟩ := mem_oneMultiset.mp hone
      exact ⟨by omega, by omega⟩
  have hle0 : v 0 ≤ 1 := by
    have h := apply_zero_le_of_isFlattened hflat i₁
    rwa [hi₁] at h
  have hv0 : v 0 = 1 := le_antisymm hle0 (hv_bounds 0).1
  have hcons : Fin.cons 1 (Fin.tail v) = v := by
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨t, rfl⟩
    · exact hv0.symm
    · rfl
  have hms_tail : 1 ::ₘ wordMultiset (Fin.tail v) =
      (Finset.Icc 1 (n + 1)).val + oneMultiset r := by
    rw [← wordMultiset_cons, hcons, hms]
  have hcnt1 : (wordMultiset (Fin.tail v)).count 1 = r := by
    have hc := congrArg (Multiset.count 1) hms_tail
    rw [Multiset.count_cons_self, Multiset.count_add, count_finset_val, count_oneMultiset] at hc
    have h1Icc : 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 n⟩
    simp only [h1Icc, ↓reduceIte] at hc
    omega
  refine ⟨hv0, hcnt1, fun z hz ↦ ?_, fun t ↦ hv_bounds t.succ⟩
  have hc := congrArg (Multiset.count z) hms_tail
  rw [Multiset.count_cons_of_ne hz, Multiset.count_add, count_finset_val, count_oneMultiset] at hc
  simp only [hz, ↓reduceIte, add_zero] at hc
  rw [hc]
  by_cases hz2 : z ∈ Finset.Icc 2 (n + 1)
  · obtain ⟨h2, hn⟩ := Finset.mem_Icc.mp hz2
    have hz1 : z ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, hn⟩
    simp [hz2, hz1]
  · simp only [hz2, ↓reduceIte, ite_eq_right_iff]
    intro hz1
    obtain ⟨h1, hn⟩ := Finset.mem_Icc.mp hz1
    exact False.elim (hz2 (Finset.mem_Icc.mpr ⟨by omega, hn⟩))

private lemma onesBefore_tail_lt {n r : ℕ} {v : Fin (n + r + 1) → ℕ}
    (hms : wordMultiset v = (Finset.Icc 1 (n + 1)).val + oneMultiset r)
    (hflat : IsFlattened v) {t : Fin (n + r)} (ht : Fin.tail v t = 1) :
    onesBefore (Fin.tail v) t < r := by
  obtain ⟨_, hcnt1, _, _⟩ := count_tail_of_flat_oneMultiset hms hflat
  calc
    onesBefore (Fin.tail v) t
      < (Finset.univ.filter fun s : Fin (n + r) ↦ Fin.tail v s = 1).card := by
        refine Finset.card_lt_card ⟨fun s hs ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.2⟩, fun hsub ↦ ?_⟩
        have ht_mem : t ∈ Finset.univ.filter (fun s ↦ Fin.tail v s = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
        exact Nat.lt_irrefl t.1 (Finset.mem_filter.mp (hsub ht_mem)).2.1
    _ = (wordMultiset (Fin.tail v)).count 1 := (count_wordMultiset _ 1).symm
    _ = r := hcnt1

private lemma shift_tail_lt {n r : ℕ} {v : Fin (n + r + 1) → ℕ}
    (hms : wordMultiset v = (Finset.Icc 1 (n + 1)).val + oneMultiset r)
    (hflat : IsFlattened v) {t : Fin (n + r)} (ht : Fin.tail v t ≠ 1) :
    r + (Fin.tail v t - 2) < n + r := by
  obtain ⟨_, _, _, hbounds⟩ := count_tail_of_flat_oneMultiset hms hflat
  have hb := hbounds t
  omega

private def expandWordFun {n r : ℕ} {v : Fin (n + r + 1) → ℕ}
    (hms : wordMultiset v = (Finset.Icc 1 (n + 1)).val + oneMultiset r)
    (hflat : IsFlattened v) (t : Fin (n + r)) : Fin (n + r) :=
  if ht : Fin.tail v t = 1 then
    ⟨onesBefore (Fin.tail v) t,
      Nat.lt_of_lt_of_le (onesBefore_tail_lt hms hflat ht) (Nat.le_add_left r n)⟩
  else
    ⟨r + (Fin.tail v t - 2), shift_tail_lt hms hflat ht⟩

private lemma expandWordFun_injective {n r : ℕ} {v : Fin (n + r + 1) → ℕ}
    (hms : wordMultiset v = (Finset.Icc 1 (n + 1)).val + oneMultiset r)
    (hflat : IsFlattened v) :
    Function.Injective (expandWordFun hms hflat) := by
  obtain ⟨_, _, hcnt_ne, hbounds⟩ := count_tail_of_flat_oneMultiset hms hflat
  intro t₁ t₂ hgt
  have hval := congrArg Fin.val hgt
  simp only [expandWordFun] at hval
  by_cases h1 : Fin.tail v t₁ = 1 <;> by_cases h2 : Fin.tail v t₂ = 1
  · simp only [h1, h2, ↓reduceDIte] at hval
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt'
    · have hlt_card : onesBefore (Fin.tail v) t₁ < onesBefore (Fin.tail v) t₂ := by
        refine Finset.card_lt_card ⟨fun s hs ↦ ?_, fun hsub ↦ ?_⟩
        · obtain ⟨hs_lt, hs1⟩ := (Finset.mem_filter.mp hs).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_lt.trans hlt, hs1⟩
        · have ht₁_mem : t₁ ∈ Finset.univ.filter (fun s ↦ s < t₂ ∧ Fin.tail v s = 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h1⟩
          exact Nat.lt_irrefl t₁.1 (Finset.mem_filter.mp (hsub ht₁_mem)).2.1
      omega
    · exact heq
    · have hlt_card : onesBefore (Fin.tail v) t₂ < onesBefore (Fin.tail v) t₁ := by
        refine Finset.card_lt_card ⟨fun s hs ↦ ?_, fun hsub ↦ ?_⟩
        · obtain ⟨hs_lt, hs1⟩ := (Finset.mem_filter.mp hs).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_lt.trans hgt', hs1⟩
        · have ht₂_mem : t₂ ∈ Finset.univ.filter (fun s ↦ s < t₁ ∧ Fin.tail v s = 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt', h2⟩
          exact Nat.lt_irrefl t₂.1 (Finset.mem_filter.mp (hsub ht₂_mem)).2.1
      omega
  · simp only [h1, h2, ↓reduceDIte] at hval
    have := onesBefore_tail_lt hms hflat h1; omega
  · simp only [h1, h2, ↓reduceDIte] at hval
    have := onesBefore_tail_lt hms hflat h2; omega
  · simp only [h1, h2, ↓reduceDIte] at hval
    have hb₁ := hbounds t₁
    have hb₂ := hbounds t₂
    have hu_eq : Fin.tail v t₁ = Fin.tail v t₂ := by omega
    by_contra hne
    have hcnt2 : 2 ≤ (wordMultiset (Fin.tail v)).count (Fin.tail v t₁) := by
      rw [count_wordMultiset]
      exact Finset.one_lt_card.mpr ⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        t₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_eq.symm⟩, hne⟩
    have hcnt_le : (wordMultiset (Fin.tail v)).count (Fin.tail v t₁) ≤ 1 := by
      rw [hcnt_ne (Fin.tail v t₁) h1]; split_ifs <;> omega
    omega

private noncomputable def expandWordPerm {n r : ℕ} {v : Fin (n + r + 1) → ℕ}
    (hms : wordMultiset v = (Finset.Icc 1 (n + 1)).val + oneMultiset r)
    (hflat : IsFlattened v) : Equiv.Perm (Fin (n + r)) :=
  Equiv.ofBijective (expandWordFun hms hflat)
    (Finite.injective_iff_bijective.mp (expandWordFun_injective hms hflat))

private lemma isPrefixIncreasing_expandWordPerm {n r : ℕ} {v : Fin (n + r + 1) → ℕ}
    (hms : wordMultiset v = (Finset.Icc 1 (n + 1)).val + oneMultiset r)
    (hflat : IsFlattened v) :
    IsPrefixIncreasing r (expandWordPerm hms hflat) := by
  intro s t hs ht hst
  simp only [expandWordPerm, Equiv.ofBijective_apply, expandWordFun] at hs ht ⊢
  by_cases hus : Fin.tail v s = 1 <;> by_cases hut : Fin.tail v t = 1
  · simp only [hus, hut, ↓reduceDIte, Fin.mk_lt_mk]
    refine Finset.card_lt_card ⟨fun q hq ↦ ?_, fun hsub ↦ ?_⟩
    · obtain ⟨hq_lt, hq1⟩ := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_lt.trans hst, hq1⟩
    · have hs_mem : s ∈ Finset.univ.filter (fun q ↦ q < t ∧ Fin.tail v q = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, hus⟩
      exact Nat.lt_irrefl s.1 (Finset.mem_filter.mp (hsub hs_mem)).2.1
  · simp only [hut, ↓reduceDIte] at ht; omega
  · simp only [hus, ↓reduceDIte] at hs; omega
  · simp only [hus, ↓reduceDIte] at hs; omega

private lemma collapse_augPermWord_expandWordPerm {n r : ℕ} {v : Fin (n + r + 1) → ℕ}
    (hms : wordMultiset v = (Finset.Icc 1 (n + 1)).val + oneMultiset r)
    (hflat : IsFlattened v) :
    collapseStep r ∘ augPermWord (expandWordPerm hms hflat) = v := by
  obtain ⟨hv0, _, _, hbounds⟩ := count_tail_of_flat_oneMultiset hms hflat
  funext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨t, rfl⟩
  · simp [collapseStep, hv0]
  · simp only [Function.comp_apply, augPermWord_succ, expandWordPerm, Equiv.ofBijective_apply,
      expandWordFun, collapseStep]
    by_cases ht : Fin.tail v t = 1
    · simp only [ht, ↓reduceDIte]
      have hlt := onesBefore_tail_lt hms hflat ht
      rw [ite_eq_left_iff.mpr
        (fun hnot ↦ absurd (by omega : onesBefore (Fin.tail v) t + 1 ≤ r) hnot)]
      exact ht.symm
    · simp only [ht, ↓reduceDIte]
      have hb := hbounds t
      rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle (by omega))]
      change r + (Fin.tail v t - 2) + 1 - r + 1 = Fin.tail v t
      omega

private lemma expandWordPerm_eq_of_eq {n r : ℕ} {v₁ v₂ : Fin (n + r + 1) → ℕ}
    (h : v₁ = v₂)
    (hms₁ : wordMultiset v₁ = (Finset.Icc 1 (n + 1)).val + oneMultiset r)
    (hflat₁ : IsFlattened v₁)
    (hms₂ : wordMultiset v₂ = (Finset.Icc 1 (n + 1)).val + oneMultiset r)
    (hflat₂ : IsFlattened v₂) :
    expandWordPerm hms₁ hflat₁ = expandWordPerm hms₂ hflat₂ := by
  subst h; rfl

private lemma expandWordPerm_collapse_augPermWord {n r : ℕ} {σ : Equiv.Perm (Fin (n + r))}
    (hinc : IsPrefixIncreasing r σ)
    (hms : wordMultiset (collapseStep r ∘ augPermWord σ) =
      (Finset.Icc 1 (n + 1)).val + oneMultiset r)
    (hflat : IsFlattened (collapseStep r ∘ augPermWord σ)) :
    expandWordPerm hms hflat = σ := by
  ext t
  simp only [expandWordPerm, Equiv.ofBijective_apply, expandWordFun]
  have htail : Fin.tail (collapseStep r ∘ augPermWord σ) =
      fun s : Fin (n + r) ↦ collapseStep r ((σ s).1 + 1) := rfl
  by_cases ht : (σ t).1 < r
  · have hu1 : Fin.tail (collapseStep r ∘ augPermWord σ) t = 1 := by
      rw [htail]; simp only [collapseStep, show (σ t).1 + 1 ≤ r by omega, ↓reduceIte]
    simp only [hu1, ↓reduceDIte, htail]
    exact onesBefore_collapse_augPermWord hinc ht
  · have hune1 : Fin.tail (collapseStep r ∘ augPermWord σ) t ≠ 1 := by
      rw [htail]; simp only [collapseStep, show ¬ (σ t).1 + 1 ≤ r by omega, ↓reduceIte]; omega
    simp only [hune1, ↓reduceDIte]
    simp only [htail, collapseStep, show ¬ (σ t).1 + 1 ≤ r by omega, ↓reduceIte]
    omega

/-- Explicit cycling-and-collapsing bijection between $r$-Bell set partitions of `Fin (n + r)` and
$\mathrm{flat}(\mathcal{PF}_{n + 1}(\mathbf{1}_r))$. -/
noncomputable def rBellPartitionsEquiv (n r : ℕ) :
    {P // P ∈ rBellPartitions n r} ≃
      {w // w ∈ flatInsertionPF (n + 1) (oneMultiset r)} := by
  have hlen : (n + 1) + (oneMultiset r).card = n + r + 1 := by rw [card_oneMultiset]; omega
  refine
    { toFun := fun P ↦
        let σ := permOfPartition P.1
        let hinc : IsPrefixIncreasing r σ :=
          (isPrefixIncreasing_permOfPartition_iff n r P.1).mpr P.2
        ⟨(collapseStep r ∘ augPermWord σ) ∘ Fin.cast hlen, mem_flatInsertionPF.mpr
          ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr
            (by rw [wordMultiset_comp_cast, wordMultiset_collapse_augPermWord]),
            (isFlattened_comp_cast hlen _).mpr
              ((isFlattened_collapse_augPermWord_iff r hinc).mpr
                (isFlattened_augPermWord_permOfPartition P.1))⟩⟩
      invFun := fun w ↦
        let v : Fin (n + r + 1) → ℕ := w.1 ∘ Fin.cast hlen.symm
        let hms : wordMultiset v = (Finset.Icc 1 (n + 1)).val + oneMultiset r := by
          rw [wordMultiset_comp_cast]
          exact mem_insertionParkingFunctions_iff_wordMultiset.mp (mem_flatInsertionPF.mp w.2).1
        let hflat : IsFlattened v :=
          (isFlattened_comp_cast hlen.symm w.1).mpr (mem_flatInsertionPF.mp w.2).2
        let σ := expandWordPerm hms hflat
        let hinc := isPrefixIncreasing_expandWordPerm hms hflat
        let hflat_aug : IsFlattened (augPermWord σ) :=
          (isFlattened_collapse_augPermWord_iff r hinc).mp
            ((collapse_augPermWord_expandWordPerm hms hflat).symm ▸ hflat)
        ⟨partitionOfPerm σ,
          (isPrefixIncreasing_permOfPartition_iff n r _).mp
            ((permOfPartition_partitionOfPerm hflat_aug).symm ▸ hinc)⟩
      left_inv := fun P ↦ Subtype.ext <| by
        dsimp only
        have hinc : IsPrefixIncreasing r (permOfPartition P.1) :=
          (isPrefixIncreasing_permOfPartition_iff n r P.1).mpr P.2
        have hv_eq : ((collapseStep r ∘ augPermWord (permOfPartition P.1)) ∘ Fin.cast hlen) ∘
            Fin.cast hlen.symm = collapseStep r ∘ augPermWord (permOfPartition P.1) := by
          funext i; simp
        have hms₂ := wordMultiset_collapse_augPermWord n r (permOfPartition P.1)
        have hflat₂ := (isFlattened_collapse_augPermWord_iff r hinc).mpr
          (isFlattened_augPermWord_permOfPartition P.1)
        rw [expandWordPerm_eq_of_eq hv_eq _ _ hms₂ hflat₂,
          expandWordPerm_collapse_augPermWord hinc hms₂ hflat₂,
          partitionOfPerm_permOfPartition]
      right_inv := fun w ↦ Subtype.ext <| by
        let v : Fin (n + r + 1) → ℕ := w.1 ∘ Fin.cast hlen.symm
        have hms : wordMultiset v = (Finset.Icc 1 (n + 1)).val + oneMultiset r := by
          rw [wordMultiset_comp_cast]
          exact mem_insertionParkingFunctions_iff_wordMultiset.mp (mem_flatInsertionPF.mp w.2).1
        have hflat : IsFlattened v :=
          (isFlattened_comp_cast hlen.symm w.1).mpr (mem_flatInsertionPF.mp w.2).2
        have hinc := isPrefixIncreasing_expandWordPerm hms hflat
        have hflat_aug : IsFlattened (augPermWord (expandWordPerm hms hflat)) :=
          (isFlattened_collapse_augPermWord_iff r hinc).mp
            ((collapse_augPermWord_expandWordPerm hms hflat).symm ▸ hflat)
        change (collapseStep r ∘ augPermWord
          (permOfPartition (partitionOfPerm (expandWordPerm hms hflat)))) ∘ Fin.cast hlen = w.1
        rw [permOfPartition_partitionOfPerm hflat_aug,
          collapse_augPermWord_expandWordPerm hms hflat]
        funext i; simp [v] }

/-- Under `rBellPartitionsEquiv n r`, the run count of the image word equals one plus the number of
blocks of size at least `2` in `P`. -/
theorem runCount_rBellPartitionsEquiv (n r : ℕ) (P : {P // P ∈ rBellPartitions n r}) :
    runCount (rBellPartitionsEquiv n r P).1 =
      (P.1.parts.filter fun B ↦ 2 ≤ B.card).card + 1 := by
  have hinc : IsPrefixIncreasing r (permOfPartition P.1) :=
    (isPrefixIncreasing_permOfPartition_iff n r P.1).mpr P.2
  change runCount (((collapseStep r ∘ augPermWord (permOfPartition P.1)) ∘ Fin.cast _)) = _
  rw [runCount_comp_cast, runCount_collapse_augPermWord r hinc,
    runCount_augPermWord_permOfPartition]

/-- Master $(r, k)$-Bell bijection between `rkBellPartitions k n r` and
`flatInsertionPFOfRuns (n + 1) (oneMultiset r) (k + 1)`. -/
noncomputable def rkBellPartitionsEquiv (k n r : ℕ) :
    {P // P ∈ rkBellPartitions k n r} ≃
      {w // w ∈ flatInsertionPFOfRuns (n + 1) (oneMultiset r) (k + 1)} where
  toFun P :=
    let P' : {Q // Q ∈ rBellPartitions n r} := ⟨P.1, (mem_rkBellPartitions.mp P.2).1⟩
    ⟨(rBellPartitionsEquiv n r P').1, mem_flatInsertionPFOfRuns.mpr
      ⟨(mem_flatInsertionPF.mp (rBellPartitionsEquiv n r P').2).1,
        (mem_flatInsertionPF.mp (rBellPartitionsEquiv n r P').2).2,
        by rw [runCount_rBellPartitionsEquiv, (mem_rkBellPartitions.mp P.2).2]⟩⟩
  invFun w :=
    let w' : {u // u ∈ flatInsertionPF (n + 1) (oneMultiset r)} :=
      ⟨w.1, mem_flatInsertionPF.mpr
        ⟨(mem_flatInsertionPFOfRuns.mp w.2).1, (mem_flatInsertionPFOfRuns.mp w.2).2.1⟩⟩
    let P' := (rBellPartitionsEquiv n r).symm w'
    ⟨P'.1, mem_rkBellPartitions.mpr ⟨P'.2, by
      have hrun := runCount_rBellPartitionsEquiv n r P'
      rw [Equiv.apply_symm_apply] at hrun
      have hwrun := (mem_flatInsertionPFOfRuns.mp w.2).2.2
      change runCount w.1 = k + 1 at hwrun
      change runCount w.1 = _ at hrun
      omega⟩⟩
  left_inv P := Subtype.ext <| by
    dsimp only
    exact congrArg Subtype.val ((rBellPartitionsEquiv n r).symm_apply_apply
      ⟨P.1, (mem_rkBellPartitions.mp P.2).1⟩)
  right_inv w := Subtype.ext <| by
    dsimp only
    exact congrArg Subtype.val ((rBellPartitionsEquiv n r).apply_symm_apply
      ⟨w.1, mem_flatInsertionPF.mpr
        ⟨(mem_flatInsertionPFOfRuns.mp w.2).1, (mem_flatInsertionPFOfRuns.mp w.2).2.1⟩⟩)

/-! ### Enumerative consequences: $(r, k)$-Bell, $r$-Bell, $T(n, k)$, Bell, and Eulerian numbers -/

/-- The set $\mathrm{flat}_{k + 1}(\mathcal{PF}_{n + 1}(\mathbf{1}_r))$ of $\mathbf{1}_r$-insertion
flattened parking functions with `k + 1` runs is enumerated by the $(r, k)$-Bell number
$B_k(n, r)$. -/
theorem flatInsCountRuns_oneMultiset_eq_rkBellCount (k n r : ℕ) :
    flatInsCountRuns (oneMultiset r) (n + 1) (k + 1) = rkBellCount k n r := by
  rw [flatInsCountRuns_def, rkBellCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (rkBellPartitionsEquiv k n r).symm

/-- Summing over the run count shows that $\mathrm{flat}(\mathcal{PF}_{n + 1}(\mathbf{1}_r))$ is
enumerated by the $r$-Bell number $B(n, r)$. -/
theorem flatInsCount_oneMultiset_eq_rBellCount (n r : ℕ) :
    flatInsCount (oneMultiset r) (n + 1) = rBellCount n r := by
  have hzero : flatInsCountRuns (oneMultiset r) (n + 1) 0 = 0 := by
    rw [flatInsCountRuns_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    have hpos := runCount_pos_of_pos (by omega : 0 < (n + 1) + (oneMultiset r).card) w
    rw [(mem_flatInsertionPFOfRuns.mp hw).2.2] at hpos
    exact Nat.lt_irrefl 0 hpos
  rw [← sum_flatInsCountRuns_eq_flatInsCount, card_oneMultiset,
    show (n + 1) + r + 1 = (n + r + 1) + 1 by omega, Finset.sum_range_succ', hzero, add_zero]
  simp_rw [flatInsCountRuns_oneMultiset_eq_rkBellCount]
  exact sum_rkBellCount_eq_rBellCount n r

/-- Concrete evaluation $T(3, 1) = 4$: the set partitions of `{0, 1, 2}` with exactly one block of
size at least `2` are `012`, `0/12`, `1/02`, and `2/01`. -/
theorem setPartitionGeTwoCount_three_one : setPartitionGeTwoCount 3 1 = 4 := by
  rw [← rkBellCount_one 1 2, rkBellCount_eq_card_perm]
  decide

/-- For all `n ≥ 1` and all `k : ℕ`, the number of `{1}`-insertion flattened parking functions of
length `n + 1` with `k + 1` runs equals $T(n, k)$. -/
theorem flatInsCountRuns_singleton_one_add_one_eq_setPartitionGeTwoCount {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) : flatInsCountRuns {1} n (k + 1) = setPartitionGeTwoCount n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← oneMultiset_one, flatInsCountRuns_oneMultiset_eq_rkBellCount, rkBellCount_one]

/-- If `n ≥ 1` and `k ≥ 1`, then $f(\{1\}; n, k + 1) = T(n, k)$. -/
theorem flatInsCountRuns_singleton_one_succ_eq_setPartitionGeTwoCount {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    flatInsCountRuns {1} n (k + 1) = setPartitionGeTwoCount n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← oneMultiset_one, flatInsCountRuns_oneMultiset_eq_rkBellCount, rkBellCount_one]

/-- The cardinality of $\mathrm{flat}(\mathcal{PF}_n(\{1\}))$ equals the Bell number $B(n)$. -/
theorem flatInsCount_singleton_one_eq_bell (n : ℕ) :
    flatInsCount {1} n = Nat.bell n := by
  rcases n with _ | m
  · rw [Nat.bell_zero, flatInsCount_def]
    let w₀ : Fin (0 + ({1} : Multiset ℕ).card) → ℕ := fun _ ↦ 1
    have heq : flatInsertionPF 0 ({1} : Multiset ℕ) = {w₀} := by
      ext w
      rw [mem_flatInsertionPF, mem_insertionParkingFunctions_iff_wordMultiset,
        Finset.mem_singleton]
      simp only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.empty_val, zero_add]
      constructor
      · rintro ⟨hms, _⟩
        funext i
        have hm : w i ∈ ({1} : Multiset ℕ) := hms ▸ mem_wordMultiset.mpr ⟨i, rfl⟩
        simpa [w₀] using hm
      · rintro rfl
        exact ⟨by decide, isFlattened_one _⟩
    rw [heq, Finset.card_singleton]
  · rw [← oneMultiset_one, flatInsCount_oneMultiset_eq_rBellCount, rBellCount_def,
      rBellPartitions_one, Finset.card_univ, PowerSeries.card_finpartition_univ_fin]

private lemma isPrefixIncreasing_one {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    IsPrefixIncreasing 1 σ := by
  intro s t hs ht hst
  have heq : σ s = σ t := Fin.ext (by omega)
  exact False.elim (ne_of_lt hst (σ.injective heq))

private lemma runCount_augPermWord_eq_descentCount_add_one {m : ℕ}
    (π : Equiv.Perm (Fin (m + 1))) :
    runCount (augPermWord π) = π.descentCount + 1 := by
  have hins : augPermWord π = insertAt 0 0 (fun j : Fin (m + 1) ↦ (π j).1 + 1) := by
    rw [insertAt_zero]; rfl
  have hstrict : StrictMono (fun x : Fin (m + 1) ↦ x.1 + 1) :=
    fun _ _ hab ↦ Nat.succ_lt_succ hab
  rw [hins, runCount_insertAt_zero_of_le (Nat.zero_le _)]
  change runCount ((fun x : Fin (m + 1) ↦ x.1 + 1) ∘ (π : Fin (m + 1) → Fin (m + 1))) = _
  rw [runCount_comp_strictMono hstrict, runCount_perm_eq_descentCount_add_one (Nat.succ_pos m)]

private lemma isFlattened_augPermWord_of_runCount_eq_two {M : ℕ} {σ : Equiv.Perm (Fin M)}
    (hrun : runCount (augPermWord σ) = 2) : IsFlattened (augPermWord σ) := by
  intro a b ha hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨s, rfl⟩
    · simp
    · have h0s : (0 : Fin (M + 1)) < s.succ := Fin.succ_pos s
      have hsub : ({0, s.succ, b} : Finset (Fin (M + 1))) ⊆ runStartFinset (augPermWord σ) := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact mem_runStartFinset.mpr (isRunStart_zero _)
        · rcases Finset.mem_insert.mp ht' with rfl | ht''
          · exact mem_runStartFinset.mpr ha
          · rw [Finset.mem_singleton.mp ht'']
            exact mem_runStartFinset.mpr hb
      have hcard3 : ({0, s.succ, b} : Finset (Fin (M + 1))).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hlt)]
        simp [ne_of_lt h0s, ne_of_lt (h0s.trans hlt)]
      have h3 : 3 ≤ runCount (augPermWord σ) := hcard3 ▸ Finset.card_le_card hsub
      omega

/-- Explicit bijection between `flatInsertionPFOfRuns n {1} 2` (for `n ≥ 1`) and permutations on
`Fin n` with exactly one descent (`π.descentCount = 1`). -/
noncomputable def flatInsertionPFOfRunsTwoEquiv {n : ℕ} (hn : 1 ≤ n) :
    {w // w ∈ flatInsertionPFOfRuns n {1} 2} ≃
      {π : Equiv.Perm (Fin n) // π.descentCount = 1} :=
  match n, hn with
  | m + 1, _ =>
    ((rkBellPartitionsEquiv 1 m 1).symm.trans (rkBellPartitionsEquivPerm 1 m 1)).trans
      (Equiv.subtypeEquivRight fun π ↦ by
        constructor
        · rintro ⟨_, _, hrun⟩
          rw [runCount_augPermWord_eq_descentCount_add_one] at hrun
          omega
        · intro hdesc
          have hrun : runCount (augPermWord π) = 2 := by
            rw [runCount_augPermWord_eq_descentCount_add_one, hdesc]
          exact ⟨isPrefixIncreasing_one π,
            isFlattened_augPermWord_of_runCount_eq_two hrun, hrun⟩)

/-- The cardinality of $\mathrm{flat}_2(\mathcal{PF}_n(\{1\}))$ equals the Eulerian number
$A(n, 1)$. -/
theorem flatInsCountRuns_singleton_one_two_eq_eulerianNumber (n : ℕ) :
    flatInsCountRuns {1} n 2 = n.eulerianNumber 1 := by
  rcases n with _ | m
  · rw [flatInsCountRuns_eq_zero_of_lt {1} (by decide), Nat.eulerianNumber_zero_succ]
  · rw [flatInsCountRuns_def, ← Equiv.Perm.card_filter_descentCount_eq_eulerianNumber,
      ← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr
      ((flatInsertionPFOfRunsTwoEquiv (Nat.succ_pos m)).trans
        (Equiv.subtypeEquivRight fun _ ↦ by simp))

/-! ### Concrete small-value checks for $(r, k)$-Bell numbers -/

/-- Concrete evaluation $B_0(0, 2) = 1$ ($f(\mathbf{1}_2; 1, 1) = 1$). -/
theorem rkBellCount_zero_zero_two : rkBellCount 0 0 2 = 1 := by
  rw [rkBellCount_eq_card_perm]; decide

/-- Concrete evaluation $B_0(1, 2) = 1$ ($f(\mathbf{1}_2; 2, 1) = 1$). -/
theorem rkBellCount_zero_one_two : rkBellCount 0 1 2 = 1 := by
  rw [rkBellCount_eq_card_perm]; decide

/-- Concrete evaluation $B_1(1, 2) = 2$ ($f(\mathbf{1}_2; 2, 2) = 2$). -/
theorem rkBellCount_one_one_two : rkBellCount 1 1 2 = 2 := by
  rw [rkBellCount_eq_card_perm]; decide

/-- Concrete evaluation $B_0(2, 2) = 1$ ($f(\mathbf{1}_2; 3, 1) = 1$). -/
theorem rkBellCount_zero_two_two : rkBellCount 0 2 2 = 1 := by
  rw [rkBellCount_eq_card_perm]; decide

/-- Concrete evaluation $B_1(2, 2) = 7$ ($f(\mathbf{1}_2; 3, 2) = 7$). -/
theorem rkBellCount_one_two_two : rkBellCount 1 2 2 = 7 := by
  rw [rkBellCount_eq_card_perm]; decide

/-- Concrete evaluation $B_2(2, 2) = 2$ ($f(\mathbf{1}_2; 3, 3) = 2$). -/
theorem rkBellCount_two_two_two : rkBellCount 2 2 2 = 2 := by
  rw [rkBellCount_eq_card_perm]; decide

/-- Concrete evaluation $B_1(3, 2) = 18$ ($f(\mathbf{1}_2; 4, 2) = 18$). -/
theorem rkBellCount_one_three_two : rkBellCount 1 3 2 = 18 := by
  rw [rkBellCount_eq_card_perm]; decide

/-- Concrete evaluation $B_2(3, 2) = 18$ ($f(\mathbf{1}_2; 4, 3) = 18$). -/
theorem rkBellCount_two_three_two : rkBellCount 2 3 2 = 18 := by
  rw [rkBellCount_eq_card_perm]; decide

/-- Concrete evaluation $B_1(1, 3) = 3$ ($f(\mathbf{1}_3; 2, 2) = 3$). -/
theorem rkBellCount_one_one_three : rkBellCount 1 1 3 = 3 := by
  rw [rkBellCount_eq_card_perm]; decide

/-- Concrete evaluation $B_1(2, 3) = 10$ ($f(\mathbf{1}_3; 3, 2) = 10$). -/
theorem rkBellCount_one_two_three : rkBellCount 1 2 3 = 10 := by
  rw [rkBellCount_eq_card_perm]; decide

/-- Concrete evaluation $B_2(2, 3) = 6$ ($f(\mathbf{1}_3; 3, 3) = 6$). -/
theorem rkBellCount_two_two_three : rkBellCount 2 2 3 = 6 := by
  rw [rkBellCount_eq_card_perm]; decide

/-- Concrete evaluation $B_0(1, 4) = 1$ ($f(\mathbf{1}_4; 2, 1) = 1$). -/
theorem rkBellCount_zero_one_four : rkBellCount 0 1 4 = 1 := by
  rw [rkBellCount_eq_card_perm]; decide

/-- Concrete evaluation $B_1(1, 4) = 4$ ($f(\mathbf{1}_4; 2, 2) = 4$). -/
theorem rkBellCount_one_one_four : rkBellCount 1 1 4 = 4 := by
  rw [rkBellCount_eq_card_perm]; decide

/-- Concrete evaluation $B_0(0, 5) = 1$ ($f(\mathbf{1}_5; 1, 1) = 1$). -/
theorem rkBellCount_zero_zero_five : rkBellCount 0 0 5 = 1 := by
  rw [rkBellCount_eq_card_perm]; decide

/-- Table 2 caption counterexample (`r = 2, n = 1, k = 1`): Table 2 prints `1` whereas
`B_1(1, 2) = 2` (`1` is `B_0(0, 2)`). -/
theorem rkBellCount_one_one_two_ne_one : rkBellCount 1 1 2 ≠ 1 := by
  rw [rkBellCount_one_one_two]; decide

/-- Table 2 caption counterexample (`r = 2, n = 3, k = 2`): Table 2 prints `7` whereas
`B_2(3, 2) = 18` (`7` is `B_1(2, 2)`). -/
theorem rkBellCount_two_three_two_ne_seven : rkBellCount 2 3 2 ≠ 7 := by
  rw [rkBellCount_two_three_two]; decide

/-- Table 2 caption counterexample (`r = 3, n = 2, k = 2`): Table 2 prints `3` whereas
`B_2(2, 3) = 6` (`3` is `B_1(1, 3)`). -/
theorem rkBellCount_two_two_three_ne_three : rkBellCount 2 2 3 ≠ 3 := by
  rw [rkBellCount_two_two_three]; decide

/-- Table 2 caption counterexample (`r = 4, n = 1, k = 1`): Table 2 prints `1` whereas
`B_1(1, 4) = 4` (`1` is `B_0(0, 4)`). -/
theorem rkBellCount_one_one_four_ne_one : rkBellCount 1 1 4 ≠ 1 := by
  rw [rkBellCount_one_one_four]; decide

end

end Papers.arxiv_2210_14206
