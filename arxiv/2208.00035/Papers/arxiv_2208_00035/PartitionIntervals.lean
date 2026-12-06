module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Taylor Jones, "Box-counting
   dimension and differentiability of box-like statistically self-affine functions",
   arXiv:2208.00035v1, https://arxiv.org/abs/2208.00035v1, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126909. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Fin

/-!
# Symbolic Space and Partition Intervals

This module develops the deterministic symbolic-space and partition-interval infrastructure for
statistically self-affine functions on $[0, 1]$ (`arXiv:2208.00035`):
* unit partitions $0 = b_0 < b_1 < \dots < b_m = 1$ into $m \ge 2$ subintervals
  (`Papers.«arxiv-2208.00035».UnitPartition`) and uniform partitions (`uniformPartition`);
* finite words of length $n$ (`wordsOfLength`), prefixes of infinite words (`infPrefix`), and the
  longest common prefix $\sigma \wedge \tau$ of finite words (`longestCommonPrefix`);
* basic interval lengths $l_w$ (`UnitPartition.wordLen`) and endpoints $[b_w, b_{w'}]$
  (`UnitPartition.wordLeftPt`, `UnitPartition.wordRightPt`), their sum expansion, prefix nesting,
  lexicographic separation, and level-$n$ partition decompositions of $[0, 1)$ and $[0, 1]$.

## Main declarations

* `Papers.«arxiv-2208.00035».UnitPartition`, `Papers.«arxiv-2208.00035».uniformPartition`:
  unit-interval partitions and uniform $m$-partitions.
* `Papers.«arxiv-2208.00035».wordsOfLength`, `Papers.«arxiv-2208.00035».infPrefix`,
  `Papers.«arxiv-2208.00035».longestCommonPrefix`: symbolic words and prefixes.
* `Papers.«arxiv-2208.00035».UnitPartition.wordLen`,
  `Papers.«arxiv-2208.00035».UnitPartition.wordLeftPt`,
  `Papers.«arxiv-2208.00035».UnitPartition.wordRightPt`: basic interval length $l_w$ and endpoints
  $b_w < b_{w'}$.

## Source correspondence

* `random-self-affine-functions.tex` (`arXiv:2208.00035`):
  - `\label{sec:main results}` (symbolic space $\mathcal{I}_n, \mathcal{I}^*, \mathcal{I}$,
    endpoints $b_\omega, b_{\omega'}$, lengths $l_i, l_\omega$): `UnitPartition`,
    `wordsOfLength`, `infPrefix`, `UnitPartition.wordLen`, `UnitPartition.wordLeftPt`,
    `UnitPartition.wordRightPt`, `uniformPartition`.
  - `\label{sec:box-dimension}` ($\delta = \min l_i$ and longest common prefix
    $\sigma \wedge \tau$): `UnitPartition.minLen`, `longestCommonPrefix`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2208_00035

/-! ### Partitions of the unit interval -/

/-- A partition $0 = b_0 < b_1 < \dots < b_m = 1$ of the unit interval $[0, 1]$ into $m \ge 2$
nondegenerate subintervals. -/
@[ext]
structure UnitPartition (m : ℕ) where
  /-- Partition endpoints $0 = b_0 < b_1 < \dots < b_m = 1$. -/
  pts : Fin (m + 1) → ℝ
  /-- The partition has at least two subintervals ($m \ge 2$). -/
  two_le : 2 ≤ m
  /-- Left endpoint $b_0 = 0$. -/
  pts_zero : pts 0 = 0
  /-- Right endpoint $b_m = 1$. -/
  pts_last : pts (Fin.last m) = 1
  /-- Strict monotonicity $b_0 < b_1 < \dots < b_m$. -/
  strictMono : StrictMono pts

attribute [simp, grind =] UnitPartition.pts_zero UnitPartition.pts_last

namespace UnitPartition

section Basic

variable {m : ℕ}

/-- The number of subintervals $m$ of a unit partition is strictly positive. -/
theorem pos (P : UnitPartition m) : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le

/-- The number of subintervals $m$ of a unit partition satisfies $1 < m$. -/
theorem one_lt (P : UnitPartition m) : 1 < m := Nat.lt_of_lt_of_le Nat.one_lt_two P.two_le

/-- Convenience `NeZero m` witness induced by a unit partition. -/
theorem neZero (P : UnitPartition m) : NeZero m := ⟨P.pos.ne'⟩

/-- The alphabet $\mathrm{Fin}\, m$ of a unit partition is nonempty. -/
theorem nonempty_fin (P : UnitPartition m) : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp P.pos

/-- The alphabet $\mathrm{Fin}\, m$ of a unit partition has at least two distinct symbols. -/
theorem nontrivial_fin (P : UnitPartition m) : Nontrivial (Fin m) :=
  Fin.nontrivial_iff_two_le.mpr P.two_le

variable (P : UnitPartition m)

/-- Monotonicity of the partition endpoints $i \mapsto b_i$. -/
theorem pts_mono : Monotone P.pts := P.strictMono.monotone

@[simp, grind =] theorem pts_lt_pts {i j : Fin (m + 1)} : P.pts i < P.pts j ↔ i < j :=
  P.strictMono.lt_iff_lt

@[simp, grind =] theorem pts_le_pts {i j : Fin (m + 1)} : P.pts i ≤ P.pts j ↔ i ≤ j :=
  P.strictMono.le_iff_le

/-- Injectivity of the partition endpoints $i \mapsto b_i$. -/
theorem pts_injective : Function.Injective P.pts := P.strictMono.injective

/-- Every partition endpoint satisfies $0 \le b_i$. -/
theorem pts_nonneg (i : Fin (m + 1)) : 0 ≤ P.pts i := by
  simpa using P.pts_mono (Fin.zero_le i)

/-- Every partition endpoint satisfies $b_i \le 1$. -/
theorem pts_le_one (i : Fin (m + 1)) : P.pts i ≤ 1 := by
  simpa using P.pts_mono (Fin.le_last i)

/-- Every partition endpoint belongs to $[0, 1]$. -/
theorem pts_mem_Icc (i : Fin (m + 1)) : P.pts i ∈ Icc 0 1 := ⟨P.pts_nonneg i, P.pts_le_one i⟩

/-- Every nonzero partition index $i \ne 0$ has strictly positive endpoint $0 < b_i$. -/
theorem pts_pos_of_ne_zero {i : Fin (m + 1)} (hi : i ≠ 0) : 0 < P.pts i := by
  simpa using P.strictMono (Fin.pos_iff_ne_zero.mpr hi)

/-- Every non-terminal partition index $i \ne m$ satisfies $b_i < 1$. -/
theorem pts_lt_one_of_ne_last {i : Fin (m + 1)} (hi : i ≠ Fin.last m) : P.pts i < 1 := by
  simpa using P.strictMono (lt_of_le_of_ne (Fin.le_last i) hi)

/-- Length $l_i = b_{i+1} - b_i$ of the $i$-th subinterval $[b_i, b_{i+1}]$. -/
def len (i : Fin m) : ℝ := P.pts i.succ - P.pts i.castSucc

theorem len_def (i : Fin m) : P.len i = P.pts i.succ - P.pts i.castSucc := rfl

@[simp, grind =]
theorem pts_castSucc_add_len (i : Fin m) : P.pts i.castSucc + P.len i = P.pts i.succ :=
  add_sub_cancel _ _

/-- Each piece length $l_i = b_{i+1} - b_i$ is strictly positive. -/
theorem len_pos (i : Fin m) : 0 < P.len i := sub_pos.mpr (P.strictMono Fin.castSucc_lt_succ)

/-- Each piece length $l_i$ is nonnegative. -/
theorem len_nonneg (i : Fin m) : 0 ≤ P.len i := (P.len_pos i).le

/-- Each piece length $l_i$ is nonzero. -/
theorem len_ne_zero (i : Fin m) : P.len i ≠ 0 := (P.len_pos i).ne'

/-- The piece lengths sum to $1$: $\sum_{i=0}^{m-1} l_i = b_m - b_0 = 1$. -/
@[simp, grind =]
theorem sum_len : ∑ i : Fin m, P.len i = 1 := by
  have htel : ∀ k (f : Fin (k + 1) → ℝ),
      ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0 := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have hcongr : ∑ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc) =
          ∑ i : Fin k, (f i.succ.castSucc - f i.castSucc.castSucc) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
      rw [hcongr, ih (fun j ↦ f j.castSucc)]
      simp only [Fin.castSucc_zero, Fin.succ_last]
      ring
  simpa [len] using htel m P.pts

/-- Because $m \ge 2$, every piece length satisfies $l_i < 1$. -/
theorem len_lt_one (i : Fin m) : P.len i < 1 := by
  have hnt : Nontrivial (Fin m) := P.nontrivial_fin
  obtain ⟨j, hji⟩ := exists_ne i
  have hle : P.len i + P.len j ≤ ∑ k : Fin m, P.len k := by
    have hpair : ∑ k ∈ ({i, j} : Finset (Fin m)), P.len k ≤ ∑ k : Fin m, P.len k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ P.len_nonneg k
    rwa [Finset.sum_pair hji.symm] at hpair
  linarith [P.sum_len, P.len_pos j]

/-- Every piece length satisfies $l_i \le 1$. -/
theorem len_le_one (i : Fin m) : P.len i ≤ 1 := (P.len_lt_one i).le

/-- Minimum piece length $\delta = L = \min_{0 \le i < m} l_i$ of the partition. -/
def minLen : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr P.nonempty_fin) P.len

theorem minLen_def :
    P.minLen = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr P.nonempty_fin) P.len := rfl

/-- The minimum piece length bounds every piece length from below. -/
theorem minLen_le_len (i : Fin m) : P.minLen ≤ P.len i := Finset.inf'_le P.len (Finset.mem_univ i)

@[simp, grind =] theorem le_minLen_iff {c : ℝ} : c ≤ P.minLen ↔ ∀ i : Fin m, c ≤ P.len i := by
  simp [minLen]

/-- The minimum piece length $\min_i l_i$ is strictly positive. -/
theorem minLen_pos : 0 < P.minLen := (Finset.lt_inf'_iff _).mpr fun i _ ↦ P.len_pos i

/-- The minimum piece length $\min_i l_i$ is nonnegative. -/
theorem minLen_nonneg : 0 ≤ P.minLen := P.minLen_pos.le

/-- Because the partition has $m \ge 2$ pieces summing to $1$, $\min_i l_i \le 1 / 2$. -/
theorem minLen_le_one_half : P.minLen ≤ 1 / 2 := by
  have hsum : ∑ _i : Fin m, P.minLen ≤ ∑ i : Fin m, P.len i :=
    Finset.sum_le_sum fun i _ ↦ P.minLen_le_len i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, P.sum_len] at hsum
  have hm : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr P.two_le
  nlinarith [P.minLen_nonneg]

/-- The minimum piece length satisfies $\min_i l_i < 1$. -/
theorem minLen_lt_one : P.minLen < 1 := by linarith [P.minLen_le_one_half]

/-- Maximum piece length $\max_{0 \le i < m} l_i$ of the partition. -/
def maxLen : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr P.nonempty_fin) P.len

theorem maxLen_def :
    P.maxLen = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr P.nonempty_fin) P.len := rfl

/-- Every piece length is bounded above by `maxLen`. -/
theorem len_le_maxLen (i : Fin m) : P.len i ≤ P.maxLen := Finset.le_sup' P.len (Finset.mem_univ i)

@[simp, grind =] theorem maxLen_le_iff {c : ℝ} : P.maxLen ≤ c ↔ ∀ i : Fin m, P.len i ≤ c := by
  simp [maxLen]

/-- `minLen` does not exceed `maxLen`. -/
theorem minLen_le_maxLen : P.minLen ≤ P.maxLen := by
  obtain ⟨i⟩ := P.nonempty_fin
  exact (P.minLen_le_len i).trans (P.len_le_maxLen i)

/-- The maximum piece length $\max_i l_i$ is strictly positive. -/
theorem maxLen_pos : 0 < P.maxLen := P.minLen_pos.trans_le P.minLen_le_maxLen

/-- The maximum piece length $\max_i l_i$ is nonnegative. -/
theorem maxLen_nonneg : 0 ≤ P.maxLen := P.maxLen_pos.le

/-- Because $m \ge 2$, the maximum piece length satisfies $\max_i l_i < 1$. -/
theorem maxLen_lt_one : P.maxLen < 1 := (Finset.sup'_lt_iff _).mpr fun i _ ↦ P.len_lt_one i

/-- The maximum piece length satisfies $\max_i l_i \le 1$. -/
theorem maxLen_le_one : P.maxLen ≤ 1 := P.maxLen_lt_one.le

end Basic

end UnitPartition

/-- The uniform partition of $[0, 1]$ into $m \ge 2$ equal subintervals with endpoints
$b_i = i / m$. -/
noncomputable def uniformPartition (m : ℕ) (hm : 2 ≤ m) : UnitPartition m where
  pts i := (i.1 : ℝ) / (m : ℝ)
  two_le := hm
  pts_zero := by simp
  pts_last := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hm0]
  strictMono _ _ hij := div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr (by omega))

theorem uniformPartition_def (m : ℕ) (hm : 2 ≤ m) :
    (uniformPartition m hm).pts = fun i : Fin (m + 1) ↦ (i.1 : ℝ) / (m : ℝ) := rfl

@[simp, grind =]
theorem uniformPartition_pts {m : ℕ} (hm : 2 ≤ m) (i : Fin (m + 1)) :
    (uniformPartition m hm).pts i = (i.1 : ℝ) / (m : ℝ) := rfl

@[simp, grind =]
theorem uniformPartition_len {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    (uniformPartition m hm).len i = 1 / (m : ℝ) := by
  rw [UnitPartition.len_def, uniformPartition_pts, uniformPartition_pts]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

@[simp, grind =]
theorem uniformPartition_minLen {m : ℕ} (hm : 2 ≤ m) :
    (uniformPartition m hm).minLen = 1 / (m : ℝ) := by
  refine le_antisymm (((uniformPartition m hm).minLen_le_len ⟨0, by omega⟩).trans_eq
    (uniformPartition_len hm _)) (UnitPartition.le_minLen_iff _ |>.mpr fun i ↦ ?_)
  rw [uniformPartition_len]

@[simp, grind =]
theorem uniformPartition_maxLen {m : ℕ} (hm : 2 ≤ m) :
    (uniformPartition m hm).maxLen = 1 / (m : ℝ) := by
  refine le_antisymm (UnitPartition.maxLen_le_iff _ |>.mpr fun i ↦ ?_)
    ((uniformPartition_len hm ⟨0, by omega⟩).symm.trans_le
      ((uniformPartition m hm).len_le_maxLen _))
  rw [uniformPartition_len]

/-! ### Symbolic space: finite words, prefixes, and longest common prefix -/

/-- The finite set $\mathcal{I}_n = \{0, \dots, m - 1\}^n$ of words of length $n$ over
$\mathrm{Fin}\, m$. -/
def wordsOfLength (m n : ℕ) : Finset (List (Fin m)) :=
  (Finset.univ : Finset (Fin n → Fin m)).map ⟨List.ofFn, List.ofFn_injective⟩

theorem wordsOfLength_def (m n : ℕ) :
    wordsOfLength m n =
      (Finset.univ : Finset (Fin n → Fin m)).map ⟨List.ofFn, List.ofFn_injective⟩ := rfl

@[simp, grind =]
theorem mem_wordsOfLength {m n : ℕ} {w : List (Fin m)} :
    w ∈ wordsOfLength m n ↔ w.length = n := by
  simp only [wordsOfLength, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
  exact ⟨fun ⟨_, hf⟩ ↦ hf ▸ List.length_ofFn, fun hw ↦
    ⟨fun k ↦ w[k.1]'(hw ▸ k.2), List.ext_getElem (by simp [hw]) fun _ _ _ ↦ by simp⟩⟩

@[simp, grind =]
theorem wordsOfLength_zero (m : ℕ) : wordsOfLength m 0 = {[]} := by ext w; simp

/-- There are $m^n$ words of length $n$ over an alphabet of size $m$. -/
@[simp, grind =]
theorem card_wordsOfLength (m n : ℕ) : (wordsOfLength m n).card = m ^ n := by
  simp [wordsOfLength]

/-- For $m > 0$, $\mathcal{I}_n$ is nonempty for every $n$. -/
theorem wordsOfLength_nonempty {m : ℕ} (hm : 0 < m) (n : ℕ) : (wordsOfLength m n).Nonempty :=
  ⟨List.replicate n ⟨0, hm⟩, by simp⟩

/-- Bottom-up decomposition of $\mathcal{I}_{n+1}$ by appending a final letter
$i \in \mathrm{Fin}\, m$ to each word $w \in \mathcal{I}_n$. -/
theorem wordsOfLength_succ (m n : ℕ) :
    wordsOfLength m (n + 1) =
      (wordsOfLength m n).biUnion fun w ↦ Finset.univ.image fun i : Fin m ↦ w ++ [i] := by
  ext u
  simp only [mem_wordsOfLength, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · have hne : u ≠ [] := by intro h; simp [h] at hu
    exact ⟨u.dropLast, by simp [hu], u.getLast hne, List.dropLast_append_getLast hne⟩
  · rintro ⟨w, rfl, i, rfl⟩; simp

/-- Top-down decomposition of $\mathcal{I}_{n+1}$ by prepending an initial letter
$i \in \mathrm{Fin}\, m$ to each word $w \in \mathcal{I}_n$. -/
theorem wordsOfLength_succ_cons (m n : ℕ) :
    wordsOfLength m (n + 1) =
      Finset.univ.biUnion fun i : Fin m ↦ (wordsOfLength m n).image fun w ↦ i :: w := by
  ext u
  simp only [mem_wordsOfLength, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · cases u with
    | nil => simp at hu
    | cons i w => exact ⟨i, w, Nat.succ.inj hu, rfl⟩
  · rintro ⟨i, w, rfl, rfl⟩; simp

/-- Summing over $\mathcal{I}_{n+1}$ decomposes by appending a child symbol
$i \in \mathrm{Fin}\, m$ to each parent $w \in \mathcal{I}_n$. -/
theorem sum_wordsOfLength_succ {β : Type*} [AddCommMonoid β] (m n : ℕ)
    (f : List (Fin m) → β) :
    ∑ u ∈ wordsOfLength m (n + 1), f u =
      ∑ w ∈ wordsOfLength m n, ∑ i : Fin m, f (w ++ [i]) := by
  rw [wordsOfLength_succ, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_image fun _ _ _ _ h ↦ by simpa using h
  · intro u _ v _ huv
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ ⟨j, heq⟩
    exact huv (List.append_inj_left' heq.symm rfl)

/-- Summing over $\mathcal{I}_{n+1}$ decomposes by prepending a first symbol
$i \in \mathrm{Fin}\, m$ to each suffix $w \in \mathcal{I}_n$. -/
theorem sum_wordsOfLength_succ_cons {β : Type*} [AddCommMonoid β] (m n : ℕ)
    (f : List (Fin m) → β) :
    ∑ u ∈ wordsOfLength m (n + 1), f u =
      ∑ i : Fin m, ∑ w ∈ wordsOfLength m n, f (i :: w) := by
  rw [wordsOfLength_succ_cons, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_image fun _ _ _ _ h ↦ (List.cons.inj h).2
  · intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨u, _, rfl⟩ ⟨v, _, heq⟩
    exact hij (List.cons.inj heq.symm).1

/-- Distinct words of the same length cannot have one as a prefix of the other. -/
theorem not_isPrefix_of_length_eq_of_ne {α : Type*} {u v : List α}
    (hlen : u.length = v.length) (hne : u ≠ v) : ¬ u <+: v := by
  rintro ⟨t, rfl⟩
  simp only [List.length_append, Nat.left_eq_add, List.length_eq_zero_iff] at hlen
  subst hlen
  exact hne (List.append_nil u).symm

/-- Length-$n$ prefix $\omega|_n = (\omega_0, \dots, \omega_{n-1})$ of an infinite word
$\omega : \mathbb{N} \to \mathrm{Fin}\, m$. -/
def infPrefix {m : ℕ} (ω : ℕ → Fin m) (n : ℕ) : List (Fin m) :=
  List.ofFn fun k : Fin n ↦ ω k.1

theorem infPrefix_def {m : ℕ} (ω : ℕ → Fin m) (n : ℕ) :
    infPrefix ω n = List.ofFn fun k : Fin n ↦ ω k.1 := rfl

@[simp, grind =]
theorem length_infPrefix {m : ℕ} (ω : ℕ → Fin m) (n : ℕ) :
    (infPrefix ω n).length = n := List.length_ofFn

@[simp, grind =]
theorem getElem_infPrefix {m : ℕ} (ω : ℕ → Fin m) (n k : ℕ)
    (hk : k < (infPrefix ω n).length) :
    (infPrefix ω n)[k] = ω k := by simp [infPrefix]

@[simp, grind =] theorem infPrefix_zero {m : ℕ} (ω : ℕ → Fin m) : infPrefix ω 0 = [] := by
  simp [infPrefix]

@[simp, grind =] theorem infPrefix_one {m : ℕ} (ω : ℕ → Fin m) : infPrefix ω 1 = [ω 0] := by
  simp [infPrefix]

/-- Extending an infinite-word prefix by one step appends $\omega_n$:
$\omega|_{n+1} = (\omega|_n)\,\omega_n$. -/
theorem infPrefix_succ {m : ℕ} (ω : ℕ → Fin m) (n : ℕ) :
    infPrefix ω (n + 1) = infPrefix ω n ++ [ω n] := by
  refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
  rw [getElem_infPrefix]
  simp only [length_infPrefix] at hk1
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk1) with hlt | rfl
  · rw [List.getElem_append_left (by simpa using hlt), getElem_infPrefix]
  · simp

/-- Unfolding $\omega|_{n+1}$ from the front gives $\omega_0 :: (\sigma\omega)|_n$, where
$(\sigma\omega)_k = \omega_{k+1}$. -/
theorem infPrefix_succ_cons {m : ℕ} (ω : ℕ → Fin m) (n : ℕ) :
    infPrefix ω (n + 1) = ω 0 :: infPrefix (fun k ↦ ω (k + 1)) n := by
  simp [infPrefix, List.ofFn_succ]

@[simp, grind =]
theorem take_infPrefix {m : ℕ} (ω : ℕ → Fin m) (n k : ℕ) :
    (infPrefix ω n).take k = infPrefix ω (min k n) :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- Every length-$n$ prefix $\omega|_n$ belongs to `wordsOfLength m n`. -/
theorem infPrefix_mem_wordsOfLength {m : ℕ} (ω : ℕ → Fin m) (n : ℕ) :
    infPrefix ω n ∈ wordsOfLength m n := by simp

/-- Monotonicity of infinite-word prefixes under the prefix order: if $k \le n$, then
$\omega|_k$ is a prefix of $\omega|_n$. -/
theorem infPrefix_isPrefix_of_le {m : ℕ} (ω : ℕ → Fin m) {k n : ℕ} (h : k ≤ n) :
    infPrefix ω k <+: infPrefix ω n := by
  have htake : (infPrefix ω n).take k = infPrefix ω k := by rw [take_infPrefix, min_eq_left h]
  exact htake ▸ List.take_prefix k (infPrefix ω n)

/-- The longest common prefix $\sigma \wedge \tau$ of two finite words. -/
def longestCommonPrefix {α : Type*} [DecidableEq α] : List α → List α → List α
  | [], _ => []
  | _, [] => []
  | a :: u, b :: v => if a = b then a :: longestCommonPrefix u v else []

theorem longestCommonPrefix_def {α : Type*} [DecidableEq α] (u v : List α) :
    longestCommonPrefix u v =
      match u, v with
      | [], _ => []
      | _, [] => []
      | a :: u', b :: v' => if a = b then a :: longestCommonPrefix u' v' else [] := by
  cases u <;> cases v <;> rfl

@[simp, grind =]
theorem longestCommonPrefix_nil_left {α : Type*} [DecidableEq α] (v : List α) :
    longestCommonPrefix [] v = [] := rfl

@[simp, grind =]
theorem longestCommonPrefix_nil_right {α : Type*} [DecidableEq α] (u : List α) :
    longestCommonPrefix u [] = [] := by cases u <;> rfl

@[simp, grind =]
theorem longestCommonPrefix_cons_cons {α : Type*} [DecidableEq α] (a b : α) (u v : List α) :
    longestCommonPrefix (a :: u) (b :: v) =
      if a = b then a :: longestCommonPrefix u v else [] := rfl

/-- Symmetry of the longest common prefix: $\sigma \wedge \tau = \tau \wedge \sigma$. -/
theorem longestCommonPrefix_comm {α : Type*} [DecidableEq α] (u v : List α) :
    longestCommonPrefix u v = longestCommonPrefix v u := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      simp only [longestCommonPrefix_cons_cons, ih v]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]

@[simp, grind =]
theorem longestCommonPrefix_self {α : Type*} [DecidableEq α] (u : List α) :
    longestCommonPrefix u u = u := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih]

/-- Prepending a common prefix distributes out of `longestCommonPrefix`. -/
theorem longestCommonPrefix_append_left {α : Type*} [DecidableEq α] (w u v : List α) :
    longestCommonPrefix (w ++ u) (w ++ v) = w ++ longestCommonPrefix u v := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- `longestCommonPrefix u v` is a prefix of `u`. -/
theorem longestCommonPrefix_isPrefix_left {α : Type*} [DecidableEq α] (u v : List α) :
    longestCommonPrefix u v <+: u := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      simp only [longestCommonPrefix_cons_cons]
      split_ifs
      · exact List.cons_prefix_cons.mpr ⟨rfl, ih v⟩
      · exact List.nil_prefix

/-- `longestCommonPrefix u v` is a prefix of `v`. -/
theorem longestCommonPrefix_isPrefix_right {α : Type*} [DecidableEq α] (u v : List α) :
    longestCommonPrefix u v <+: v :=
  longestCommonPrefix_comm u v ▸ longestCommonPrefix_isPrefix_left v u

/-- Maximality of the longest common prefix: every common prefix of `u` and `v` is a prefix of
`longestCommonPrefix u v`. -/
theorem isPrefix_longestCommonPrefix {α : Type*} [DecidableEq α] {w u v : List α}
    (hwu : w <+: u) (hwv : w <+: v) :
    w <+: longestCommonPrefix u v := by
  induction w generalizing u v with
  | nil => exact List.nil_prefix
  | cons c w ih =>
    rcases hwu with ⟨u', rfl⟩
    rcases hwv with ⟨v', rfl⟩
    simp only [longestCommonPrefix_cons_cons, ↓reduceIte, List.cons_append]
    exact List.cons_prefix_cons.mpr ⟨rfl, ih ⟨u', rfl⟩ ⟨v', rfl⟩⟩

/-- When `u` is not a prefix of `v`, their longest common prefix is strictly shorter than `u`. -/
theorem length_longestCommonPrefix_lt_left {α : Type*} [DecidableEq α] {u v : List α}
    (huv : ¬ u <+: v) :
    (longestCommonPrefix u v).length < u.length := by
  have hpref := longestCommonPrefix_isPrefix_left u v
  refine lt_of_le_of_ne hpref.length_le fun heq ↦ huv ?_
  have hgu : longestCommonPrefix u v = u := by
    rcases hpref with ⟨t, ht⟩
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
      have hlen := congrArg List.length ht
      simp only [List.length_append] at hlen; omega)
    simpa [ht0] using ht
  exact hgu ▸ longestCommonPrefix_isPrefix_right u v

/-- When `v` is not a prefix of `u`, their longest common prefix is strictly shorter than `v`. -/
theorem length_longestCommonPrefix_lt_right {α : Type*} [DecidableEq α] {u v : List α}
    (hvu : ¬ v <+: u) :
    (longestCommonPrefix u v).length < v.length :=
  longestCommonPrefix_comm u v ▸ length_longestCommonPrefix_lt_left hvu

/-- Taking `(longestCommonPrefix u v).length + 1` letters of `u` appends the first diverging
letter of `u` to `longestCommonPrefix u v`. -/
theorem take_length_longestCommonPrefix_succ_left {α : Type*} [DecidableEq α] {u v : List α}
    (huv : ¬ u <+: v) :
    u.take ((longestCommonPrefix u v).length + 1) =
      longestCommonPrefix u v ++
        [u[(longestCommonPrefix u v).length]'(length_longestCommonPrefix_lt_left huv)] := by
  have hlt := length_longestCommonPrefix_lt_left huv
  have htake : u.take (longestCommonPrefix u v).length = longestCommonPrefix u v := by
    rcases longestCommonPrefix_isPrefix_left u v with ⟨t, ht⟩
    calc u.take (longestCommonPrefix u v).length
        = (longestCommonPrefix u v ++ t).take (longestCommonPrefix u v).length := by rw [ht]
      _ = longestCommonPrefix u v := List.take_left
  rw [List.take_add_one, htake, List.getElem?_eq_getElem hlt, Option.toList_some]

/-- Taking `(longestCommonPrefix u v).length + 1` letters of `v` appends the first diverging
letter of `v` to `longestCommonPrefix u v`. -/
theorem take_length_longestCommonPrefix_succ_right {α : Type*} [DecidableEq α] {u v : List α}
    (hvu : ¬ v <+: u) :
    v.take ((longestCommonPrefix u v).length + 1) =
      longestCommonPrefix u v ++
        [v[(longestCommonPrefix u v).length]'(length_longestCommonPrefix_lt_right hvu)] := by
  simpa [longestCommonPrefix_comm] using take_length_longestCommonPrefix_succ_left hvu

/-- When neither `u` nor `v` is a prefix of the other, they disagree at index
`(longestCommonPrefix u v).length`. -/
theorem getElem_length_longestCommonPrefix_ne {α : Type*} [DecidableEq α] {u v : List α}
    (huv : ¬ u <+: v) (hvu : ¬ v <+: u) :
    u[(longestCommonPrefix u v).length]'(length_longestCommonPrefix_lt_left huv) ≠
      v[(longestCommonPrefix u v).length]'(length_longestCommonPrefix_lt_right hvu) := by
  intro heq
  set g := longestCommonPrefix u v
  set a := u[g.length]'(length_longestCommonPrefix_lt_left huv)
  have hpu : g ++ [a] <+: u :=
    take_length_longestCommonPrefix_succ_left huv ▸ List.take_prefix _ u
  have hpv : g ++ [a] <+: v := by
    have hr := take_length_longestCommonPrefix_succ_right hvu
    change v.take (g.length + 1) = g ++ [v[g.length]'(length_longestCommonPrefix_lt_right hvu)]
      at hr
    rw [← heq] at hr
    exact hr ▸ List.take_prefix _ v
  have hmax := (isPrefix_longestCommonPrefix hpu hpv).length_le
  simp only [g, List.length_append, List.length_singleton] at hmax
  omega

/-! ### Basic intervals $[b_w, b_{w'}]$ and lengths $l_w$ -/

namespace UnitPartition

section WordIntervals

variable {m : ℕ}

/-- Length $l_w = \prod_k l_{w_k}$ of the basic interval associated to finite word $w$. -/
def wordLen (P : UnitPartition m) : List (Fin m) → ℝ
  | [] => 1
  | i :: w => P.len i * wordLen P w

/-- Left endpoint $b_w$ of the basic interval associated to finite word $w$. -/
def wordLeftPt (P : UnitPartition m) : List (Fin m) → ℝ
  | [] => 0
  | i :: w => P.pts i.castSucc + P.len i * wordLeftPt P w

variable (P : UnitPartition m)

theorem wordLen_def (w : List (Fin m)) : P.wordLen w = (w.map P.len).prod := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [wordLen, ih]

@[simp, grind =] theorem wordLen_nil : P.wordLen [] = 1 := rfl

@[simp, grind =] theorem wordLen_cons (i : Fin m) (w : List (Fin m)) :
    P.wordLen (i :: w) = P.len i * P.wordLen w := rfl

/-- The length of a single-letter word $[i]$ equals $l_i$. -/
@[grind =] theorem wordLen_singleton (i : Fin m) : P.wordLen [i] = P.len i := mul_one (P.len i)

@[simp, grind =] theorem wordLen_append (u v : List (Fin m)) :
    P.wordLen (u ++ v) = P.wordLen u * P.wordLen v := by
  induction u with
  | nil => simp
  | cons i u ih => simp [ih, mul_assoc]

@[simp, grind =] theorem wordLen_replicate (n : ℕ) (i : Fin m) :
    P.wordLen (List.replicate n i) = P.len i ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, pow_succ']

/-- Every basic interval length $l_w$ is strictly positive. -/
theorem wordLen_pos (w : List (Fin m)) : 0 < P.wordLen w := by
  induction w with
  | nil => norm_num
  | cons i w ih => exact mul_pos (P.len_pos i) ih

/-- Every basic interval length $l_w$ is nonnegative. -/
theorem wordLen_nonneg (w : List (Fin m)) : 0 ≤ P.wordLen w := (P.wordLen_pos w).le

/-- Every basic interval length $l_w$ is nonzero. -/
theorem wordLen_ne_zero (w : List (Fin m)) : P.wordLen w ≠ 0 := (P.wordLen_pos w).ne'

/-- Every basic interval length satisfies $l_w \le 1$. -/
theorem wordLen_le_one (w : List (Fin m)) : P.wordLen w ≤ 1 := by
  induction w with
  | nil => norm_num
  | cons i w ih =>
    rw [wordLen_cons]
    exact (mul_le_mul (P.len_le_one i) ih (P.wordLen_nonneg w) zero_le_one).trans_eq (one_mul 1)

/-- Upper bound $l_w \le (\max_i l_i)^{|w|}$ in terms of `maxLen`. -/
theorem wordLen_le_pow_maxLen (w : List (Fin m)) : P.wordLen w ≤ P.maxLen ^ w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [wordLen_cons, List.length_cons, pow_succ']
    exact mul_le_mul (P.len_le_maxLen i) ih (P.wordLen_nonneg w) P.maxLen_nonneg

/-- Lower bound $(\min_i l_i)^{|w|} \le l_w$ in terms of `minLen`. -/
theorem pow_minLen_le_wordLen (w : List (Fin m)) : P.minLen ^ w.length ≤ P.wordLen w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.length_cons, pow_succ', wordLen_cons]
    exact mul_le_mul (P.minLen_le_len i) ih (pow_nonneg P.minLen_nonneg _) (P.len_nonneg i)

/-- At every level $n$, the basic interval lengths sum to $1$:
$\sum_{w \in \mathcal{I}_n} l_w = 1$. -/
@[simp, grind =]
theorem sum_wordsOfLength_wordLen (n : ℕ) :
    ∑ w ∈ wordsOfLength m n, P.wordLen w = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_wordsOfLength_succ_cons]
    simp_rw [wordLen_cons, ← Finset.mul_sum, ih, mul_one, P.sum_len]

theorem wordLeftPt_def (w : List (Fin m)) :
    P.wordLeftPt w =
      match w with
      | [] => 0
      | i :: w' => P.pts i.castSucc + P.len i * P.wordLeftPt w' := by
  cases w <;> rfl

@[simp, grind =] theorem wordLeftPt_nil : P.wordLeftPt [] = 0 := rfl

@[simp, grind =] theorem wordLeftPt_cons (i : Fin m) (w : List (Fin m)) :
    P.wordLeftPt (i :: w) = P.pts i.castSucc + P.len i * P.wordLeftPt w := rfl

/-- The left endpoint of a single-letter word $[i]$ equals $b_i$. -/
@[grind =] theorem wordLeftPt_singleton (i : Fin m) : P.wordLeftPt [i] = P.pts i.castSucc := by
  simp

@[simp, grind =] theorem wordLeftPt_append (u v : List (Fin m)) :
    P.wordLeftPt (u ++ v) = P.wordLeftPt u + P.wordLen u * P.wordLeftPt v := by
  induction u with
  | nil => simp
  | cons i u ih =>
    simp only [List.cons_append, wordLeftPt_cons, ih, wordLen_cons]
    ring

/-- Explicit sum-of-products expansion
$b_w = \sum_{k=0}^{|w|-1} b_{w_k} \prod_{j=0}^{k-1} (b_{w_j + 1} - b_{w_j})$. -/
theorem wordLeftPt_eq_sum (w : List (Fin m)) :
    P.wordLeftPt w =
      ∑ k : Fin w.length,
        P.pts w[k.1].castSucc * ∏ j : Fin k.1, P.len (w[j.1]'(lt_trans j.2 k.2)) := by
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [wordLeftPt_cons, ih]
    simp only [List.length_cons]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · have hp : (∏ j : Fin (0 : Fin (u.length + 1)).1,
          P.len ((i :: u)[j.1]'(lt_trans j.2 (0 : Fin (u.length + 1)).2))) = 1 :=
        Finset.prod_eq_one fun j _ ↦ absurd j.2 (by simp)
      rw [hp, mul_one]
      simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change P.len i * (P.pts u[k.1].castSucc * ∏ j : Fin k.1, P.len u[j.1]) =
        P.pts (i :: u)[k.1 + 1].castSucc * ∏ j : Fin (k.1 + 1), P.len (i :: u)[j.1]
      rw [Fin.prod_univ_succ]
      simp only [List.getElem_cons_succ, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ]
      ring

/-- Right endpoint $b_{w'} = b_w + l_w$ of the basic interval associated to finite word $w$. -/
def wordRightPt (w : List (Fin m)) : ℝ := P.wordLeftPt w + P.wordLen w

theorem wordRightPt_def (w : List (Fin m)) : P.wordRightPt w = P.wordLeftPt w + P.wordLen w := rfl

@[simp, grind =] theorem wordRightPt_nil : P.wordRightPt [] = 1 := by simp [wordRightPt]

@[simp, grind =] theorem wordRightPt_singleton (i : Fin m) :
    P.wordRightPt [i] = P.pts i.succ := by simp [wordRightPt]

/-- Prepending $i$ maps the right endpoint affinely via $b_i + l_i b_{w'}$. -/
@[grind =] theorem wordRightPt_cons (i : Fin m) (w : List (Fin m)) :
    P.wordRightPt (i :: w) = P.pts i.castSucc + P.len i * P.wordRightPt w := by
  simp only [wordRightPt, wordLeftPt_cons, wordLen_cons]; ring

/-- Appending $v$ to $u$ places the right endpoint at $b_u + l_u b_{v'}$. -/
@[grind =] theorem wordRightPt_append (u v : List (Fin m)) :
    P.wordRightPt (u ++ v) = P.wordLeftPt u + P.wordLen u * P.wordRightPt v := by
  simp only [wordRightPt, wordLeftPt_append, wordLen_append]; ring

/-- Appending a single digit $i$ places the right endpoint at $b_u + l_u b_{i+1}$. -/
theorem wordRightPt_append_singleton (u : List (Fin m)) (i : Fin m) :
    P.wordRightPt (u ++ [i]) = P.wordLeftPt u + P.wordLen u * P.pts i.succ := by
  rw [wordRightPt_append, wordRightPt_singleton]

@[simp, grind =] theorem wordRightPt_sub_wordLeftPt (w : List (Fin m)) :
    P.wordRightPt w - P.wordLeftPt w = P.wordLen w := add_sub_cancel_left _ _

/-- Every basic interval $[b_w, b_{w'}]$ has strictly ordered endpoints $b_w < b_{w'}$. -/
theorem wordLeftPt_lt_wordRightPt (w : List (Fin m)) : P.wordLeftPt w < P.wordRightPt w := by
  linarith [P.wordRightPt_def w, P.wordLen_pos w]

/-- Non-strict ordering $b_w \le b_{w'}$ of basic interval endpoints. -/
theorem wordLeftPt_le_wordRightPt (w : List (Fin m)) : P.wordLeftPt w ≤ P.wordRightPt w :=
  (P.wordLeftPt_lt_wordRightPt w).le

/-- Every basic interval left endpoint satisfies $0 \le b_w$. -/
theorem wordLeftPt_nonneg (w : List (Fin m)) : 0 ≤ P.wordLeftPt w := by
  induction w with
  | nil => norm_num
  | cons i w ih => exact add_nonneg (P.pts_nonneg i.castSucc) (mul_nonneg (P.len_nonneg i) ih)

/-- Every basic interval right endpoint satisfies $b_{w'} \le 1$. -/
theorem wordRightPt_le_one (w : List (Fin m)) : P.wordRightPt w ≤ 1 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [wordRightPt_cons]
    calc P.pts i.castSucc + P.len i * P.wordRightPt w
        ≤ P.pts i.castSucc + P.len i * 1 := by gcongr; exact P.len_nonneg i
      _ = P.pts i.succ := by rw [mul_one, P.pts_castSucc_add_len]
      _ ≤ 1 := P.pts_le_one i.succ

/-- Every basic interval left endpoint satisfies $b_w < 1$. -/
theorem wordLeftPt_lt_one (w : List (Fin m)) : P.wordLeftPt w < 1 :=
  (P.wordLeftPt_lt_wordRightPt w).trans_le (P.wordRightPt_le_one w)

/-- Every basic interval left endpoint belongs to $[0, 1)$. -/
theorem wordLeftPt_mem_Ico (w : List (Fin m)) : P.wordLeftPt w ∈ Ico 0 1 :=
  ⟨P.wordLeftPt_nonneg w, P.wordLeftPt_lt_one w⟩

/-- Every basic interval right endpoint belongs to $[0, 1]$. -/
theorem wordRightPt_mem_Icc (w : List (Fin m)) : P.wordRightPt w ∈ Icc 0 1 :=
  ⟨(P.wordLeftPt_nonneg w).trans (P.wordLeftPt_le_wordRightPt w), P.wordRightPt_le_one w⟩

/-- Consecutive child intervals of $u$ share their interior boundary endpoint:
$b_{u(i+1)} = b_{(ui)'}$. -/
theorem wordLeftPt_append_succ (u : List (Fin m)) (i : Fin m) (h : i.1 + 1 < m) :
    P.wordLeftPt (u ++ [⟨i.1 + 1, h⟩]) = P.wordRightPt (u ++ [i]) := by
  have hcast : (⟨i.1 + 1, h⟩ : Fin m).castSucc = i.succ := by ext; rfl
  rw [wordLeftPt_append, wordLeftPt_singleton, hcast, wordRightPt_append_singleton]

/-- Appending the leftmost letter $0$ preserves the left endpoint $b_{u0} = b_u$. -/
@[grind =]
theorem wordLeftPt_append_zero_mk (u : List (Fin m)) {h : 0 < m} :
    P.wordLeftPt (u ++ [⟨0, h⟩]) = P.wordLeftPt u := by
  have h0 : (⟨0, h⟩ : Fin m).castSucc = 0 := by ext; rfl
  simp [h0]

/-- Appending `(0 : Fin m)` preserves the left endpoint $b_{u0} = b_u$. -/
@[grind =]
theorem wordLeftPt_append_zero [NeZero m] (u : List (Fin m)) :
    P.wordLeftPt (u ++ [0]) = P.wordLeftPt u := by
  have h0 : (0 : Fin m).castSucc = 0 := by ext; simp
  simp [h0]

@[simp, grind =]
theorem wordRightPt_append_last_mk (u : List (Fin m)) {h : m - 1 < m} :
    P.wordRightPt (u ++ [⟨m - 1, h⟩]) = P.wordRightPt u := by
  have hlast : (⟨m - 1, h⟩ : Fin m).succ = Fin.last m := by
    ext; have hm : 0 < m := P.pos; simp [Nat.sub_add_cancel hm]
  rw [wordRightPt_append_singleton, hlast, P.pts_last, mul_one, wordRightPt_def]

@[simp, grind =]
theorem wordLeftPt_replicate_zero_mk (k : ℕ) {h : 0 < m} :
    P.wordLeftPt (List.replicate k ⟨0, h⟩) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, show (⟨0, h⟩ : Fin m).castSucc = 0 by ext; rfl]

/-- Appending $k$ copies of $0$ preserves the left endpoint $b_{u 0^k} = b_u$. -/
@[grind =]
theorem wordLeftPt_append_replicate_zero_mk (u : List (Fin m)) (k : ℕ) {h : 0 < m} :
    P.wordLeftPt (u ++ List.replicate k ⟨0, h⟩) = P.wordLeftPt u := by simp

@[simp, grind =]
theorem wordRightPt_append_replicate_last_mk (u : List (Fin m)) (k : ℕ) {h : m - 1 < m} :
    P.wordRightPt (u ++ List.replicate k ⟨m - 1, h⟩) = P.wordRightPt u := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, wordRightPt_append_last_mk, ih]

/-- Prefix monotonicity of left endpoints: if $u$ is a prefix of $v$, then $b_u \le b_v$. -/
theorem wordLeftPt_mono_of_isPrefix {u v : List (Fin m)} (h : u <+: v) :
    P.wordLeftPt u ≤ P.wordLeftPt v := by
  rcases h with ⟨t, rfl⟩
  rw [wordLeftPt_append]
  linarith [mul_nonneg (P.wordLen_nonneg u) (P.wordLeftPt_nonneg t)]

/-- Prefix antitonicity of right endpoints: if $u$ is a prefix of $v$, then $b_{v'} \le b_{u'}$. -/
theorem wordRightPt_anti_of_isPrefix {u v : List (Fin m)} (h : u <+: v) :
    P.wordRightPt v ≤ P.wordRightPt u := by
  rcases h with ⟨t, rfl⟩
  have ht1 : P.wordRightPt t ≤ 1 := P.wordRightPt_le_one t
  rw [wordRightPt_append, P.wordRightPt_def u]
  nlinarith [P.wordLen_nonneg u]

/-- Closed basic intervals nest along prefixes: $[b_v, b_{v'}] \subseteq [b_u, b_{u'}]$. -/
theorem wordIcc_subset_of_isPrefix {u v : List (Fin m)} (h : u <+: v) :
    Icc (P.wordLeftPt v) (P.wordRightPt v) ⊆ Icc (P.wordLeftPt u) (P.wordRightPt u) :=
  Icc_subset_Icc (P.wordLeftPt_mono_of_isPrefix h) (P.wordRightPt_anti_of_isPrefix h)

/-- Half-open basic intervals nest along prefixes: $[b_v, b_{v'}) \subseteq [b_u, b_{u'})$. -/
theorem wordIco_subset_of_isPrefix {u v : List (Fin m)} (h : u <+: v) :
    Ico (P.wordLeftPt v) (P.wordRightPt v) ⊆ Ico (P.wordLeftPt u) (P.wordRightPt u) :=
  Ico_subset_Ico (P.wordLeftPt_mono_of_isPrefix h) (P.wordRightPt_anti_of_isPrefix h)

/-- Words sharing prefix $g$ and diverging with $i < j$ satisfy $b_{(gi u')'} \le b_{gj v'}$. -/
theorem wordRightPt_le_wordLeftPt_of_append_cons_lt (g u' v' : List (Fin m)) {i j : Fin m}
    (hij : i < j) :
    P.wordRightPt (g ++ i :: u') ≤ P.wordLeftPt (g ++ j :: v') := by
  have hu : g ++ [i] <+: g ++ i :: u' := ⟨u', by simp⟩
  have hv : g ++ [j] <+: g ++ j :: v' := ⟨v', by simp⟩
  have hij_pts : P.pts i.succ ≤ P.pts j.castSucc :=
    P.pts_mono (show i.succ ≤ j.castSucc from hij)
  calc P.wordRightPt (g ++ i :: u')
      ≤ P.wordRightPt (g ++ [i]) := P.wordRightPt_anti_of_isPrefix hu
    _ = P.wordLeftPt g + P.wordLen g * P.pts i.succ := P.wordRightPt_append_singleton g i
    _ ≤ P.wordLeftPt g + P.wordLen g * P.pts j.castSucc := by gcongr; exact P.wordLen_nonneg g
    _ = P.wordLeftPt (g ++ [j]) := by simp
    _ ≤ P.wordLeftPt (g ++ j :: v') := P.wordLeftPt_mono_of_isPrefix hv

/-- Lexicographic separation of basic intervals: when neither $u$ nor $v$ is a prefix of the other
and $u_k < v_k$ at $k = |u \wedge v|$, we have $b_{u'} \le b_v$. -/
theorem wordRightPt_le_wordLeftPt_of_lt_longestCommonPrefix {u v : List (Fin m)}
    (huv : ¬ u <+: v) (hvu : ¬ v <+: u)
    (hlt : u[(longestCommonPrefix u v).length]'(length_longestCommonPrefix_lt_left huv) <
      v[(longestCommonPrefix u v).length]'(length_longestCommonPrefix_lt_right hvu)) :
    P.wordRightPt u ≤ P.wordLeftPt v := by
  set k := (longestCommonPrefix u v).length
  have hpu : longestCommonPrefix u v ++ [u[k]'(length_longestCommonPrefix_lt_left huv)] <+: u :=
    take_length_longestCommonPrefix_succ_left huv ▸ List.take_prefix _ u
  have hpv : longestCommonPrefix u v ++ [v[k]'(length_longestCommonPrefix_lt_right hvu)] <+: v :=
    take_length_longestCommonPrefix_succ_right hvu ▸ List.take_prefix _ v
  rcases hpu with ⟨u', hu'⟩
  rcases hpv with ⟨v', hv'⟩
  rw [List.append_assoc, List.singleton_append] at hu' hv'
  calc P.wordRightPt u
      = P.wordRightPt (longestCommonPrefix u v ++ u[k]'(length_longestCommonPrefix_lt_left huv) ::
          u') := congrArg P.wordRightPt hu'.symm
    _ ≤ P.wordLeftPt (longestCommonPrefix u v ++ v[k]'(length_longestCommonPrefix_lt_right hvu) ::
          v') := P.wordRightPt_le_wordLeftPt_of_append_cons_lt _ u' v' hlt
    _ = P.wordLeftPt v := congrArg P.wordLeftPt hv'

/-- Incomparable words have disjoint half-open basic intervals $[b_u, b_{u'})$ and
$[b_v, b_{v'})$. -/
theorem disjoint_wordIco_of_incomparable {u v : List (Fin m)}
    (huv : ¬ u <+: v) (hvu : ¬ v <+: u) :
    Disjoint (Ico (P.wordLeftPt u) (P.wordRightPt u))
      (Ico (P.wordLeftPt v) (P.wordRightPt v)) := by
  rcases lt_or_gt_of_ne (getElem_length_longestCommonPrefix_ne huv hvu) with hlt | hgt
  · rw [Set.disjoint_left]
    intro x hxu hxv
    linarith [hxu.2, hxv.1, P.wordRightPt_le_wordLeftPt_of_lt_longestCommonPrefix huv hvu hlt]
  · rw [Set.disjoint_left]
    intro x hxu hxv
    have hgt' : v[(longestCommonPrefix v u).length]'(length_longestCommonPrefix_lt_left hvu) <
        u[(longestCommonPrefix v u).length]'(length_longestCommonPrefix_lt_right huv) := by
      simpa [longestCommonPrefix_comm] using hgt
    linarith [hxv.2, hxu.1, P.wordRightPt_le_wordLeftPt_of_lt_longestCommonPrefix hvu huv hgt']

/-- Incomparable words have disjoint open basic intervals $(b_u, b_{u'})$ and $(b_v, b_{v'})$. -/
theorem disjoint_wordIoo_of_incomparable {u v : List (Fin m)}
    (huv : ¬ u <+: v) (hvu : ¬ v <+: u) :
    Disjoint (Ioo (P.wordLeftPt u) (P.wordRightPt u))
      (Ioo (P.wordLeftPt v) (P.wordRightPt v)) :=
  (P.disjoint_wordIco_of_incomparable huv hvu).mono Ioo_subset_Ico_self Ioo_subset_Ico_self

/-- Distinct words of length $n$ have disjoint half-open basic intervals. -/
theorem disjoint_wordIco_of_mem_wordsOfLength {n : ℕ} {u v : List (Fin m)}
    (hu : u ∈ wordsOfLength m n) (hv : v ∈ wordsOfLength m n) (hne : u ≠ v) :
    Disjoint (Ico (P.wordLeftPt u) (P.wordRightPt u))
      (Ico (P.wordLeftPt v) (P.wordRightPt v)) := by
  have hlen : u.length = v.length := by rw [mem_wordsOfLength.mp hu, mem_wordsOfLength.mp hv]
  exact P.disjoint_wordIco_of_incomparable
    (not_isPrefix_of_length_eq_of_ne hlen hne)
    (not_isPrefix_of_length_eq_of_ne hlen.symm hne.symm)

/-- Distinct words of length $n$ have disjoint open basic intervals. -/
theorem disjoint_wordIoo_of_mem_wordsOfLength {n : ℕ} {u v : List (Fin m)}
    (hu : u ∈ wordsOfLength m n) (hv : v ∈ wordsOfLength m n) (hne : u ≠ v) :
    Disjoint (Ioo (P.wordLeftPt u) (P.wordRightPt u))
      (Ioo (P.wordLeftPt v) (P.wordRightPt v)) :=
  (P.disjoint_wordIco_of_mem_wordsOfLength hu hv hne).mono Ioo_subset_Ico_self Ioo_subset_Ico_self

/-- Every $x \in [0, 1)$ belongs to a unique half-open partition piece $[b_i, b_{i+1})$. -/
theorem existsUnique_mem_Ico_pts {x : ℝ} (hx : x ∈ Ico 0 1) :
    ∃! i : Fin m, x ∈ Ico (P.pts i.castSucc) (P.pts i.succ) := by
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ P.pts j ≤ x
  have h0S : (0 : Fin (m + 1)) ∈ S := by simp [S, hx.1]
  let k : Fin (m + 1) := S.max' ⟨0, h0S⟩
  have hk_le : P.pts k ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  have hk_ne_last : k ≠ Fin.last m := fun hlast ↦ by
    rw [hlast, P.pts_last] at hk_le; linarith [hx.2]
  let i : Fin m := ⟨k.1, lt_of_le_of_ne (Fin.le_last k) (Fin.val_ne_of_ne hk_ne_last)⟩
  have hki : i.castSucc = k := by ext; rfl
  have hlt_succ : k < i.succ := by simpa [hki] using (Fin.castSucc_lt_succ (i := i))
  refine ⟨i, ?_, ?_⟩
  · refine ⟨hki ▸ hk_le, ?_⟩
    by_contra! hle
    exact not_lt_of_ge (Finset.le_max' S i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
      hlt_succ
  · intro j hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hj.2, hki ▸ hk_le, P.pts_mono (show j.succ ≤ i.castSucc from hlt)]
    · have hsucc_not_mem : i.succ ∉ S := fun hm ↦
        not_lt_of_ge (Finset.le_max' S i.succ hm) hlt_succ
      have hx_lt : x < P.pts i.succ := by simpa [S] using hsucc_not_mem
      linarith [hj.1, P.pts_mono (show i.succ ≤ j.castSucc from hgt)]

/-- The half-open pieces $[b_i, b_{i+1})$ partition $[0, 1)$. -/
theorem iUnion_Ico_pts : (⋃ i : Fin m, Ico (P.pts i.castSucc) (P.pts i.succ)) = Ico 0 1 := by
  ext x
  simp only [mem_iUnion]
  exact ⟨fun ⟨i, hx1, hx2⟩ ↦ ⟨(P.pts_nonneg i.castSucc).trans hx1,
    hx2.trans_le (P.pts_le_one i.succ)⟩, fun hx ↦ (P.existsUnique_mem_Ico_pts hx).exists⟩

/-- The closed pieces $[b_i, b_{i+1}]$ cover $[0, 1]$. -/
theorem iUnion_Icc_pts : (⋃ i : Fin m, Icc (P.pts i.castSucc) (P.pts i.succ)) = Icc 0 1 := by
  ext x
  simp only [mem_iUnion]
  refine ⟨fun ⟨i, hx1, hx2⟩ ↦ ⟨(P.pts_nonneg i.castSucc).trans hx1,
    hx2.trans (P.pts_le_one i.succ)⟩, fun hx ↦ ?_⟩
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · obtain ⟨i, hi⟩ := (P.existsUnique_mem_Ico_pts ⟨hx.1, hlt⟩).exists
    exact ⟨i, Ico_subset_Icc_self hi⟩
  · refine ⟨⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩, P.pts_le_one _, ?_⟩
    have hlast : (⟨m - 1, Nat.sub_lt P.pos Nat.one_pos⟩ : Fin m).succ = Fin.last m := by
      ext; have hm : 0 < m := P.pos; simp [Nat.sub_add_cancel hm]
    rw [hlast, P.pts_last]

/-- At every level $n$, the half-open basic intervals $[b_w, b_{w'})$ ($w \in \mathcal{I}_n$)
cover $[0, 1)$. -/
theorem biUnion_wordsOfLength_wordIco (n : ℕ) :
    (⋃ w ∈ wordsOfLength m n, Ico (P.wordLeftPt w) (P.wordRightPt w)) = Ico 0 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext x
    simp only [wordsOfLength_succ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      mem_iUnion, exists_prop]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨_, ⟨u, _, i, rfl⟩, hx⟩
      exact ⟨(P.wordLeftPt_nonneg _).trans hx.1, hx.2.trans_le (P.wordRightPt_le_one _)⟩
    · have hx' : x ∈ ⋃ w ∈ wordsOfLength m n, Ico (P.wordLeftPt w) (P.wordRightPt w) := ih ▸ hx
      simp only [mem_iUnion, exists_prop] at hx'
      rcases hx' with ⟨u, hu, hxu⟩
      have hpos : 0 < P.wordLen u := P.wordLen_pos u
      have hy : (x - P.wordLeftPt u) / P.wordLen u ∈ Ico 0 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hxu.1) hpos.le,
          (div_lt_one hpos).mpr (by linarith [hxu.2, P.wordRightPt_def u])⟩
      obtain ⟨i, hi⟩ := (P.existsUnique_mem_Ico_pts hy).exists
      refine ⟨u ++ [i], ⟨u, hu, i, rfl⟩, ?_, ?_⟩
      · rw [wordLeftPt_append, wordLeftPt_singleton]
        linarith [(le_div_iff₀ hpos).mp hi.1]
      · rw [wordRightPt_append_singleton]
        linarith [(div_lt_iff₀ hpos).mp hi.2]

/-- At every level $n$, the closed basic intervals $[b_w, b_{w'}]$ ($w \in \mathcal{I}_n$)
cover $[0, 1]$. -/
theorem biUnion_wordsOfLength_wordIcc (n : ℕ) :
    (⋃ w ∈ wordsOfLength m n, Icc (P.wordLeftPt w) (P.wordRightPt w)) = Icc 0 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext x
    simp only [wordsOfLength_succ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      mem_iUnion, exists_prop]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨_, ⟨u, _, i, rfl⟩, hx⟩
      exact ⟨(P.wordLeftPt_nonneg _).trans hx.1, hx.2.trans (P.wordRightPt_le_one _)⟩
    · have hx' : x ∈ ⋃ w ∈ wordsOfLength m n, Icc (P.wordLeftPt w) (P.wordRightPt w) := ih ▸ hx
      simp only [mem_iUnion, exists_prop] at hx'
      rcases hx' with ⟨u, hu, hxu⟩
      have hpos : 0 < P.wordLen u := P.wordLen_pos u
      have hy : (x - P.wordLeftPt u) / P.wordLen u ∈ Icc 0 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hxu.1) hpos.le,
          (div_le_one hpos).mpr (by linarith [hxu.2, P.wordRightPt_def u])⟩
      have hy' : (x - P.wordLeftPt u) / P.wordLen u ∈
          ⋃ i : Fin m, Icc (P.pts i.castSucc) (P.pts i.succ) := P.iUnion_Icc_pts ▸ hy
      simp only [mem_iUnion] at hy'
      rcases hy' with ⟨i, hi⟩
      refine ⟨u ++ [i], ⟨u, hu, i, rfl⟩, ?_, ?_⟩
      · rw [wordLeftPt_append, wordLeftPt_singleton]
        linarith [(le_div_iff₀ hpos).mp hi.1]
      · rw [wordRightPt_append_singleton]
        linarith [(div_le_iff₀ hpos).mp hi.2]

end WordIntervals

end UnitPartition

end Papers.arxiv_2208_00035
