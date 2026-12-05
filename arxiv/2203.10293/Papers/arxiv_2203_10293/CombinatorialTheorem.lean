module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. L. Polyakov, "A note on the Canonical
   Ramsey Theorem and Ramsey ultrafilters", arXiv:2203.10293 (v1),
   https://arxiv.org/abs/2203.10293. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10293.Defs
public import Papers.arxiv_2203_10293.CascadeBase
public import Papers.arxiv_2203_10293.Cascade

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Canonical Partition Theorem and the Canonical Ramsey Theorem

This module completes the formalization of Section 1 of N. L. Polyakov, *"A note on the Canonical
Ramsey Theorem and Ramsey ultrafilters"* (`arXiv:2203.10293v1`), under standard Lean axioms,
building on `Defs`, `CascadeBase`, and `Cascade`:

1. **Sparsity reduction on `IQ`** (`partEquiv_iff_forall_finsetNth_eq`): For `2 ≤ n`, an infinite
   `X ⊆ ℕ` with `[X]^{2n} ⊆ Q ∈ canonPartition n P`, and `x, y ∈ [X^-]^n` of sparsity at least
   `mBound n`, `partEquiv P x y ↔ ∀ i ∈ IQ n P Q, finsetNth x i.1 = finsetNth y i.1`.
2. **Explicit and quantified canonical decomposition** (`residueBlock`,
   `setSparsity_residueBlock`, `canonicalPartition_decomp_explicit`,
   `canonicalPartition_decomp`): Every infinite `X` with `[X]^{2n} ⊆ Q ∈ canonPartition n P`
   partitions into a finite head `R 0` of size at most `mBound n` and `mBound n` infinite
   `(IQ n P Q)`-canonical residue classes `R j.succ` of set sparsity `mBound n` (when `j.1 = 0`,
   and `≥ mBound n` for all `j` — specifically `setSparsity X (residueBlock X n j) = mBound n`
   using consecutive residue steps).
3. **Finite-partition canonical decomposition**
   (`isCanonical_union_of_isHomogeneous_canonPartition`, `exists_finite_partition_canonical`): For
   every partition `P` of `[ℕ]^n` (`1 ≤ n`), there is a finite partition `Q` of `[ℕ]^{2n}` whose
   homogeneous sets are finite unions of `P`-canonical sets.
4. **Canonical Ramsey Theorem and deduction of Ramsey's Theorem** (`canonicalRamseyTheorem`,
   `isICanonical_empty_of_isCanonical_of_infinite_of_finite`,
   `ramseyTheorem_of_canonicalRamseyTheorem`), plus concrete witnesses on `minPart2` and
   `consecPart2`.

## Main declarations

- `partEquiv_iff_forall_finsetNth_eq`: sparsity characterization of `partEquiv P` on `IQ n P Q`.
- `residueBlock`, `setSparsity_residueBlock`, `canonicalPartition_decomp_explicit`,
  `canonicalPartition_decomp`: residue-class sparsity and explicit/existential forms of the
  canonical decomposition theorem.
- `isCanonical_union_of_isHomogeneous_canonPartition`, `exists_finite_partition_canonical`:
  finite-union canonical decomposition of `Q`-homogeneous sets.
- `canonicalRamseyTheorem`, `isICanonical_empty_of_isCanonical_of_infinite_of_finite`,
  `isHomogeneous_of_isCanonical_of_infinite_of_finite`,
  `ramseyTheorem_of_canonicalRamseyTheorem`: Erdős–Rado Canonical Ramsey Theorem and its
  specialization to Ramsey's Theorem.
- `even_infinite`, `isHomogeneous_consecPart2_even`, `isICanonical_empty_consecPart2_even`,
  `isCanonical_consecPart2_even`, `not_exists_infinite_isHomogeneous_minPart2`: benchmark witnesses
  on `[ℕ]^2`.

## Source correspondence

Corresponds to Section 1 of `main.tex` (`arXiv:2203.10293v1`):
- Lines 167–171 and 509–530: `partEquiv_iff_forall_finsetNth_eq`.
- Lines 130–135, 142–150, and 531–542: `residueBlock`,
  `setSparsity_residueBlock`, `canonicalPartition_decomp_explicit`, `canonicalPartition_decomp`
  (for `n ≥ 2`, indexing `R j.succ = residueBlock X n j` by
  `setNth X (mBound n + j.1 + k * mBound n)` for `j : Fin (mBound n)` and `k : ℕ`).
- Lines 105–106: `isCanonical_union_of_isHomogeneous_canonPartition`,
  `exists_finite_partition_canonical`.
- Lines 96–100 and 107 (`CRT(n)` and deduction of `RT(n)`): `canonicalRamseyTheorem`,
  `isICanonical_empty_of_isCanonical_of_infinite_of_finite`,
  `ramseyTheorem_of_canonicalRamseyTheorem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_10293

private lemma one_le_mBound {n : ℕ} (hn : 1 ≤ n) : 1 ≤ mBound n := by
  rw [mBound_def]
  exact Nat.one_le_pow _ _ hn

private lemma setNth_rankX {X : Set ℕ} (hX : X.Infinite) {u : ℕ} (hu : u ∈ X) :
    setNth X ((X ∩ Set.Iio u).ncard) = u := by
  obtain ⟨k, rfl⟩ := setNth_surj_of_infinite hX hu
  rw [ncard_inter_Iio_setNth hX k]

/-! ### 1. Sparsity Reduction on `IQ` -/

section MainLemma

private noncomputable def idxHat (X : Set ℕ) (n : ℕ) (P : Set (Set (Finset ℕ)))
    (Q : Set (Finset ℕ)) [DecidablePred (· ∈ IQ n P Q)] (x : Finset ℕ) : ℕ → ℕ
  | 0 => if h0 : 0 < n then
      if ⟨0, h0⟩ ∈ IQ n P Q then (X ∩ Set.Iio (finsetNth x 0)).ncard else mBound n
    else 0
  | i + 1 => if hi : i + 1 < n then
      if ⟨i + 1, hi⟩ ∈ IQ n P Q then (X ∩ Set.Iio (finsetNth x (i + 1))).ncard
      else idxHat X n P Q x i + mBound n
    else 0

private lemma mBound_le_rankX_zero {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {x : Finset ℕ} (hx : x ∈ Finset.kSubsets (minusMin X) n)
    (hsp : (mBound n : WithTop ℕ) ≤ sparsity X x) :
    mBound n ≤ (X ∩ Set.Iio (finsetNth x 0)).ncard := by
  rw [Finset.mem_kSubsets] at hx
  have h0 : 0 < x.card := by omega
  have hx0_mem : finsetNth x 0 ∈ x := finsetNth_mem h0
  have hx0_minus : finsetNth x 0 ∈ minusMin X := hx.1 hx0_mem
  have hx0_X : finsetNth x 0 ∈ X := minusMin_subset X hx0_minus
  have hne : minElem X ≠ finsetNth x 0 := (minElem_lt_of_mem_minusMin hX hx0_minus).ne
  have hle := le_setDist_of_le_sparsity hsp (minElem_mem_plusMin X x)
    (subset_plusMin X x hx0_mem) hne
  rw [minElem_def, ← setNth_rankX hX hx0_X, setDist_setNth hX] at hle
  omega

private lemma rankX_add_mBound_le {X : Set ℕ} {n : ℕ} (hX : X.Infinite) {x : Finset ℕ}
    (hx : x ∈ Finset.kSubsets (minusMin X) n) (hsp : (mBound n : WithTop ℕ) ≤ sparsity X x)
    {i : ℕ} (hi : i + 1 < n) :
    (X ∩ Set.Iio (finsetNth x i)).ncard + mBound n ≤
      (X ∩ Set.Iio (finsetNth x (i + 1))).ncard := by
  rw [Finset.mem_kSubsets] at hx
  have hi0 : i < x.card := by omega
  have hi1 : i + 1 < x.card := by omega
  have hmem0 : finsetNth x i ∈ x := finsetNth_mem hi0
  have hmem1 : finsetNth x (i + 1) ∈ x := finsetNth_mem hi1
  have hlt : finsetNth x i < finsetNth x (i + 1) :=
    finsetNth_strictMono x hi0 hi1 (Nat.lt_succ_self i)
  have hle := le_setDist_of_le_sparsity hsp (subset_plusMin X x hmem0)
    (subset_plusMin X x hmem1) hlt.ne
  have hx0 : finsetNth x i ∈ X := minusMin_subset X (hx.1 hmem0)
  have hx1 : finsetNth x (i + 1) ∈ X := minusMin_subset X (hx.1 hmem1)
  have hr0 := setNth_rankX hX hx0
  have hr1 := setNth_rankX hX hx1
  rw [← hr0, ← hr1, setDist_setNth hX] at hle
  have hrlt : (X ∩ Set.Iio (finsetNth x i)).ncard <
      (X ∩ Set.Iio (finsetNth x (i + 1))).ncard := by
    rw [← setNth_lt_iff_lt hX, hr0, hr1]
    exact hlt
  omega

private lemma idxHat_bounds {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} [DecidablePred (· ∈ IQ n P Q)]
    {x : Finset ℕ} (hx : x ∈ Finset.kSubsets (minusMin X) n)
    (hsp : (mBound n : WithTop ℕ) ≤ sparsity X x) :
    ∀ i < n, mBound n ≤ idxHat X n P Q x i ∧
      idxHat X n P Q x i ≤ (X ∩ Set.Iio (finsetNth x i)).ncard := by
  intro i hi
  induction i with
  | zero =>
    have hm0 := mBound_le_rankX_zero hn hX hx hsp
    simp only [idxHat, hi, ↓reduceDIte]
    split_ifs <;> omega
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (Nat.lt_of_succ_lt hi)
    have hstep := rankX_add_mBound_le hX hx hsp hi
    simp only [idxHat, hi, ↓reduceDIte]
    split_ifs <;> omega

private lemma idxHat_add_mBound_le {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} [DecidablePred (· ∈ IQ n P Q)]
    {x : Finset ℕ} (hx : x ∈ Finset.kSubsets (minusMin X) n)
    (hsp : (mBound n : WithTop ℕ) ≤ sparsity X x) {i : ℕ} (hi : i + 1 < n) :
    idxHat X n P Q x i + mBound n ≤ idxHat X n P Q x (i + 1) := by
  have hib := (idxHat_bounds (P := P) (Q := Q) hn hX hx hsp i (Nat.lt_of_succ_lt hi)).2
  have hstep := rankX_add_mBound_le hX hx hsp hi
  simp only [idxHat, hi, ↓reduceDIte]
  split_ifs <;> omega

private lemma idxHat_eq_of_mem_IQ {X : Set ℕ} {n : ℕ} {P : Set (Set (Finset ℕ))}
    {Q : Set (Finset ℕ)} [DecidablePred (· ∈ IQ n P Q)] (x : Finset ℕ) {k : ℕ} (hk : k < n)
    (hIQ : (⟨k, hk⟩ : Fin n) ∈ IQ n P Q) :
    idxHat X n P Q x k = (X ∩ Set.Iio (finsetNth x k)).ncard := by
  cases k with
  | zero =>
    simp only [idxHat, hk, ↓reduceDIte, hIQ, ↓reduceIte]
  | succ m =>
    simp only [idxHat, hk, ↓reduceDIte, hIQ, ↓reduceIte]

private lemma idxHat_congr {X : Set ℕ} {n : ℕ} {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    [DecidablePred (· ∈ IQ n P Q)] {x y : Finset ℕ}
    (hcoord : ∀ i ∈ IQ n P Q, finsetNth x i.1 = finsetNth y i.1) :
    ∀ k < n, idxHat X n P Q x k = idxHat X n P Q y k := by
  intro k hk
  induction k with
  | zero =>
    simp only [idxHat, hk, ↓reduceDIte]
    split_ifs with h0
    · rw [hcoord ⟨0, hk⟩ h0]
    · rfl
  | succ m ih =>
    simp only [idxHat, hk, ↓reduceDIte]
    split_ifs with hm
    · rw [hcoord ⟨m + 1, hk⟩ hm]
    · rw [ih (Nat.lt_of_succ_lt hk)]

private noncomputable def idxAt (X : Set ℕ) (n : ℕ) (P : Set (Set (Finset ℕ)))
    (Q : Set (Finset ℕ)) [DecidablePred (· ∈ IQ n P Q)] (x : Finset ℕ) (k j : ℕ) : ℕ :=
  if j < k then idxHat X n P Q x j else (X ∩ Set.Iio (finsetNth x j)).ncard

private noncomputable def valSeq (X : Set ℕ) (n : ℕ) (P : Set (Set (Finset ℕ)))
    (Q : Set (Finset ℕ)) [DecidablePred (· ∈ IQ n P Q)] (x : Finset ℕ) (k j : ℕ) : ℕ :=
  if j < k then setNth X (idxHat X n P Q x j) else finsetNth x j

private noncomputable def xSeq (X : Set ℕ) (n : ℕ) (P : Set (Set (Finset ℕ)))
    (Q : Set (Finset ℕ)) [DecidablePred (· ∈ IQ n P Q)] (x : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.range n).image (valSeq X n P Q x k)

private lemma valSeq_eq_setNth_idxAt {X : Set ℕ} {n : ℕ} (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} [DecidablePred (· ∈ IQ n P Q)]
    {x : Finset ℕ} (hx : x ∈ Finset.kSubsets (minusMin X) n) (k : ℕ) {j : ℕ} (hj : j < n) :
    valSeq X n P Q x k j = setNth X (idxAt X n P Q x k j) := by
  rw [Finset.mem_kSubsets] at hx
  simp only [valSeq, idxAt]
  split_ifs with hjk
  · rfl
  · have hxj : finsetNth x j ∈ X := minusMin_subset X (hx.1 (finsetNth_mem (hx.2 ▸ hj)))
    exact (setNth_rankX hX hxj).symm

private lemma mBound_le_idxAt_zero {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} [DecidablePred (· ∈ IQ n P Q)]
    {x : Finset ℕ} (hx : x ∈ Finset.kSubsets (minusMin X) n)
    (hsp : (mBound n : WithTop ℕ) ≤ sparsity X x) (k : ℕ) :
    mBound n ≤ idxAt X n P Q x k 0 := by
  simp only [idxAt]
  split_ifs
  · exact (idxHat_bounds hn hX hx hsp 0 (by omega)).1
  · exact mBound_le_rankX_zero hn hX hx hsp

private lemma idxAt_step_le {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} [DecidablePred (· ∈ IQ n P Q)]
    {x : Finset ℕ} (hx : x ∈ Finset.kSubsets (minusMin X) n)
    (hsp : (mBound n : WithTop ℕ) ≤ sparsity X x) (k : ℕ) {j : ℕ} (hj : j + 1 < n) :
    idxAt X n P Q x k j + mBound n ≤ idxAt X n P Q x k (j + 1) := by
  simp only [idxAt]
  have hib := (idxHat_bounds (P := P) (Q := Q) hn hX hx hsp j (Nat.lt_of_succ_lt hj)).2
  have hstep := rankX_add_mBound_le hX hx hsp hj
  have hhat := idxHat_add_mBound_le (P := P) (Q := Q) hn hX hx hsp hj
  split_ifs with h1 h2 h3
  · exact hhat
  · exact (Nat.add_le_add_right hib _).trans hstep
  · omega
  · exact hstep

private lemma idxAt_add_mBound_le_of_lt {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} [DecidablePred (· ∈ IQ n P Q)]
    {x : Finset ℕ} (hx : x ∈ Finset.kSubsets (minusMin X) n)
    (hsp : (mBound n : WithTop ℕ) ≤ sparsity X x) (k : ℕ) {j₁ j₂ : ℕ} (h12 : j₁ < j₂)
    (hj₂ : j₂ < n) :
    idxAt X n P Q x k j₁ + mBound n ≤ idxAt X n P Q x k j₂ := by
  induction j₂, h12 using Nat.le_induction with
  | base => exact idxAt_step_le hn hX hx hsp k hj₂
  | succ m _ ih =>
    have := ih (Nat.lt_of_succ_lt hj₂)
    have := idxAt_step_le (P := P) (Q := Q) hn hX hx hsp k hj₂
    omega

private lemma idxAt_strictMonoOn {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} [DecidablePred (· ∈ IQ n P Q)]
    {x : Finset ℕ} (hx : x ∈ Finset.kSubsets (minusMin X) n)
    (hsp : (mBound n : WithTop ℕ) ≤ sparsity X x) (k : ℕ) :
    StrictMonoOn (idxAt X n P Q x k) (Set.Iio n) := by
  intro j₁ _ j₂ hj₂ h12
  have hm := one_le_mBound (by omega : 1 ≤ n)
  have h := idxAt_add_mBound_le_of_lt (P := P) (Q := Q) hn hX hx hsp k h12 hj₂
  omega

private lemma valSeq_strictMonoOn {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} [DecidablePred (· ∈ IQ n P Q)]
    {x : Finset ℕ} (hx : x ∈ Finset.kSubsets (minusMin X) n)
    (hsp : (mBound n : WithTop ℕ) ≤ sparsity X x) (k : ℕ) :
    StrictMonoOn (valSeq X n P Q x k) (Set.Iio n) := by
  intro j₁ hj₁ j₂ hj₂ h12
  rw [valSeq_eq_setNth_idxAt hX hx k hj₁, valSeq_eq_setNth_idxAt hX hx k hj₂, setNth_lt_iff_lt hX]
  exact idxAt_strictMonoOn hn hX hx hsp k hj₁ hj₂ h12

private lemma xSeq_card_and_finsetNth {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} [DecidablePred (· ∈ IQ n P Q)]
    {x : Finset ℕ} (hx : x ∈ Finset.kSubsets (minusMin X) n)
    (hsp : (mBound n : WithTop ℕ) ≤ sparsity X x) (k : ℕ) :
    (xSeq X n P Q x k).card = n ∧
      ∀ j < n, finsetNth (xSeq X n P Q x k) j = valSeq X n P Q x k j :=
  finsetNth_unique (valSeq_strictMonoOn hn hX hx hsp k) rfl

private lemma xSeq_mem_kSubsets {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} [DecidablePred (· ∈ IQ n P Q)]
    {x : Finset ℕ} (hx : x ∈ Finset.kSubsets (minusMin X) n)
    (hsp : (mBound n : WithTop ℕ) ≤ sparsity X x) (k : ℕ) :
    xSeq X n P Q x k ∈ Finset.kSubsets (minusMin X) n := by
  rw [Finset.mem_kSubsets]
  refine ⟨fun u hu ↦ ?_, (xSeq_card_and_finsetNth hn hX hx hsp k).1⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨j, hj, rfl⟩
  rw [Finset.mem_range] at hj
  rw [valSeq_eq_setNth_idxAt hX hx k hj, minusMin_eq_setOf_setNth hX]
  have hm := one_le_mBound (by omega : 1 ≤ n)
  have h0 := mBound_le_idxAt_zero (P := P) (Q := Q) hn hX hx hsp k
  have hge : mBound n ≤ idxAt X n P Q x k j := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact h0
    · exact h0.trans ((idxAt_strictMonoOn (P := P) (Q := Q) hn hX hx hsp k
        (Set.mem_Iio.mpr (Nat.zero_lt_of_lt hj)) hj hjpos).le)
  exact ⟨idxAt X n P Q x k j, hm.trans hge, rfl⟩

private lemma mBound_le_sparsity_xSeq {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} [DecidablePred (· ∈ IQ n P Q)]
    {x : Finset ℕ} (hx : x ∈ Finset.kSubsets (minusMin X) n)
    (hsp : (mBound n : WithTop ℕ) ≤ sparsity X x) (k : ℕ) :
    (mBound n : WithTop ℕ) ≤ sparsity X (xSeq X n P Q x k) := by
  rw [sparsity_ge_coe_iff_of_lt]
  intro u hu v hv huv
  have hmem := (Finset.mem_kSubsets.mp (xSeq_mem_kSubsets (P := P) (Q := Q) hn hX hx hsp k)).1
  have hv_xseq : v ∈ xSeq X n P Q x k := by
    refine (mem_plusMin.mp hv).elim (fun h ↦ ?_) id
    have hmin_le : minElem X ≤ u := (mem_plusMin.mp hu).elim (fun hu0 ↦ hu0 ▸ le_rfl)
      (fun hux ↦ (minElem_lt_of_mem_minusMin hX (hmem hux)).le)
    rw [h] at huv
    omega
  rcases Finset.mem_image.mp hv_xseq with ⟨j₂, hj₂, rfl⟩
  rw [Finset.mem_range] at hj₂
  rw [valSeq_eq_setNth_idxAt hX hx k hj₂] at huv ⊢
  rcases mem_plusMin.mp hu with rfl | hu_xseq
  · rw [minElem_def, setDist_setNth hX]
    have h0 := mBound_le_idxAt_zero (P := P) (Q := Q) hn hX hx hsp k
    have hge : mBound n ≤ idxAt X n P Q x k j₂ := by
      rcases Nat.eq_zero_or_pos j₂ with rfl | hj₂pos
      · exact h0
      · exact h0.trans ((idxAt_strictMonoOn (P := P) (Q := Q) hn hX hx hsp k
          (Set.mem_Iio.mpr (Nat.zero_lt_of_lt hj₂)) hj₂ hj₂pos).le)
    change mBound n ≤ Int.natAbs ((0 : ℤ) - idxAt X n P Q x k j₂)
    omega
  · rcases Finset.mem_image.mp hu_xseq with ⟨j₁, hj₁, rfl⟩
    rw [Finset.mem_range] at hj₁
    rw [valSeq_eq_setNth_idxAt hX hx k hj₁] at huv ⊢
    rw [setDist_setNth hX]
    have hidx_lt : idxAt X n P Q x k j₁ < idxAt X n P Q x k j₂ := by
      simpa only [setNth_lt_iff_lt hX] using huv
    have hj_lt : j₁ < j₂ :=
      (idxAt_strictMonoOn (P := P) (Q := Q) hn hX hx hsp k).lt_iff_lt hj₁ hj₂ |>.mp hidx_lt
    have hdist := idxAt_add_mBound_le_of_lt (P := P) (Q := Q) hn hX hx hsp k hj_lt hj₂
    change mBound n ≤ Int.natAbs ((idxAt X n P Q x k j₁ : ℤ) - idxAt X n P Q x k j₂)
    omega

private lemma xSeq_zero {X : Set ℕ} {n : ℕ} {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    [DecidablePred (· ∈ IQ n P Q)] {x : Finset ℕ} (hx : x.card = n) :
    xSeq X n P Q x 0 = x := by
  have h : xSeq X n P Q x 0 = (Finset.range x.card).image (finsetNth x) := by
    rw [xSeq, hx]
    refine Finset.image_congr fun j _ ↦ ?_
    simp [valSeq]
  rw [h, image_finsetNth_range]

private lemma xSeq_n_eq_of_coord {X : Set ℕ} {n : ℕ} {P : Set (Set (Finset ℕ))}
    {Q : Set (Finset ℕ)} [DecidablePred (· ∈ IQ n P Q)] {x y : Finset ℕ}
    (hcoord : ∀ i ∈ IQ n P Q, finsetNth x i.1 = finsetNth y i.1) :
    xSeq X n P Q x n = xSeq X n P Q y n := by
  refine Finset.image_congr fun j hj ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range] at hj
  simp only [valSeq, hj, ↓reduceIte]
  rw [idxHat_congr hcoord j hj]

private lemma xSeq_succ_eq_insert_erase {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} [DecidablePred (· ∈ IQ n P Q)]
    {x : Finset ℕ} (hx : x ∈ Finset.kSubsets (minusMin X) n)
    (hsp : (mBound n : WithTop ℕ) ≤ sparsity X x) {k : ℕ} (hk : k < n) :
    xSeq X n P Q x (k + 1) =
      insert (setNth X (idxHat X n P Q x k))
        ((xSeq X n P Q x k).erase (finsetNth (xSeq X n P Q x k) k)) := by
  have hnth := (xSeq_card_and_finsetNth (P := P) (Q := Q) hn hX hx hsp k).2 k hk
  have hvalk : valSeq X n P Q x k k = finsetNth x k := by simp [valSeq]
  have hinj := (valSeq_strictMonoOn (P := P) (Q := Q) hn hX hx hsp k).injOn
  have hnth_img : finsetNth ((Finset.range n).image (valSeq X n P Q x k)) k = finsetNth x k := by
    change finsetNth (xSeq X n P Q x k) k = finsetNth x k
    rw [hnth, hvalk]
  ext z
  simp only [xSeq, Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_erase]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, rfl⟩
    by_cases hjk : j = k
    · subst hjk
      exact Or.inl (by simp [valSeq])
    · refine Or.inr ⟨?_, j, hj, ?_⟩
      · rw [hnth_img]
        have hval_ne : valSeq X n P Q x k j ≠ valSeq X n P Q x k k :=
          fun heq ↦ hjk (hinj hj hk heq)
        have heq_val : valSeq X n P Q x (k + 1) j = valSeq X n P Q x k j := by
          simp only [valSeq]
          split_ifs with h1 h2 <;> first | rfl | omega
        rw [heq_val, ← hvalk]
        exact hval_ne
      · simp only [valSeq]
        split_ifs with h1 h2 <;> first | rfl | omega
  · rintro (rfl | ⟨hne, j, hj, rfl⟩)
    · exact ⟨k, hk, by simp [valSeq]⟩
    · have hjk : j ≠ k := by
        rintro rfl
        exact hne (hvalk.trans hnth_img.symm)
      refine ⟨j, hj, ?_⟩
      simp only [valSeq]
      split_ifs with h1 h2 <;> first | rfl | omega

private lemma relEquivQ_xSeq_step {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} [DecidablePred (· ∈ IQ n P Q)]
    (hP : IsPartition P (Finset.kSubsets Set.univ n)) (hQ : Q ∈ canonPartition n P)
    (hXQ : Finset.kSubsets X (2 * n) ⊆ Q) {x : Finset ℕ}
    (hx : x ∈ Finset.kSubsets (minusMin X) n) (hsp : (mBound n : WithTop ℕ) ≤ sparsity X x)
    {k : ℕ} (hk : k < n) :
    RelEquivQ X n P Q (xSeq X n P Q x k) (xSeq X n P Q x (k + 1)) := by
  have hx_k := xSeq_mem_kSubsets (P := P) (Q := Q) hn hX hx hsp k
  have hsp_k := mBound_le_sparsity_xSeq (P := P) (Q := Q) hn hX hx hsp k
  by_cases hIQ : (⟨k, hk⟩ : Fin n) ∈ IQ n P Q
  · have hsame : xSeq X n P Q x (k + 1) = xSeq X n P Q x k := by
      refine Finset.image_congr fun j hj ↦ ?_
      rw [Finset.mem_coe, Finset.mem_range] at hj
      by_cases hjk : j = k
      · subst hjk
        simp only [valSeq, lt_add_one, ↓reduceIte, lt_self_iff_false]
        rw [idxHat_eq_of_mem_IQ x hk hIQ]
        have hmemX : finsetNth x j ∈ X := minusMin_subset X
          ((Finset.mem_kSubsets.mp hx).1 (finsetNth_mem ((Finset.mem_kSubsets.mp hx).2 ▸ hk)))
        exact setNth_rankX hX hmemX
      · simp only [valSeq]
        split_ifs with h1 h2 <;> first | rfl | omega
    rw [hsame]
    exact relEquivQ_refl hP hX hQ hXQ (Finset.kSubsets_mono (minusMin_subset X) hx_k)
  · have hx_k1 := xSeq_mem_kSubsets (P := P) (Q := Q) hn hX hx hsp (k + 1)
    have hsp_k1 := mBound_le_sparsity_xSeq (P := P) (Q := Q) hn hX hx hsp (k + 1)
    have hy_eq := xSeq_succ_eq_insert_erase (P := P) (Q := Q) hn hX hx hsp hk
    have ha_X : setNth X (idxHat X n P Q x k) ∈ X := setNth_mem hX _
    have hbetw : (if k = 0 then minElem X < setNth X (idxHat X n P Q x k)
        else finsetNth (xSeq X n P Q x k) (k - 1) < setNth X (idxHat X n P Q x k)) ∧
        setNth X (idxHat X n P Q x k) ≤ finsetNth (xSeq X n P Q x k) k := by
      have hnth_k := (xSeq_card_and_finsetNth (P := P) (Q := Q) hn hX hx hsp k).2 k hk
      have hval_k : valSeq X n P Q x k k = finsetNth x k := by simp [valSeq]
      have hx_mem : finsetNth x k ∈ X := minusMin_subset X
        ((Finset.mem_kSubsets.mp hx).1 (finsetNth_mem ((Finset.mem_kSubsets.mp hx).2 ▸ hk)))
      have hle_k : setNth X (idxHat X n P Q x k) ≤ finsetNth (xSeq X n P Q x k) k := by
        rw [hnth_k, hval_k, ← setNth_rankX hX hx_mem, setNth_le_iff_le hX]
        exact (idxHat_bounds hn hX hx hsp k hk).2
      refine ⟨?_, hle_k⟩
      cases k with
      | zero =>
        simp only [↓reduceIte, minElem_def, setNth_lt_iff_lt hX]
        have hm := one_le_mBound (by omega : 1 ≤ n)
        have h0 := (idxHat_bounds (P := P) (Q := Q) hn hX hx hsp 0 hk).1
        omega
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hnth_m := (xSeq_card_and_finsetNth (P := P) (Q := Q) hn hX hx hsp (m + 1)).2
          m (Nat.lt_of_succ_lt hk)
        have hval_m : valSeq X n P Q x (m + 1) m = setNth X (idxHat X n P Q x m) := by
          simp [valSeq]
        rw [hnth_m, hval_m, setNth_lt_iff_lt hX]
        have hm := one_le_mBound (by omega : 1 ≤ n)
        have hstep := idxHat_add_mBound_le (P := P) (Q := Q) hn hX hx hsp hk
        omega
    exact relEquivQ_shift hn hX hP hQ hXQ hx_k ⟨k, hk⟩ hIQ ha_X hy_eq hsp_k hsp_k1 hbetw

private lemma relEquivQ_xSeq_n {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)} [DecidablePred (· ∈ IQ n P Q)]
    (hP : IsPartition P (Finset.kSubsets Set.univ n)) (hQ : Q ∈ canonPartition n P)
    (hXQ : Finset.kSubsets X (2 * n) ⊆ Q) {x : Finset ℕ}
    (hx : x ∈ Finset.kSubsets (minusMin X) n) (hsp : (mBound n : WithTop ℕ) ≤ sparsity X x) :
    RelEquivQ X n P Q x (xSeq X n P Q x n) := by
  have hchain : ∀ k ≤ n, RelEquivQ X n P Q x (xSeq X n P Q x k) := by
    intro k hk
    induction k with
    | zero =>
      rw [xSeq_zero (Finset.mem_kSubsets.mp hx).2]
      exact relEquivQ_refl hP hX hQ hXQ (Finset.kSubsets_mono (minusMin_subset X) hx)
    | succ m ih =>
      exact relEquivQ_trans hP hX hQ hXQ (ih (Nat.le_of_succ_le hk))
        (relEquivQ_xSeq_step hn hX hP hQ hXQ hx hsp hk)
  exact hchain n le_rfl

/-- For `2 ≤ n`, an infinite set `X` with `[X]^{2n} ⊆ Q ∈ canonPartition n P`, and
`x, y ∈ Finset.kSubsets (minusMin X) n` of sparsity at least `mBound n`, `x` and `y` lie in the
same block of `P` iff `finsetNth x i.1 = finsetNth y i.1` for all `i ∈ IQ n P Q`. -/
theorem partEquiv_iff_forall_finsetNth_eq {X : Set ℕ} {n : ℕ} (hn : 2 ≤ n) (hX : X.Infinite)
    {P : Set (Set (Finset ℕ))} {Q : Set (Finset ℕ)}
    (hP : IsPartition P (Finset.kSubsets Set.univ n)) (hQ : Q ∈ canonPartition n P)
    (hXQ : Finset.kSubsets X (2 * n) ⊆ Q) {x y : Finset ℕ}
    (hx : x ∈ Finset.kSubsets (minusMin X) n) (hy : y ∈ Finset.kSubsets (minusMin X) n)
    (hsp : (mBound n : WithTop ℕ) ≤ min (sparsity X x) (sparsity X y)) :
    partEquiv P x y ↔ ∀ i ∈ IQ n P Q, finsetNth x i.1 = finsetNth y i.1 := by
  classical
  refine ⟨fun heq i hi ↦ finsetNth_eq_of_partEquiv hX hQ hXQ
    (Finset.kSubsets_mono (minusMin_subset X) hx)
    (Finset.kSubsets_mono (minusMin_subset X) hy) heq hi, fun hcoord ↦ ?_⟩
  obtain ⟨hspx, hspy⟩ := le_min_iff.mp hsp
  have hrx := relEquivQ_xSeq_n hn hX hP hQ hXQ hx hspx
  have hry := relEquivQ_xSeq_n hn hX hP hQ hXQ hy hspy
  rw [← xSeq_n_eq_of_coord (X := X) (P := P) (Q := Q) hcoord] at hry
  exact (relEquivQ_iff_partEquiv hX hQ hXQ
    (Finset.kSubsets_mono (minusMin_subset X) hx)
    (Finset.kSubsets_mono (minusMin_subset X) hy)).mp
    (relEquivQ_trans hP hX hQ hXQ hrx (relEquivQ_symm hry))

end MainLemma

/-! ### 2. Canonical Decomposition of Homogeneous Blocks of `canonPartition` -/

section CanonicalDecomposition

private lemma mem_kSubsets_Iio_two_one {p : Finset ℕ} :
    p ∈ Finset.kSubsets (Set.Iio 2) 1 ↔ p = {0} ∨ p = {1} := by
  rw [Finset.mem_kSubsets]
  refine ⟨fun ⟨hpsub, hpcard⟩ ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hpcard
    have ha : a < 2 := hpsub (Finset.mem_coe.mpr (Finset.mem_singleton_self a))
    have ha' : a = 0 ∨ a = 1 := by omega
    rcases ha' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨fun a ha ↦ by simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha; simp [ha],
        Finset.card_singleton 0⟩
    · exact ⟨fun a ha ↦ by simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha; simp [ha],
        Finset.card_singleton 1⟩

private lemma pair_image_finsetNth_of_lt {a b : ℕ} (hab : a < b) :
    ({0} : Finset ℕ).image (finsetNth ({a, b} : Finset ℕ)) = {a} ∧
      ({1} : Finset ℕ).image (finsetNth ({a, b} : Finset ℕ)) = {b} := by
  simp [finsetNth_pair_zero hab, finsetNth_pair_one hab]

private lemma QSet_one_pair_mem_iff {P : Set (Set (Finset ℕ))} {a b : ℕ} (hab : a ≠ b) :
    ({a, b} : Finset ℕ) ∈ QSet 1 P {0} {1} ↔ partEquiv P {a} {b} := by
  rw [mem_QSet]
  have hmem : ({a, b} : Finset ℕ) ∈ Finset.kSubsets Set.univ (2 * 1) :=
    Finset.mem_kSubsets.mpr ⟨Set.subset_univ _, Finset.card_pair hab⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · obtain ⟨h0, h1⟩ := pair_image_finsetNth_of_lt hlt
    simp only [hmem, true_and, h0, h1]
  · obtain ⟨h0, h1⟩ := pair_image_finsetNth_of_lt hgt
    rw [Finset.pair_comm b a] at h0 h1
    simp only [hmem, true_and, h0, h1, partEquiv_comm]

private lemma isICanonical_one_of_canonPartition {P : Set (Set (Finset ℕ))}
    (hP : IsPartition P (Finset.kSubsets Set.univ 1)) {Q : Set (Finset ℕ)}
    (hQ : Q ∈ canonPartition 1 P) {X : Set ℕ} (hXQ : Finset.kSubsets X 2 ⊆ Q) :
    IsICanonical 1 P (IQ 1 P Q) X := by
  by_cases hsub : Q ⊆ QSet 1 P {0} {1}
  · have hIQ_empty : IQ 1 P Q = ∅ := by
      ext i
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hi
      have h0 : ({0} : Finset ℕ) ∈ Finset.kSubsets (Set.Iio (2 * 1)) 1 :=
        mem_kSubsets_Iio_two_one.mpr (Or.inl rfl)
      have h1 : ({1} : Finset ℕ) ∈ Finset.kSubsets (Set.Iio (2 * 1)) 1 :=
        mem_kSubsets_Iio_two_one.mpr (Or.inr rfl)
      have hi_pq := IQ_subset_I_pq h0 h1 hsub hi
      rw [mem_I_pq] at hi_pq
      have hi0 : i.1 = 0 := by omega
      rw [hi0, finsetNth_singleton, finsetNth_singleton] at hi_pq
      omega
    rw [hIQ_empty]
    intro p hp q hq
    rw [Finset.kSubsets_one, Set.mem_image] at hp hq
    obtain ⟨a, haX, rfl⟩ := hp
    obtain ⟨b, hbX, rfl⟩ := hq
    refine iff_of_true ?_ (fun _ hi ↦ False.elim hi)
    by_cases hab : a = b
    · subst hab
      exact hP.partEquiv_refl (by simp [Finset.mem_kSubsets])
    · have hzX : ({a, b} : Finset ℕ) ∈ Finset.kSubsets X 2 := by
        rw [Finset.mem_kSubsets]
        refine ⟨fun u hu ↦ ?_, Finset.card_pair hab⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu
        exact hu.elim (· ▸ haX) (· ▸ hbX)
      exact (QSet_one_pair_mem_iff hab).mp (hsub (hXQ hzX))
  · have hIQ_univ : IQ 1 P Q = Set.univ := by
      ext i
      simp only [Set.mem_univ, iff_true, mem_IQ, mem_I_pq]
      intro p hp q hq hQpq
      rw [mul_one, mem_kSubsets_Iio_two_one] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · rfl
      · exact absurd hQpq hsub
      · exact absurd (QSet_comm 1 P {1} {0} ▸ hQpq) hsub
      · rfl
    obtain ⟨_, S, rfl⟩ := mem_canonPartition_iff.mp hQ
    have hp0 : ({0} : Finset ℕ) ∈ Finset.kSubsets (Set.Iio (2 * 1)) 1 :=
      mem_kSubsets_Iio_two_one.mpr (Or.inl rfl)
    have hp1 : ({1} : Finset ℕ) ∈ Finset.kSubsets (Set.Iio (2 * 1)) 1 :=
      mem_kSubsets_Iio_two_one.mpr (Or.inr rfl)
    have hSfalse : S ({0}, {1}) = false := by
      by_contra hnot
      have htrue : S ({0}, {1}) = true := Bool.eq_true_of_not_eq_false hnot
      exact hsub fun z hz ↦ ((mem_atomPiece_iff.mp hz).2 {0} hp0 {1} hp1).mp htrue
    rw [hIQ_univ]
    intro p hp q hq
    rw [Finset.kSubsets_one, Set.mem_image] at hp hq
    obtain ⟨a, haX, rfl⟩ := hp
    obtain ⟨b, hbX, rfl⟩ := hq
    refine ⟨fun heq ↦ ?_, fun hcoord ↦ ?_⟩
    · by_contra hnot
      have hab : a ≠ b := fun hab ↦ hnot fun i _ ↦ by rw [hab]
      have hzX : ({a, b} : Finset ℕ) ∈ Finset.kSubsets X 2 := by
        rw [Finset.mem_kSubsets]
        refine ⟨fun u hu ↦ ?_, Finset.card_pair hab⟩
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu
        exact hu.elim (· ▸ haX) (· ▸ hbX)
      have hz_mem : ({a, b} : Finset ℕ) ∈ QSet 1 P {0} {1} := (QSet_one_pair_mem_iff hab).mpr heq
      have hz_not : ({a, b} : Finset ℕ) ∉ QSet 1 P {0} {1} := by
        intro hmem
        have hfalse := ((mem_atomPiece_iff.mp (hXQ hzX)).2 {0} hp0 {1} hp1).mpr hmem
        rw [hSfalse] at hfalse
        exact Bool.false_ne_true hfalse
      exact hz_not hz_mem
    · have h0 := hcoord 0 (Set.mem_univ _)
      rw [Fin.val_zero, finsetNth_singleton, finsetNth_singleton] at h0
      rw [h0]
      exact hP.partEquiv_refl (by simp [Finset.mem_kSubsets])

private theorem canonicalPartition_decomp_one
    {P : Set (Set (Finset ℕ))} (hP : IsPartition P (Finset.kSubsets Set.univ 1))
    {Q : Set (Finset ℕ)} (hQ : Q ∈ canonPartition 1 P)
    {X : Set ℕ} (hX : X.Infinite) (hXQ : Finset.kSubsets X 2 ⊆ Q) :
    ∃ R : Fin (mBound 1 + 1) → Set ℕ, IsPartition (Set.range R) X ∧
      Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧
      (R 0).Finite ∧ (R 0).ncard ≤ mBound 1 ∧
      ∀ j : Fin (mBound 1), (R j.succ).Infinite ∧ IsICanonical 1 P (IQ 1 P Q) (R j.succ) := by
  have hm1 : mBound 1 = 1 := by simp [mBound_def]
  let R : Fin (mBound 1 + 1) → Set ℕ := fun i ↦ if i = 0 then ∅ else X
  have hR0 : R 0 = ∅ := by simp [R]
  have hRsucc : ∀ j : Fin (mBound 1), R j.succ = X := fun j ↦ by
    simp [R, Fin.succ_ne_zero j]
  have hdisj : Pairwise (fun i j ↦ Disjoint (R i) (R j)) := by
    intro i j hij
    rcases eq_or_ne i 0 with rfl | hi0 <;> rcases eq_or_ne j 0 with rfl | hj0
    · exact (hij rfl).elim
    · simp [R]
    · simp [R]
    · have hi' : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have hj' : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have : i.1 = j.1 := by omega
      exact (hij (Fin.ext this)).elim
  have hpart : IsPartition (Set.range R) X := by
    rw [isPartition_iff]
    refine ⟨?_, ?_⟩
    · rw [Set.sUnion_range]
      ext a
      simp only [Set.mem_iUnion]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ha ↦ ⟨(⟨0, by omega⟩ : Fin (mBound 1)).succ, ?_⟩⟩
      · dsimp only [R] at hi
        split_ifs at hi
        · exact hi.elim
        · exact hi
      · rwa [hRsucc ⟨0, by omega⟩]
    · rintro A ⟨i, rfl⟩ B ⟨j, rfl⟩ hne
      exact hdisj fun heq ↦ hne (congrArg R heq)
  refine ⟨R, hpart, hdisj, by simp [hR0], by simp [hR0], fun j ↦ ?_⟩
  rw [hRsucc j]
  exact ⟨hX, isICanonical_one_of_canonPartition hP hQ hXQ⟩

/-- The `j`-th infinite residue-class block of `X \ {setNth X i | i < mBound n}`, consisting of
`setNth X (mBound n + j.1 + k * mBound n)` for `k : ℕ`. -/
noncomputable def residueBlock (X : Set ℕ) (n : ℕ) (j : Fin (mBound n)) : Set ℕ :=
  Set.range (fun k : ℕ ↦ setNth X (mBound n + j.1 + k * mBound n))

/-- Definitional equality for `residueBlock`. -/
lemma residueBlock_def (X : Set ℕ) (n : ℕ) (j : Fin (mBound n)) :
    residueBlock X n j = Set.range (fun k : ℕ ↦ setNth X (mBound n + j.1 + k * mBound n)) := by
  rfl

/-- Every infinite residue-class block `residueBlock X n j` has exact set sparsity `mBound n` when
`X` is infinite and `1 ≤ n`. -/
theorem setSparsity_residueBlock {X : Set ℕ} (hX : X.Infinite) {n : ℕ} (hn : 1 ≤ n)
    (j : Fin (mBound n)) :
    setSparsity X (residueBlock X n j) = (mBound n : WithTop ℕ) := by
  have hm_pos : 0 < mBound n := one_le_mBound hn
  have hsub : residueBlock X n j ⊆ minusMin X := by
    rintro _ ⟨k, rfl⟩
    rw [minusMin_eq_setOf_setNth hX]
    exact ⟨mBound n + j.1 + k * mBound n, by omega, rfl⟩
  refine le_antisymm ?_ ?_
  · have hu : setNth X (mBound n + j.1 + 0 * mBound n) ∈ setPlusMin X (residueBlock X n j) :=
      subset_setPlusMin X _ ⟨0, rfl⟩
    have hv : setNth X (mBound n + j.1 + 1 * mBound n) ∈ setPlusMin X (residueBlock X n j) :=
      subset_setPlusMin X _ ⟨1, rfl⟩
    have hne : setNth X (mBound n + j.1 + 0 * mBound n) ≠
        setNth X (mBound n + j.1 + 1 * mBound n) :=
      fun heq ↦ by have := setNth_inj hX heq; omega
    have hle := (le_setSparsity_iff.mp le_rfl) _ hu _ hv hne
    have hdist : setDist X (setNth X (mBound n + j.1 + 0 * mBound n))
        (setNth X (mBound n + j.1 + 1 * mBound n)) = mBound n := by
      rw [setDist_setNth hX]
      change Int.natAbs
        (((mBound n + j.1 + 0 * mBound n : ℕ) : ℤ) - (mBound n + j.1 + 1 * mBound n)) = mBound n
      omega
    rwa [hdist] at hle
  · rw [setSparsity_ge_coe_iff_of_lt]
    intro u hu v hv huv
    have hv_R : v ∈ residueBlock X n j := by
      refine (mem_setPlusMin.mp hv).elim (fun h ↦ ?_) id
      have hmin_le : minElem X ≤ u := (mem_setPlusMin.mp hu).elim (fun hu0 ↦ hu0 ▸ le_rfl)
        (fun huR ↦ (minElem_lt_of_mem_minusMin hX (hsub huR)).le)
      rw [h] at huv
      omega
    obtain ⟨k₂, rfl⟩ := hv_R
    rcases mem_setPlusMin.mp hu with rfl | hu_R
    · rw [minElem_def, setDist_setNth hX, Nat.cast_zero, zero_sub,
        Int.natAbs_neg, Int.natAbs_natCast]
      change mBound n ≤ mBound n + j.1 + k₂ * mBound n
      omega
    · obtain ⟨k₁, rfl⟩ := hu_R
      rw [setNth_lt_iff_lt hX] at huv
      have hk12 : k₁ < k₂ := by
        by_contra hnot
        have := Nat.mul_le_mul_right (mBound n) (not_lt.mp hnot)
        omega
      have hk_mul : mBound n ≤ (k₂ - k₁) * mBound n := by
        have h1 : 1 ≤ k₂ - k₁ := by omega
        simpa only [one_mul] using Nat.mul_le_mul_right (mBound n) h1
      rw [setDist_setNth hX]
      change mBound n ≤
        Int.natAbs (((mBound n + j.1 + k₁ * mBound n : ℕ) : ℤ) - (mBound n + j.1 + k₂ * mBound n))
      have hsub_eq :
          (mBound n + j.1 + k₂ * mBound n) - (mBound n + j.1 + k₁ * mBound n) =
            (k₂ - k₁) * mBound n := by
        rw [Nat.sub_mul]
        omega
      omega

private theorem canonicalPartition_decomp_ge_two {n : ℕ} (hn : 2 ≤ n)
    {P : Set (Set (Finset ℕ))} (hP : IsPartition P (Finset.kSubsets Set.univ n))
    {Q : Set (Finset ℕ)} (hQ : Q ∈ canonPartition n P)
    {X : Set ℕ} (hX : X.Infinite) (hXQ : Finset.kSubsets X (2 * n) ⊆ Q) :
    ∃ R : Fin (mBound n + 1) → Set ℕ, IsPartition (Set.range R) X ∧
      Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧
      (R 0).Finite ∧ (R 0).ncard ≤ mBound n ∧
      ∀ j : Fin (mBound n), (R j.succ).Infinite ∧ IsICanonical n P (IQ n P Q) (R j.succ) := by
  have hm_pos : 0 < mBound n := one_le_mBound (by omega : 1 ≤ n)
  let R0 : Set ℕ := ((Finset.range (mBound n)).image (setNth X) : Finset ℕ)
  let Rs : Fin (mBound n) → Set ℕ := residueBlock X n
  let R : Fin (mBound n + 1) → Set ℕ := Fin.cases R0 Rs
  have hR0_eq : R 0 = R0 := by simp [R]
  have hRs_eq : ∀ j : Fin (mBound n), R j.succ = residueBlock X n j := fun j ↦ by simp [R, Rs]
  have hdisj : Pairwise (fun i j ↦ Disjoint (R i) (R j)) := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j' =>
        rw [hR0_eq, hRs_eq, residueBlock_def, Set.disjoint_left]
        rintro _ hu ⟨k, rfl⟩
        rw [Finset.mem_coe, Finset.mem_image] at hu
        obtain ⟨a, ha, haeq⟩ := hu
        rw [Finset.mem_range] at ha
        have heq := setNth_inj hX haeq
        omega
    | succ i' =>
      induction j using Fin.cases with
      | zero =>
        rw [hRs_eq, residueBlock_def, hR0_eq, Set.disjoint_left]
        rintro _ ⟨k, rfl⟩ hu
        rw [Finset.mem_coe, Finset.mem_image] at hu
        obtain ⟨a, ha, haeq⟩ := hu
        rw [Finset.mem_range] at ha
        have heq := setNth_inj hX haeq
        omega
      | succ j' =>
        rw [hRs_eq, hRs_eq, residueBlock_def, residueBlock_def, Set.disjoint_left]
        rintro _ ⟨k₁, rfl⟩ ⟨k₂, heq⟩
        have hinj := setNth_inj hX heq.symm
        have hmod : (mBound n + i'.1 + k₁ * mBound n) % mBound n =
            (mBound n + j'.1 + k₂ * mBound n) % mBound n :=
          congrArg (· % mBound n) hinj
        have hl : (mBound n + i'.1 + k₁ * mBound n) % mBound n = i'.1 := by
          rw [show mBound n + i'.1 + k₁ * mBound n = i'.1 + (1 + k₁) * mBound n by ring,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i'.2]
        have hr : (mBound n + j'.1 + k₂ * mBound n) % mBound n = j'.1 := by
          rw [show mBound n + j'.1 + k₂ * mBound n = j'.1 + (1 + k₂) * mBound n by ring,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j'.2]
        rw [hl, hr] at hmod
        exact hij (congrArg Fin.succ (Fin.ext hmod))
  have hpart : IsPartition (Set.range R) X := by
    rw [isPartition_iff]
    refine ⟨?_, ?_⟩
    · rw [Set.sUnion_range]
      ext u
      simp only [Set.mem_iUnion]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hu ↦ ?_⟩
      · induction i using Fin.cases with
        | zero =>
          rw [hR0_eq, Finset.mem_coe, Finset.mem_image] at hi
          obtain ⟨a, _, rfl⟩ := hi
          exact setNth_mem hX a
        | succ j =>
          rw [hRs_eq, residueBlock_def, Set.mem_range] at hi
          obtain ⟨k, rfl⟩ := hi
          exact setNth_mem hX _
      · obtain ⟨t, rfl⟩ := setNth_surj_of_infinite hX hu
        by_cases htm : t < mBound n
        · refine ⟨0, ?_⟩
          rw [hR0_eq, Finset.mem_coe, Finset.mem_image]
          exact ⟨t, Finset.mem_range.mpr htm, rfl⟩
        · let j : Fin (mBound n) := ⟨(t - mBound n) % mBound n, Nat.mod_lt _ hm_pos⟩
          let k : ℕ := (t - mBound n) / mBound n
          refine ⟨j.succ, ?_⟩
          rw [hRs_eq, residueBlock_def, Set.mem_range]
          refine ⟨k, congrArg (setNth X) ?_⟩
          have hdiv := Nat.div_add_mod' (t - mBound n) (mBound n)
          dsimp only [j, k]
          omega
    · rintro A ⟨i, rfl⟩ B ⟨j, rfl⟩ hne
      exact hdisj fun heq ↦ hne (congrArg R heq)
  have hR0_fin : (R 0).Finite := by
    rw [hR0_eq]
    exact Finset.finite_toSet _
  have hR0_card : (R 0).ncard ≤ mBound n := by
    rw [hR0_eq, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ (setNth_inj hX), Finset.card_range]
  refine ⟨R, hpart, hdisj, hR0_fin, hR0_card, fun j ↦ ?_⟩
  have hRj_inf : (R j.succ).Infinite := by
    rw [hRs_eq, residueBlock_def]
    refine Set.infinite_range_of_injective fun k₁ k₂ heq ↦ ?_
    have hinj := setNth_inj hX heq
    have hmul : k₁ * mBound n = k₂ * mBound n := by omega
    exact Nat.eq_of_mul_eq_mul_right hm_pos hmul
  have hRj_sub : R j.succ ⊆ minusMin X := by
    rw [hRs_eq, residueBlock_def]
    rintro _ ⟨k, rfl⟩
    rw [minusMin_eq_setOf_setNth hX]
    exact ⟨mBound n + j.1 + k * mBound n, by omega, rfl⟩
  have hRj_sp : ∀ x ∈ Finset.kSubsets (R j.succ) n,
      (mBound n : WithTop ℕ) ≤ sparsity X x := fun x hx ↦ by
    rw [sparsity_eq_setSparsity]
    exact (setSparsity_residueBlock hX (by omega : 1 ≤ n) j).symm.trans_le
      (setSparsity_anti (hRs_eq j ▸ (Finset.mem_kSubsets.mp hx).1))
  refine ⟨hRj_inf, fun x hx y hy ↦ ?_⟩
  exact partEquiv_iff_forall_finsetNth_eq hn hX hP hQ hXQ
    (Finset.kSubsets_mono hRj_sub hx) (Finset.kSubsets_mono hRj_sub hy)
    (le_min (hRj_sp x hx) (hRj_sp y hy))

/-- Explicit canonical decomposition theorem using `mBound n` and `IQ n P Q`: for `1 ≤ n`, any
infinite set `X` with `Finset.kSubsets X (2 * n) ⊆ Q` for `Q ∈ canonPartition n P` admits a
partition `R : Fin (mBound n + 1) → Set ℕ` into a finite part `R 0` of cardinality at most
`mBound n` and infinite `IQ n P Q`-canonical parts `R j.succ`. -/
theorem canonicalPartition_decomp_explicit {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Set (Finset ℕ))} (hP : IsPartition P (Finset.kSubsets Set.univ n))
    {Q : Set (Finset ℕ)} (hQ : Q ∈ canonPartition n P)
    {X : Set ℕ} (hX : X.Infinite) (hXQ : Finset.kSubsets X (2 * n) ⊆ Q) :
    ∃ R : Fin (mBound n + 1) → Set ℕ, IsPartition (Set.range R) X ∧
      Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧
      (R 0).Finite ∧ (R 0).ncard ≤ mBound n ∧
      ∀ j : Fin (mBound n), (R j.succ).Infinite ∧ IsICanonical n P (IQ n P Q) (R j.succ) := by
  rcases eq_or_lt_of_le hn with rfl | h2
  · exact canonicalPartition_decomp_one hP hQ hX hXQ
  · exact canonicalPartition_decomp_ge_two h2 hP hQ hX hXQ

/-- Quantified canonical decomposition theorem: for every `n ≥ 1`, there exists `m : ℕ` such that
for every partition `P` of `[ℕ]^n` and every `Q ∈ canonPartition n P`, there exists
`I : Set (Fin n)` such that every infinite `X ⊆ ℕ` with `[X]^{2n} ⊆ Q` partitions into `R 0`
(finite, cardinality at most `m`) and `m` infinite `I`-canonical sets `R j.succ`. -/
theorem canonicalPartition_decomp {n : ℕ} (hn : 1 ≤ n) :
    ∃ m : ℕ, ∀ P : Set (Set (Finset ℕ)), IsPartition P (Finset.kSubsets Set.univ n) →
      ∀ Q ∈ canonPartition n P, ∃ I : Set (Fin n), ∀ X : Set ℕ, X.Infinite →
        Finset.kSubsets X (2 * n) ⊆ Q →
        ∃ R : Fin (m + 1) → Set ℕ, IsPartition (Set.range R) X ∧
          Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧
          (R 0).Finite ∧ (R 0).ncard ≤ m ∧
          ∀ j : Fin m, (R j.succ).Infinite ∧ IsICanonical n P I (R j.succ) :=
  ⟨mBound n, fun _ hP _ hQ ↦ ⟨IQ n _ _, fun _ hX hXQ ↦
    canonicalPartition_decomp_explicit hn hP hQ hX hXQ⟩⟩

end CanonicalDecomposition

/-! ### 3. Finite-Union Canonical Decomposition of Homogeneous Sets -/

section FinitePartitionCanonical

/-- Any set `X : Set ℕ` homogeneous of arity `2 * n` for `canonPartition n P` (`1 ≤ n`) is a
finite union of canonical sets for `P`. -/
theorem isCanonical_union_of_isHomogeneous_canonPartition {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Set (Finset ℕ))} (hP : IsPartition P (Finset.kSubsets Set.univ n))
    {X : Set ℕ} (hX : IsHomogeneous (2 * n) (canonPartition n P) X) :
    ∃ F : Set (Set ℕ), F.Finite ∧ ⋃₀ F = X ∧ ∀ R ∈ F, IsCanonical n P R := by
  by_cases hXfin : X.Finite
  · exact isCanonical_finite hP hXfin
  · obtain ⟨Q, hQ, hXQ⟩ := isHomogeneous_iff.mp hX
    obtain ⟨R, hpart, _, hR0fin, _, hRsucc⟩ :=
      canonicalPartition_decomp_explicit hn hP hQ hXfin hXQ
    obtain ⟨F₀, hF₀_fin, hF₀_sU, hF₀_can⟩ := isCanonical_finite hP hR0fin
    refine ⟨F₀ ∪ Set.range (fun j : Fin (mBound n) ↦ R j.succ),
      hF₀_fin.union (Set.finite_range _), ?_, ?_⟩
    · rw [Set.sUnion_union, hF₀_sU, Set.sUnion_range]
      have hU : (⋃ i : Fin (mBound n + 1), R i) = X := by
        rw [← Set.sUnion_range]
        exact (isPartition_iff.mp hpart).1
      rw [← hU]
      ext a
      simp only [Set.mem_union, Set.mem_iUnion]
      refine ⟨fun ha ↦ ha.elim (fun ha0 ↦ ⟨0, ha0⟩) (fun ⟨j, haj⟩ ↦ ⟨j.succ, haj⟩),
        fun ⟨i, hai⟩ ↦ ?_⟩
      induction i using Fin.cases with
      | zero => exact Or.inl hai
      | succ j => exact Or.inr ⟨j, hai⟩
    · rintro S (hSF₀ | ⟨j, rfl⟩)
      · exact hF₀_can S hSF₀
      · exact ⟨IQ n P Q, (hRsucc j).2⟩

/-- For every `1 ≤ n` and partition `P` of `[ℕ]^n`, there exists a finite partition `Q` of
`[ℕ]^{2n}` such that every `Q`-homogeneous set `X : Set ℕ` is a finite union of canonical sets
for `P`. -/
theorem exists_finite_partition_canonical {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Set (Finset ℕ))} (hP : IsPartition P (Finset.kSubsets Set.univ n)) :
    ∃ Q : Set (Set (Finset ℕ)), Q.Finite ∧ IsPartition Q (Finset.kSubsets Set.univ (2 * n)) ∧
      ∀ X : Set ℕ, IsHomogeneous (2 * n) Q X →
        ∃ F : Set (Set ℕ), F.Finite ∧ ⋃₀ F = X ∧ ∀ R ∈ F, IsCanonical n P R :=
  ⟨canonPartition n P, canonPartition_finite n P, isPartition_canonPartition n P,
    fun _ hX ↦ isCanonical_union_of_isHomogeneous_canonPartition hn hP hX⟩

end FinitePartitionCanonical

/-! ### 4. Canonical Ramsey Theorem, Ramsey's Theorem, and Concrete Witnesses -/

section CanonicalRamsey

/-- Erdős–Rado Canonical Ramsey Theorem: for every `1 ≤ n` and every partition `P` of
`Finset.kSubsets Set.univ n`, there exists an infinite set `Y : Set ℕ` that is canonical for `P`. -/
theorem canonicalRamseyTheorem {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Set (Finset ℕ))} (hP : IsPartition P (Finset.kSubsets Set.univ n)) :
    ∃ Y : Set ℕ, Y.Infinite ∧ IsCanonical n P Y := by
  obtain ⟨Q, hQfin, hQpart, hQcan⟩ := exists_finite_partition_canonical hn hP
  have hQcov : Finset.kSubsets (Set.univ : Set ℕ) (2 * n) ⊆ ⋃ q : Q, q.1 := by
    intro z hz
    obtain ⟨q, hq, hzq⟩ := hQpart.exists_mem_of_mem hz
    exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hzq⟩
  obtain ⟨X, hXinf, q, hXq⟩ :=
    @Finset.exists_infinite_kSubsets_subset_univ ℕ Q _ hQfin.to_subtype (2 * n) Subtype.val hQcov
  obtain ⟨F, hFfin, hFsU, hFcan⟩ := hQcan X ⟨q.1, q.2, hXq⟩
  have hex : ∃ R ∈ F, R.Infinite := by
    by_contra hnot
    push Not at hnot
    exact hXinf (hFsU ▸ hFfin.sUnion hnot)
  obtain ⟨R, hR, hRinf⟩ := hex
  exact ⟨R, hRinf, hFcan R hR⟩

/-- Any infinite canonical set `X` for a finite partition `P` of `Finset.kSubsets Set.univ n` is
`∅`-canonical for `P`. -/
theorem isICanonical_empty_of_isCanonical_of_infinite_of_finite {n : ℕ}
    {P : Set (Set (Finset ℕ))} (hP : IsPartition P (Finset.kSubsets Set.univ n))
    (hPfin : P.Finite) {X : Set ℕ} (hXinf : X.Infinite) (hXcan : IsCanonical n P X) :
    IsICanonical n P ∅ X := by
  classical
  obtain ⟨I, hI⟩ := hXcan
  have hIempty : I = ∅ := by
    by_contra hne
    obtain ⟨i₀, hi₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
    let p : ℕ → Finset ℕ := fun k ↦ (Finset.range n).image (fun j ↦ setNth X (k * n + j))
    have hp_nth : ∀ k : ℕ, (p k).card = n ∧
        ∀ j < n, finsetNth (p k) j = setNth X (k * n + j) := fun k ↦ by
      refine finsetNth_unique (fun j₁ _ j₂ _ h12 ↦ ?_) rfl
      rw [setNth_lt_iff_lt hXinf]
      omega
    have hp_mem : ∀ k : ℕ, p k ∈ Finset.kSubsets X n := fun k ↦ by
      rw [Finset.mem_kSubsets]
      refine ⟨fun u hu ↦ ?_, (hp_nth k).1⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨j, _, rfl⟩
      exact setNth_mem hXinf _
    let blockOf : ℕ → ↥P := fun k ↦
      ⟨(hP.exists_mem_of_mem (Finset.kSubsets_mono (Set.subset_univ X) (hp_mem k))).choose,
       (hP.exists_mem_of_mem (Finset.kSubsets_mono (Set.subset_univ X) (hp_mem k))).choose_spec.1⟩
    have hin_block : ∀ k : ℕ, p k ∈ (blockOf k).1 := fun k ↦
      (hP.exists_mem_of_mem (Finset.kSubsets_mono (Set.subset_univ X) (hp_mem k))).choose_spec.2
    obtain ⟨k₁, k₂, hk12, hbeq⟩ :=
      @Finite.exists_ne_map_eq_of_infinite ℕ ↥P _ hPfin.to_subtype blockOf
    have heqv : partEquiv P (p k₁) (p k₂) :=
      ⟨(blockOf k₁).1, (blockOf k₁).2, hin_block k₁, hbeq ▸ hin_block k₂⟩
    have hcoord := (hI (p k₁) (hp_mem k₁) (p k₂) (hp_mem k₂)).mp heqv i₀ hi₀
    rw [(hp_nth k₁).2 i₀.1 i₀.2, (hp_nth k₂).2 i₀.1 i₀.2] at hcoord
    have hinj := setNth_inj hXinf hcoord
    have hlt1 := i₀.2
    rcases lt_or_gt_of_ne hk12 with hlt | hgt
    · have : k₁ * n + n ≤ k₂ * n := by
        simpa only [Nat.succ_mul] using Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
      omega
    · have : k₂ * n + n ≤ k₁ * n := by
        simpa only [Nat.succ_mul] using Nat.mul_le_mul_right n (Nat.succ_le_of_lt hgt)
      omega
  exact hIempty ▸ hI

/-- Any infinite canonical set `X` for a finite partition `P` of `Finset.kSubsets Set.univ n` is
homogeneous for `P`. -/
theorem isHomogeneous_of_isCanonical_of_infinite_of_finite {n : ℕ}
    {P : Set (Set (Finset ℕ))} (hP : IsPartition P (Finset.kSubsets Set.univ n))
    (hPfin : P.Finite) {X : Set ℕ} (hXinf : X.Infinite) (hXcan : IsCanonical n P X) :
    IsHomogeneous n P X :=
  isHomogeneous_of_isICanonical_empty hP
    (isICanonical_empty_of_isCanonical_of_infinite_of_finite hP hPfin hXinf hXcan)

/-- Deduction of the infinite Ramsey Theorem (`RT(n)`) from the Canonical Ramsey Theorem
(`CRT(n)`): every finite partition `P` of `Finset.kSubsets Set.univ n` (`1 ≤ n`) admits an
infinite homogeneous set `Y : Set ℕ`. -/
theorem ramseyTheorem_of_canonicalRamseyTheorem {n : ℕ} (hn : 1 ≤ n)
    {P : Set (Set (Finset ℕ))} (hP : IsPartition P (Finset.kSubsets Set.univ n))
    (hPfin : P.Finite) :
    ∃ Y : Set ℕ, Y.Infinite ∧ IsHomogeneous n P Y := by
  obtain ⟨Y, hYinf, hYcan⟩ := canonicalRamseyTheorem hn hP
  exact ⟨Y, hYinf, isHomogeneous_of_isCanonical_of_infinite_of_finite hP hPfin hYinf hYcan⟩

/-! ### 5. Concrete Benchmark Witnesses -/

/-- The set of even natural numbers is infinite. -/
theorem even_infinite : ({k : ℕ | Even k}).Infinite := by
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun a b h ↦ by
    dsimp only at h
    omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩
  exact even_two_mul k

/-- The even natural numbers form an infinite homogeneous set for `consecPart2`. -/
theorem isHomogeneous_consecPart2_even : IsHomogeneous 2 consecPart2 {k : ℕ | Even k} := by
  refine ⟨{e ∈ Finset.kSubsets Set.univ 2 | finsetNth e 0 + 1 ≠ finsetNth e 1},
    Set.mem_insert_of_mem _ (Set.mem_singleton _), fun e he ↦ ?_⟩
  rw [Finset.mem_kSubsets] at he
  refine ⟨Finset.mem_kSubsets.mpr ⟨Set.subset_univ _, he.2⟩, fun hcon ↦ ?_⟩
  have h0 : Even (finsetNth e 0) := he.1 (finsetNth_mem (by omega : 0 < e.card))
  have h1 : Even (finsetNth e 1) := he.1 (finsetNth_mem (by omega : 1 < e.card))
  rw [← hcon] at h1
  exact (Nat.not_even_iff_odd.mpr h0.add_one) h1

/-- The even natural numbers are `∅`-canonical for `consecPart2`. -/
theorem isICanonical_empty_consecPart2_even :
    IsICanonical 2 consecPart2 ∅ {k : ℕ | Even k} :=
  (isICanonical_empty_iff_isHomogeneous isPartition_consecPart2).mpr
    isHomogeneous_consecPart2_even

/-- The even natural numbers provide an infinite canonical witness for `consecPart2` (while
`not_isCanonical_consecPart2_univ` shows `Set.univ` is not canonical for `consecPart2`). -/
theorem isCanonical_consecPart2_even : IsCanonical 2 consecPart2 {k : ℕ | Even k} :=
  ⟨∅, isICanonical_empty_consecPart2_even⟩

/-- The infinite partition `minPart2` has no infinite homogeneous set (while
`isCanonical_minPart2` shows `Set.univ` is `{0}`-canonical for `minPart2`). -/
theorem not_exists_infinite_isHomogeneous_minPart2 :
    ¬ ∃ Y : Set ℕ, Y.Infinite ∧ IsHomogeneous 2 minPart2 Y := by
  rintro ⟨Y, hYinf, S, hS, hsub⟩
  rcases hS with ⟨k, rfl⟩
  obtain ⟨e, he⟩ :=
    Finset.nonempty_kSubsets (hYinf.sdiff (Finset.finite_toSet (Finset.range (k + 1)))) 2
  obtain ⟨he_diff, he_card⟩ := Finset.mem_kSubsets.mp he
  have heY : e ∈ Finset.kSubsets Y 2 := Finset.mem_kSubsets.mpr
    ⟨he_diff.trans Set.sdiff_subset, he_card⟩
  have hmem := (hsub heY).2
  have hnot : finsetNth e 0 ∉ (Finset.range (k + 1) : Set ℕ) :=
    (he_diff (Finset.mem_coe.mpr (finsetNth_mem (by omega : 0 < e.card)))).2
  rw [Finset.coe_range, Set.mem_Iio] at hnot
  omega

end CanonicalRamsey

end Papers.arxiv_2203_10293
