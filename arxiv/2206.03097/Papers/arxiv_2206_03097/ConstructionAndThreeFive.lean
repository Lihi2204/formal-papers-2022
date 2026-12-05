module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, Mingfu Shao, "Locality-sensitive
   bucketing functions for the edit distance", arXiv:2206.03097,
   https://arxiv.org/abs/2206.03097, DOI: https://doi.org/10.4230/LIPIcs.WABI.2022.22. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03097.GuaranteedSubsets

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Optimal `(1, 1)`-Guaranteed Subsets and `(3, 5)`-Sensitive Bucketing (Sections 4.3–4.4, 5, 7)

Formalization of Sections 4.3 (`sec:1-construction`), 4.4 (`sec:1-hash-collision`), the Table 1
summary corollaries (Section 5), and the maximal-independent-set remark (Section 7) of Ke Chen and
Mingfu Shao, *Locality-sensitive bucketing functions for the edit distance* (`arXiv:2206.03097`).

## Main definitions

* `Papers.arxiv_2206_03097.partitionSet`: recursive construction of the partition subsets
  `B_{n+1}^i ⊆ α^{n+1}` (`i : Fin |α|`, Section 4.3, lines 816–840).
* `Papers.arxiv_2206_03097.backwardScanIndex`: linear-time backward-scan membership algorithm
  computing the unique partition index of a sequence without materializing `B_{n+1}^i`
  (Section 4.3, lines 997–1026).

## Main results

* `Papers.arxiv_2206_03097.mem_partitionSet_iff_backwardScanIndex`: correctness of the
  linear-time backward-scan membership query.
* `Papers.arxiv_2206_03097.partitionSet_disjoint`,
  `Papers.arxiv_2206_03097.biUnion_partitionSet`,
  `Papers.arxiv_2206_03097.card_partitionSet`: `{B_{n+1}^i}` partitions `α^{n+1}` into `|α|`
  disjoint subsets of cardinality `|α|^n`.
* `Papers.arxiv_2206_03097.partitionSet_isMinimumGuaranteed`: **Lemma 10 (`lem:1-construction`)**
  — each `B_{n+1}^i` is a minimum `(1, 1)`-guaranteed subset of `α^{n+1}`.
* `Papers.arxiv_2206_03097.card_neighborhood_one_inter_partitionSet`: **Lemma 11 (`lem:1-fs`)**
  — `|N_{n+1}^1(s) ∩ B_{n+1}^i| = 1` if `s ∈ B_{n+1}^i` and `n + 1` otherwise.
* `Papers.arxiv_2206_03097.isLSB_three_five_of_one_one`: **Theorem 2 (`thm:h2c`)** —
  if `B ⊆ α^n` is `(1, 1)`-guaranteed, then `f^2_B` is `(3, 5)`-sensitive.
* `Papers.arxiv_2206_03097.partitionSet_isMaximalIndependent`: each `B_{n+1}^i` is a maximal
  independent set in the `1`-neighbor graph `G_{n+1}^1` (Section 7, lines 1333–1336).
-/

public section

namespace Papers.arxiv_2206_03097

section CyclicFin

/-- Cyclic addition `(i + k) mod m` on `Fin m`. -/
def finAdd {m : ℕ} (i k : Fin m) : Fin m :=
  ⟨(i.1 + k.1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩

/-- Cyclic subtraction `(j + m - k) mod m` on `Fin m` (0-indexed form of
`ℓ = (j + m + 1 - k) mod m`, Section 4.3, line 1019). -/
def finSub {m : ℕ} (j k : Fin m) : Fin m :=
  ⟨(j.1 + m - k.1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j))⟩

private theorem finAdd_eq_iff_eq_finSub {m : ℕ} (i k j : Fin m) :
    finAdd i k = j ↔ i = finSub j k := by
  have hi := i.2
  have hk := k.2
  have hj := j.2
  constructor
  · intro h
    have hv : (i.1 + k.1) % m = j.1 := congrArg Fin.val h
    apply Fin.ext
    change i.1 = (j.1 + m - k.1) % m
    by_cases hlt : i.1 + k.1 < m
    · rw [Nat.mod_eq_of_lt hlt] at hv
      have hsub : j.1 + m - k.1 = i.1 + m := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have hmod : (i.1 + k.1) % m = i.1 + k.1 - m := by
        have h1 : i.1 + k.1 = (i.1 + k.1 - m) + m := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hv
      have hsub : j.1 + m - k.1 = i.1 := by omega
      rw [hsub, Nat.mod_eq_of_lt hi]
  · intro h
    have hv : i.1 = (j.1 + m - k.1) % m := congrArg Fin.val h
    apply Fin.ext
    change (i.1 + k.1) % m = j.1
    by_cases hle : k.1 ≤ j.1
    · have hmod : (j.1 + m - k.1) % m = j.1 - k.1 := by
        have h1 : j.1 + m - k.1 = (j.1 - k.1) + m := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hv
      have hsum : i.1 + k.1 = j.1 := by omega
      rw [hsum, Nat.mod_eq_of_lt hj]
    · have hmod : (j.1 + m - k.1) % m = j.1 + m - k.1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hv
      have hsum : i.1 + k.1 = j.1 + m := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private theorem finAdd_comm {m : ℕ} (i k : Fin m) : finAdd i k = finAdd k i := by
  apply Fin.ext
  simp only [finAdd, Nat.add_comm]

end CyclicFin

section OptimalConstruction

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Recursive construction of the partition subsets `B_{n+1}^i ⊆ α^{n+1}` (`i : Fin |α|`)
from Section 4.3 (lines 816–840):
- Base case (`n = 0`, length `1`): `B_1^i = {fun _ ↦ σ i}`.
- Recursive step (`n → n + 1`, length `n + 2`):
  `B_{n+2}^i = ⋃_{k : Fin |α|} (σ k ∘ B_{n+1}^{i + k mod |α|})`. -/
def partitionSet (σ : Fin (Fintype.card α) ≃ α) :
    (n : ℕ) → Fin (Fintype.card α) → Finset (Fin (n + 1) → α)
  | 0, i => {fun _ ↦ σ i}
  | n + 1, i =>
    Finset.univ.biUnion fun k : Fin (Fintype.card α) ↦
      (partitionSet σ n (finAdd i k)).image (Fin.cons (α := fun _ ↦ α) (σ k))

/-- Linear-time backward-scan membership index (Section 4.3, lines 997–1026): scans
`s : Fin (n + 1) → α` from right to left and returns the unique `ℓ : Fin |α|` with
`s ∈ partitionSet σ n ℓ`. -/
def backwardScanIndex (σ : Fin (Fintype.card α) ≃ α) :
    {n : ℕ} → (Fin (n + 1) → α) → Fin (Fintype.card α)
  | 0, s => σ.symm (s 0)
  | _ + 1, s => finSub (backwardScanIndex σ (Fin.tail s)) (σ.symm (s 0))

/-- Correctness of the `O(n)` backward-scan membership query (Section 4.3, lines 997–1026):
`s ∈ B_{n+1}^i` if and only if `backwardScanIndex σ s = i`. -/
theorem mem_partitionSet_iff_backwardScanIndex (σ : Fin (Fintype.card α) ≃ α) :
    ∀ {n : ℕ} (s : Fin (n + 1) → α) (i : Fin (Fintype.card α)),
      s ∈ partitionSet σ n i ↔ backwardScanIndex σ s = i
  | 0, s, i => by
    simp only [partitionSet, Finset.mem_singleton, backwardScanIndex]
    constructor
    · intro h
      have h0 : s 0 = σ i := congrFun h 0
      rw [h0, Equiv.symm_apply_apply]
    · intro h
      funext j
      rw [Fin.eq_zero j, ← h, Equiv.apply_symm_apply]
  | n + 1, s, i => by
    simp only [partitionSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      backwardScanIndex]
    constructor
    · rintro ⟨k, s', hs', rfl⟩
      rw [mem_partitionSet_iff_backwardScanIndex σ s' (finAdd i k)] at hs'
      simp only [Fin.tail_cons, Fin.cons_zero, Equiv.symm_apply_apply]
      exact ((finAdd_eq_iff_eq_finSub i k (backwardScanIndex σ s')).mp hs'.symm).symm
    · intro h
      refine ⟨σ.symm (s 0), Fin.tail s, ?_, ?_⟩
      · rw [mem_partitionSet_iff_backwardScanIndex]
        exact ((finAdd_eq_iff_eq_finSub i (σ.symm (s 0))
          (backwardScanIndex σ (Fin.tail s))).mpr h.symm).symm
      · rw [Equiv.apply_symm_apply]
        exact Fin.cons_self_tail s

/-- Section 4.3 partition property (lines 877–879): distinct `B_{n+1}^i` and `B_{n+1}^j` are
disjoint. -/
theorem partitionSet_disjoint (σ : Fin (Fintype.card α) ≃ α) (n : ℕ)
    {i j : Fin (Fintype.card α)} (hij : i ≠ j) :
    Disjoint (partitionSet σ n i) (partitionSet σ n j) := by
  rw [Finset.disjoint_left]
  intro s hsi hsj
  rw [mem_partitionSet_iff_backwardScanIndex] at hsi hsj
  exact hij (hsi.symm.trans hsj)

/-- Section 4.3 partition property (lines 877–879): the disjoint union of `B_{n+1}^i` over all
`i : Fin |α|` equals all of `α^{n+1}`. -/
theorem biUnion_partitionSet (σ : Fin (Fintype.card α) ≃ α) (n : ℕ) :
    Finset.univ.biUnion (partitionSet σ n) = Finset.univ := by
  ext s
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact ⟨backwardScanIndex σ s, (mem_partitionSet_iff_backwardScanIndex σ s _).mpr rfl⟩

private theorem partitionSet_succ (σ : Fin (Fintype.card α) ≃ α) (n : ℕ)
    (i : Fin (Fintype.card α)) :
    partitionSet σ (n + 1) i =
      Finset.univ.biUnion fun k : Fin (Fintype.card α) ↦
        (partitionSet σ n (finAdd i k)).image (Fin.cons (α := fun _ ↦ α) (σ k)) := rfl

/-- Exact cardinality of each constructed subset: `|B_{n+1}^i| = |α|^n`. -/
theorem card_partitionSet (σ : Fin (Fintype.card α) ≃ α) :
    ∀ (n : ℕ) (i : Fin (Fintype.card α)),
      (partitionSet σ n i).card = Fintype.card α ^ n
  | 0, i => by simp [partitionSet]
  | n + 1, i => by
    rw [partitionSet_succ, Finset.card_biUnion]
    · calc ∑ k : Fin (Fintype.card α),
              ((partitionSet σ n (finAdd i k)).image (Fin.cons (α := fun _ ↦ α) (σ k))).card
          = ∑ k : Fin (Fintype.card α), (partitionSet σ n (finAdd i k)).card := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hinj : Function.Injective
                (Fin.cons (α := fun _ ↦ α) (σ k) : (Fin (n + 1) → α) → (Fin (n + 2) → α)) := by
              intro s₁ s₂ h
              have := congrArg Fin.tail h
              simpa only [Fin.tail_cons] using this
            exact Finset.card_image_of_injective _ hinj
        _ = ∑ _k : Fin (Fintype.card α), Fintype.card α ^ n :=
            Finset.sum_congr rfl fun k _ ↦ card_partitionSet σ n (finAdd i k)
        _ = Fintype.card α ^ (n + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ']
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hs₁
      obtain ⟨s₂, _, heq⟩ := Finset.mem_image.mp hs₂
      have h0 : σ k₁ = σ k₂ := by
        have := congrFun heq 0
        simpa only [Fin.cons_zero] using this.symm
      exact hne (σ.injective h0)

/-- Key single-coordinate uniqueness property of `partitionSet`: for any sequence `s`, position `p`,
and partition index `i`, there is a unique character `c : α` such that substituting `c` at
position `p` lands in `B_{n+1}^i`. -/
theorem existsUnique_update_mem_partitionSet (σ : Fin (Fintype.card α) ≃ α) :
    ∀ {n : ℕ} (s : Fin (n + 1) → α) (p : Fin (n + 1)) (i : Fin (Fintype.card α)),
      ∃! c : α, Function.update s p c ∈ partitionSet σ n i
  | 0, s, p, i => by
    refine ⟨σ i, ?_, ?_⟩
    · dsimp only
      rw [mem_partitionSet_iff_backwardScanIndex]
      simp [backwardScanIndex, Fin.eq_zero p]
    · intro c hc
      rw [mem_partitionSet_iff_backwardScanIndex] at hc
      simp only [backwardScanIndex, Fin.eq_zero p, Function.update_self] at hc
      exact (σ.symm_apply_eq).mp hc
  | n + 1, s, p, i => by
    refine Fin.cases ?_ ?_ p
    · -- Position `p = 0`: `Fin.tail` is unchanged, solve `finSub j (σ.symm c) = i`.
      let j := backwardScanIndex σ (Fin.tail s)
      refine ⟨σ (finSub j i), ?_, ?_⟩
      · dsimp only
        rw [mem_partitionSet_iff_backwardScanIndex]
        simp only [backwardScanIndex, Function.update_self, Equiv.symm_apply_apply]
        have htail : Fin.tail (Function.update s 0 (σ (finSub j i))) = Fin.tail s := by
          funext q
          simp [Fin.tail]
        rw [htail]
        have hadd : finAdd i (finSub j i) = j := by
          rw [finAdd_comm, finAdd_eq_iff_eq_finSub]
        exact ((finAdd_eq_iff_eq_finSub i (finSub j i) j).mp hadd).symm
      · intro c hc
        rw [mem_partitionSet_iff_backwardScanIndex] at hc
        have htail : Fin.tail (Function.update s 0 c) = Fin.tail s := by
          funext q
          simp [Fin.tail]
        simp only [backwardScanIndex, Function.update_self, htail] at hc
        have hadd : finAdd i (σ.symm c) = j :=
          (finAdd_eq_iff_eq_finSub i (σ.symm c) j).mpr hc.symm
        rw [finAdd_comm] at hadd
        have hsub : σ.symm c = finSub j i := (finAdd_eq_iff_eq_finSub (σ.symm c) i j).mp hadd
        exact (σ.symm_apply_eq).mp hsub
    · -- Position `p = q.succ`: head character is unchanged, recurse on `Fin.tail s`.
      intro q
      let k := σ.symm (s 0)
      obtain ⟨c, hc_mem, hc_uniq⟩ :=
        existsUnique_update_mem_partitionSet σ (Fin.tail s) q (finAdd i k)
      have htail_upd : ∀ x : α,
          Fin.tail (Function.update s q.succ x) = Function.update (Fin.tail s) q x := by
        intro x
        funext r
        by_cases hrq : r = q
        · subst hrq; simp [Fin.tail]
        · have hne : r.succ ≠ q.succ := fun h ↦ hrq (Fin.succ_inj.mp h)
          simp [Fin.tail, Function.update_of_ne hrq, Function.update_of_ne hne]
      have hzero_upd : ∀ x : α, Function.update s q.succ x 0 = s 0 := fun x ↦
        Function.update_of_ne (Fin.succ_ne_zero q).symm x s
      refine ⟨c, ?_, ?_⟩
      · rw [mem_partitionSet_iff_backwardScanIndex] at hc_mem ⊢
        simp only [backwardScanIndex, htail_upd c, hzero_upd c, hc_mem]
        exact ((finAdd_eq_iff_eq_finSub i k (finAdd i k)).mp rfl).symm
      · intro x hx
        rw [mem_partitionSet_iff_backwardScanIndex] at hx
        simp only [backwardScanIndex, htail_upd x, hzero_upd x] at hx
        apply hc_uniq
        rw [mem_partitionSet_iff_backwardScanIndex]
        exact ((finAdd_eq_iff_eq_finSub i k _).mpr hx.symm).symm

/-- Each `B_{n+1}^i` constructed in Section 4.3 is `(1, 1)`-guaranteed. -/
theorem partitionSet_isGuaranteed (σ : Fin (Fintype.card α) ≃ α) (n : ℕ)
    (i : Fin (Fintype.card α)) :
    IsGuaranteed (partitionSet σ n i) 1 1 := by
  rw [isGuaranteed_iff]
  intro s t hdist
  have hham : hammingDist s t ≤ 1 := seqEditDist_le_one_iff_hammingDist_le_one.mp hdist
  have hex_pos : ∃ p : Fin (n + 1), ∀ j : Fin (n + 1), j ≠ p → s j = t j := by
    by_cases hst : s = t
    · subst hst; exact ⟨0, fun _ _ ↦ rfl⟩
    · have hpos : 0 < hammingDist s t := hammingDist_pos.mpr hst
      have h1 : (Finset.univ.filter fun j : Fin (n + 1) ↦ s j ≠ t j).card = 1 := by
        change hammingDist s t = 1; omega
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      refine ⟨p, fun j hjp ↦ ?_⟩
      by_contra hne
      have hmem : j ∈ Finset.univ.filter fun k : Fin (n + 1) ↦ s k ≠ t k := by simp [hne]
      rw [hp, Finset.mem_singleton] at hmem
      exact hjp hmem
  obtain ⟨p, hagree⟩ := hex_pos
  obtain ⟨c, hc_mem, _⟩ := existsUnique_update_mem_partitionSet σ s p i
  let y := Function.update s p c
  have hty : y = Function.update t p c := by
    funext j
    by_cases hjp : j = p
    · subst hjp; simp [y]
    · simp [y, Function.update_of_ne hjp, hagree j hjp]
  refine ⟨y, hc_mem, seqEditDist_update_self_le_one s p c, ?_⟩
  rw [hty]
  exact seqEditDist_update_self_le_one t p c

/-- **Lemma 10 (`lem:1-construction`)**: Each constructed `B_{n+1}^i` is a minimum
`(1, 1)`-guaranteed subset of `α^{n+1}`: it is `(1, 1)`-guaranteed, has size `|α|^n`, and
satisfies `|B_{n+1}^i| ≤ |B|` for every `(1, 1)`-guaranteed subset `B ⊆ α^{n+1}`. -/
theorem partitionSet_isMinimumGuaranteed (σ : Fin (Fintype.card α) ≃ α) (n : ℕ)
    (i : Fin (Fintype.card α)) :
    IsGuaranteed (partitionSet σ n i) 1 1 ∧
    (partitionSet σ n i).card = Fintype.card α ^ n ∧
    ∀ B : Finset (Fin (n + 1) → α), IsGuaranteed B 1 1 → (partitionSet σ n i).card ≤ B.card := by
  have : Nonempty α := ⟨σ i⟩
  refine ⟨partitionSet_isGuaranteed σ n i, card_partitionSet σ n i, fun B hB ↦ ?_⟩
  rw [card_partitionSet]
  simpa only [Nat.add_sub_cancel] using hB.card_ge_pow_sub_one

/-- **Lemma 11 (`lem:1-fs`)**: For every `s ∈ α^{n+1}` and each `i : Fin |α|`,
`|N_{n+1}^1(s) ∩ B_{n+1}^i| = 1` if `s ∈ B_{n+1}^i`, and `n + 1` if `s ∉ B_{n+1}^i`. -/
theorem card_neighborhood_one_inter_partitionSet (σ : Fin (Fintype.card α) ≃ α) (n : ℕ)
    (i : Fin (Fintype.card α)) (s : Fin (n + 1) → α) :
    (neighborhood (n + 1) 1 s ∩ partitionSet σ n i).card =
      if s ∈ partitionSet σ n i then 1 else n + 1 := by
  by_cases hs : s ∈ partitionSet σ n i
  · simp only [hs, ↓reduceIte]
    have hset : neighborhood (n + 1) 1 s ∩ partitionSet σ n i = {s} := by
      ext t
      simp only [Finset.mem_inter, mem_neighborhood_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hdist, htB⟩
        by_contra hne
        have hham : hammingDist s t = 1 := by
          have hle := seqEditDist_le_one_iff_hammingDist_le_one.mp hdist
          have hpos : 0 < hammingDist s t := hammingDist_pos.mpr (Ne.symm hne)
          omega
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hham
        have ht_upd : t = Function.update s p (t p) := by
          funext j
          by_cases hjp : j = p
          · subst hjp; simp
          · rw [Function.update_of_ne hjp]
            by_contra hdiff
            have hmem : j ∈ Finset.univ.filter fun k ↦ s k ≠ t k := by simp [Ne.symm hdiff]
            rw [hp, Finset.mem_singleton] at hmem
            exact hjp hmem
        obtain ⟨_, _, huniq⟩ := existsUnique_update_mem_partitionSet σ s p i
        have hs_eq : s p = _ := huniq (s p) (by simpa [Function.update_eq_self] using hs)
        have ht_eq : t p = _ := huniq (t p) (by dsimp only; rwa [← ht_upd])
        have htp : t p = s p := ht_eq.trans hs_eq.symm
        exact hne (by rw [ht_upd, htp, Function.update_eq_self])
      · rintro rfl
        exact ⟨by simp, hs⟩
    rw [hset, Finset.card_singleton]
  · simp only [hs, ↓reduceIte]
    have hex : ∀ p : Fin (n + 1),
        ∃ c : α, Function.update s p c ∈ partitionSet σ n i ∧
          ∀ x : α, Function.update s p x ∈ partitionSet σ n i → x = c := fun p ↦ by
      obtain ⟨c, hc, huniq⟩ := existsUnique_update_mem_partitionSet σ s p i
      exact ⟨c, hc, huniq⟩
    choose c hc_mem hc_uniq using hex
    have hc_ne : ∀ p : Fin (n + 1), c p ≠ s p := fun p heq ↦ by
      have hmem := hc_mem p
      rw [heq, Function.update_eq_self] at hmem
      exact hs hmem
    let v : Fin (n + 1) → (Fin (n + 1) → α) := fun p ↦ Function.update s p (c p)
    have hv_inj : Function.Injective v := by
      intro p q hpq
      by_contra hne
      have hval := congrFun hpq p
      simp only [v, Function.update_self, Function.update_of_ne hne] at hval
      exact hc_ne p hval
    have hset : neighborhood (n + 1) 1 s ∩ partitionSet σ n i = Finset.univ.image v := by
      ext t
      simp only [Finset.mem_inter, mem_neighborhood_iff, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hdist, htB⟩
        have hne : t ≠ s := fun h ↦ hs (h ▸ htB)
        have hham : hammingDist s t = 1 := by
          have hle := seqEditDist_le_one_iff_hammingDist_le_one.mp hdist
          have hpos : 0 < hammingDist s t := hammingDist_pos.mpr (Ne.symm hne)
          omega
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hham
        have ht_upd : t = Function.update s p (t p) := by
          funext j
          by_cases hjp : j = p
          · subst hjp; simp
          · rw [Function.update_of_ne hjp]
            by_contra hdiff
            have hmem : j ∈ Finset.univ.filter fun k ↦ s k ≠ t k := by simp [Ne.symm hdiff]
            rw [hp, Finset.mem_singleton] at hmem
            exact hjp hmem
        have htp : t p = c p := hc_uniq p (t p) (ht_upd ▸ htB)
        exact ⟨p, by rw [ht_upd, htp]⟩
      · rintro ⟨p, rfl⟩
        exact ⟨seqEditDist_update_self_le_one s p (c p), hc_mem p⟩
    rw [hset, Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]

/-- Exact bucket count of `f^1_{B_{n+1}^i}` matching Lemma 11 and Table 1 (row 3). -/
theorem card_neighborhoodBucketing_one_partitionSet (σ : Fin (Fintype.card α) ≃ α) (n : ℕ)
    (i : Fin (Fintype.card α)) (s : Fin (n + 1) → α) :
    (neighborhoodBucketing (partitionSet σ n i) 1 s).card =
      if s ∈ partitionSet σ n i then 1 else n + 1 := by
  rw [card_neighborhoodBucketing, card_neighborhood_one_inter_partitionSet]

/-- Combined positive-length optimality statement for `(1, 1)`-guaranteed subsets (Lemmas 9–11):
for any `0 < n` and nonempty finite `α`, there exists a `(1, 1)`-guaranteed subset `B ⊆ α^n` of
minimum size `|α|^{n - 1}` whose `(1, 3)`-sensitive bucketing function `f^1_B` satisfies
`|f^1_B(s)| = 1` if `s ∈ B` and `n` otherwise. -/
theorem exists_optimal_one_one_guaranteed [Nonempty α] {n : ℕ} (hn : 0 < n) :
    ∃ B : Finset (Fin n → α),
      IsGuaranteed B 1 1 ∧
      IsLSB (neighborhoodBucketing B 1) 1 3 ∧
      B.card = Fintype.card α ^ (n - 1) ∧
      (∀ B' : Finset (Fin n → α), IsGuaranteed B' 1 1 → B.card ≤ B'.card) ∧
      (∀ s : Fin n → α, (neighborhoodBucketing B 1 s).card = if s ∈ B then 1 else n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let σ : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let i₀ : Fin (Fintype.card α) := ⟨0, Fintype.card_pos⟩
  obtain ⟨hguar, hcard, hmin⟩ := partitionSet_isMinimumGuaranteed σ k i₀
  refine ⟨partitionSet σ k i₀, hguar, isLSB_neighborhoodBucketing_iff.mpr hguar,
    by simpa using hcard, hmin, fun s ↦ card_neighborhoodBucketing_one_partitionSet σ k i₀ s⟩

/-! ### Section 4.4: A `(3, 5)`-sensitive bucketing function (`thm:h2c`) -/

/-- **Theorem 2 (`thm:h2c`)**: Let `B ⊆ α^n` be any `(1, 1)`-guaranteed subset. Then the
neighborhood bucketing function `f^2_B` is `(3, 5)`-sensitive. -/
theorem isLSB_three_five_of_one_one {n : ℕ} {B : Finset (Fin n → α)}
    (hB : IsGuaranteed B 1 1) :
    IsLSB (neighborhoodBucketing B 2) 3 5 := by
  rw [show (5 : ℕ) = 2 * 2 + 1 from rfl, isLSB_neighborhoodBucketing_iff, isGuaranteed_iff]
  intro s t hdist
  by_cases hle2 : seqEditDist s t ≤ 2
  · obtain ⟨v, hvB, hsv, htv⟩ := hB.exists_dist_le_one_two hle2
    exact ⟨v, hvB, by omega, htv⟩
  · obtain ⟨D, S, hsum, hsplit⟩ := exists_seq_split s t
    have hS_pos : 1 ≤ S := by omega
    obtain ⟨x, hsx, hxt⟩ := hsplit 0 1 (Nat.zero_le D) hS_pos
    have hxt2 : seqEditDist x t ≤ 2 := by omega
    obtain ⟨z, hzB, hxz, htz⟩ := hB.exists_dist_le_one_two hxt2
    refine ⟨z, hzB, ?_, htz⟩
    have htri := seqEditDist_triangle s x z
    omega

/-! ### Section 5 (Table 1) and Section 7 (Maximal Independent Set) corollaries -/

/-- Table 1 (row 5): using any constructed `B_{n+1}^i`, `f^r_{B_{n+1}^i}` is
`(r, 2r + 1)`-sensitive for every `r ≥ 1`, with `|B_{n+1}^i| = |α|^n` and
`|f^r_{B_{n+1}^i}(s)| ≤ |N_{n+1}^r(s)|`. -/
theorem isLSB_partitionSet_r (σ : Fin (Fintype.card α) ≃ α) (n : ℕ)
    (i : Fin (Fintype.card α)) {r : ℕ} (hr : 1 ≤ r) :
    IsLSB (neighborhoodBucketing (partitionSet σ n i) r) r (2 * r + 1) ∧
    (partitionSet σ n i).card = Fintype.card α ^ n ∧
    ∀ s : Fin (n + 1) → α,
      (neighborhoodBucketing (partitionSet σ n i) r s).card ≤ (neighborhood (n + 1) r s).card := by
  refine ⟨isLSB_neighborhoodBucketing_iff.mpr ((partitionSet_isGuaranteed σ n i).of_one_one hr),
    card_partitionSet σ n i, fun s ↦ ?_⟩
  rw [card_neighborhoodBucketing]
  exact Finset.card_le_card Finset.inter_subset_left

/-- Table 1 (row 4): using any constructed `B_{n+1}^i`, `f^2_{B_{n+1}^i}` is `(3, 5)`-sensitive,
with `|B_{n+1}^i| = |α|^n` and `|f^2_{B_{n+1}^i}(s)| ≤ |N_{n+1}^2(s)|`. -/
theorem isLSB_partitionSet_three_five (σ : Fin (Fintype.card α) ≃ α) (n : ℕ)
    (i : Fin (Fintype.card α)) :
    IsLSB (neighborhoodBucketing (partitionSet σ n i) 2) 3 5 ∧
    (partitionSet σ n i).card = Fintype.card α ^ n ∧
    ∀ s : Fin (n + 1) → α,
      (neighborhoodBucketing (partitionSet σ n i) 2 s).card ≤ (neighborhood (n + 1) 2 s).card := by
  refine ⟨isLSB_three_five_of_one_one (partitionSet_isGuaranteed σ n i),
    card_partitionSet σ n i, fun s ↦ ?_⟩
  rw [card_neighborhoodBucketing]
  exact Finset.card_le_card Finset.inter_subset_left

/-- Section 7 remark (lines 1333–1336): each constructed optimal `(1, 1)`-guaranteed subset
`B_{n+1}^i` is a maximal independent set in the `1`-neighbor graph `G_{n+1}^1` on `α^{n+1}`:
any two distinct elements of `B_{n+1}^i` have edit distance at least `2`, and every sequence
outside `B_{n+1}^i` has edit distance `1` to at least one element of `B_{n+1}^i`. -/
theorem partitionSet_isMaximalIndependent (σ : Fin (Fintype.card α) ≃ α) (n : ℕ)
    (i : Fin (Fintype.card α)) :
    (∀ s ∈ partitionSet σ n i, ∀ t ∈ partitionSet σ n i, s ≠ t → 2 ≤ seqEditDist s t) ∧
    (∀ s : Fin (n + 1) → α, s ∉ partitionSet σ n i →
      ∃ t ∈ partitionSet σ n i, seqEditDist s t = 1) := by
  refine ⟨?_, ?_⟩
  · intro s hs t ht hne
    by_contra hlt
    have hcard := card_neighborhood_one_inter_partitionSet σ n i s
    simp only [hs, ↓reduceIte] at hcard
    have hsub : ({s, t} : Finset (Fin (n + 1) → α)) ⊆
        neighborhood (n + 1) 1 s ∩ partitionSet σ n i := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨self_mem_neighborhood x, hs⟩
      · exact Finset.mem_inter.mpr ⟨mem_neighborhood_iff.mpr (by omega), ht⟩
    have h2 : 2 ≤ (neighborhood (n + 1) 1 s ∩ partitionSet σ n i).card := by
      calc 2 = ({s, t} : Finset (Fin (n + 1) → α)).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
  · intro s hs
    have hcard := card_neighborhood_one_inter_partitionSet σ n i s
    simp only [hs, ↓reduceIte] at hcard
    have hne : (neighborhood (n + 1) 1 s ∩ partitionSet σ n i).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨t, ht⟩ := hne
    obtain ⟨htN, htB⟩ := Finset.mem_inter.mp ht
    rw [mem_neighborhood_iff] at htN
    have hst_ne : s ≠ t := fun h ↦ hs (h ▸ htB)
    have hpos : 0 < seqEditDist s t := by
      by_contra h0
      exact hst_ne (seqEditDist_eq_zero_iff.mp (by omega))
    exact ⟨t, htB, by omega⟩

end OptimalConstruction

/-! ### Concrete intended-domain non-vacuity witnesses (DNA alphabet `Fin 4`) -/

section ConcreteWitnesses

/-- Concrete intended-domain witness matching the paper's DNA example (`Σ = {A, C, G, T} = Fin 4`,
`n = 2`, Section 4.3 lines 845–848): `B_2^1` (`i = 0`) has size `4`, contains `AA, CC, GG, TT`,
excludes `AC`, has `|N_2^1(AC) ∩ B_2^1| = 2`, is `(1, 1)`-guaranteed, and induces a `(3, 5)`-LSB
bucketing function `f^2_{B_2^1}`. -/
theorem dna_len2_partitionSet_witness :
    let σ : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := finCongr (Fintype.card_fin 4)
    let B := partitionSet σ 1 ⟨0, by decide⟩
    B.card = 4 ∧
    (![(0 : Fin 4), 0] ∈ B ∧ ![(1 : Fin 4), 1] ∈ B ∧
      ![(2 : Fin 4), 2] ∈ B ∧ ![(3 : Fin 4), 3] ∈ B) ∧
    ![(0 : Fin 4), 1] ∉ B ∧
    (neighborhood 2 1 ![(0 : Fin 4), 1] ∩ B).card = 2 ∧
    IsGuaranteed B 1 1 ∧
    IsLSB (neighborhoodBucketing B 2) 3 5 := by
  intro σ B
  have hmem : ∀ s : Fin 2 → Fin 4, s ∈ B ↔ backwardScanIndex σ s = ⟨0, by decide⟩ :=
    fun s ↦ mem_partitionSet_iff_backwardScanIndex σ s ⟨0, by decide⟩
  have h01 : ![(0 : Fin 4), 1] ∉ B := by
    rw [hmem]
    decide
  refine ⟨card_partitionSet σ 1 ⟨0, by decide⟩,
    ⟨(hmem _).mpr (by decide), (hmem _).mpr (by decide),
      (hmem _).mpr (by decide), (hmem _).mpr (by decide)⟩,
    h01, ?_, partitionSet_isGuaranteed σ 1 ⟨0, by decide⟩,
    isLSB_three_five_of_one_one (partitionSet_isGuaranteed σ 1 ⟨0, by decide⟩)⟩
  have h := card_neighborhood_one_inter_partitionSet σ 1 ⟨0, by decide⟩ ![(0 : Fin 4), 1]
  have h01' : ![(0 : Fin 4), 1] ∉ partitionSet σ 1 ⟨0, by decide⟩ := h01
  simpa only [h01', ↓reduceIte] using h

/-- Concrete intended-domain witness matching the paper's DNA example (`Σ = {A, C, G, T} = Fin 4`,
`n = 3`, Section 4.3 lines 849–850): `B_3^1` (`i = 0`) has size `16`, contains `AAA` and `CGT`,
is `(1, 1)`-guaranteed, and induces a `(3, 5)`-LSB bucketing function `f^2_{B_3^1}`. -/
theorem dna_len3_partitionSet_witness :
    let σ : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := finCongr (Fintype.card_fin 4)
    let B := partitionSet σ 2 ⟨0, by decide⟩
    B.card = 16 ∧
    ![(0 : Fin 4), 0, 0] ∈ B ∧
    ![(1 : Fin 4), 2, 3] ∈ B ∧
    ![(0 : Fin 4), 0, 1] ∉ B ∧
    IsGuaranteed B 1 1 ∧
    IsLSB (neighborhoodBucketing B 2) 3 5 := by
  intro σ B
  have hmem : ∀ s : Fin 3 → Fin 4, s ∈ B ↔ backwardScanIndex σ s = ⟨0, by decide⟩ :=
    fun s ↦ mem_partitionSet_iff_backwardScanIndex σ s ⟨0, by decide⟩
  refine ⟨card_partitionSet σ 2 ⟨0, by decide⟩,
    (hmem _).mpr (by decide), (hmem _).mpr (by decide),
    by rw [hmem]; decide,
    partitionSet_isGuaranteed σ 2 ⟨0, by decide⟩,
    isLSB_three_five_of_one_one (partitionSet_isGuaranteed σ 2 ⟨0, by decide⟩)⟩

end ConcreteWitnesses

end Papers.arxiv_2206_03097
