module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Tong, Jian Xu, Shao-Lun Huang, "An
   Information-theoretic Method for Collaborative Distributed Learning with Limited
   Communication", arXiv:2205.06515 (v1), https://arxiv.org/abs/2205.06515. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2205_06515.Defs

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Partition-Based Eigenvalue Allocation and Algorithm 1 Global Optimality

This module formalizes the second half of Section III of Xinyi Tong, Jian Xu, and Shao-Lun Huang,
*"An Information-theoretic Method for Collaborative Distributed Learning with Limited
Communication"* (`arXiv:2205.06515v1`) under standard Lean axioms, covering Theorem 6
(`\label{thm:wsd}`), eq. (24) (`\label{eq:asd}`), Algorithm 1 (`\label{alg:1}`), the Bell number
search-space cardinality $B_k$, and the top-$k$ eigenvector reduction remark of Section III.

## Main declarations

- Zero-padded block weight API: `antitone_paddedBlockWeights`, `paddedBlockWeights_nonneg`,
  `partitionPermObjective_paddedBlockWeights_eq_split`.
- Theorem 6 (`\label{thm:wsd}`) and eq. (24) (`\label{eq:asd}`): `partitionPermObjective_refl_le`,
  `partitionPermObjective_paddedBlockWeights_refl_le`, `discreteScalarEPR_comp_perm_le`.
- Standard ($1$-th) set partitions (Definition 8) and Bell number identity:
  `IsMthPartition.pairwiseDisjoint_of_one`, `equivFinpartition_allSetPartitions`,
  `card_allSetPartitions_eq_bell`, `card_allSetPartitions_zero`, `card_allSetPartitions_one`,
  `card_allSetPartitions_two`, `card_allSetPartitions_two_lt_self_pow`.
- Algorithm 1 (`\label{alg:1}`) global discrete optimality and Section III top-$k$ reduction:
  `exists_setPartition_le_discreteScalarEPR`, `exists_allocation_of_setPartition`,
  `exists_top_k_allocation_le_discreteScalarEPR`, `algorithm1_global_optimality`.
-/

public section

noncomputable section

open Finset

namespace Papers.arxiv_2205_06515

/-! ### Zero-padded block weights and Theorem 6 (`\label{thm:wsd}`, eq. (24)) -/

section Theorem6Rearrangement

/-- When $n_i \ge 0$ for all $i$ and the block sample weights $j \mapsto \sum_{i \in t_j} n_i$ are
sorted in nonincreasing order (`Antitone`), the zero-padded weight vector
`paddedBlockWeights n t` is `Antitone` across all $d$ coordinates. -/
theorem antitone_paddedBlockWeights {k r d : ℕ} {n : Fin k → ℝ} (hn : ∀ i, 0 ≤ n i)
    {t : Fin r → Finset (Fin k)} (ht : Antitone (fun j : Fin r ↦ ∑ i ∈ t j, n i)) :
    Antitone (paddedBlockWeights n t : Fin d → ℝ) := by
  intro j₁ j₂ hj₁₂
  by_cases h₂ : j₂.val < r
  · have h₁ : j₁.val < r := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hj₁₂) h₂
    rw [paddedBlockWeights_of_lt n t h₁, paddedBlockWeights_of_lt n t h₂]
    exact ht (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hj₁₂))
  · rw [paddedBlockWeights_of_ge n t (not_lt.mp h₂)]
    by_cases h₁ : j₁.val < r
    · rw [paddedBlockWeights_of_lt n t h₁]
      exact Finset.sum_nonneg fun i _ ↦ hn i
    · rw [paddedBlockWeights_of_ge n t (not_lt.mp h₁)]

/-- Every entry of `paddedBlockWeights n t` is nonnegative when $n_i \ge 0$. -/
theorem paddedBlockWeights_nonneg {k r d : ℕ} {n : Fin k → ℝ} (hn : ∀ i, 0 ≤ n i)
    (t : Fin r → Finset (Fin k)) (j : Fin d) :
    0 ≤ paddedBlockWeights n t j := by
  rw [paddedBlockWeights_def]
  split_ifs with h
  · exact Finset.sum_nonneg fun i _ ↦ hn i
  · exact le_rfl

/-- Splitting `partitionPermObjective` with `paddedBlockWeights` into the active partition blocks
$j < r$ and the unallocated eigenvalue tail $j \ge r$ (eq. (24), `\label{eq:asd}`):
$$\sum_{j < r} \frac{\lambda_{\sigma(j)}}{n_0 + \sum_{i \in t_j} n_i} +
\sum_{j \ge r} \frac{\lambda_{\sigma(j)}}{n_0}.$$ -/
theorem partitionPermObjective_paddedBlockWeights_eq_split {k r d : ℕ} (lam : Fin d → ℝ)
    (n₀ : ℝ) (n : Fin k → ℝ) (t : Fin r → Finset (Fin k)) (σ : Equiv.Perm (Fin d)) :
    partitionPermObjective lam n₀ (paddedBlockWeights n t) σ =
      (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < r),
        lam (σ j) / (n₀ + paddedBlockWeights n t j)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ j.val < r),
        lam (σ j) / n₀) := by
  rw [partitionPermObjective_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d ↦ j.val < r)]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hge : r ≤ j.val := not_lt.mp (Finset.mem_filter.mp hj).2
  rw [paddedBlockWeights_of_ge n t hge, add_zero]

/-- **Theorem 6 (`\label{thm:wsd}`)**: When the eigenvalues
$\lambda_0 \ge \lambda_1 \ge \dots \ge \lambda_{d-1}$ and the nonnegative block sample weights
$w_0 \ge w_1 \ge \dots \ge w_{d-1} \ge 0$ are sorted in nonincreasing order and $n_0 > 0$, the
identity permutation $\sigma = 1$ ($\lambda_i^* = \lambda_i$) globally minimizes
`partitionPermObjective lam n₀ w σ` (eq. (24), `\label{eq:asd}`) over all permutations
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\, d)$. -/
theorem partitionPermObjective_refl_le {d : ℕ} {lam : Fin d → ℝ} (hlam : Antitone lam)
    {n₀ : ℝ} (hn₀ : 0 < n₀) {w : Fin d → ℝ} (hw_anti : Antitone w) (hw_nonneg : ∀ j, 0 ≤ w j)
    (σ : Equiv.Perm (Fin d)) :
    partitionPermObjective lam n₀ w (Equiv.refl (Fin d)) ≤
      partitionPermObjective lam n₀ w σ := by
  simp only [partitionPermObjective_def, Equiv.refl_apply, div_eq_mul_inv]
  have h_inv_mono : Monotone (fun j : Fin d ↦ (n₀ + w j)⁻¹) := by
    intro j₁ j₂ hj₁₂
    have hpos₂ : 0 < n₀ + w j₂ := add_pos_of_pos_of_nonneg hn₀ (hw_nonneg j₂)
    exact inv_anti₀ hpos₂ (add_le_add_right (hw_anti hj₁₂) n₀)
  exact (hlam.antivary h_inv_mono).sum_mul_le_sum_comp_perm_mul

/-- Specialization of **Theorem 6 (`\label{thm:wsd}`)** to `paddedBlockWeights`: when the
eigenvalues $\lambda$ and the partition block sample weights $j \mapsto \sum_{i \in t_j} n_i$ are
sorted in nonincreasing order, the identity permutation $\lambda_i^* = \lambda_i$ globally
minimizes eq. (24) (`\label{eq:asd}`) over all permutations
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\, d)$. -/
theorem partitionPermObjective_paddedBlockWeights_refl_le {k r d : ℕ} {lam : Fin d → ℝ}
    (hlam : Antitone lam) {n₀ : ℝ} (hn₀ : 0 < n₀) {n : Fin k → ℝ} (hn : ∀ i, 0 ≤ n i)
    {t : Fin r → Finset (Fin k)} (ht : Antitone (fun j : Fin r ↦ ∑ i ∈ t j, n i))
    (σ : Equiv.Perm (Fin d)) :
    partitionPermObjective lam n₀ (paddedBlockWeights n t) (Equiv.refl (Fin d)) ≤
      partitionPermObjective lam n₀ (paddedBlockWeights n t) σ :=
  partitionPermObjective_refl_le hlam hn₀ (antitone_paddedBlockWeights hn ht)
    (paddedBlockWeights_nonneg hn t) σ

/-- Reindexing any node-to-eigenvector allocation $c : \mathrm{Fin}\, k \to \mathrm{Fin}\, d$ by a
permutation $\tau \in \mathrm{Perm}(\mathrm{Fin}\, d)$ that sorts the fiber sample weights into
nonincreasing order $w_{\tau(0)} \ge w_{\tau(1)} \ge \dots \ge w_{\tau(d-1)}$ weakly decreases
`discreteScalarEPR` (Theorem 6, `\label{thm:wsd}`):
$$\mathrm{discreteScalarEPR}(\lambda, n_0, n, \tau^{-1} \circ c) \le
\mathrm{discreteScalarEPR}(\lambda, n_0, n, c).$$ -/
theorem discreteScalarEPR_comp_perm_le {d k : ℕ} {lam : Fin d → ℝ} (hlam : Antitone lam)
    {n₀ : ℝ} (hn₀ : 0 < n₀) {n : Fin k → ℝ} (hn : ∀ i, 0 ≤ n i)
    (c : Fin k → Fin d) (τ : Equiv.Perm (Fin d))
    (hsort : Antitone (fun j : Fin d ↦
      ∑ i ∈ Finset.univ.filter (fun i ↦ c i = τ j), n i)) :
    discreteScalarEPR lam n₀ n (fun i ↦ τ.symm (c i)) ≤
      discreteScalarEPR lam n₀ n c := by
  set w : Fin d → ℝ := fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ c i = τ j), n i
  have hw_nonneg : ∀ j, 0 ≤ w j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hn i
  have hLHS :
      discreteScalarEPR lam n₀ n (fun i ↦ τ.symm (c i)) =
        partitionPermObjective lam n₀ w (Equiv.refl (Fin d)) := by
    simp only [discreteScalarEPR_def, partitionPermObjective_def, Equiv.refl_apply, w]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext i
    simp [Equiv.symm_apply_eq]
  have hRHS :
      discreteScalarEPR lam n₀ n c = partitionPermObjective lam n₀ w τ := by
    simp only [discreteScalarEPR_def, partitionPermObjective_def, w]
    exact (Equiv.sum_comp τ (fun j ↦ lam j /
      (n₀ + ∑ i ∈ Finset.univ.filter (fun i ↦ c i = j), n i))).symm
  rw [hLHS, hRHS]
  exact partitionPermObjective_refl_le hlam hn₀ hsort hw_nonneg τ

end Theorem6Rearrangement

/-! ### Standard ($1$-th) set partitions and Bell number complexity (Algorithm 1) -/

section SetPartitionsAndBell

/-- A standard ($1$-th) partition of $T$ in Definition 8 has pairwise disjoint nonempty blocks
whose union is $T$. -/
theorem IsMthPartition.pairwiseDisjoint_of_one {T : Type*} [Fintype T] [DecidableEq T]
    {𝒯 : Finset (Finset T)} (h : IsMthPartition 1 𝒯) :
    (𝒯 : Set (Finset T)).PairwiseDisjoint id := by
  intro A hA B hB hAB
  rw [Function.onFun, id, id, Finset.disjoint_left]
  intro t htA htB
  have hsub : ({A, B} : Finset (Finset T)) ⊆ 𝒯.filter (fun C ↦ t ∈ C) := by
    intro C hC
    rw [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hA, htA⟩
    · exact Finset.mem_filter.mpr ⟨hB, htB⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hAB, h.card_filter_mem_eq t] at hcard
  omega

/-- Every standard ($1$-th) partition of a finite type $T$ has at most $|T|$ blocks. -/
private theorem isMthPartition_card_le_of_one {T : Type*} [Fintype T] [DecidableEq T]
    {𝒯 : Finset (Finset T)} (h : IsMthPartition 1 𝒯) :
    𝒯.card ≤ Fintype.card T := by
  have hle : 𝒯.card ≤ ∑ A ∈ 𝒯, A.card := by
    calc 𝒯.card
      _ = ∑ _A ∈ 𝒯, 1 := by simp
      _ ≤ ∑ A ∈ 𝒯, A.card := by
        refine Finset.sum_le_sum fun A hA ↦ ?_
        have hne : A ≠ ∅ := fun hEmpty ↦ h.empty_notMem (hEmpty ▸ hA)
        exact Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have hsum : ∑ A ∈ 𝒯, A.card = Fintype.card T := by
    have hcard := Finset.card_biUnion (s := 𝒯) (t := id) h.pairwiseDisjoint_of_one
    rw [h.biUnion_eq_univ, Finset.card_univ] at hcard
    exact hcard.symm
  exact hsum ▸ hle

private lemma sup_id_eq_biUnion {α : Type*} [DecidableEq α] (s : Finset (Finset α)) :
    s.sup id = s.biUnion id := by
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    simp [Finset.sup_insert, Finset.biUnion_insert, ih]

/-- Canonical equivalence between the Algorithm 1 (`\label{alg:1}`) search space
`allSetPartitions k` of standard ($1$-th) partitions of $\mathrm{Fin}\, k$ (Definition 8) and
Mathlib's `Finpartition (Finset.univ : Finset (Fin k))`. -/
def equivFinpartition_allSetPartitions (k : ℕ) :
    {𝒯 : Finset (Finset (Fin k)) // 𝒯 ∈ allSetPartitions k} ≃
      Finpartition (Finset.univ : Finset (Fin k)) where
  toFun x :=
    have hx : IsMthPartition 1 x.1 := (mem_allSetPartitions_iff x.1).mp x.2
    { parts := x.1
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr hx.pairwiseDisjoint_of_one
      sup_parts := by
        rw [sup_id_eq_biUnion]
        exact hx.biUnion_eq_univ
      bot_notMem := hx.empty_notMem }
  invFun P :=
    ⟨P.parts, (mem_allSetPartitions_iff P.parts).mpr
      { empty_notMem := P.bot_notMem
        biUnion_eq_univ := by
          rw [← sup_id_eq_biUnion]
          exact P.sup_parts
        card_filter_mem_eq := fun t ↦ by
          obtain ⟨A, hA, htA⟩ := P.exists_mem (Finset.mem_univ t)
          have hfilt : P.parts.filter (fun B ↦ t ∈ B) = {A} := by
            ext B
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hB, htB⟩
              by_contra hBA
              exact Finset.disjoint_left.mp (P.disjoint hB hA hBA) htB htA
            · rintro rfl
              exact ⟨hA, htA⟩
          rw [hfilt, Finset.card_singleton] }⟩
  left_inv x := Subtype.ext rfl
  right_inv P := Finpartition.ext rfl

private lemma card_finpartition_eq_bell {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, ∀ s : Finset α, s.card = n → Fintype.card (Finpartition s) = n.bell
  | 0, s, hs => by
    have hse : s = ∅ := Finset.card_eq_zero.mp hs
    subst hse
    change Fintype.card (Finpartition (⊥ : Finset α)) = (0 : ℕ).bell
    rw [Fintype.card_unique, Nat.bell_zero]
  | n + 1, s, hs => by
    have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, has⟩ := hsne
    let t : Finset α := s.erase a
    have hat : a ∉ t := Finset.notMem_erase a s
    have hst : insert a t = s := Finset.insert_erase has
    have htcard : t.card = n := by
      have h1 : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem has
      change (s.erase a).card = n
      omega
    have hsub_disj : ∀ S : Finset α, S ⊆ t → Disjoint (t \ S) (insert a S) := by
      intro S hSt
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_insert] at hx'
      rcases hx' with rfl | hxS
      · exact hat hx.1
      · exact hx.2 hxS
    have hsub_union : ∀ S : Finset α, S ⊆ t → (t \ S) ⊔ insert a S = s := by
      intro S hSt
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, ← hst]
      by_cases hxa : x = a
      · subst hxa; simp
      · by_cases hxS : x ∈ S
        · simp [hxS, hSt hxS]
        · simp [hxa, hxS]
    let e : Finpartition s ≃ Σ S : {S : Finset α // S ⊆ t}, Finpartition (t \ S.1) :=
      { toFun := fun P ↦
          let S : Finset α := (P.part a).erase a
          have hSt : S ⊆ t := by
            intro x hx
            rw [Finset.mem_erase] at hx
            exact Finset.mem_erase.mpr ⟨hx.1, P.le (P.part_mem.mpr has) hx.2⟩
          ⟨⟨S, hSt⟩,
            { parts := P.parts.erase (P.part a)
              supIndep := P.supIndep.subset (Finset.erase_subset _ _)
              sup_parts := by
                ext x
                rw [sup_id_eq_biUnion, Finset.mem_biUnion, Finset.mem_sdiff]
                constructor
                · rintro ⟨B, hB, hxB⟩
                  rw [Finset.mem_erase] at hB
                  have hx_not_pa : x ∉ P.part a := fun hxa ↦
                    Finset.disjoint_left.mp (P.disjoint hB.2 (P.part_mem.mpr has) hB.1) hxB hxa
                  have hx_ne_a : x ≠ a := fun hxa ↦
                    hx_not_pa (hxa.symm ▸ P.mem_part_self.mpr has)
                  have hxs : x ∈ s := P.le hB.2 hxB
                  exact ⟨Finset.mem_erase.mpr ⟨hx_ne_a, hxs⟩,
                    fun hxS ↦ hx_not_pa (Finset.mem_of_mem_erase hxS)⟩
                · rintro ⟨hxt, hxnotS⟩
                  have hxs : x ∈ s := Finset.mem_of_mem_erase hxt
                  have hx_ne_a : x ≠ a := (Finset.mem_erase.mp hxt).1
                  refine ⟨P.part x, Finset.mem_erase.mpr ⟨?_, P.part_mem.mpr hxs⟩,
                    P.mem_part_self.mpr hxs⟩
                  intro hEq
                  have hx_pa : x ∈ P.part a := hEq ▸ P.mem_part_self.mpr hxs
                  exact hxnotS (Finset.mem_erase.mpr ⟨hx_ne_a, hx_pa⟩)
              bot_notMem := fun h ↦ P.bot_notMem (Finset.mem_of_mem_erase h) }⟩
        invFun := fun ⟨⟨S, hSt⟩, Q⟩ ↦
          Q.extend (Finset.insert_ne_empty a S) (hsub_disj S hSt) (hsub_union S hSt)
        left_inv := fun P ↦ by
          apply Finpartition.ext
          change insert (insert a ((P.part a).erase a)) (P.parts.erase (P.part a)) = P.parts
          rw [Finset.insert_erase (P.mem_part_self.mpr has),
            Finset.insert_erase (P.part_mem.mpr has)]
        right_inv := fun ⟨⟨S, hSt⟩, Q⟩ ↦ by
          have haS : a ∉ S := fun haS ↦ hat (hSt haS)
          let P := Q.extend (Finset.insert_ne_empty a S) (hsub_disj S hSt) (hsub_union S hSt)
          have hmem : insert a S ∈ P.parts := Finset.mem_insert_self _ _
          have hpa : P.part a = insert a S :=
            P.part_eq_of_mem hmem (Finset.mem_insert_self a S)
          have hnotQ : insert a S ∉ Q.parts := fun hQ ↦
            have ha_tS : a ∈ t \ S := Q.le hQ (Finset.mem_insert_self a S)
            hat (Finset.mem_sdiff.mp ha_tS).1
          have hS_eq : (P.part a).erase a = S := by
            rw [hpa, Finset.erase_insert haS]
          have hparts : P.parts.erase (P.part a) = Q.parts := by
            change (insert (insert a S) Q.parts).erase (P.part a) = Q.parts
            rw [hpa, Finset.erase_insert hnotQ]
          refine Sigma.ext (Subtype.ext hS_eq) ?_
          have hsub : ∀ {A B : Finset α} (hAB : A = B) (P₁ : Finpartition A) (P₂ : Finpartition B),
              P₁.parts = P₂.parts → HEq P₁ P₂ := by
            rintro A _ rfl P₁ P₂ h
            exact heq_of_eq (Finpartition.ext h)
          exact hsub (congrArg (fun U ↦ t \ U) hS_eq) _ Q hparts }
    let : Fintype {S : Finset α // S ⊆ t} :=
      Fintype.ofEquiv t.powerset (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset)
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hsum1 : ∑ S : {S : Finset α // S ⊆ t}, Fintype.card (Finpartition (t \ S.1)) =
        ∑ S ∈ t.powerset, (n - S.card).bell := by
      rw [← Finset.sum_coe_sort t.powerset (fun S ↦ (n - S.card).bell)]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_powerset.symm) _ _ ?_
      intro ⟨S, hSt⟩
      have hcard : (t \ S).card = n - S.card := by
        rw [Finset.card_sdiff_of_subset hSt, htcard]
      exact card_finpartition_eq_bell (n - S.card) (t \ S) hcard
    rw [hsum1, Nat.bell_succ]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := t.powerset) (t := Finset.Iic n)
      (g := Finset.card) (f := fun S ↦ (n - S.card).bell)
      (fun S hS ↦ Finset.mem_Iic.mpr (htcard ▸ Finset.card_le_card (Finset.mem_powerset.mp hS)))
    rw [← hfib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hfilt : t.powerset.filter (fun S ↦ S.card = i) = t.powersetCard i := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]),
      Finset.sum_const, hfilt, Finset.card_powersetCard, htcard, smul_eq_mul]

/-- Exact Bell-number cardinality of the Algorithm 1 (`\label{alg:1}`) partition search space
$\mathcal{Q}$: $|\mathcal{Q}| = B_k = \mathrm{Nat.bell}\, k$. -/
theorem card_allSetPartitions_eq_bell (k : ℕ) :
    (allSetPartitions k).card = Nat.bell k := by
  calc (allSetPartitions k).card
    _ = Fintype.card {𝒯 : Finset (Finset (Fin k)) // 𝒯 ∈ allSetPartitions k} :=
      (Fintype.card_coe (allSetPartitions k)).symm
    _ = Fintype.card (Finpartition (Finset.univ : Finset (Fin k))) :=
      Fintype.card_congr (equivFinpartition_allSetPartitions k)
    _ = Nat.bell k :=
      card_finpartition_eq_bell k (Finset.univ : Finset (Fin k)) (Finset.card_fin k)

/-- The Bell number for $k = 0$ is $B_0 = 1$ (the empty partition $\emptyset$). -/
theorem card_allSetPartitions_zero : (allSetPartitions 0).card = 1 := by
  rw [card_allSetPartitions_eq_bell]
  exact Nat.bell_zero

/-- The Bell number for $k = 1$ is $B_1 = 1$ (the single partition $\{\{1\}\}$). -/
theorem card_allSetPartitions_one : (allSetPartitions 1).card = 1 := by
  rw [card_allSetPartitions_eq_bell]
  exact Nat.bell_one

/-- The Bell number for $k = 2$ is $B_2 = 2$, corresponding to the two strategies
$\{\{1\}, \{2\}\}$ and $\{\{1, 2\}\}$ of Proposition 5. -/
theorem card_allSetPartitions_two : (allSetPartitions 2).card = 2 := by
  rw [card_allSetPartitions_eq_bell]
  exact Nat.bell_two

/-- For $k = 2$, the partition search complexity $B_2 = 2$ of Algorithm 1 (`\label{alg:1}`) is
strictly smaller than the brute-force allocation complexity $k^k = 2^2 = 4$. -/
theorem card_allSetPartitions_two_lt_self_pow : (allSetPartitions 2).card < 2 ^ 2 := by
  rw [card_allSetPartitions_two]
  norm_num

end SetPartitionsAndBell

/-! ### Algorithm 1 (`\label{alg:1}`) global discrete optimality and top-$k$ reduction -/

section Algorithm1Optimality

/-- Every embedding `e : Fin r ↪ Fin d` with `r ≤ d` extends to a permutation
`σ : Equiv.Perm (Fin d)` agreeing with `e` on `Fin.castLE hrd`. -/
private theorem exists_perm_extending_embedding {r d : ℕ} (hrd : r ≤ d) (e : Fin r ↪ Fin d) :
    ∃ σ : Equiv.Perm (Fin d), ∀ q : Fin r, σ (Fin.castLE hrd q) = e q := by
  let S₁ : Finset (Fin d) := Finset.univ.image (Fin.castLE hrd)
  let S₂ : Finset (Fin d) := Finset.univ.image e
  have hcard₁ : S₁.card = r := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hrd), Finset.card_fin]
  have hcard₂ : S₂.card = r := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_fin]
  have hcomp_card : Fintype.card {l : Fin d // l ∉ S₁} = Fintype.card {l : Fin d // l ∉ S₂} := by
    have h1 : Fintype.card {l : Fin d // l ∉ S₁} = (Finset.univ \ S₁).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext l
      simp
    have h2 : Fintype.card {l : Fin d // l ∉ S₂} = (Finset.univ \ S₂).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext l
      simp
    rw [h1, h2, Finset.card_sdiff, Finset.card_sdiff]
    simp [hcard₁, hcard₂]
  let eComp : {l : Fin d // l ∉ S₁} ≃ {l : Fin d // l ∉ S₂} :=
    Fintype.equivOfCardEq hcomp_card
  have hmemS₁ : ∀ l : Fin d, l ∈ S₁ ↔ l.val < r := by
    intro l
    simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, rfl⟩
      exact q.isLt
    · intro hlt
      exact ⟨⟨l.val, hlt⟩, Fin.ext rfl⟩
  let f : Fin d → Fin d := fun l ↦
    if h : l.val < r then e ⟨l.val, h⟩
    else (eComp ⟨l, fun hmem ↦ h ((hmemS₁ l).mp hmem)⟩).1
  have hf_inj : Function.Injective f := by
    intro l₁ l₂ hEq
    dsimp only [f] at hEq
    by_cases h₁ : l₁.val < r <;> by_cases h₂ : l₂.val < r
    · simp only [h₁, h₂, ↓reduceDIte] at hEq
      exact Fin.ext (Fin.mk.inj (e.injective hEq))
    · simp only [h₁, h₂, ↓reduceDIte] at hEq
      exfalso
      have hmem : e ⟨l₁.val, h₁⟩ ∈ S₂ :=
        Finset.mem_image.mpr ⟨⟨l₁.val, h₁⟩, Finset.mem_univ _, rfl⟩
      rw [hEq] at hmem
      exact (eComp ⟨l₂, fun hm ↦ h₂ ((hmemS₁ l₂).mp hm)⟩).2 hmem
    · simp only [h₁, h₂, ↓reduceDIte] at hEq
      exfalso
      have hmem : e ⟨l₂.val, h₂⟩ ∈ S₂ :=
        Finset.mem_image.mpr ⟨⟨l₂.val, h₂⟩, Finset.mem_univ _, rfl⟩
      rw [← hEq] at hmem
      exact (eComp ⟨l₁, fun hm ↦ h₁ ((hmemS₁ l₁).mp hm)⟩).2 hmem
    · simp only [h₁, h₂, ↓reduceDIte] at hEq
      have hsub := eComp.injective (Subtype.ext hEq)
      exact congr_arg Subtype.val hsub
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun q ↦ ?_⟩
  simp only [Equiv.ofBijective_apply, f, Fin.val_castLE, q.isLt, ↓reduceDIte, Fin.eta]

/-- **Algorithm 1 (`\label{alg:1}`) global discrete optimality (lower bound)**: for antitone
eigenvalues $\lambda_0 \ge \dots \ge \lambda_{d-1}$, $n_0 > 0$, $n_i \ge 0$, and any discrete
eigenvector allocation $c : \mathrm{Fin}\, k \to \mathrm{Fin}\, d$, the fibers of $c$ induce a
standard set partition $\mathcal{T} \in \mathrm{allSetPartitions}\, k$ with
$r = |\mathcal{T}| \le \min(k, d)$ and a weight-sorted enumeration
$t : \mathrm{Fin}\, r \to \mathrm{Finset}\, (\mathrm{Fin}\, k)$ of $\mathcal{T}$ whose
identity-permutation EPR objective (eq. (24), `\label{eq:asd}`) is at most
`discreteScalarEPR lam n₀ n c`. -/
theorem exists_setPartition_le_discreteScalarEPR {d k : ℕ} {lam : Fin d → ℝ}
    (hlam : Antitone lam) {n₀ : ℝ} {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i)
    (c : Fin k → Fin d) :
    ∃ (𝒯 : Finset (Finset (Fin k))) (t : Fin 𝒯.card → Finset (Fin k)),
      𝒯 ∈ allSetPartitions k ∧ 𝒯.card ≤ k ∧ 𝒯.card ≤ d ∧
      Function.Injective t ∧ (∀ A, A ∈ 𝒯 ↔ ∃ q, t q = A) ∧
      Antitone (fun q : Fin 𝒯.card ↦ ∑ i ∈ t q, n i) ∧
      partitionPermObjective lam n₀ (paddedBlockWeights n t) (Equiv.refl (Fin d)) ≤
        discreteScalarEPR lam n₀ n c := by
  let S : Finset (Fin d) := Finset.univ.image c
  let fiber : Fin d → Finset (Fin k) := fun j ↦ Finset.univ.filter (fun i ↦ c i = j)
  have hfiber_ne : ∀ j ∈ S, (fiber j).Nonempty := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hfiber_inj : Set.InjOn fiber S := by
    intro j₁ hj₁ j₂ hj₂ hEq
    obtain ⟨i, hi₁⟩ := hfiber_ne j₁ hj₁
    have hi₂ : i ∈ fiber j₂ := hEq ▸ hi₁
    exact (Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2
  let 𝒯 : Finset (Finset (Fin k)) := S.image fiber
  have h𝒯_card_eq : 𝒯.card = S.card := Finset.card_image_of_injOn hfiber_inj
  have h𝒯_mem : 𝒯 ∈ allSetPartitions k := by
    rw [mem_allSetPartitions_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro hEmpty
      obtain ⟨j, hjS, hEq⟩ := Finset.mem_image.mp hEmpty
      obtain ⟨i, hi⟩ := hfiber_ne j hjS
      rw [hEq] at hi
      exact Finset.notMem_empty i hi
    · ext i
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      refine ⟨fiber (c i), ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      exact Finset.mem_image.mpr ⟨c i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩
    · intro i
      have hfilt : 𝒯.filter (fun A ↦ i ∈ A) = {fiber (c i)} := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hA𝒯, hiA⟩
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA𝒯
          have hcj : c i = j := (Finset.mem_filter.mp hiA).2
          rw [hcj]
        · rintro rfl
          refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
          exact Finset.mem_image.mpr ⟨c i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩
      rw [hfilt, Finset.card_singleton]
  have hrk : 𝒯.card ≤ k := by
    rw [h𝒯_card_eq]
    calc S.card
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Finset.card_fin k
  have hrd : 𝒯.card ≤ d := by
    rw [h𝒯_card_eq]
    calc S.card
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ S
      _ = d := Finset.card_fin d
  let eS : Fin 𝒯.card ≃ {j : Fin d // j ∈ S} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, h𝒯_card_eq])).symm
  let e₀ : Fin 𝒯.card ↪ Fin d :=
    ⟨fun q ↦ (eS q).1, fun q₁ q₂ h ↦ eS.injective (Subtype.ext h)⟩
  have he₀ : ∀ q, e₀ q = (eS q).1 := fun _ ↦ rfl
  let t₀ : Fin 𝒯.card → Finset (Fin k) := fun q ↦ fiber (e₀ q)
  let w₀ : Fin 𝒯.card → ℝ := fun q ↦ ∑ i ∈ t₀ q, n i
  let τ : Equiv.Perm (Fin 𝒯.card) := Tuple.sort (fun q : Fin 𝒯.card ↦ -(w₀ q))
  have hτ_anti : Antitone (fun q : Fin 𝒯.card ↦ w₀ (τ q)) := by
    intro q₁ q₂ hq
    have hmono := Tuple.monotone_sort (fun q : Fin 𝒯.card ↦ -(w₀ q)) hq
    dsimp only [Function.comp_apply] at hmono
    linarith
  let t : Fin 𝒯.card → Finset (Fin k) := fun q ↦ t₀ (τ q)
  have ht_inj : Function.Injective t := by
    intro q₁ q₂ hEq
    have heq : e₀ (τ q₁) = e₀ (τ q₂) :=
      hfiber_inj (eS (τ q₁)).2 (eS (τ q₂)).2 hEq
    exact τ.injective (e₀.injective heq)
  have ht_surj : ∀ A, A ∈ 𝒯 ↔ ∃ q, t q = A := by
    intro A
    constructor
    · intro hA
      obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hA
      refine ⟨τ.symm (eS.symm ⟨j, hjS⟩), ?_⟩
      simp [t, t₀, he₀]
    · rintro ⟨q, rfl⟩
      exact Finset.mem_image.mpr ⟨e₀ (τ q), (eS (τ q)).2, rfl⟩
  let e' : Fin 𝒯.card ↪ Fin d := τ.toEmbedding.trans e₀
  obtain ⟨σ, hσ⟩ := exists_perm_extending_embedding hrd e'
  have hweight : ∀ j : Fin d,
      (∑ i ∈ fiber (σ j), n i) = paddedBlockWeights n t j := by
    intro j
    by_cases hj : j.val < 𝒯.card
    · rw [paddedBlockWeights_of_lt n t hj]
      let q : Fin 𝒯.card := ⟨j.val, hj⟩
      have hσj : σ j = e₀ (τ q) := by
        simpa [e', q] using hσ q
      rw [hσj]
    · rw [paddedBlockWeights_of_ge n t (not_lt.mp hj)]
      have hnotS : σ j ∉ S := by
        intro hmem
        let q : Fin 𝒯.card := τ.symm (eS.symm ⟨σ j, hmem⟩)
        have hEq : σ (Fin.castLE hrd q) = σ j := by
          rw [hσ q]
          simp [e', he₀, q]
        have hjEq := σ.injective hEq
        have hval : q.val = j.val := by simpa using congr_arg Fin.val hjEq
        exact hj (hval ▸ q.isLt)
      have hfilt : fiber (σ j) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ hnotS ?_
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
      rw [hfilt, Finset.sum_empty]
  have hdisc_eq :
      discreteScalarEPR lam n₀ n c =
        partitionPermObjective lam n₀ (paddedBlockWeights n t) σ := by
    rw [discreteScalarEPR_def, partitionPermObjective_def, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hweight j]
  refine ⟨𝒯, t, h𝒯_mem, hrk, hrd, ht_inj, ht_surj, hτ_anti, ?_⟩
  rw [hdisc_eq]
  exact partitionPermObjective_paddedBlockWeights_refl_le hlam hn₀ hn hτ_anti σ

/-- **Algorithm 1 (`\label{alg:1}`) realizability (upper bound)**: every standard set partition
$\mathcal{T} \in \mathrm{allSetPartitions}\, k$ enumerated by a bijection
$t : \mathrm{Fin}\, r \to \mathrm{Finset}\, (\mathrm{Fin}\, k)$ onto $\mathcal{T}$ with $r \le d$
is realized by an explicit allocation $c : \mathrm{Fin}\, k \to \mathrm{Fin}\, d$ taking values in
$\{j \in \mathrm{Fin}\, d \mid j < \min(k, d)\}$ whose discrete EPR equals the identity-permutation
objective of `paddedBlockWeights n t`. -/
theorem exists_allocation_of_setPartition {d k r : ℕ} (lam : Fin d → ℝ) (n₀ : ℝ)
    (n : Fin k → ℝ) {𝒯 : Finset (Finset (Fin k))} (h𝒯 : 𝒯 ∈ allSetPartitions k)
    {t : Fin r → Finset (Fin k)} (ht_inj : Function.Injective t)
    (ht_surj : ∀ A, A ∈ 𝒯 ↔ ∃ q, t q = A) (hrd : r ≤ d) :
    ∃ c : Fin k → Fin d,
      (∀ i, (c i).val < min k d) ∧
      discreteScalarEPR lam n₀ n c =
        partitionPermObjective lam n₀ (paddedBlockWeights n t) (Equiv.refl (Fin d)) := by
  have hP : IsMthPartition 1 𝒯 := (mem_allSetPartitions_iff 𝒯).mp h𝒯
  have h𝒯_eq_img : 𝒯 = Finset.univ.image t := by
    ext A
    rw [ht_surj A, Finset.mem_image]
    simp
  have hrk : r ≤ k := by
    have hcard : r = 𝒯.card := by
      rw [h𝒯_eq_img, Finset.card_image_of_injective _ ht_inj, Finset.card_fin]
    rw [hcard]
    simpa [Fintype.card_fin] using isMthPartition_card_le_of_one hP
  have hq_ex : ∀ i : Fin k, ∃ q : Fin r, i ∈ t q := by
    intro i
    have hi : i ∈ 𝒯.biUnion id := by
      rw [hP.biUnion_eq_univ]
      exact Finset.mem_univ i
    obtain ⟨A, hA𝒯, hiA⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨q, rfl⟩ := (ht_surj A).mp hA𝒯
    exact ⟨q, hiA⟩
  let qOf : Fin k → Fin r := fun i ↦ Classical.choose (hq_ex i)
  have hqOf_mem : ∀ i : Fin k, i ∈ t (qOf i) := fun i ↦ Classical.choose_spec (hq_ex i)
  have hqOf_iff : ∀ (i : Fin k) (q : Fin r), qOf i = q ↔ i ∈ t q := by
    intro i q
    constructor
    · rintro rfl
      exact hqOf_mem i
    · intro hiq
      by_contra hne
      have hne_set : t (qOf i) ≠ t q := fun hEq ↦ hne (ht_inj hEq)
      have hmem₁ : t (qOf i) ∈ 𝒯 := (ht_surj _).mpr ⟨qOf i, rfl⟩
      have hmem₂ : t q ∈ 𝒯 := (ht_surj _).mpr ⟨q, rfl⟩
      exact Finset.disjoint_left.mp (hP.pairwiseDisjoint_of_one hmem₁ hmem₂ hne_set)
        (hqOf_mem i) hiq
  let c : Fin k → Fin d := fun i ↦ Fin.castLE hrd (qOf i)
  refine ⟨c, ?_, ?_⟩
  · intro i
    have hlt : (qOf i).val < r := (qOf i).isLt
    exact lt_of_lt_of_le hlt (le_min hrk hrd)
  · rw [discreteScalarEPR_def, partitionPermObjective_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Equiv.refl_apply]
    congr 2
    by_cases hj : j.val < r
    · rw [paddedBlockWeights_of_lt n t hj]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c, Fin.ext_iff, Fin.val_castLE]
      rw [← hqOf_iff i ⟨j.val, hj⟩, Fin.ext_iff]
    · rw [paddedBlockWeights_of_ge n t (not_lt.mp hj)]
      have hfilt : Finset.univ.filter (fun i : Fin k ↦ c i = j) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun i _ hEq ↦ hj ?_
        have hval : (qOf i).val = j.val := by simpa [c] using congr_arg Fin.val hEq
        exact hval ▸ (qOf i).isLt
      rw [hfilt, Finset.sum_empty]

/-- **Section III top-$k$ reduction remark**: for antitone eigenvalues
$\lambda_0 \ge \dots \ge \lambda_{d-1}$, $n_0 > 0$, and $n_i \ge 0$, every discrete eigenvector
allocation $c : \mathrm{Fin}\, k \to \mathrm{Fin}\, d$ is dominated by an allocation
$c' : \mathrm{Fin}\, k \to \mathrm{Fin}\, d$ using only the top $k$ eigenvectors
(`∀ i, (c' i).val < k`). -/
theorem exists_top_k_allocation_le_discreteScalarEPR {d k : ℕ} {lam : Fin d → ℝ}
    (hlam : Antitone lam) {n₀ : ℝ} {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i)
    (c : Fin k → Fin d) :
    ∃ c' : Fin k → Fin d,
      (∀ i, (c' i).val < k) ∧
      discreteScalarEPR lam n₀ n c' ≤ discreteScalarEPR lam n₀ n c := by
  obtain ⟨𝒯, t, h𝒯, _, hrd, ht_inj, ht_surj, _, hle⟩ :=
    exists_setPartition_le_discreteScalarEPR hlam hn₀ hn c
  obtain ⟨c', hc'_lt, hc'_eq⟩ :=
    exists_allocation_of_setPartition lam n₀ n h𝒯 ht_inj ht_surj hrd
  exact ⟨c', fun i ↦ lt_of_lt_of_le (hc'_lt i) (min_le_left k d), hc'_eq ▸ hle⟩

/-- **Algorithm 1 (`\label{alg:1}`) global discrete optimality**: for `0 < d`, antitone eigenvalues
$\lambda_0 \ge \dots \ge \lambda_{d-1}$, $n_0 > 0$, and $n_i \ge 0$, there exist a standard set
partition $\mathcal{T}^\star \in \mathrm{allSetPartitions}\, k$ with at most $\min(k, d)$ blocks,
a weight-sorted bijection $t^\star : \mathrm{Fin}\, |\mathcal{T}^\star| \to \mathcal{T}^\star$,
and a top-$\min(k, d)$ allocation $c^\star : \mathrm{Fin}\, k \to \mathrm{Fin}\, d$ realizing
`paddedBlockWeights n tStar` such that $c^\star$ minimizes `discreteScalarEPR lam n₀ n` over all
allocations $\mathrm{Fin}\, k \to \mathrm{Fin}\, d$ and $\mathcal{T}^\star$ minimizes the
identity-permutation partition objective over all standard set partitions of size $r \le d$. -/
theorem algorithm1_global_optimality {d k : ℕ} (hd : 0 < d) {lam : Fin d → ℝ}
    (hlam : Antitone lam) {n₀ : ℝ} {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) :
    ∃ (𝒯Star : Finset (Finset (Fin k))) (tStar : Fin 𝒯Star.card → Finset (Fin k))
      (cStar : Fin k → Fin d),
      𝒯Star ∈ allSetPartitions k ∧
      𝒯Star.card ≤ min k d ∧
      Function.Injective tStar ∧
      (∀ A, A ∈ 𝒯Star ↔ ∃ q, tStar q = A) ∧
      Antitone (fun q : Fin 𝒯Star.card ↦ ∑ i ∈ tStar q, n i) ∧
      (∀ i, (cStar i).val < min k d) ∧
      discreteScalarEPR lam n₀ n cStar =
        partitionPermObjective lam n₀ (paddedBlockWeights n tStar) (Equiv.refl (Fin d)) ∧
      (∀ c : Fin k → Fin d,
        discreteScalarEPR lam n₀ n cStar ≤ discreteScalarEPR lam n₀ n c) ∧
      (∀ (𝒯 : Finset (Finset (Fin k))) {r : ℕ} (t : Fin r → Finset (Fin k)),
        𝒯 ∈ allSetPartitions k → Function.Injective t → (∀ A, A ∈ 𝒯 ↔ ∃ q, t q = A) →
        r ≤ d →
        partitionPermObjective lam n₀ (paddedBlockWeights n tStar) (Equiv.refl (Fin d)) ≤
          partitionPermObjective lam n₀ (paddedBlockWeights n t) (Equiv.refl (Fin d))) := by
  have huniv : (Finset.univ : Finset (Fin k → Fin d)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨c₀, _, hc₀_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin k → Fin d))
      (fun c ↦ discreteScalarEPR lam n₀ n c) huniv
  obtain ⟨𝒯Star, tStar, h𝒯Star, hcard_k, hcard_d, htStar_inj, htStar_surj, htStar_anti, hle_c₀⟩ :=
    exists_setPartition_le_discreteScalarEPR hlam hn₀ hn c₀
  obtain ⟨cStar, hcStar_lt, hcStar_eq⟩ :=
    exists_allocation_of_setPartition lam n₀ n h𝒯Star htStar_inj htStar_surj hcard_d
  refine ⟨𝒯Star, tStar, cStar, h𝒯Star, le_min hcard_k hcard_d, htStar_inj, htStar_surj,
    htStar_anti, hcStar_lt, hcStar_eq, ?_, ?_⟩
  · intro c
    exact hcStar_eq.trans_le (hle_c₀.trans (hc₀_min c (Finset.mem_univ c)))
  · intro 𝒯 r t h𝒯 ht_inj ht_surj hrd
    obtain ⟨c, _, hc_eq⟩ := exists_allocation_of_setPartition lam n₀ n h𝒯 ht_inj ht_surj hrd
    exact hle_c₀.trans ((hc₀_min c (Finset.mem_univ c)).trans_eq hc_eq)

end Algorithm1Optimality

end Papers.arxiv_2205_06515
