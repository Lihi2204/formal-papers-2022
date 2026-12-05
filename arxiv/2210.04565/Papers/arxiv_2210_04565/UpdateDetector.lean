module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz, "Data
   Synchronization: A Complete Theoretical Solution for Filesystems", arXiv:2210.04565 (v1),
   https://arxiv.org/abs/2210.04565. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2210_04565.CanonicalSet

import Mathlib.Data.Set.Finite.Lattice

/-!
# State-Based and Command-Based Update Detectors

This module formalizes Section 4.3 (Propositions 6 and 7) of Elod P. Csirmaz and Laszlo Csirmaz,
*Data Synchronization: A Complete Theoretical Solution for Filesystems* (`arXiv:2210.04565v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.04565».stateDiffNodes`, `Papers.«arxiv-2210.04565».stateDiffCmds`,
  `Papers.«arxiv-2210.04565».prop6_state_update_detector`: the state-based update detector (`A*`)
  constructed from the original and modified filesystems.
- `Papers.«arxiv-2210.04565».cmdUpdateListStep`, `Papers.«arxiv-2210.04565».cmdUpdateSet`,
  `Papers.«arxiv-2210.04565».cmdUpdateSet_eq_stateDiffCmds`,
  `Papers.«arxiv-2210.04565».prop7_cmd_update_detector`: the command-based update detector
  constructed by left-to-right folding over an executable command sequence.

## Source correspondence

- `prop:6` (`data-sync.tex:991-999`): `stateDiffNodes`, `stateDiffCmds`, `mem_stateDiffCmds`,
  `prop6_state_update_detector`.
- `prop:7` (`data-sync.tex:1055-1065`): `cmdUpdateListStep`, `cmdUpdateSet`,
  `cmdUpdateSet_eq_stateDiffCmds`, `prop7_cmd_update_detector`.
-/

namespace Papers.arxiv_2210_04565

public section

variable {N F : Type*} (ns : Namespace N)

/-! ### 1. State-Based Update Detector (`prop:6`) -/

/-- The finite set of nodes on which two filesystems `Φ` and `Φ₁` have distinct values. -/
noncomputable def stateDiffNodes (Φ Φ₁ : Filesystem ns F) : Finset N := by
  classical
  have hsub : {n : N | Φ.val n ≠ Φ₁.val n} ⊆
      {n : N | Φ.val n ≠ .empty} ∪ {n : N | Φ₁.val n ≠ .empty} := by
    intro n hn
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hn (hnot.1.trans hnot.2.symm)
  exact ((Φ.finite_support.union Φ₁.finite_support).subset hsub).toFinset

@[simp] theorem mem_stateDiffNodes {Φ Φ₁ : Filesystem ns F} {n : N} :
    n ∈ stateDiffNodes ns Φ Φ₁ ↔ Φ.val n ≠ Φ₁.val n := by
  classical
  simp [stateDiffNodes]

/-- The command set recording every node where `Φ` and `Φ₁` differ as `⟨n, Φ(n), Φ₁(n)⟩`. -/
noncomputable def stateDiffCmds (Φ Φ₁ : Filesystem ns F) : Finset (Cmd N F) := by
  classical
  exact (stateDiffNodes ns Φ Φ₁).image (fun n ↦ ⟨n, Φ.val n, Φ₁.val n⟩)

@[simp] theorem mem_stateDiffCmds {Φ Φ₁ : Filesystem ns F} {σ : Cmd N F} :
    σ ∈ stateDiffCmds ns Φ Φ₁ ↔
      Φ.val σ.node ≠ Φ₁.val σ.node ∧ σ.pre = Φ.val σ.node ∧ σ.post = Φ₁.val σ.node := by
  classical
  simp only [stateDiffCmds, Finset.mem_image, mem_stateDiffNodes]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨hn, rfl, rfl⟩
  · rintro ⟨hn, hpre, hpost⟩
    refine ⟨σ.node, hn, ?_⟩
    cases σ
    simp_all

private theorem stateDiffCmds_nonNull (Φ Φ₁ : Filesystem ns F) :
    ∀ σ ∈ stateDiffCmds ns Φ Φ₁, ¬ σ.IsNull := by
  intro σ hσ hnull
  rw [Cmd.isNull_def] at hnull
  obtain ⟨hne, hpre, hpost⟩ := (mem_stateDiffCmds ns).mp hσ
  exact hne (hpre.symm.trans (hnull.trans hpost))

private theorem stateDiffCmds_node_inj (Φ Φ₁ : Filesystem ns F) :
    ∀ σ ∈ stateDiffCmds ns Φ Φ₁, ∀ τ ∈ stateDiffCmds ns Φ Φ₁, σ.node = τ.node → σ = τ := by
  intro σ hσ τ hτ hnode
  obtain ⟨_, hσpre, hσpost⟩ := (mem_stateDiffCmds ns).mp hσ
  obtain ⟨_, hτpre, hτpost⟩ := (mem_stateDiffCmds ns).mp hτ
  cases σ
  cases τ
  simp only at hnode hσpre hσpost hτpre hτpost
  simp [hnode, hσpre, hσpost, hτpre, hτpost]

private noncomputable def prefixVal (Φ Φ₁ : Filesystem ns F) (α : List (Cmd N F))
    (i : Nat) (k : N) : NodeVal F := by
  classical
  exact if ∃ σ ∈ α.take i, σ.node = k then Φ₁.val k else Φ.val k

private theorem prefixVal_zero (Φ Φ₁ : Filesystem ns F) (α : List (Cmd N F)) (k : N) :
    prefixVal ns Φ Φ₁ α 0 k = Φ.val k := by
  classical
  simp [prefixVal]

private theorem prefixVal_mem_take {Φ Φ₁ : Filesystem ns F} {α : List (Cmd N F)}
    {i : Nat} {k : N} (h : ∃ σ ∈ α.take i, σ.node = k) :
    prefixVal ns Φ Φ₁ α i k = Φ₁.val k := by
  classical
  simp [prefixVal, h]

private theorem prefixVal_not_mem_take {Φ Φ₁ : Filesystem ns F} {α : List (Cmd N F)}
    {i : Nat} {k : N} (h : ¬ ∃ σ ∈ α.take i, σ.node = k) :
    prefixVal ns Φ Φ₁ α i k = Φ.val k := by
  classical
  simp [prefixVal, h]

private theorem prefixVal_finite_support {Φ Φ₁ : Filesystem ns F} (α : List (Cmd N F))
    (i : Nat) : {k : N | prefixVal ns Φ Φ₁ α i k ≠ .empty}.Finite := by
  classical
  have hsub : {k : N | prefixVal ns Φ Φ₁ α i k ≠ .empty} ⊆
      {k : N | Φ.val k ≠ .empty} ∪ {k : N | Φ₁.val k ≠ .empty} := by
    intro k hk
    simp only [Set.mem_ofPred_eq, prefixVal] at hk
    split_ifs at hk with h
    · exact Set.mem_union_right _ hk
    · exact Set.mem_union_left _ hk
  exact (Φ.finite_support.union Φ₁.finite_support).subset hsub

private theorem mem_take_iff_exists_idx {α : List (Cmd N F)} {i : Nat} {k : N} :
    (∃ σ ∈ α.take i, σ.node = k) ↔ ∃ j, ∃ (_ : j < i) (_ : j < α.length), α[j].node = k := by
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hσ
    simp only [List.length_take] at hj
    refine ⟨j, (Nat.lt_min.mp hj).1, (Nat.lt_min.mp hj).2, ?_⟩
    simp [List.getElem_take]
  · rintro ⟨j, hji, hjl, hjk⟩
    have hj : j < (α.take i).length := by simp [List.length_take, hji, hjl]
    refine ⟨(α.take i)[j], List.getElem_mem hj, ?_⟩
    simpa [List.getElem_take] using hjk

private theorem prefixVal_tree_prop {Φ Φ₁ : Filesystem ns F} {α : List (Cmd N F)}
    (hhon : HonorsExecOrder ns α)
    (hvals : ∀ σ ∈ α, σ.pre = Φ.val σ.node ∧ σ.post = Φ₁.val σ.node)
    (hdiff : ∀ k, Φ.val k ≠ Φ₁.val k → ∃ σ ∈ α, σ.node = k)
    (i : Nat) ⦃p c : N⦄ (hpc : ns.parent c = some p)
    (hc : prefixVal ns Φ Φ₁ α i c ≠ .empty) :
    prefixVal ns Φ Φ₁ α i p = .dir := by
  classical
  rw [honorsExecOrder_def] at hhon
  by_cases hp : ∃ σ ∈ α.take i, σ.node = p <;> by_cases hc_mem : ∃ τ ∈ α.take i, τ.node = c
  · rw [prefixVal_mem_take ns hc_mem] at hc
    rw [prefixVal_mem_take ns hp]
    exact Φ₁.tree_prop hpc hc
  · rw [prefixVal_not_mem_take ns hc_mem] at hc
    rw [prefixVal_mem_take ns hp]
    by_cases hc1 : Φ₁.val c = .empty
    · by_contra hp1
      obtain ⟨j₁, hj₁i, hj₁l, hj₁p⟩ := mem_take_iff_exists_idx.mp hp
      have hp_dir : Φ.val p = .dir := Φ.tree_prop hpc hc
      have hc_diff : Φ.val c ≠ Φ₁.val c := by rw [hc1]; exact hc
      obtain ⟨τ, hτ, hτc⟩ := hdiff c hc_diff
      obtain ⟨j₂, hj₂l, rfl⟩ := List.mem_iff_getElem.mp hτ
      have hj₂_ge : i ≤ j₂ := by
        by_contra hj₂_lt
        exact hc_mem (mem_take_iff_exists_idx.mpr ⟨j₂, Nat.lt_of_not_le hj₂_lt, hj₂l, hτc⟩)
      obtain ⟨hτpre, hτpost⟩ := hvals α[j₂] (List.getElem_mem hj₂l)
      obtain ⟨hσpre, hσpost⟩ := hvals α[j₁] (List.getElem_mem hj₁l)
      have hexec : ExecOrder ns α[j₂] α[j₁] := by
        rw [execOrder_def]
        refine Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hτc, hj₁p]; exact hpc
        · rw [hτpre]
          cases h' : Φ.val α[j₂].node with
          | empty => exact (hc (hτc ▸ h')).elim
          | file _ => simp
          | dir => simp
        · simp [hτpost, hτc, hc1]
        · simp [hσpre, hj₁p, hp_dir]
        · rw [hσpost, hj₁p]
          cases h' : Φ₁.val p with
          | empty => simp
          | file _ => simp
          | dir => exact (hp1 h').elim
      have hlt := hhon hj₂l hj₁l hexec
      omega
    · exact Φ₁.tree_prop hpc hc1
  · rw [prefixVal_mem_take ns hc_mem] at hc
    rw [prefixVal_not_mem_take ns hp]
    by_cases hc0 : Φ.val c = .empty
    · by_contra hp0
      obtain ⟨j₁, hj₁i, hj₁l, hj₁c⟩ := mem_take_iff_exists_idx.mp hc_mem
      have hp1_dir : Φ₁.val p = .dir := Φ₁.tree_prop hpc hc
      have hp_diff : Φ.val p ≠ Φ₁.val p := by rw [hp1_dir]; exact hp0
      obtain ⟨σ, hσ, hσp⟩ := hdiff p hp_diff
      obtain ⟨j₂, hj₂l, rfl⟩ := List.mem_iff_getElem.mp hσ
      have hj₂_ge : i ≤ j₂ := by
        by_contra hj₂_lt
        exact hp (mem_take_iff_exists_idx.mpr ⟨j₂, Nat.lt_of_not_le hj₂_lt, hj₂l, hσp⟩)
      obtain ⟨hσpre, hσpost⟩ := hvals α[j₂] (List.getElem_mem hj₂l)
      obtain ⟨hτpre, hτpost⟩ := hvals α[j₁] (List.getElem_mem hj₁l)
      have hexec : ExecOrder ns α[j₂] α[j₁] := by
        rw [execOrder_def]
        refine Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hj₁c, hσp]; exact hpc
        · rw [hσpre, hσp]
          cases h' : Φ.val p with
          | empty => simp
          | file _ => simp
          | dir => exact (hp0 h').elim
        · simp [hσpost, hσp, hp1_dir]
        · simp [hτpre, hj₁c, hc0]
        · rw [hτpost, hj₁c]
          cases h' : Φ₁.val c with
          | empty => exact (hc h').elim
          | file _ => simp
          | dir => simp
      have hlt := hhon hj₂l hj₁l hexec
      omega
    · exact Φ.tree_prop hpc hc0
  · rw [prefixVal_not_mem_take ns hc_mem] at hc
    rw [prefixVal_not_mem_take ns hp]
    exact Φ.tree_prop hpc hc

private noncomputable def prefixFS {Φ Φ₁ : Filesystem ns F} {α : List (Cmd N F)}
    (hhon : HonorsExecOrder ns α)
    (hvals : ∀ σ ∈ α, σ.pre = Φ.val σ.node ∧ σ.post = Φ₁.val σ.node)
    (hdiff : ∀ k, Φ.val k ≠ Φ₁.val k → ∃ σ ∈ α, σ.node = k)
    (i : Nat) : Filesystem ns F :=
  ⟨prefixVal ns Φ Φ₁ α i,
    prefixVal_tree_prop ns hhon hvals hdiff i,
    prefixVal_finite_support ns α i⟩

private theorem prefixFS_step {Φ Φ₁ : Filesystem ns F} {α : List (Cmd N F)}
    (hhon : HonorsExecOrder ns α) (hnodup : (α.map Cmd.node).Nodup)
    (hvals : ∀ σ ∈ α, σ.pre = Φ.val σ.node ∧ σ.post = Φ₁.val σ.node)
    (hdiff : ∀ k, Φ.val k ≠ Φ₁.val k → ∃ σ ∈ α, σ.node = k)
    {i : Nat} (hi : i < α.length) :
    applyCmd ns α[i] (prefixFS ns hhon hvals hdiff i) =
      some (prefixFS ns hhon hvals hdiff (i + 1)) := by
  classical
  let Φi := prefixFS ns hhon hvals hdiff i
  let Φi1 := prefixFS ns hhon hvals hdiff (i + 1)
  have hnot_pre : ¬ ∃ σ ∈ α.take i, σ.node = α[i].node := by
    intro h
    obtain ⟨j, hji, hjl, hjeq⟩ := mem_take_iff_exists_idx.mp h
    have hi_m : i < (α.map Cmd.node).length := by simpa using hi
    have hj_m : j < (α.map Cmd.node).length := by simpa using hjl
    have hmap : (α.map Cmd.node)[j]'hj_m = (α.map Cmd.node)[i]'hi_m := by simpa using hjeq
    have hji_eq := (List.Nodup.getElem_inj_iff hnodup).mp hmap
    omega
  have hmem_succ : ∃ σ ∈ α.take (i + 1), σ.node = α[i].node := by
    refine ⟨α[i], ?_, rfl⟩
    rw [List.take_succ_eq_append_getElem hi]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have htake_ne : ∀ k ≠ α[i].node,
      (∃ σ ∈ α.take (i + 1), σ.node = k) ↔ (∃ σ ∈ α.take i, σ.node = k) := by
    intro k hne
    rw [List.take_succ_eq_append_getElem hi]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨σ, hσ | rfl, rfl⟩
      · exact ⟨σ, hσ, rfl⟩
      · exact (hne rfl).elim
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ, Or.inl hσ, rfl⟩
  obtain ⟨hpre, hpost⟩ := hvals α[i] (List.getElem_mem hi)
  have hval_i : Φi.val α[i].node = α[i].pre := by
    dsimp only [Φi, prefixFS]
    rw [prefixVal_not_mem_take ns hnot_pre, hpre]
  have hval_i1_self : Φi1.val α[i].node = α[i].post := by
    dsimp only [Φi1, prefixFS]
    rw [prefixVal_mem_take ns hmem_succ, hpost]
  have hval_i1_ne : ∀ k ≠ α[i].node, Φi1.val k = Φi.val k := by
    intro k hk
    dsimp only [Φi, Φi1, prefixFS]
    by_cases hmem : ∃ σ ∈ α.take i, σ.node = k
    · rw [prefixVal_mem_take ns ((htake_ne k hk).mpr hmem), prefixVal_mem_take ns hmem]
    · rw [prefixVal_not_mem_take ns (mt (htake_ne k hk).mp hmem), prefixVal_not_mem_take ns hmem]
  rw [applyCmd_eq_some_iff]
  refine ⟨(Cmd.applicable_def ns α[i] Φi).mpr ⟨hval_i, fun p c hpc hc ↦ ?_⟩,
    hval_i1_self, hval_i1_ne⟩
  have hc1 : Φi1.val c ≠ .empty := by
    rcases hc with ⟨rfl, hc0⟩ | ⟨hcn, hc0⟩
    · rwa [hval_i1_self]
    · rwa [hval_i1_ne c hcn]
  have hp1 : Φi1.val p = .dir := Φi1.tree_prop hpc hc1
  by_cases hpn : p = α[i].node
  · subst hpn
    exact Or.inl ⟨rfl, by rw [← hval_i1_self, hp1]⟩
  · exact Or.inr ⟨hpn, by rw [← hval_i1_ne p hpn, hp1]⟩

/-- State-based update detector: the set `A* = { ⟨n, Φ(n), Φ₁(n)⟩ | Φ(n) ≠ Φ₁(n) }` is a
canonical command set and transforms `Φ` into `Φ₁`. -/
theorem prop6_state_update_detector (Φ Φ₁ : Filesystem ns F) :
    IsCanonicalSet ns (stateDiffCmds ns Φ Φ₁) ∧
      applySet ns (stateDiffCmds ns Φ Φ₁) Φ = some Φ₁ := by
  classical
  let A := stateDiffCmds ns Φ Φ₁
  let α := execSort ns A
  have hnn : ∀ σ ∈ α, ¬ σ.IsNull := fun σ hσ ↦
    stateDiffCmds_nonNull ns Φ Φ₁ σ ((mem_execSort ns).mp hσ)
  have hnodup : (α.map Cmd.node).Nodup :=
    execSort_map_node_nodup ns (stateDiffCmds_node_inj ns Φ Φ₁)
  have hhon : HonorsExecOrder ns α := execSort_honors ns A
  have hvals : ∀ σ ∈ α, σ.pre = Φ.val σ.node ∧ σ.post = Φ₁.val σ.node := by
    intro σ hσ
    exact ((mem_stateDiffCmds ns).mp ((mem_execSort ns).mp hσ)).2
  have hdiff : ∀ k, Φ.val k ≠ Φ₁.val k → ∃ σ ∈ α, σ.node = k := by
    intro k hk
    refine ⟨⟨k, Φ.val k, Φ₁.val k⟩, (mem_execSort ns).mpr ?_, rfl⟩
    exact (mem_stateDiffCmds ns).mpr ⟨hk, rfl, rfl⟩
  have hrun : ∀ i, i ≤ α.length →
      applySeq ns (α.take i) Φ = some (prefixFS ns hhon hvals hdiff i) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [List.take_zero, applySeq_nil, Option.some.injEq]
      apply Filesystem.ext
      intro k
      exact (prefixVal_zero ns Φ Φ₁ α k).symm
    | succ i ih =>
      intro hi1
      have hi : i < α.length := hi1
      rw [List.take_succ_eq_append_getElem hi, applySeq_append, ih (Nat.le_of_lt hi),
        Option.bind_some, applySeq_singleton]
      exact prefixFS_step ns hhon hnodup hvals hdiff hi
  have hseq_end : applySeq ns α Φ = some Φ₁ := by
    have h1 := hrun α.length (Nat.le_refl _)
    rw [List.take_length] at h1
    have heq : prefixFS ns hhon hvals hdiff α.length = Φ₁ := by
      apply Filesystem.ext
      intro k
      dsimp only [prefixFS]
      by_cases hmem : ∃ σ ∈ α, σ.node = k
      · exact prefixVal_mem_take ns (by simpa using hmem)
      · have hnot : ¬ ∃ σ ∈ α.take α.length, σ.node = k := by simpa using hmem
        rw [prefixVal_not_mem_take ns hnot]
        by_contra hne
        exact hmem (hdiff k hne)
    rwa [heq] at h1
  have hnb : NonBreaking ns α := (nonBreaking_iff_exists_some ns α).mpr ⟨Φ, Φ₁, hseq_end⟩
  have hcan_seq : IsCanonicalSeq ns α := (isCanonicalSeq_def ns α).mpr ⟨hnn, hnodup, hnb⟩
  have hset_eq : α.toFinset = A := by
    ext σ
    simp only [List.mem_toFinset, α, mem_execSort, A]
  have hcan_set : IsCanonicalSet ns A := by
    rw [← hset_eq]
    exact isCanonicalSet_of_isCanonicalSeq ns hcan_seq
  refine ⟨hcan_set, ?_⟩
  rw [applySet_def]
  exact hseq_end

/-! ### 2. Command-Based Update Detector (`prop:7`) -/

/-- One left-to-right accumulation step of the command-based update detector: if `acc` already
holds a command `τ` on `σ.node`, replace `τ` with the composition `⟨σ.node, τ.pre, σ.post⟩`;
otherwise prepend `σ`. -/
def cmdUpdateListStep [DecidableEq N] (acc : List (Cmd N F)) (σ : Cmd N F) : List (Cmd N F) :=
  match acc.find? (fun τ ↦ τ.node == σ.node) with
  | none => σ :: acc
  | some τ => ⟨σ.node, τ.pre, σ.post⟩ :: acc.filter (fun ω ↦ ω.node != σ.node)

theorem cmdUpdateListStep_def [DecidableEq N] :
    (cmdUpdateListStep : List (Cmd N F) → Cmd N F → List (Cmd N F)) = fun acc σ ↦
      match acc.find? (fun τ ↦ τ.node == σ.node) with
      | none => σ :: acc
      | some τ => ⟨σ.node, τ.pre, σ.post⟩ :: acc.filter (fun ω ↦ ω.node != σ.node) := by
  rfl

@[simp] theorem cmdUpdateListStep_apply [DecidableEq N]
    (acc : List (Cmd N F)) (σ : Cmd N F) :
    cmdUpdateListStep acc σ =
      match acc.find? (fun τ ↦ τ.node == σ.node) with
      | none => σ :: acc
      | some τ => ⟨σ.node, τ.pre, σ.post⟩ :: acc.filter (fun ω ↦ ω.node != σ.node) := by
  rfl

/-- Command-based update detector: folds left-to-right over `α`, composing commands on each node
and deleting resulting null commands. -/
def cmdUpdateSet [DecidableEq N] [DecidableEq F] (α : List (Cmd N F)) : Finset (Cmd N F) :=
  ((α.foldl cmdUpdateListStep []).filter (fun σ ↦ decide (σ.pre ≠ σ.post))).toFinset

theorem cmdUpdateSet_def [DecidableEq N] [DecidableEq F] :
    (cmdUpdateSet : List (Cmd N F) → Finset (Cmd N F)) = fun α ↦
      ((α.foldl cmdUpdateListStep []).filter (fun σ ↦ decide (σ.pre ≠ σ.post))).toFinset := by
  rfl

@[simp] theorem cmdUpdateSet_apply [DecidableEq N] [DecidableEq F] (α : List (Cmd N F)) :
    cmdUpdateSet α =
      ((α.foldl cmdUpdateListStep []).filter (fun σ ↦ decide (σ.pre ≠ σ.post))).toFinset := by
  rfl

theorem mem_cmdUpdateSet [DecidableEq N] [DecidableEq F]
    (α : List (Cmd N F)) (σ : Cmd N F) :
    σ ∈ cmdUpdateSet α ↔ σ ∈ α.foldl cmdUpdateListStep [] ∧ σ.pre ≠ σ.post := by
  simp [cmdUpdateSet_apply]

private def CmdAccumInv {N F : Type*} {ns : Namespace N}
    (Φ₀ Φ : Filesystem ns F) (acc : List (Cmd N F)) : Prop :=
  (acc.map Cmd.node).Nodup ∧
  (∀ τ ∈ acc, τ.pre = Φ₀.val τ.node ∧ τ.post = Φ.val τ.node) ∧
  (∀ k : N, Φ₀.val k ≠ Φ.val k → ∃ τ ∈ acc, τ.node = k)

private theorem cmdAccumInv_step [DecidableEq N] {Φ₀ Φ Φ' : Filesystem ns F}
    {acc : List (Cmd N F)} {σ : Cmd N F}
    (hinv : CmdAccumInv Φ₀ Φ acc) (hσ : applyCmd ns σ Φ = some Φ') :
    CmdAccumInv Φ₀ Φ' (cmdUpdateListStep acc σ) := by
  obtain ⟨hnodup, hvals, hdiff⟩ := hinv
  have hpre : Φ.val σ.node = σ.pre := Cmd.applicable_pre ns (applyCmd_applicable ns hσ)
  have hpost : Φ'.val σ.node = σ.post := applyCmd_val_self ns hσ
  have hne : ∀ k ≠ σ.node, Φ'.val k = Φ.val k := fun k hk ↦ applyCmd_val_ne ns hσ hk
  rw [cmdUpdateListStep_apply]
  cases hfind : acc.find? (fun τ ↦ τ.node == σ.node) with
  | none =>
    have hnot : ∀ τ ∈ acc, τ.node ≠ σ.node := by
      intro τ hτ heq
      have h1 := List.find?_eq_none.mp hfind τ hτ
      simp [heq] at h1
    have hσ_pre0 : σ.pre = Φ₀.val σ.node := by
      rw [← hpre]
      by_contra hne0
      obtain ⟨τ, hτ, hτn⟩ := hdiff σ.node (Ne.symm hne0)
      exact hnot τ hτ hτn
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
      exact ⟨fun τ hτ heq ↦ hnot τ hτ heq, hnodup⟩
    · intro ω hω
      rcases List.mem_cons.mp hω with rfl | hω_acc
      · exact ⟨hσ_pre0, hpost.symm⟩
      · obtain ⟨h1, h2⟩ := hvals ω hω_acc
        exact ⟨h1, h2.trans (hne ω.node (hnot ω hω_acc)).symm⟩
    · intro k hk
      by_cases hkn : k = σ.node
      · exact ⟨σ, List.mem_cons_self, hkn.symm⟩
      · rw [hne k hkn] at hk
        obtain ⟨τ, hτ, hτn⟩ := hdiff k hk
        exact ⟨τ, List.mem_cons_of_mem σ hτ, hτn⟩
  | some τ =>
    have hτ_mem : τ ∈ acc := List.mem_of_find?_eq_some hfind
    have hτ_node : τ.node = σ.node := by simpa using List.find?_some hfind
    obtain ⟨hτpre, _⟩ := hvals τ hτ_mem
    have hfilt_nd : ((acc.filter (fun ω ↦ ω.node != σ.node)).map Cmd.node).Nodup := by
      have hsub : List.Sublist ((acc.filter (fun ω ↦ ω.node != σ.node)).map Cmd.node)
          (acc.map Cmd.node) := (List.filter_sublist).map Cmd.node
      exact hnodup.sublist hsub
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, List.nodup_cons, List.mem_map, List.mem_filter,
        bne_iff_ne, ne_eq, not_exists, not_and]
      exact ⟨fun ω ⟨_, hneω⟩ heq ↦ hneω heq, hfilt_nd⟩
    · intro ω hω
      rcases List.mem_cons.mp hω with rfl | hω_filt
      · exact ⟨hτpre.trans (congrArg Φ₀.val hτ_node), hpost.symm⟩
      · rw [List.mem_filter, bne_iff_ne, ne_eq] at hω_filt
        obtain ⟨h1, h2⟩ := hvals ω hω_filt.1
        exact ⟨h1, h2.trans (hne ω.node hω_filt.2).symm⟩
    · intro k hk
      by_cases hkn : k = σ.node
      · exact ⟨⟨σ.node, τ.pre, σ.post⟩, List.mem_cons_self, hkn.symm⟩
      · rw [hne k hkn] at hk
        obtain ⟨ω, hω, hωn⟩ := hdiff k hk
        refine ⟨ω, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hω, ?_⟩), hωn⟩
        simp [bne_iff_ne, hωn, hkn]

private theorem cmdAccumInv_foldl [DecidableEq N] {Φ₀ : Filesystem ns F} :
    ∀ (α : List (Cmd N F)) (acc : List (Cmd N F)) (Φ Φ₁ : Filesystem ns F),
      CmdAccumInv Φ₀ Φ acc → applySeq ns α Φ = some Φ₁ →
      CmdAccumInv Φ₀ Φ₁ (α.foldl cmdUpdateListStep acc) := by
  intro α
  induction α with
  | nil =>
    intro acc Φ Φ₁ hinv hseq
    simp only [applySeq_nil, Option.some.injEq] at hseq
    subst hseq
    simpa using hinv
  | cons σ rest ih =>
    intro acc Φ Φ₁ hinv hseq
    simp only [applySeq_cons, Option.bind_eq_some_iff] at hseq
    obtain ⟨Φ', hσ, hrest⟩ := hseq
    exact ih (cmdUpdateListStep acc σ) Φ' Φ₁ (cmdAccumInv_step ns hinv hσ) hrest

/-- The command-based update detector computes the exact same command set as the state-based
update detector on any executable sequence `α`. -/
theorem cmdUpdateSet_eq_stateDiffCmds [DecidableEq N] [DecidableEq F]
    {α : List (Cmd N F)} {Φ Φ₁ : Filesystem ns F} (h : applySeq ns α Φ = some Φ₁) :
    cmdUpdateSet α = stateDiffCmds ns Φ Φ₁ := by
  have hinv0 : CmdAccumInv Φ Φ ([] : List (Cmd N F)) :=
    ⟨List.nodup_nil, fun _ hmem ↦ (List.not_mem_nil hmem).elim, fun _ hne ↦ (hne rfl).elim⟩
  obtain ⟨_, hvals, hdiff⟩ := cmdAccumInv_foldl ns α [] Φ Φ₁ hinv0 h
  ext σ
  rw [mem_cmdUpdateSet, mem_stateDiffCmds]
  constructor
  · rintro ⟨hmem, hne⟩
    obtain ⟨hpre, hpost⟩ := hvals σ hmem
    refine ⟨?_, hpre, hpost⟩
    intro heq
    exact hne (hpre.trans (heq.trans hpost.symm))
  · rintro ⟨hne, hpre, hpost⟩
    obtain ⟨τ, hτ, hτnode⟩ := hdiff σ.node hne
    obtain ⟨hτpre, hτpost⟩ := hvals τ hτ
    have hτ_eq : τ = σ := by
      cases τ; cases σ
      simp only at hτnode hτpre hτpost hpre hpost
      simp [hτnode, hτpre, hτpost, hpre, hpost]
    refine ⟨hτ_eq ▸ hτ, ?_⟩
    rw [hpre, hpost]
    exact hne

/-- Command-based update detector: if `α` transforms `Φ` into `Φ₁`, then `cmdUpdateSet α` is a
canonical command set transforming `Φ` into `Φ₁`. -/
theorem prop7_cmd_update_detector [DecidableEq N] [DecidableEq F]
    {α : List (Cmd N F)} {Φ Φ₁ : Filesystem ns F} (h : applySeq ns α Φ = some Φ₁) :
    IsCanonicalSet ns (cmdUpdateSet α) ∧ applySet ns (cmdUpdateSet α) Φ = some Φ₁ := by
  rw [cmdUpdateSet_eq_stateDiffCmds ns h]
  exact prop6_state_update_detector ns Φ Φ₁

end

end Papers.arxiv_2210_04565
