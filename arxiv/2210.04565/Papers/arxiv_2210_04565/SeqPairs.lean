module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz, "Data
   Synchronization: A Complete Theoretical Solution for Filesystems", arXiv:2210.04565 (v2),
   https://arxiv.org/abs/2210.04565. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2210_04565.Defs

/-!
# Command Pairs and Sequence Semantics

This module formalizes Propositions 1 and 2 in Section 4 of Elod P. Csirmaz and Laszlo Csirmaz,
*Data Synchronization: A Complete Theoretical Solution for Filesystems* (`arXiv:2210.04565v2`),
together with basic semantic congruence and filesystem-construction lemmas used throughout the
subsequent sections, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.04565».BreaksAll`: predicate for sequences breaking every filesystem
  (`α ≡ ε`).
- `Papers.«arxiv-2210.04565».prop1_same_node`: classification of two commands on the same node.
- `Papers.«arxiv-2210.04565».comm_of_incomp`, `prop2`, `prop2_comp`: commutation on
  incomparable nodes and execution-order characterization on comparable nodes.
- `Papers.«arxiv-2210.04565».exists_filesystem_at_node`: construction of a minimal filesystem with
  a prescribed value at one node and directories on its proper ancestors.

## Source correspondence

- `prop:1` (`data-sync.tex:740-748`): `prop1_same_node`.
- `prop:2` (`data-sync.tex:765-773`): `comm_of_incomp`, `prop2`, `prop2_comp`.
-/

namespace Papers.arxiv_2210_04565

public section

variable {N F : Type*} (ns : Namespace N)

/-! ### 1. Applicability and Sequence-Semantics Helpers -/

theorem Cmd.applicable_pre {σ : Cmd N F} {Φ : Filesystem ns F} (h : σ.Applicable ns Φ) :
    Φ.val σ.node = σ.pre :=
  ((Cmd.applicable_def ns σ Φ).mp h).1

theorem Cmd.applicable_tree {σ : Cmd N F} {Φ : Filesystem ns F} (h : σ.Applicable ns Φ)
    {p c : N} (hpc : ns.parent c = some p)
    (hc : (c = σ.node ∧ σ.post ≠ .empty) ∨ (c ≠ σ.node ∧ Φ.val c ≠ .empty)) :
    (p = σ.node ∧ σ.post = .dir) ∨ (p ≠ σ.node ∧ Φ.val p = .dir) :=
  ((Cmd.applicable_def ns σ Φ).mp h).2 hpc hc

theorem applySeq_two (σ τ : Cmd N F) (Φ : Filesystem ns F) :
    applySeq ns [σ, τ] Φ = (applyCmd ns σ Φ).bind (applyCmd ns τ) := by
  rw [applySeq_cons]
  cases applyCmd ns σ Φ with
  | none => rfl
  | some Φ₁ => exact applySeq_singleton ns τ Φ₁

/-- If `σ` is applicable to `Φ`, then `applyCmd ns σ Φ` succeeds and yields some filesystem `Ψ`. -/
theorem applyCmd_of_applicable {σ : Cmd N F} {Φ : Filesystem ns F} (h : σ.Applicable ns Φ) :
    ∃ Ψ : Filesystem ns F, applyCmd ns σ Φ = some Ψ := by
  cases hres : applyCmd ns σ Φ with
  | none => exact ((applyCmd_eq_none_iff ns).mp hres h).elim
  | some Ψ => exact ⟨Ψ, rfl⟩

/-- Construct a valid filesystem having value `x` at `n`, `.dir` at all strict ancestors of `n`,
and `.empty` at all other nodes. -/
theorem exists_filesystem_at_node (n : N) (x : NodeVal F) :
    ∃ Φ : Filesystem ns F,
      Φ.val n = x ∧
      (∀ a : N, ns.IsAnc a n → Φ.val a = .dir) ∧
      (∀ k : N, ¬ ns.IsAncEq k n → Φ.val k = .empty) ∧
      (∀ k : N, Φ.val k ≠ .empty → ns.IsAncEq k n) := by
  classical
  let val0 : N → NodeVal F := fun k ↦
    if k = n then x else if ns.IsAnc k n then .dir else .empty
  have htree : ∀ ⦃p c : N⦄, ns.parent c = some p → val0 c ≠ .empty → val0 p = .dir := by
    intro p c hpc hc
    have hc_ancEq : ns.IsAncEq c n := by
      by_cases hcn : c = n
      · rw [hcn]; exact ns.isAncEq_refl n
      · simp only [val0, hcn, ↓reduceIte] at hc
        split_ifs at hc with hca
        · exact ns.isAncEq_of_isAnc hca
        · exact (hc rfl).elim
    have hp_anc : ns.IsAnc p n :=
      ns.isAnc_of_isAnc_of_isAncEq (ns.isAnc_of_parent hpc) hc_ancEq
    have hp_ne : p ≠ n := fun hp ↦ ns.isAnc_irrefl n (hp ▸ hp_anc)
    simp [val0, hp_ne, hp_anc]
  have hsupp : {k : N | val0 k ≠ .empty}.Finite := by
    have hsub : {k : N | val0 k ≠ .empty} ⊆ {k : N | ns.IsAncEq k n} := by
      intro k hk
      by_cases hkn : k = n
      · rw [hkn]; exact ns.isAncEq_refl n
      · simp only [Set.mem_ofPred_eq, val0, hkn, ↓reduceIte] at hk
        split_ifs at hk with hka
        · exact ns.isAncEq_of_isAnc hka
        · exact (hk rfl).elim
    exact (ns.finite_ancestors n).subset hsub
  refine ⟨⟨val0, htree, hsupp⟩, ?_, ?_, ?_, ?_⟩
  · simp [val0]
  · intro a han
    have hne : a ≠ n := fun h ↦ ns.isAnc_irrefl n (h ▸ han)
    simp [val0, hne, han]
  · intro k hk
    have hne : k ≠ n := fun h ↦ hk (h ▸ ns.isAncEq_refl n)
    have hnot : ¬ ns.IsAnc k n := fun ha ↦ hk (ns.isAncEq_of_isAnc ha)
    simp [val0, hne, hnot]
  · intro k hk
    dsimp only at hk
    by_cases hkn : k = n
    · rw [hkn]; exact ns.isAncEq_refl n
    · simp only [val0, hkn, ↓reduceIte] at hk
      split_ifs at hk with hka
      · exact ns.isAncEq_of_isAnc hka
      · exact (hk rfl).elim

theorem semLe_cons_congr {σ : Cmd N F} {α β : List (Cmd N F)}
    (h : SemLe ns α β) : SemLe ns (σ :: α) (σ :: β) := by
  rw [semLe_def] at h ⊢
  intro Φ Ψ hσ
  simp only [applySeq_cons, Option.bind_eq_some_iff] at hσ ⊢
  obtain ⟨Φ₁, h1, h2⟩ := hσ
  exact ⟨Φ₁, h1, h Φ₁ Ψ h2⟩

theorem semLe_append_left {α β γ : List (Cmd N F)}
    (h : SemLe ns β γ) : SemLe ns (α ++ β) (α ++ γ) := by
  rw [semLe_def] at h ⊢
  intro Φ Ψ hα
  rw [applySeq_append, Option.bind_eq_some_iff] at hα ⊢
  obtain ⟨Φ₁, h1, h2⟩ := hα
  exact ⟨Φ₁, h1, h Φ₁ Ψ h2⟩

theorem semLe_append_right {α α' β : List (Cmd N F)}
    (h : SemLe ns α α') : SemLe ns (α ++ β) (α' ++ β) := by
  rw [semLe_def] at h ⊢
  intro Φ Ψ hα
  rw [applySeq_append, Option.bind_eq_some_iff] at hα ⊢
  obtain ⟨Φ₁, h1, h2⟩ := hα
  exact ⟨Φ₁, h Φ Φ₁ h1, h2⟩

theorem nonBreaking_of_semLe {α β : List (Cmd N F)}
    (hnb : NonBreaking ns α) (hle : SemLe ns α β) : NonBreaking ns β := by
  rw [nonBreaking_iff_exists_some] at hnb ⊢
  rw [semLe_def] at hle
  obtain ⟨Φ, Ψ, h⟩ := hnb
  exact ⟨Φ, Ψ, hle Φ Ψ h⟩

theorem nonBreaking_append_left {α β : List (Cmd N F)}
    (h : NonBreaking ns (α ++ β)) : NonBreaking ns α := by
  rw [nonBreaking_iff_exists_some] at h ⊢
  obtain ⟨Φ, _, hα⟩ := h
  rw [applySeq_append, Option.bind_eq_some_iff] at hα
  obtain ⟨Φ₁, h1, _⟩ := hα
  exact ⟨Φ, Φ₁, h1⟩

theorem nonBreaking_append_right {α β : List (Cmd N F)}
    (h : NonBreaking ns (α ++ β)) : NonBreaking ns β := by
  rw [nonBreaking_iff_exists_some] at h ⊢
  obtain ⟨_, Ψ, hα⟩ := h
  rw [applySeq_append, Option.bind_eq_some_iff] at hα
  obtain ⟨Φ₁, _, h2⟩ := hα
  exact ⟨Φ₁, Ψ, h2⟩

theorem nonBreaking_sublist_mid {p q r : List (Cmd N F)}
    (hnb : NonBreaking ns (p ++ q ++ r)) : NonBreaking ns q := by
  rw [List.append_assoc] at hnb
  exact nonBreaking_append_left ns (nonBreaking_append_right ns hnb)

/-- A sequence with no command on node `n` preserves the filesystem value at `n`. -/
theorem node_val_invariant_of_not_mem {α : List (Cmd N F)} {n : N}
    (hnot : ∀ c ∈ α, c.node ≠ n) {Φ Ψ : Filesystem ns F}
    (h : applySeq ns α Φ = some Ψ) : Ψ.val n = Φ.val n := by
  induction α generalizing Φ with
  | nil =>
    simp only [applySeq_nil, Option.some.injEq] at h
    subst h; rfl
  | cons σ rest ih =>
    simp only [applySeq_cons, Option.bind_eq_some_iff] at h
    obtain ⟨Φ₁, h1, h2⟩ := h
    have hne : σ.node ≠ n := hnot σ (List.mem_cons_self)
    rw [ih (fun c hc ↦ hnot c (List.mem_cons_of_mem σ hc)) h2,
      applyCmd_val_ne ns h1 hne.symm]

/-- Executing a sequence with distinct target nodes sets every mentioned node from its precondition
to its postcondition and leaves all unmentioned nodes unchanged. -/
theorem applySeq_nodup_node_val {α : List (Cmd N F)}
    (hnodup : (α.map Cmd.node).Nodup) {Φ Ψ : Filesystem ns F}
    (h : applySeq ns α Φ = some Ψ) :
    (∀ σ ∈ α, Φ.val σ.node = σ.pre ∧ Ψ.val σ.node = σ.post) ∧
    (∀ k, (∀ σ ∈ α, σ.node ≠ k) → Ψ.val k = Φ.val k) := by
  induction α generalizing Φ with
  | nil =>
    simp only [applySeq_nil, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hm ↦ (List.not_mem_nil hm).elim, fun _ _ ↦ rfl⟩
  | cons ω rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnodup
    simp only [applySeq_cons, Option.bind_eq_some_iff] at h
    obtain ⟨Φ₁, hω, hrest⟩ := h
    obtain ⟨ih1, ih2⟩ := ih hnodup.2 hrest
    have hω_not_in_rest : ∀ c ∈ rest, c.node ≠ ω.node := fun c hc heq ↦ hnodup.1 c hc heq
    constructor
    · intro σ hσ
      rcases List.mem_cons.mp hσ with rfl | hσ_rest
      · refine ⟨Cmd.applicable_pre ns (applyCmd_applicable ns hω), ?_⟩
        rw [ih2 σ.node hω_not_in_rest, applyCmd_val_self ns hω]
      · obtain ⟨hpre, hpost⟩ := ih1 σ hσ_rest
        have hne : σ.node ≠ ω.node := fun heq ↦ hω_not_in_rest σ hσ_rest heq
        exact ⟨(applyCmd_val_ne ns hω hne).symm.trans hpre, hpost⟩
    · intro k hk
      rw [ih2 k (fun c hc ↦ hk c (List.mem_cons_of_mem ω hc)),
        applyCmd_val_ne ns hω (hk ω List.mem_cons_self).symm]

/-! ### 2. Breaking Sequences and Command Pairs (`prop:1`, `prop:2`) -/

/-- A sequence breaks every filesystem (`α ≡ ε`). -/
def BreaksAll (α : List (Cmd N F)) : Prop :=
  ∀ Φ : Filesystem ns F, applySeq ns α Φ = none

theorem breaksAll_def (α : List (Cmd N F)) :
    BreaksAll ns α ↔ ∀ Φ : Filesystem ns F, applySeq ns α Φ = none := Iff.rfl

theorem breaksAll_iff_not_nonBreaking (α : List (Cmd N F)) :
    BreaksAll ns α ↔ ¬ NonBreaking ns α := by
  simp only [breaksAll_def, nonBreaking_def, Option.isSome_iff_exists, not_exists]
  constructor
  · intro h Φ Ψ hΨ; rw [h Φ] at hΨ; cases hΨ
  · intro h Φ
    cases hΦ : applySeq ns α Φ with
    | none => rfl
    | some Ψ => exact (h Φ Ψ hΦ).elim

/-- Proposition 1: For two commands `σ, τ` on the same node `n`, either `σ τ ⊑ ω` for some `ω`
on `n`, or `σ τ ≡ ε`. -/
theorem prop1_same_node {σ τ : Cmd N F} (hnode : σ.node = τ.node) :
    (∃ ω : Cmd N F, ω.node = σ.node ∧ SemLe ns [σ, τ] [ω]) ∨ BreaksAll ns [σ, τ] := by
  by_cases hmid : σ.post = τ.pre
  · left
    let ω : Cmd N F := ⟨σ.node, σ.pre, τ.post⟩
    refine ⟨ω, rfl, ?_⟩
    rw [semLe_def]
    intro Φ Ψ h
    rw [applySeq_two, Option.bind_eq_some_iff] at h
    obtain ⟨Φ₁, hσ, hτ⟩ := h
    obtain ⟨hσ_app, _, h1_ne⟩ := (applyCmd_eq_some_iff ns).mp hσ
    obtain ⟨_, h2_self, h2_ne⟩ := (applyCmd_eq_some_iff ns).mp hτ
    rw [applySeq_singleton, applyCmd_eq_some_iff]
    refine ⟨(Cmd.applicable_def ns ω Φ).mpr
      ⟨by simpa [ω] using Cmd.applicable_pre ns hσ_app, ?_⟩, ?_, ?_⟩
    · intro p c hpc hc
      dsimp only [ω] at hc ⊢
      have hc' : Ψ.val c ≠ .empty := by
        rcases hc with ⟨rfl, hc0⟩ | ⟨hcn, hc0⟩
        · rw [hnode, h2_self]; exact hc0
        · have hcn' : c ≠ τ.node := hnode ▸ hcn
          rwa [h2_ne c hcn', h1_ne c hcn]
      have hp' := Ψ.tree_prop hpc hc'
      by_cases hpn : p = σ.node
      · left; refine ⟨hpn, ?_⟩
        rw [← hp', hpn, hnode, h2_self]
      · right; refine ⟨hpn, ?_⟩
        have hpn' : p ≠ τ.node := hnode ▸ hpn
        rw [h2_ne p hpn', h1_ne p hpn] at hp'
        exact hp'
    · dsimp only [ω]; rw [hnode, h2_self]
    · intro k hk
      dsimp only [ω] at hk ⊢
      have hk' : k ≠ τ.node := hnode ▸ hk
      rw [h2_ne k hk', h1_ne k hk]
  · right
    rw [breaksAll_def]
    intro Φ
    rw [applySeq_two]
    cases hσ : applyCmd ns σ Φ with
    | none => rfl
    | some Φ₁ =>
      have h1 := applyCmd_val_self ns hσ
      have hnot : ¬ τ.Applicable ns Φ₁ := by
        intro ha
        have hpre := Cmd.applicable_pre ns ha
        rw [← hnode, h1] at hpre
        exact hmid hpre
      rw [Option.bind_some, (applyCmd_eq_none_iff ns).mpr hnot]

private theorem semLe_comm_of_not_parent {σ τ : Cmd N F}
    (hne : σ.node ≠ τ.node) (h1 : ns.parent σ.node ≠ some τ.node)
    (h2 : ns.parent τ.node ≠ some σ.node) :
    SemLe ns [σ, τ] [τ, σ] := by
  rw [semLe_def]
  intro Φ Ψ h
  rw [applySeq_two, Option.bind_eq_some_iff] at h
  obtain ⟨Φ₁, hσ, hτ⟩ := h
  obtain ⟨hσ_app, h1_self, h1_ne⟩ := (applyCmd_eq_some_iff ns).mp hσ
  obtain ⟨hτ_app1, h2_self, h2_ne⟩ := (applyCmd_eq_some_iff ns).mp hτ
  have hτ_app : τ.Applicable ns Φ := by
    rw [Cmd.applicable_def]
    refine ⟨by rw [← h1_ne τ.node hne.symm]; exact Cmd.applicable_pre ns hτ_app1,
      fun p c hpc hc ↦ ?_⟩
    rcases hc with ⟨rfl, hc0⟩ | ⟨hcn, hc0⟩
    · have hp_ne_σ : p ≠ σ.node := fun hp ↦ h2 (hp ▸ hpc)
      rcases Cmd.applicable_tree ns hτ_app1 hpc (Or.inl ⟨rfl, hc0⟩) with
        ⟨hp, hp_dir⟩ | ⟨hp, hp_dir⟩
      · exact Or.inl ⟨hp, hp_dir⟩
      · exact Or.inr ⟨hp, by rwa [h1_ne p hp_ne_σ] at hp_dir⟩
    · by_cases hpn : p = τ.node
      · subst hpn
        have hc_ne_σ : c ≠ σ.node := fun hcs ↦ h1 (hcs ▸ hpc)
        rcases Cmd.applicable_tree ns hτ_app1 hpc
            (Or.inr ⟨hcn, by rw [h1_ne c hc_ne_σ]; exact hc0⟩) with
          ⟨hp, hp_dir⟩ | ⟨hp, _⟩
        · exact Or.inl ⟨hp, hp_dir⟩
        · exact (hp rfl).elim
      · exact Or.inr ⟨hpn, Φ.tree_prop hpc hc0⟩
  obtain ⟨Φ₂, hτ_cmd⟩ := applyCmd_of_applicable ns hτ_app
  have hσ_app2 : σ.Applicable ns Φ₂ := by
    rw [Cmd.applicable_def]
    refine ⟨by rw [applyCmd_val_ne ns hτ_cmd hne]; exact Cmd.applicable_pre ns hσ_app,
      fun p c hpc hc ↦ ?_⟩
    rcases hc with ⟨rfl, hc0⟩ | ⟨hcn, hc0⟩
    · have hp_ne_τ : p ≠ τ.node := fun hp ↦ h1 (hp ▸ hpc)
      rcases Cmd.applicable_tree ns hσ_app hpc (Or.inl ⟨rfl, hc0⟩) with
        ⟨hp, hp_dir⟩ | ⟨hp, hp_dir⟩
      · exact Or.inl ⟨hp, hp_dir⟩
      · exact Or.inr ⟨hp, by rw [applyCmd_val_ne ns hτ_cmd hp_ne_τ]; exact hp_dir⟩
    · by_cases hpn : p = σ.node
      · subst hpn
        have hc_ne_τ : c ≠ τ.node := fun hct ↦ h2 (hct ▸ hpc)
        have hc' := hc0
        rw [applyCmd_val_ne ns hτ_cmd hc_ne_τ] at hc'
        rcases Cmd.applicable_tree ns hσ_app hpc (Or.inr ⟨hcn, hc'⟩) with
          ⟨hp, hp_dir⟩ | ⟨hp, _⟩
        · exact Or.inl ⟨hp, hp_dir⟩
        · exact (hp rfl).elim
      · exact Or.inr ⟨hpn, Φ₂.tree_prop hpc hc0⟩
  obtain ⟨Φ'', hσ_cmd⟩ := applyCmd_of_applicable ns hσ_app2
  have hΦ_eq : Φ'' = Ψ := by
    apply Filesystem.ext
    intro k
    by_cases hkσ : k = σ.node
    · subst hkσ
      rw [applyCmd_val_self ns hσ_cmd, h2_ne σ.node hne, h1_self]
    · by_cases hkτ : k = τ.node
      · subst hkτ
        rw [applyCmd_val_ne ns hσ_cmd hne.symm, applyCmd_val_self ns hτ_cmd, h2_self]
      · rw [applyCmd_val_ne ns hσ_cmd hkσ, applyCmd_val_ne ns hτ_cmd hkτ, h2_ne k hkτ, h1_ne k hkσ]
  rw [applySeq_two, hτ_cmd, Option.bind_some, hσ_cmd, hΦ_eq]

/-- Commands on incomparable nodes commute semantically (`σ ∥ τ → σ τ ≡ τ σ`). -/
theorem comm_of_incomp {σ τ : Cmd N F} (hcomp : ns.Incomp σ.node τ.node) :
    SemEquiv ns [σ, τ] [τ, σ] := by
  have hne : σ.node ≠ τ.node := ns.incomp_ne hcomp
  rw [Namespace.incomp_def, Namespace.comparable_def] at hcomp
  have h1 : ns.parent σ.node ≠ some τ.node :=
    fun hp ↦ hcomp (Or.inr (ns.isAncEq_of_parent hp))
  have h2 : ns.parent τ.node ≠ some σ.node :=
    fun hp ↦ hcomp (Or.inl (ns.isAncEq_of_parent hp))
  rw [semEquiv_iff_semLe]
  exact ⟨semLe_comm_of_not_parent ns hne h1 h2,
    semLe_comm_of_not_parent ns hne.symm h2 h1⟩

private theorem nonBreaking_of_execOrder {σ τ : Cmd N F} (h : ExecOrder ns σ τ) :
    NonBreaking ns [σ, τ] := by
  obtain ⟨Φ0, hΦ_self, hΦ_anc, hΦ_out, hΦ_supp⟩ := exists_filesystem_at_node ns σ.node σ.pre
  rw [execOrder_def] at h
  rcases h with ⟨hpc, _, hσpost, hτpre, _⟩ | ⟨hpc, _, hσpost, hτpre, _⟩
  · have hσpost_eq : σ.post = .empty := by cases h' : σ.post <;> simp_all
    have hτpre_eq : τ.pre = .dir := by cases h' : τ.pre <;> simp_all
    have hne : σ.node ≠ τ.node := (ns.parent_ne_self hpc).symm
    have hσ_app : σ.Applicable ns Φ0 := by
      rw [Cmd.applicable_def]
      refine ⟨hΦ_self, fun p c hpc' hc ↦ ?_⟩
      rcases hc with ⟨rfl, hc0⟩ | ⟨hcn, hc0⟩
      · exact (hc0 hσpost_eq).elim
      · have hanc_c := hΦ_supp c hc0
        have hp_ne : p ≠ σ.node := fun hp ↦ ns.isAnc_irrefl σ.node
          (ns.isAnc_of_isAnc_of_isAncEq (hp ▸ ns.isAnc_of_parent hpc') hanc_c)
        exact Or.inr ⟨hp_ne, Φ0.tree_prop hpc' hc0⟩
    obtain ⟨Φ1, hσ_cmd⟩ := applyCmd_of_applicable ns hσ_app
    have hτ_pre1 : Φ1.val τ.node = τ.pre := by
      rw [applyCmd_val_ne ns hσ_cmd hne.symm, hΦ_anc τ.node (ns.isAnc_of_parent hpc), hτpre_eq]
    have hτ_app : τ.Applicable ns Φ1 := by
      rw [Cmd.applicable_def]
      refine ⟨hτ_pre1, fun p c hpc' hc ↦ ?_⟩
      rcases hc with ⟨rfl, _⟩ | ⟨hcn, hc0⟩
      · have hp_ne : p ≠ τ.node := ns.parent_ne_self hpc'
        have hanc_p : ns.IsAnc p σ.node :=
          ns.isAnc_trans (ns.isAnc_of_parent hpc') (ns.isAnc_of_parent hpc)
        have hp_ne_σ : p ≠ σ.node := fun h ↦ ns.isAnc_irrefl p (h ▸ hanc_p)
        exact Or.inr ⟨hp_ne, by rw [applyCmd_val_ne ns hσ_cmd hp_ne_σ, hΦ_anc p hanc_p]⟩
      · have hcn_σ : c ≠ σ.node := fun hcs ↦ by
          rw [hcs, applyCmd_val_self ns hσ_cmd] at hc0
          exact hc0 hσpost_eq
        have hc0' := hc0
        rw [applyCmd_val_ne ns hσ_cmd hcn_σ] at hc0'
        have hc_anc := hΦ_supp c hc0'
        have hp_ne : p ≠ τ.node := fun hp ↦ by
          subst hp
          have hlt : ns.IsAnc c σ.node := (ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hc_anc, hcn_σ⟩
          obtain ⟨q, hcq, hqσ⟩ := ns.isAnc_iff_exists_parent_bot.mp hlt
          have hqτ : q = τ.node := Option.some.inj (hqσ.symm.trans hpc)
          exact ns.isAnc_irrefl τ.node
            (ns.isAnc_of_isAnc_of_isAncEq (ns.isAnc_of_parent hpc') (hqτ ▸ hcq))
        exact Or.inr ⟨hp_ne, Φ1.tree_prop hpc' hc0⟩
    obtain ⟨Φ2, hτ_cmd⟩ := applyCmd_of_applicable ns hτ_app
    rw [nonBreaking_iff_exists_some]
    exact ⟨Φ0, Φ2, by rw [applySeq_two, hσ_cmd, Option.bind_some, hτ_cmd]⟩
  · have hσpost_eq : σ.post = .dir := by cases h' : σ.post <;> simp_all
    have hτpre_eq : τ.pre = .empty := by cases h' : τ.pre <;> simp_all
    have hne : σ.node ≠ τ.node := ns.parent_ne_self hpc
    have hσ_app : σ.Applicable ns Φ0 := by
      rw [Cmd.applicable_def]
      refine ⟨hΦ_self, fun p c hpc' hc ↦ ?_⟩
      rcases hc with ⟨rfl, _⟩ | ⟨hcn, hc0⟩
      · have hp_ne : p ≠ σ.node := ns.parent_ne_self hpc'
        exact Or.inr ⟨hp_ne, hΦ_anc p (ns.isAnc_of_parent hpc')⟩
      · by_cases hpn : p = σ.node
        · exact Or.inl ⟨hpn, hσpost_eq⟩
        · exact Or.inr ⟨hpn, Φ0.tree_prop hpc' hc0⟩
    obtain ⟨Φ1, hσ_cmd⟩ := applyCmd_of_applicable ns hσ_app
    have hτ_pre1 : Φ1.val τ.node = τ.pre := by
      have hnot : ¬ ns.IsAncEq τ.node σ.node := fun hanc ↦
        ns.isAnc_irrefl σ.node (ns.isAnc_of_isAnc_of_isAncEq (ns.isAnc_of_parent hpc) hanc)
      rw [applyCmd_val_ne ns hσ_cmd hne.symm, hΦ_out τ.node hnot, hτpre_eq]
    have hτ_app : τ.Applicable ns Φ1 := by
      rw [Cmd.applicable_def]
      refine ⟨hτ_pre1, fun p c hpc' hc ↦ ?_⟩
      rcases hc with ⟨rfl, _⟩ | ⟨hcn, hc0⟩
      · have hp_eq : p = σ.node := Option.some.inj (hpc'.symm.trans hpc)
        exact Or.inr ⟨ns.parent_ne_self hpc',
          by rw [hp_eq, applyCmd_val_self ns hσ_cmd]; exact hσpost_eq⟩
      · have hp_ne : p ≠ τ.node := by
          intro hp
          subst hp
          by_cases hcσ : c = σ.node
          · exact ns.isAnc_irrefl σ.node
              (ns.isAnc_trans (ns.isAnc_of_parent hpc) (ns.isAnc_of_parent (hcσ ▸ hpc')))
          · rw [applyCmd_val_ne ns hσ_cmd hcσ] at hc0
            exact ns.isAnc_irrefl σ.node (ns.isAnc_trans (ns.isAnc_of_parent hpc)
              (ns.isAnc_of_isAnc_of_isAncEq (ns.isAnc_of_parent hpc') (hΦ_supp c hc0)))
        exact Or.inr ⟨hp_ne, Φ1.tree_prop hpc' hc0⟩
    obtain ⟨Φ2, hτ_cmd⟩ := applyCmd_of_applicable ns hτ_app
    rw [nonBreaking_iff_exists_some]
    exact ⟨Φ0, Φ2, by rw [applySeq_two, hσ_cmd, Option.bind_some, hτ_cmd]⟩

/-- Proposition 2(b): Non-null commands on different comparable nodes can be composed without
breaking a filesystem if and only if `σ ≪ τ`. -/
theorem prop2_comp {σ τ : Cmd N F} (hσ : ¬ σ.IsNull) (hτ : ¬ τ.IsNull)
    (hne : σ.node ≠ τ.node) (hcomp : ns.Comparable σ.node τ.node) :
    NonBreaking ns [σ, τ] ↔ ExecOrder ns σ τ := by
  rw [Cmd.isNull_def] at hσ hτ
  rw [Namespace.comparable_def] at hcomp
  constructor
  · intro hnb
    rw [nonBreaking_iff_exists_some] at hnb
    obtain ⟨Φ, Ψ, hseq⟩ := hnb
    rw [applySeq_two, Option.bind_eq_some_iff] at hseq
    obtain ⟨Φ₁, hσ_app, hτ_app⟩ := hseq
    have hσ_pre : Φ.val σ.node = σ.pre := Cmd.applicable_pre ns (applyCmd_applicable ns hσ_app)
    have hσ_post : Φ₁.val σ.node = σ.post := applyCmd_val_self ns hσ_app
    have hτ_pre : Φ₁.val τ.node = τ.pre := Cmd.applicable_pre ns (applyCmd_applicable ns hτ_app)
    have hτ_post : Ψ.val τ.node = τ.post := applyCmd_val_self ns hτ_app
    have hσ_val_ne : Φ.val σ.node ≠ Φ₁.val σ.node := by rw [hσ_pre, hσ_post]; exact hσ
    have hτ_val_ne : Φ₁.val τ.node ≠ Ψ.val τ.node := by rw [hτ_pre, hτ_post]; exact hτ
    rw [execOrder_def]
    rcases hcomp with hanc | hanc
    · have hlt : ns.IsAnc σ.node τ.node := (ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hanc, hne⟩
      obtain ⟨c, hpc, hcb⟩ := ns.isAnc_iff_exists_parent_top.mp hlt
      have hc_eq : c = τ.node := by
        by_contra hc_ne
        have hlt_c : ns.IsAnc c τ.node := (ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hcb, hc_ne⟩
        have hc_ne_σ : c ≠ σ.node := fun h ↦ ns.parent_ne_self hpc h.symm
        have hc_dir : Φ.val c = .dir := by
          by_cases h1 : Φ₁.val τ.node = .empty
          · have h2 : Ψ.val τ.node ≠ .empty := fun h2 ↦ hτ_val_ne (h1.trans h2.symm)
            have h3 := Ψ.val_eq_dir_of_isAnc hlt_c h2
            rwa [applyCmd_val_ne ns hτ_app hc_ne, applyCmd_val_ne ns hσ_app hc_ne_σ] at h3
          · have h3 := Φ₁.val_eq_dir_of_isAnc hlt_c h1
            rwa [applyCmd_val_ne ns hσ_app hc_ne_σ] at h3
        have h_eq1 : Φ.val σ.node = .dir :=
          Φ.tree_prop hpc (by rw [hc_dir]; exact (by cases ·))
        have h_eq2 : Φ₁.val σ.node = .dir :=
          Φ₁.tree_prop hpc (by rw [applyCmd_val_ne ns hσ_app hc_ne_σ, hc_dir]; exact (by cases ·))
        exact hσ_val_ne (h_eq1.trans h_eq2.symm)
      subst hc_eq
      right
      have hτpre_empty : τ.pre = .empty := by
        by_contra hτ_ne
        have h1 : Φ.val τ.node ≠ .empty := by
          rwa [← applyCmd_val_ne ns hσ_app hne.symm, hτ_pre]
        have h2 : Φ.val σ.node = .dir := Φ.tree_prop hpc h1
        have h3 : Φ₁.val σ.node = .dir := Φ₁.tree_prop hpc (by rwa [hτ_pre])
        exact hσ_val_ne (h2.trans h3.symm)
      have hτpost_ne : τ.post ≠ .empty := fun h ↦ hτ (hτpre_empty.trans h.symm)
      have hσpost_dir : σ.post = .dir := by
        rw [← hσ_post, ← applyCmd_val_ne ns hτ_app hne]
        exact Ψ.tree_prop hpc (by rwa [hτ_post])
      have hσpre_ne_dir : σ.pre ≠ .dir := fun h ↦ hσ (h.trans hσpost_dir.symm)
      refine ⟨hpc, ?_, by simp [hσpost_dir], by simp [hτpre_empty], ?_⟩
      · cases h' : σ.pre <;> simp_all
      · cases h' : τ.post <;> simp_all
    · have hlt : ns.IsAnc τ.node σ.node := (ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hanc, hne.symm⟩
      obtain ⟨p, htp, hps⟩ := ns.isAnc_iff_exists_parent_bot.mp hlt
      have hp_eq : p = τ.node := by
        by_contra hp_ne
        have hlt_p : ns.IsAnc τ.node p :=
          (ns.isAnc_iff_isAncEq_and_ne).mpr ⟨htp, Ne.symm hp_ne⟩
        have hp_ne_σ : p ≠ σ.node := fun h ↦ ns.parent_ne_self hps h
        have hp_dir : Φ₁.val p = .dir := by
          by_cases h1 : Φ.val σ.node = .empty
          · have h2 : Φ₁.val σ.node ≠ .empty := fun h2 ↦ hσ_val_ne (h1.trans h2.symm)
            exact Φ₁.tree_prop hps h2
          · have h3 := Φ.tree_prop hps h1
            rwa [applyCmd_val_ne ns hσ_app hp_ne_σ]
        have h_eq1 : Φ₁.val τ.node = .dir :=
          Φ₁.val_eq_dir_of_isAnc hlt_p (by rw [hp_dir]; exact (by cases ·))
        have h_eq2 : Ψ.val τ.node = .dir :=
          Ψ.val_eq_dir_of_isAnc hlt_p (by
            rw [applyCmd_val_ne ns hτ_app hp_ne, hp_dir]; exact (by cases ·))
        exact hτ_val_ne (h_eq1.trans h_eq2.symm)
      subst hp_eq
      left
      have hσpost_empty : σ.post = .empty := by
        by_contra hσ_ne
        have h1 : Φ₁.val τ.node = .dir := Φ₁.tree_prop hps (by rwa [hσ_post])
        have h2 : Ψ.val τ.node = .dir := Ψ.tree_prop hps (by
          rw [applyCmd_val_ne ns hτ_app hne, hσ_post]; exact hσ_ne)
        exact hτ_val_ne (h1.trans h2.symm)
      have hσpre_ne : σ.pre ≠ .empty := fun h ↦ hσ (h.trans hσpost_empty.symm)
      have hτpre_dir : τ.pre = .dir := by
        rw [← hτ_pre, applyCmd_val_ne ns hσ_app hne.symm]
        exact Φ.tree_prop hps (by rwa [hσ_pre])
      have hτpost_ne_dir : τ.post ≠ .dir := fun h ↦ hτ (hτpre_dir.trans h.symm)
      refine ⟨hps, ?_, by simp [hσpost_empty], by simp [hτpre_dir], ?_⟩
      · cases h' : σ.pre <;> simp_all
      · cases h' : τ.post <;> simp_all
  · intro h
    exact nonBreaking_of_execOrder ns h

/-- Proposition 2 (`prop:2`): For non-null commands `σ, τ` on distinct nodes,
(a) if `σ ∥ τ` then `σ τ ≡ τ σ`, and
(b) if `¬ (σ ∥ τ)` then `σ τ` is non-breaking if and only if `σ ≪ τ`. -/
theorem prop2 {σ τ : Cmd N F} (hσ : ¬ σ.IsNull) (hτ : ¬ τ.IsNull) (hne : σ.node ≠ τ.node) :
    (ns.Incomp σ.node τ.node → SemEquiv ns [σ, τ] [τ, σ]) ∧
    (¬ ns.Incomp σ.node τ.node → (NonBreaking ns [σ, τ] ↔ ExecOrder ns σ τ)) :=
  ⟨fun hcomp ↦ comm_of_incomp ns hcomp,
   fun hnot ↦ prop2_comp ns hσ hτ hne
     (by rw [Namespace.incomp_def, not_not] at hnot; exact hnot)⟩

end

end Papers.arxiv_2210_04565
