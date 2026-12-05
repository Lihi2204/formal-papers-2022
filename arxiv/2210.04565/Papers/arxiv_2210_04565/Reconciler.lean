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

import Mathlib.Data.Fintype.Card

/-!
# Reconciler: Mergers, Refluence, and the Fundamental Synchronization Theorem

This module formalizes Section 5 (`def:merger`, `prop:meet`, `prop:toM`, `prop:thm-bc`,
`prop:indepAB`, and `thm:merge`) of Elod P. Csirmaz and Laszlo Csirmaz, *Data Synchronization: A
Complete Theoretical Solution for Filesystems* (`arXiv:2210.04565v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.04565».IsMerger`, `exists_isMerger`: maximal canonical subsets of `A ∪ B`
  (`def:merger`).
- `Papers.«arxiv-2210.04565».Refluent`: common applicability of two command sets to a filesystem.
- `Papers.«arxiv-2210.04565».SetIncomp`: pairwise node incomparability between command sets.
- `Papers.«arxiv-2210.04565».prop_meet`: downward closure of `A` inside `A ∪ B` (`prop:meet`).
- `Papers.«arxiv-2210.04565».prop_toM`: downward closure of a merger `M` inside `A ∪ B`
  (`prop:toM`).
- `Papers.«arxiv-2210.04565».prop_thm_bc`, `prop_thm_bc_right`: initial-segment decompositions
  `A ∩ M ⋐ A`, `A ∩ M ⋐ M`, `B ∩ M ⋐ B`, and `B ∩ M ⋐ M` (`prop:thm-bc`).
- `Papers.«arxiv-2210.04565».prop_indepAB`: union of compatible command sets whose non-shared
  parts are incomparable (`prop:indepAB`).
- `Papers.«arxiv-2210.04565».thm_merge_a`, `thm_merge_b`, `thm_merge_c`: the fundamental
  synchronization theorem (`thm:merge`).

## Source correspondence

- `def:merger` (`data-sync.tex:1100-1104`): `IsMerger`, `isMerger_def`, `IsMerger.symm`,
  `exists_isMerger`.
- Refluence (`data-sync.tex:1128-1133`): `Refluent`, `refluent_def`, `Refluent.symm`.
- Set independence (`data-sync.tex:1297-1301`): `SetIncomp`, `setIncomp_def`, `SetIncomp.symm`.
- `prop:meet` (`data-sync.tex:1212-1215`): `prop_meet`.
- `prop:toM` (`data-sync.tex:1233-1237`): `prop_toM`.
- `prop:thm-bc` (`data-sync.tex:1274-1277`): `prop_thm_bc`, `prop_thm_bc_right`.
- `prop:indepAB` (`data-sync.tex:1303-1307`): `prop_indepAB`.
- `thm:merge` (`data-sync.tex:1135-1146`): `thm_merge_a`, `thm_merge_b`, `thm_merge_c`.
-/

namespace Papers.arxiv_2210_04565

public section

variable {N F : Type*} (ns : Namespace N)

/-! ### 1. Mergers, Refluence, and Set Independence -/

/-- A merger of command sets `A` and `B` is a maximal canonical subset `M ⊆ A ∪ B`. -/
def IsMerger [DecidableEq N] [DecidableEq F] (A B M : Finset (Cmd N F)) : Prop :=
  IsCanonicalSet ns M ∧ M ⊆ A ∪ B ∧
  ∀ M', IsCanonicalSet ns M' → M' ⊆ A ∪ B → M ⊆ M' → M' = M

theorem isMerger_def [DecidableEq N] [DecidableEq F] (A B M : Finset (Cmd N F)) :
    IsMerger ns A B M ↔
      IsCanonicalSet ns M ∧ M ⊆ A ∪ B ∧
      ∀ M', IsCanonicalSet ns M' → M' ⊆ A ∪ B → M ⊆ M' → M' = M := Iff.rfl

theorem IsMerger.symm [DecidableEq N] [DecidableEq F] {A B M : Finset (Cmd N F)}
    (h : IsMerger ns A B M) : IsMerger ns B A M := by
  rw [isMerger_def] at h ⊢
  rw [Finset.union_comm] at h
  exact h

/-- The empty command set is canonical. -/
theorem isCanonicalSet_empty : IsCanonicalSet ns (∅ : Finset (Cmd N F)) := by
  rw [isCanonicalSet_def, execConnected_def]
  refine ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim,
    fun _ h ↦ (Finset.notMem_empty _ h).elim,
    fun _ _ h _ _ ↦ (Finset.notMem_empty _ (Finset.mem_coe.mp h)).elim⟩

private theorem exists_isMerger_aux [DecidableEq N] [DecidableEq F]
    (A B : Finset (Cmd N F)) :
    ∀ (n : Nat) (M₀ : Finset (Cmd N F)),
      IsCanonicalSet ns M₀ → M₀ ⊆ A ∪ B → ((A ∪ B) \ M₀).card ≤ n →
      ∃ M : Finset (Cmd N F), IsMerger ns A B M ∧ M₀ ⊆ M := by
  intro n
  induction n with
  | zero =>
    intro M₀ hcan hsub hcard
    have hempty : (A ∪ B) \ M₀ = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have heq : M₀ = A ∪ B :=
      Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hempty)
    refine ⟨M₀, (isMerger_def ns A B M₀).mpr ⟨hcan, hsub, fun M' _ hsub' hM0' ↦ ?_⟩,
      Finset.Subset.rfl⟩
    exact Finset.Subset.antisymm (heq ▸ hsub') hM0'
  | succ n ih =>
    intro M₀ hcan hsub hcard
    by_cases hmax : ∃ M', IsCanonicalSet ns M' ∧ M' ⊆ A ∪ B ∧ M₀ ⊆ M' ∧ M' ≠ M₀
    · obtain ⟨M', hcan', hsub', hM0', hne⟩ := hmax
      have hssub : (A ∪ B) \ M' ⊂ (A ∪ B) \ M₀ := by
        rw [Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff Finset.Subset.rfl hM0')]
        have hss : M₀ ⊂ M' := Finset.ssubset_iff_subset_ne.mpr ⟨hM0', hne.symm⟩
        obtain ⟨x, hxM', hxM0⟩ := Finset.exists_of_ssubset hss
        exact ⟨x, Finset.mem_sdiff.mpr ⟨hsub' hxM', hxM0⟩,
          fun hx ↦ (Finset.mem_sdiff.mp hx).2 hxM'⟩
      have hlt : ((A ∪ B) \ M').card < ((A ∪ B) \ M₀).card := Finset.card_lt_card hssub
      obtain ⟨M, hM, hM'⟩ := ih M' hcan' hsub' (by omega)
      exact ⟨M, hM, hM0'.trans hM'⟩
    · refine ⟨M₀, (isMerger_def ns A B M₀).mpr ⟨hcan, hsub, fun M' hcan' hsub' hM0' ↦ ?_⟩,
        Finset.Subset.rfl⟩
      by_contra hne
      exact hmax ⟨M', hcan', hsub', hM0', hne⟩

/-- Every pair of command sets admits at least one merger. -/
theorem exists_isMerger [DecidableEq N] [DecidableEq F] (A B : Finset (Cmd N F)) :
    ∃ M : Finset (Cmd N F), IsMerger ns A B M := by
  obtain ⟨M, hM, _⟩ := exists_isMerger_aux ns A B (A ∪ B).card ∅
    (isCanonicalSet_empty ns) (Finset.empty_subset _) (by simp)
  exact ⟨M, hM⟩

/-- Two command sets are refluent if there exists a common filesystem to which both are
applicable. -/
def Refluent (A B : Finset (Cmd N F)) : Prop :=
  ∃ Φ : Filesystem ns F, SetApplicable ns A Φ ∧ SetApplicable ns B Φ

theorem refluent_def (A B : Finset (Cmd N F)) :
    Refluent ns A B ↔
      ∃ Φ : Filesystem ns F, SetApplicable ns A Φ ∧ SetApplicable ns B Φ := Iff.rfl

theorem Refluent.symm {A B : Finset (Cmd N F)} (h : Refluent ns A B) : Refluent ns B A := by
  rw [refluent_def] at h ⊢
  obtain ⟨Φ, hA, hB⟩ := h
  exact ⟨Φ, hB, hA⟩

/-- Two command sets are independent if every command in the first acts on a node incomparable
to the node of every command in the second. -/
def SetIncomp (X Y : Finset (Cmd N F)) : Prop :=
  ∀ σ ∈ X, ∀ τ ∈ Y, ns.Incomp σ.node τ.node

theorem setIncomp_def (X Y : Finset (Cmd N F)) :
    SetIncomp ns X Y ↔ ∀ σ ∈ X, ∀ τ ∈ Y, ns.Incomp σ.node τ.node := Iff.rfl

theorem SetIncomp.symm {X Y : Finset (Cmd N F)} (h : SetIncomp ns X Y) : SetIncomp ns Y X := by
  rw [setIncomp_def] at h ⊢
  intro τ hτ σ hσ
  exact ns.incomp_symm (h σ hσ τ hτ)

/-! ### 2. Downward Closure Inside `A ∪ B` (`prop:meet`, `prop:toM`, `prop:thm-bc`) -/

private theorem cmd_ext {σ τ : Cmd N F}
    (hnode : σ.node = τ.node) (hpre : σ.pre = τ.pre) (hpost : σ.post = τ.post) :
    σ = τ := by
  cases σ; cases τ; subst hnode hpre hpost; rfl

private theorem reflTransGen_mono {α : Type*} {r s : α → α → Prop}
    (hrs : ∀ a b, r a b → s a b) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head x y hxy _ ih => exact Relation.ReflTransGen.head (hrs x y hxy) ih

private theorem chainConnected_mono {S T : Set (Cmd N F)} (hST : S ⊆ T)
    {σ τ : Cmd N F} (h : ChainConnected ns S σ τ) : ChainConnected ns T σ τ := by
  rw [chainConnected_def] at h ⊢
  exact h.elim
    (fun h1 ↦ Or.inl (reflTransGen_mono (fun _ _ ⟨ha, hb, hex⟩ ↦ ⟨hST ha, hST hb, hex⟩) h1))
    (fun h1 ↦ Or.inr (reflTransGen_mono (fun _ _ ⟨ha, hb, hex⟩ ↦ ⟨hST ha, hST hb, hex⟩) h1))

private theorem transGen_execOrder_of_sub {S : Set (Cmd N F)} {u v : Cmd N F}
    (h : Relation.TransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ ExecOrder ns a b) u v) :
    Relation.TransGen (ExecOrder ns) u v := by
  induction h with
  | single h1 => exact Relation.TransGen.single h1.2.2
  | tail _ hbc ih => exact Relation.TransGen.tail ih hbc.2.2

private theorem execOrder_transGen_dir {u v : Cmd N F}
    (h : Relation.TransGen (ExecOrder ns) u v) :
    (u.IsDestructor ∧ v.IsDestructor ∧ ns.IsAnc v.node u.node) ∨
    (u.IsConstructor ∧ v.IsConstructor ∧ ns.IsAnc u.node v.node) := by
  induction h with
  | single h1 =>
    rcases ExecOrder.same_dir_or_destr ns h1 with ⟨hu, hv, hp⟩ | ⟨hu, hv, hp⟩
    · exact Or.inl ⟨hu, hv, ns.isAnc_of_parent hp⟩
    · exact Or.inr ⟨hu, hv, ns.isAnc_of_parent hp⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨hu, hb, hbu⟩ | ⟨hu, hb, hub⟩
    · rcases ExecOrder.same_dir_or_destr ns hbc with ⟨_, hc, hp⟩ | ⟨hbc_con, _⟩
      · exact Or.inl ⟨hu, hc, ns.isAnc_trans (ns.isAnc_of_parent hp) hbu⟩
      · rw [Cmd.isDestructor_def] at hb
        rw [Cmd.isConstructor_def] at hbc_con
        omega
    · rcases ExecOrder.same_dir_or_destr ns hbc with ⟨hbc_des, _⟩ | ⟨_, hc, hp⟩
      · rw [Cmd.isConstructor_def] at hb
        rw [Cmd.isDestructor_def] at hbc_des
        omega
      · exact Or.inr ⟨hu, hc, ns.isAnc_trans hub (ns.isAnc_of_parent hp)⟩

private theorem execOrder_chain_constr_anc {S : Set (Cmd N F)} {u v : Cmd N F}
    (h : Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ ExecOrder ns a b) u v)
    (hu : u.IsConstructor) : ns.IsAncEq u.node v.node := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ns.isAncEq_refl v.node
  | @head u x hstep _ ih =>
    rcases ExecOrder.same_dir_or_destr ns hstep.2.2 with ⟨hdes, _⟩ | ⟨_, hx, hpar⟩
    · rw [Cmd.isConstructor_def] at hu; rw [Cmd.isDestructor_def] at hdes; omega
    · exact ns.isAncEq_trans (ns.isAncEq_of_parent hpar) (ih hx)

/-- If `A` and `B` are refluent canonical sets, `τ ∈ A`, `σ ∈ A ∪ B`, and `σ ≪ τ`, then
`σ ∈ A`. -/
theorem prop_meet [DecidableEq N] [DecidableEq F] {A B : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (href : Refluent ns A B)
    {σ τ : Cmd N F} (hτ : τ ∈ A) (hσ : σ ∈ A ∪ B) (hex : ExecOrder ns σ τ) : σ ∈ A := by
  rcases Finset.mem_union.mp hσ with hσA | hσB
  · exact hσA
  · obtain ⟨Φ, hΦA, hΦB⟩ := (refluent_def ns A B).mp href
    obtain ⟨ΨA, hΨA⟩ := (setApplicable_iff_exists ns A Φ).mp hΦA
    obtain ⟨ΨB, hΨB⟩ := (setApplicable_iff_exists ns B Φ).mp hΦB
    obtain ⟨hA_vals, hA_unchanged⟩ := applySet_node_val ns hA hΨA
    have hσ_pre : Φ.val σ.node = σ.pre := ((applySet_node_val ns hB hΨB).1 σ hσB).1
    obtain ⟨_, hτ_post⟩ := hA_vals τ hτ
    rw [execOrder_def] at hex
    rcases hex with ⟨hpc, hσpre_t, hσpost_t, _, hτpost_t⟩ |
        ⟨hpc, hσpre_t, hσpost_t, _, hτpost_t⟩
    · have hσ_pre_ne : σ.pre ≠ .empty := by
        intro h0; rcases hσpre_t with h | h <;> simp [h0] at h
      have hσ_post_eq : σ.post = .empty := by
        cases h' : σ.post <;> simp [h'] at hσpost_t ⊢
      have hτ_post_ne : τ.post ≠ .dir := by
        intro h0; rcases hτpost_t with h | h <;> simp [h0] at h
      have hex_A : ∃ σ' ∈ A, σ'.node = σ.node := by
        by_contra hno
        have hnone : ∀ σ' ∈ A, σ'.node ≠ σ.node := fun σ' hσ' heq ↦ hno ⟨σ', hσ', heq⟩
        have hval : ΨA.val σ.node ≠ .empty := by
          rw [hA_unchanged σ.node hnone, hσ_pre]; exact hσ_pre_ne
        exact hτ_post_ne (hτ_post ▸ ΨA.tree_prop hpc hval)
      obtain ⟨σ', hσ'A, hnode⟩ := hex_A
      obtain ⟨hσ'_pre, hσ'_post⟩ := hA_vals σ' hσ'A
      have hpre_eq : σ'.pre = σ.pre := by rw [← hσ'_pre, hnode, hσ_pre]
      have hpost_eq : σ'.post = σ.post := by
        rw [hσ_post_eq]
        by_contra hne
        have hval : ΨA.val σ.node ≠ .empty := by rw [← hnode, hσ'_post]; exact hne
        exact hτ_post_ne (hτ_post ▸ ΨA.tree_prop hpc hval)
      exact (cmd_ext hnode hpre_eq hpost_eq) ▸ hσ'A
    · have hσ_pre_ne : σ.pre ≠ .dir := by
        intro h0; rcases hσpre_t with h | h <;> simp [h0] at h
      have hσ_post_eq : σ.post = .dir := by
        cases h' : σ.post <;> simp [h'] at hσpost_t ⊢
      have hτ_post_ne : τ.post ≠ .empty := by
        intro h0; rcases hτpost_t with h | h <;> simp [h0] at h
      have hΨA_dir : ΨA.val σ.node = .dir :=
        ΨA.tree_prop hpc (by rw [hτ_post]; exact hτ_post_ne)
      have hex_A : ∃ σ' ∈ A, σ'.node = σ.node := by
        by_contra hno
        have hnone : ∀ σ' ∈ A, σ'.node ≠ σ.node := fun σ' hσ' heq ↦ hno ⟨σ', hσ', heq⟩
        have heq := hA_unchanged σ.node hnone
        rw [hΨA_dir, hσ_pre] at heq
        exact hσ_pre_ne heq.symm
      obtain ⟨σ', hσ'A, hnode⟩ := hex_A
      obtain ⟨hσ'_pre, hσ'_post⟩ := hA_vals σ' hσ'A
      have hpre_eq : σ'.pre = σ.pre := by rw [← hσ'_pre, hnode, hσ_pre]
      have hpost_eq : σ'.post = σ.post := by
        rw [← hσ'_post, hnode, hΨA_dir, hσ_post_eq]
      exact (cmd_ext hnode hpre_eq hpost_eq) ▸ hσ'A

/-- If `A` and `B` are refluent canonical sets and `M` is a merger of `A` and `B`, then for any
`τ ∈ M` and `σ ∈ A ∪ B` with `σ ≪ τ`, we have `σ ∈ M`. -/
theorem prop_toM [DecidableEq N] [DecidableEq F] {A B M : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (href : Refluent ns A B)
    (hM : IsMerger ns A B M) {σ τ : Cmd N F} (hτ : τ ∈ M) (hσ : σ ∈ A ∪ B)
    (hex : ExecOrder ns σ τ) : σ ∈ M := by
  obtain ⟨hM_can, hM_sub, hM_max⟩ := (isMerger_def ns A B M).mp hM
  obtain ⟨Φ, hΦA, hΦB⟩ := (refluent_def ns A B).mp href
  obtain ⟨ΨA, hΨA⟩ := (setApplicable_iff_exists ns A Φ).mp hΦA
  obtain ⟨ΨB, hΨB⟩ := (setApplicable_iff_exists ns B Φ).mp hΦB
  have hΦ_pre : ∀ ω ∈ A ∪ B, Φ.val ω.node = ω.pre := by
    intro ω hω
    rcases Finset.mem_union.mp hω with hωA | hωB
    · exact ((applySet_node_val ns hA hΨA).1 ω hωA).1
    · exact ((applySet_node_val ns hB hΨB).1 ω hωB).1
  let R : ↑(A ∪ B) → ↑(A ∪ B) → Prop := fun x y ↦ ns.IsAnc y.1.node x.1.node
  have _ : IsTrans ↑(A ∪ B) R := ⟨fun _ _ _ h1 h2 ↦ ns.isAnc_trans h2 h1⟩
  have _ : Std.Irrefl R := ⟨fun x h ↦ ns.isAnc_irrefl x.1.node h⟩
  have hwf : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  have hmain : ∀ x : ↑(A ∪ B), ∀ τ ∈ M, ExecOrder ns x.1 τ → x.1 ∈ M := by
    intro x
    induction x using hwf.induction with
    | h x ih_wf =>
      intro τ hτM hex
      let σ := x.1
      have hσ : σ ∈ A ∪ B := x.2
      by_contra hσ_not_M
      have hno_node_M : ∀ σ' ∈ M, σ'.node ≠ σ.node := by
        intro σ' hσ'M hnode
        have hnbM : NonBreaking ns (execSort ns M) :=
          ((isCanonicalSeq_def ns _).mp (isCanonicalSeq_execSort ns hM_can)).2.2
        obtain ⟨Φ₀, Ψ₀, hΨ₀⟩ := (nonBreaking_iff_exists_some ns _).mp hnbM
        rw [← applySet_def] at hΨ₀
        have hM_vals := (applySet_node_val ns hM_can hΨ₀).1
        have hpre_eq : σ'.pre = σ.pre := by
          rw [← hΦ_pre σ' (hM_sub hσ'M), hnode, hΦ_pre σ hσ]
        have hpost_eq : σ'.post = σ.post := by
          rw [execOrder_def] at hex
          rcases hex with ⟨hpc, _, hσpost_t, _, hτpost_t⟩ | ⟨hpc, _, hσpost_t, _, hτpost_t⟩
          · have hσ_post_eq : σ.post = .empty := by
              dsimp only [σ]
              cases h' : x.1.post with
              | empty => rfl
              | file _ => simp [h'] at hσpost_t
              | dir => simp [h'] at hσpost_t
            have hτ_post_ne : τ.post ≠ .dir := by
              intro h0; rcases hτpost_t with h | h <;> simp [h0] at h
            rw [hσ_post_eq]
            by_contra hne
            have hval : Ψ₀.val σ'.node ≠ .empty := by rw [(hM_vals σ' hσ'M).2]; exact hne
            have hdir := Ψ₀.tree_prop (hnode ▸ hpc) hval
            rw [(hM_vals τ hτM).2] at hdir
            exact hτ_post_ne hdir
          · have hσ_post_eq : σ.post = .dir := by
              dsimp only [σ]
              cases h' : x.1.post with
              | empty => simp [h'] at hσpost_t
              | file _ => simp [h'] at hσpost_t
              | dir => rfl
            have hτ_post_ne : τ.post ≠ .empty := by
              intro h0; rcases hτpost_t with h | h <;> simp [h0] at h
            rw [← (hM_vals σ' hσ'M).2, hσ_post_eq]
            exact Ψ₀.tree_prop (hnode ▸ hpc) (by rw [(hM_vals τ hτM).2]; exact hτ_post_ne)
        exact hσ_not_M (show σ ∈ M from (cmd_ext hnode hpre_eq hpost_eq) ▸ hσ'M)
      let M' : Finset (Cmd N F) := insert σ M
      have hM_sub_M' : (M : Set (Cmd N F)) ⊆ (M' : Set (Cmd N F)) := by
        intro c hc; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hc)
      have hnot_can : ¬ IsCanonicalSet ns M' := by
        intro hcan
        have hsub_ins : M' ⊆ A ∪ B := Finset.insert_subset_iff.mpr ⟨hσ, hM_sub⟩
        have heq := hM_max M' hcan hsub_ins (Finset.subset_insert σ M)
        exact hσ_not_M (heq ▸ Finset.mem_insert_self σ M)
      have hnn_ins : ∀ ω ∈ M', ¬ ω.IsNull := by
        intro ω hω
        rcases Finset.mem_insert.mp hω with rfl | hωM
        · rcases Finset.mem_union.mp hσ with hσA | hσB
          · exact ((isCanonicalSet_def ns A).mp hA).1 σ hσA
          · exact ((isCanonicalSet_def ns B).mp hB).1 σ hσB
        · exact ((isCanonicalSet_def ns M).mp hM_can).1 ω hωM
      have hinj_ins : ∀ u ∈ M', ∀ v ∈ M', u.node = v.node → u = v := by
        intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | huM <;>
          rcases Finset.mem_insert.mp hv with rfl | hvM
        · rfl
        · exact (hno_node_M v hvM huv.symm).elim
        · exact (hno_node_M u huM huv).elim
        · exact ((isCanonicalSet_def ns M).mp hM_can).2.1 u huM v hvM huv
      have hnot_conn : ¬ ExecConnected ns (M' : Set (Cmd N F)) := by
        intro hconn
        exact hnot_can ((isCanonicalSet_def ns M').mpr ⟨hnn_ins, hinj_ins, hconn⟩)
      have hpair : ∃ σ' ∈ M, ns.Comparable σ.node σ'.node ∧
          ¬ ChainConnected ns (M' : Set (Cmd N F)) σ σ' := by
        by_contra hno
        apply hnot_conn
        rw [execConnected_def]
        intro u v hu hv huv
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | huM <;>
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hvM
        · exact ChainConnected.refl ns _ _
        · by_contra hnc; exact hno ⟨v, hvM, huv, hnc⟩
        · by_contra hnc
          exact hno ⟨u, huM, ns.comparable_symm huv, fun hc ↦ hnc hc.symm⟩
        · exact chainConnected_mono ns hM_sub_M'
            (((execConnected_def ns _).mp ((isCanonicalSet_def ns M).mp hM_can).2.2)
              huM hvM huv)
      obtain ⟨σ', hσ'M, hcomp_σσ', hnot_conn_σσ'⟩ := hpair
      have hσ_ne_σ' : σ.node ≠ σ'.node := (hno_node_M σ' hσ'M).symm
      have hincomp : ns.Incomp τ.node σ'.node := by
        rw [Namespace.incomp_def]
        intro hcomp_τσ'
        have hconn_M : ChainConnected ns (M : Set (Cmd N F)) τ σ' :=
          ((execConnected_def ns _).mp ((isCanonicalSet_def ns M).mp hM_can).2.2)
            hτM hσ'M hcomp_τσ'
        rcases (chainConnected_def ns _ _ _).mp hconn_M with hfwd | hbwd
        · apply hnot_conn_σσ'
          rw [chainConnected_def]
          left
          refine Relation.ReflTransGen.head
            ⟨Finset.mem_coe.mpr (Finset.mem_insert_self σ M),
              hM_sub_M' (Finset.mem_coe.mpr hτM), hex⟩ ?_
          exact reflTransGen_mono (fun _ _ ⟨ha, hb, he⟩ ↦ ⟨hM_sub_M' ha, hM_sub_M' hb, he⟩) hfwd
        · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hbwd with heq | htr
          · apply hnot_conn_σσ'
            rw [chainConnected_def]
            left
            exact Relation.ReflTransGen.single
              ⟨Finset.mem_coe.mpr (Finset.mem_insert_self σ M),
                hM_sub_M' (Finset.mem_coe.mpr hσ'M), heq ▸ hex⟩
          · have htr_ex := transGen_execOrder_of_sub ns htr
            rcases ExecOrder.same_dir_or_destr ns hex with ⟨_, hτ_des, hpc⟩ | ⟨_, hτ_con, hpc⟩
            · rcases execOrder_transGen_dir ns htr_ex with ⟨_, _, hτ_anc_σ'⟩ | ⟨_, hτ_con, _⟩
              · rcases (Namespace.comparable_def ns _ _).mp hcomp_σσ' with hle | hge
                · have hanc : ns.IsAnc σ.node σ'.node :=
                    (ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hle, hσ_ne_σ'⟩
                  obtain ⟨ω, hωM, hω_node⟩ :=
                    chainConnected_between ns hconn_M (ns.isAnc_of_parent hpc) hanc
                  exact hno_node_M ω hωM hω_node
                · have hanc : ns.IsAnc σ'.node σ.node :=
                    (ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hge, hσ_ne_σ'.symm⟩
                  obtain ⟨q, hσ'q, hqσ⟩ := ns.isAnc_iff_exists_parent_bot.mp hanc
                  have hqτ : q = τ.node := Option.some.inj (hqσ.symm.trans hpc)
                  exact ns.isAnc_irrefl τ.node
                    (ns.isAnc_of_isAnc_of_isAncEq hτ_anc_σ' (hqτ ▸ hσ'q))
              · rw [Cmd.isDestructor_def] at hτ_des
                rw [Cmd.isConstructor_def] at hτ_con
                omega
            · rcases execOrder_transGen_dir ns htr_ex with ⟨_, hτ_des, _⟩ | ⟨_, _, hσ'_anc_τ⟩
              · rw [Cmd.isConstructor_def] at hτ_con
                rw [Cmd.isDestructor_def] at hτ_des
                omega
              · rcases (Namespace.comparable_def ns _ _).mp hcomp_σσ' with hle | hge
                · have hanc : ns.IsAnc σ.node σ'.node :=
                    (ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hle, hσ_ne_σ'⟩
                  obtain ⟨q, hσ'q, hqτ⟩ := ns.isAnc_iff_exists_parent_bot.mp hσ'_anc_τ
                  have hqσ : q = σ.node := Option.some.inj (hqτ.symm.trans hpc)
                  exact ns.isAnc_irrefl σ.node
                    (ns.isAnc_of_isAnc_of_isAncEq hanc (hqσ ▸ hσ'q))
                · have hanc : ns.IsAnc σ'.node σ.node :=
                    (ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hge, hσ_ne_σ'.symm⟩
                  obtain ⟨ω, hωM, hω_node⟩ :=
                    chainConnected_between ns hconn_M.symm hanc (ns.isAnc_of_parent hpc)
                  exact hno_node_M ω hωM hω_node
      have hcon_pair : σ.IsConstructor ∧ τ.IsConstructor ∧
          ns.parent τ.node = some σ.node ∧ σ.pre ≠ .dir ∧ σ.post = .dir := by
        rw [execOrder_def] at hex
        rcases hex with ⟨hpc, _⟩ | ⟨hpc, hσpre_t, hσpost_t, hτpre_t, hτpost_t⟩
        · exfalso
          apply (Namespace.incomp_def ns _ _).mp hincomp
          rcases (Namespace.comparable_def ns _ _).mp hcomp_σσ' with hle | hge
          · exact (Namespace.comparable_def ns _ _).mpr
              (Or.inl (ns.isAncEq_trans (ns.isAncEq_of_parent hpc) hle))
          · have hanc : ns.IsAnc σ'.node σ.node :=
              (ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hge, hσ_ne_σ'.symm⟩
            obtain ⟨q, hσ'q, hqσ⟩ := ns.isAnc_iff_exists_parent_bot.mp hanc
            have hqτ : q = τ.node := Option.some.inj (hqσ.symm.trans hpc)
            exact (Namespace.comparable_def ns _ _).mpr (Or.inr (hqτ ▸ hσ'q))
        · have hσ_pre_ne : σ.pre ≠ .dir := by
            intro h0
            dsimp only [σ] at h0
            rcases hσpre_t with h | h <;> simp [h0] at h
          have hσ_post_eq : σ.post = .dir := by
            dsimp only [σ]
            cases h' : x.1.post with
            | empty => simp [h'] at hσpost_t
            | file _ => simp [h'] at hσpost_t
            | dir => rfl
          have hσc : σ.IsConstructor := by
            dsimp only [σ]
            rw [Cmd.isConstructor_def, hσpost_t, NodeType.rank_dir]
            rcases hσpre_t with h | h <;> simp [h]
          have hτc : τ.IsConstructor := by
            rw [Cmd.isConstructor_def, hτpre_t, NodeType.rank_empty]
            rcases hτpost_t with h | h <;> simp [h]
          exact ⟨hσc, hτc, hpc, hσ_pre_ne, hσ_post_eq⟩
      obtain ⟨hσ_con, _, hpc_τσ, hσ_pre_ne_dir, hσ_post_dir⟩ := hcon_pair
      have hσ_anc_σ' : ns.IsAnc σ.node σ'.node := by
        rcases (Namespace.comparable_def ns _ _).mp hcomp_σσ' with hle | hge
        · exact (ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hle, hσ_ne_σ'⟩
        · exfalso
          apply (Namespace.incomp_def ns _ _).mp hincomp
          exact (Namespace.comparable_def ns _ _).mpr
            (Or.inr (ns.isAncEq_trans hge (ns.isAncEq_of_parent hpc_τσ)))
      have hΦ_σ'_empty : Φ.val σ'.node = .empty :=
        Φ.val_eq_empty_of_isAnc_of_ne_dir hσ_anc_σ'
          (by rw [hΦ_pre σ hσ]; exact hσ_pre_ne_dir)
      have hcontra : ∀ (X : Finset (Cmd N F)) (hX : IsCanonicalSet ns X)
          (hX_sub : X ⊆ A ∪ B) {ΨX : Filesystem ns F},
          applySet ns X Φ = some ΨX → σ' ∈ X → False := by
        intro X hX hX_sub ΨX hΨX hσ'X
        obtain ⟨hX_vals, hX_unchanged⟩ := applySet_node_val ns hX hΨX
        have hσ'_pre_empty : σ'.pre = .empty := by
          rw [← (hX_vals σ' hσ'X).1, hΦ_σ'_empty]
        have hσ'_nn : ¬ σ'.IsNull := ((isCanonicalSet_def ns X).mp hX).1 σ' hσ'X
        have hσ'_post_ne : σ'.post ≠ .empty := by
          intro h0
          exact hσ'_nn ((Cmd.isNull_def σ').mpr (hσ'_pre_empty.trans h0.symm))
        have hΨX_σ_dir : ΨX.val σ.node = .dir :=
          ΨX.val_eq_dir_of_isAnc hσ_anc_σ' (by rw [(hX_vals σ' hσ'X).2]; exact hσ'_post_ne)
        have hσ_in_X : σ ∈ X := by
          have hex_X : ∃ σ'' ∈ X, σ''.node = σ.node := by
            by_contra hno
            have hnone : ∀ σ'' ∈ X, σ''.node ≠ σ.node := fun σ'' hσ'' heq ↦ hno ⟨σ'', hσ'', heq⟩
            have heq := hX_unchanged σ.node hnone
            rw [hΨX_σ_dir, hΦ_pre σ hσ] at heq
            exact hσ_pre_ne_dir heq.symm
          obtain ⟨σ'', hσ''X, hnode''⟩ := hex_X
          obtain ⟨hσ''_pre, hσ''_post⟩ := hX_vals σ'' hσ''X
          have hpre_eq : σ''.pre = σ.pre := by rw [← hσ''_pre, hnode'', hΦ_pre σ hσ]
          have hpost_eq : σ''.post = σ.post := by
            rw [← hσ''_post, hnode'', hΨX_σ_dir, hσ_post_dir]
          exact (cmd_ext hnode'' hpre_eq hpost_eq) ▸ hσ''X
        have hconn_X : ChainConnected ns (X : Set (Cmd N F)) σ σ' :=
          ((execConnected_def ns _).mp ((isCanonicalSet_def ns X).mp hX).2.2)
            hσ_in_X hσ'X ((Namespace.comparable_def ns _ _).mpr
              (Or.inl (ns.isAncEq_of_isAnc hσ_anc_σ')))
        have hfwd_X : Relation.ReflTransGen
            (fun a b ↦ a ∈ (X : Set (Cmd N F)) ∧ b ∈ (X : Set (Cmd N F)) ∧ ExecOrder ns a b)
            σ σ' := by
          rcases (chainConnected_def ns _ _ _).mp hconn_X with h1 | h2
          · exact h1
          · exfalso
            have hσ'_con : σ'.IsConstructor := by
              rw [Cmd.isConstructor_def, hσ'_pre_empty, NodeVal.type_empty, NodeType.rank_empty]
              cases h' : σ'.post with
              | empty => exact (hσ'_post_ne h').elim
              | file _ => simp
              | dir => simp
            have hanc_rev := execOrder_chain_constr_anc ns h2 hσ'_con
            exact ns.isAnc_irrefl σ.node (ns.isAnc_of_isAnc_of_isAncEq hσ_anc_σ' hanc_rev)
        have lift_chain : ∀ {u : Cmd N F},
            Relation.ReflTransGen
              (fun a b ↦ a ∈ (X : Set (Cmd N F)) ∧ b ∈ (X : Set (Cmd N F)) ∧ ExecOrder ns a b)
              u σ' →
            u.IsConstructor → ns.IsAnc σ.node u.node →
            u ∈ M ∧ Relation.ReflTransGen
              (fun a b ↦ a ∈ (M' : Set (Cmd N F)) ∧
                b ∈ (M' : Set (Cmd N F)) ∧ ExecOrder ns a b)
              u σ' := by
          intro u hu hu_con hu_anc
          induction hu using Relation.ReflTransGen.head_induction_on with
          | refl => exact ⟨hσ'M, Relation.ReflTransGen.refl⟩
          | @head u w hstep _ ih_chain =>
            rcases ExecOrder.same_dir_or_destr ns hstep.2.2 with ⟨hdes, _⟩ | ⟨_, hw_con, hpw⟩
            · exfalso
              rw [Cmd.isConstructor_def] at hu_con; rw [Cmd.isDestructor_def] at hdes; omega
            · have hw_anc : ns.IsAnc σ.node w.node :=
                ns.isAnc_trans hu_anc (ns.isAnc_of_parent hpw)
              obtain ⟨hwM, hpath⟩ := ih_chain hw_con hw_anc
              have huM : u ∈ M := ih_wf ⟨u, hX_sub hstep.1⟩ hu_anc w hwM hstep.2.2
              exact ⟨huM, Relation.ReflTransGen.head
                ⟨hM_sub_M' (Finset.mem_coe.mpr huM),
                  hM_sub_M' (Finset.mem_coe.mpr hwM), hstep.2.2⟩ hpath⟩
        cases hfwd_X using Relation.ReflTransGen.head_induction_on with
        | refl => exact hσ_not_M hσ'M
        | @head _ c₁ hstep hrest =>
          rcases ExecOrder.same_dir_or_destr ns hstep.2.2 with ⟨hdes, _⟩ | ⟨_, hc₁_con, hpc₁⟩
          · exfalso
            rw [Cmd.isConstructor_def] at hσ_con; rw [Cmd.isDestructor_def] at hdes; omega
          · have hc₁_anc : ns.IsAnc σ.node c₁.node := ns.isAnc_of_parent hpc₁
            obtain ⟨hc₁M, hpath⟩ := lift_chain hrest hc₁_con hc₁_anc
            apply hnot_conn_σσ'
            rw [chainConnected_def]
            left
            exact Relation.ReflTransGen.head
              ⟨Finset.mem_coe.mpr (Finset.mem_insert_self σ M),
                hM_sub_M' (Finset.mem_coe.mpr hc₁M), hstep.2.2⟩ hpath
      rcases Finset.mem_union.mp (hM_sub hσ'M) with hσ'A | hσ'B
      · exact (hcontra A hA Finset.subset_union_left hΨA hσ'A).elim
      · exact (hcontra B hB Finset.subset_union_right hΨB hσ'B).elim
  exact hmain ⟨σ, hσ⟩ τ hτ hex

/-- Left initial-segment decomposition for a merger: `A ∩ M ⋐ A` and `A ∩ M ⋐ M`. -/
theorem prop_thm_bc [DecidableEq N] [DecidableEq F] {A B M : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (href : Refluent ns A B)
    (hM : IsMerger ns A B M) :
    SubCanonical ns (A ∩ M) A ∧ SubCanonical ns (A ∩ M) M := by
  have hM_can : IsCanonicalSet ns M := ((isMerger_def ns A B M).mp hM).1
  have hM_sub : M ⊆ A ∪ B := ((isMerger_def ns A B M).mp hM).2.1
  constructor
  · refine (prop5_subCanonical_iff ns hA Finset.inter_subset_left).mpr ?_
    intro σ τ hσA hτAM hex
    exact Finset.mem_inter.mpr ⟨hσA,
      prop_toM ns hA hB href hM (Finset.mem_inter.mp hτAM).2 (Finset.mem_union_left B hσA) hex⟩
  · refine (prop5_subCanonical_iff ns hM_can Finset.inter_subset_right).mpr ?_
    intro σ τ hσM hτAM hex
    exact Finset.mem_inter.mpr ⟨prop_meet ns hA hB href (Finset.mem_inter.mp hτAM).1
      (hM_sub hσM) hex, hσM⟩

/-- Right initial-segment decomposition for a merger: `B ∩ M ⋐ B` and `B ∩ M ⋐ M`. -/
theorem prop_thm_bc_right [DecidableEq N] [DecidableEq F] {A B M : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (href : Refluent ns A B)
    (hM : IsMerger ns A B M) :
    SubCanonical ns (B ∩ M) B ∧ SubCanonical ns (B ∩ M) M :=
  prop_thm_bc ns hB hA href.symm hM.symm

/-! ### 3. Union of Independent Canonical Sets (`prop:indepAB`) -/

private theorem applyCmd_of_agree_comparable {σ : Cmd N F} {Φ₁ Φ₂ Φ₁' : Filesystem ns F}
    (hcmd : applyCmd ns σ Φ₁ = some Φ₁')
    (hagree : ∀ k : N, ns.Comparable k σ.node → Φ₂.val k = Φ₁.val k) :
    ∃ Φ₂' : Filesystem ns F, applyCmd ns σ Φ₂ = some Φ₂' ∧
      (∀ k : N, ns.Incomp k σ.node → Φ₂'.val k = Φ₂.val k) ∧
      (∀ k : N, ns.Comparable k σ.node → Φ₂'.val k = Φ₁'.val k) := by
  classical
  have happ₁ := applyCmd_applicable ns hcmd
  have happ₂ : σ.Applicable ns Φ₂ := by
    rw [Cmd.applicable_def]
    refine ⟨(hagree σ.node (Namespace.comparable_refl ns σ.node)).trans
        (Cmd.applicable_pre ns happ₁), fun p c hpc hc ↦ ?_⟩
    rcases hc with ⟨rfl, hc0⟩ | ⟨hc_ne, hc0⟩
    · have hp_comp : ns.Comparable p σ.node :=
        (ns.comparable_def _ _).mpr (Or.inl (ns.isAncEq_of_parent hpc))
      rcases Cmd.applicable_tree ns happ₁ hpc (Or.inl ⟨rfl, hc0⟩) with
        ⟨hp, hp_dir⟩ | ⟨hp, hp_dir⟩
      · exact Or.inl ⟨hp, hp_dir⟩
      · exact Or.inr ⟨hp, (hagree p hp_comp).trans hp_dir⟩
    · by_cases hp_eq : p = σ.node
      · subst hp_eq
        have hc_comp : ns.Comparable c σ.node :=
          (ns.comparable_def _ _).mpr (Or.inr (ns.isAncEq_of_parent hpc))
        have hc1 : Φ₁.val c ≠ .empty := by rwa [← hagree c hc_comp]
        rcases Cmd.applicable_tree ns happ₁ hpc (Or.inr ⟨hc_ne, hc1⟩) with
          ⟨_, hpost⟩ | ⟨hp, _⟩
        · exact Or.inl ⟨rfl, hpost⟩
        · exact (hp rfl).elim
      · exact Or.inr ⟨hp_eq, Φ₂.tree_prop hpc hc0⟩
  obtain ⟨Φ₂', hcmd₂⟩ := applyCmd_of_applicable ns happ₂
  refine ⟨Φ₂', hcmd₂, ?_, ?_⟩
  · intro k hk
    exact applyCmd_val_ne ns hcmd₂ (ns.incomp_ne hk)
  · intro k hk
    by_cases hkn : k = σ.node
    · subst hkn
      rw [applyCmd_val_self ns hcmd₂, applyCmd_val_self ns hcmd]
    · rw [applyCmd_val_ne ns hcmd₂ hkn, applyCmd_val_ne ns hcmd hkn, hagree k hk]

private theorem applySeq_isSome_of_agree_comparable {β : List (Cmd N F)}
    {Φ₁ Φ₂ Ψ₁ : Filesystem ns F} (hseq : applySeq ns β Φ₁ = some Ψ₁)
    (hagree : ∀ k : N, (∃ τ ∈ β, ns.Comparable k τ.node) → Φ₂.val k = Φ₁.val k) :
    (applySeq ns β Φ₂).isSome := by
  induction β generalizing Φ₁ Φ₂ with
  | nil => simp
  | cons σ rest ih =>
    rw [applySeq_cons, Option.bind_eq_some_iff] at hseq
    obtain ⟨Φ₁', hcmd₁, hrest⟩ := hseq
    have hagree_σ : ∀ k : N, ns.Comparable k σ.node → Φ₂.val k = Φ₁.val k :=
      fun k hk ↦ hagree k ⟨σ, List.mem_cons_self, hk⟩
    obtain ⟨Φ₂', hcmd₂, _, _⟩ := applyCmd_of_agree_comparable ns hcmd₁ hagree_σ
    rw [applySeq_cons, hcmd₂, Option.bind_some]
    refine ih hrest ?_
    intro k ⟨τ, hτ, hkτ⟩
    by_cases hkn : k = σ.node
    · subst hkn
      rw [applyCmd_val_self ns hcmd₂, applyCmd_val_self ns hcmd₁]
    · rw [applyCmd_val_ne ns hcmd₂ hkn, applyCmd_val_ne ns hcmd₁ hkn]
      exact hagree k ⟨τ, List.mem_cons_of_mem σ hτ, hkτ⟩

private theorem isCanonicalSet_union_of_setIncomp [DecidableEq N] [DecidableEq F]
    {A B : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B)
    (hindep : SetIncomp ns (A \ B) (B \ A)) : IsCanonicalSet ns (A ∪ B) := by
  rw [setIncomp_def] at hindep
  obtain ⟨hAnn, hAinj, hAconn⟩ := (isCanonicalSet_def ns A).mp hA
  obtain ⟨hBnn, hBinj, hBconn⟩ := (isCanonicalSet_def ns B).mp hB
  rw [execConnected_def] at hAconn hBconn
  rw [isCanonicalSet_def]
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ
    rcases Finset.mem_union.mp hσ with hσA | hσB
    · exact hAnn σ hσA
    · exact hBnn σ hσB
  · intro σ hσ τ hτ hnode
    rcases Finset.mem_union.mp hσ with hσA | hσB <;>
      rcases Finset.mem_union.mp hτ with hτA | hτB
    · exact hAinj σ hσA τ hτA hnode
    · by_cases hσB : σ ∈ B
      · exact hBinj σ hσB τ hτB hnode
      · by_cases hτA : τ ∈ A
        · exact hAinj σ hσA τ hτA hnode
        · exact (ns.incomp_ne (hindep σ (Finset.mem_sdiff.mpr ⟨hσA, hσB⟩)
            τ (Finset.mem_sdiff.mpr ⟨hτB, hτA⟩)) hnode).elim
    · by_cases hσA : σ ∈ A
      · exact hAinj σ hσA τ hτA hnode
      · by_cases hτB : τ ∈ B
        · exact hBinj σ hσB τ hτB hnode
        · exact (ns.incomp_ne (ns.incomp_symm (hindep τ (Finset.mem_sdiff.mpr ⟨hτA, hτB⟩)
            σ (Finset.mem_sdiff.mpr ⟨hσB, hσA⟩))) hnode).elim
    · exact hBinj σ hσB τ hτB hnode
  · rw [execConnected_def]
    intro σ τ hσ hτ hcomp
    have hA_sub : (A : Set (Cmd N F)) ⊆ (A ∪ B : Finset (Cmd N F)) := by
      intro c hc; exact Finset.mem_coe.mpr (Finset.mem_union_left B hc)
    have hB_sub : (B : Set (Cmd N F)) ⊆ (A ∪ B : Finset (Cmd N F)) := by
      intro c hc; exact Finset.mem_coe.mpr (Finset.mem_union_right A hc)
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hσ) with hσA | hσB <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hτ) with hτA | hτB
    · exact chainConnected_mono ns hA_sub (hAconn hσA hτA hcomp)
    · by_cases hσB : σ ∈ B
      · exact chainConnected_mono ns hB_sub (hBconn hσB hτB hcomp)
      · by_cases hτA : τ ∈ A
        · exact chainConnected_mono ns hA_sub (hAconn hσA hτA hcomp)
        · exact ((Namespace.incomp_def ns _ _).mp (hindep σ (Finset.mem_sdiff.mpr ⟨hσA, hσB⟩)
            τ (Finset.mem_sdiff.mpr ⟨hτB, hτA⟩)) hcomp).elim
    · by_cases hσA : σ ∈ A
      · exact chainConnected_mono ns hA_sub (hAconn hσA hτA hcomp)
      · by_cases hτB : τ ∈ B
        · exact chainConnected_mono ns hB_sub (hBconn hσB hτB hcomp)
        · exact ((Namespace.incomp_def ns _ _).mp (ns.incomp_symm
            (hindep τ (Finset.mem_sdiff.mpr ⟨hτA, hτB⟩)
              σ (Finset.mem_sdiff.mpr ⟨hσB, hσA⟩))) hcomp).elim
    · exact chainConnected_mono ns hB_sub (hBconn hσB hτB hcomp)

private theorem setApplicable_union_disjoint_of_setIncomp [DecidableEq N] [DecidableEq F]
    {X Y : Finset (Cmd N F)} (hX : IsCanonicalSet ns X) (hY : IsCanonicalSet ns Y)
    (hindep : SetIncomp ns X Y) {Φ : Filesystem ns F}
    (hΦX : SetApplicable ns X Φ) (hΦY : SetApplicable ns Y Φ) :
    SetApplicable ns (X ∪ Y) Φ := by
  rw [setIncomp_def] at hindep
  have hXY_can : IsCanonicalSet ns (X ∪ Y) := by
    refine isCanonicalSet_union_of_setIncomp ns hX hY ?_
    rw [setIncomp_def]
    intro σ hσ τ hτ
    exact hindep σ (Finset.mem_sdiff.mp hσ).1 τ (Finset.mem_sdiff.mp hτ).1
  let α := execSort ns X
  let β := execSort ns Y
  have hnd : (α ++ β).Nodup := by
    refine List.nodup_append.mpr ⟨execSort_nodup ns X, execSort_nodup ns Y, ?_⟩
    intro σ hσ τ hτ heq
    subst heq
    exact ns.incomp_ne (hindep σ ((mem_execSort ns).mp hσ) σ ((mem_execSort ns).mp hτ)) rfl
  have hmem : ∀ σ, σ ∈ α ++ β ↔ σ ∈ X ∪ Y := by
    intro σ
    simp only [α, β, List.mem_append, mem_execSort, Finset.mem_union]
  have hhon : HonorsExecOrder ns (α ++ β) := by
    rw [honorsExecOrder_def]
    intro i j hi hj hex
    have hhonα := execSort_honors ns X
    have hhonβ := execSort_honors ns Y
    rw [honorsExecOrder_def] at hhonα hhonβ
    by_cases hi_α : i < α.length <;> by_cases hj_α : j < α.length
    · rw [List.getElem_append_left hi_α, List.getElem_append_left hj_α] at hex
      exact hhonα hi_α hj_α hex
    · omega
    · exfalso
      have hi_β : i - α.length < β.length := by simp at hi; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hi_α),
        List.getElem_append_left hj_α] at hex
      have hσY : β[i - α.length] ∈ Y := (mem_execSort ns).mp (List.getElem_mem hi_β)
      have hτX : α[j] ∈ X := (mem_execSort ns).mp (List.getElem_mem hj_α)
      exact ((Namespace.incomp_def ns _ _).mp
        (ns.incomp_symm (hindep _ hτX _ hσY)) (ExecOrder.comparable ns hex)).elim
    · have hi_β : i - α.length < β.length := by simp at hi; omega
      have hj_β : j - α.length < β.length := by simp at hj; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hi_α),
        List.getElem_append_right (Nat.le_of_not_lt hj_α)] at hex
      have hlt := hhonβ hi_β hj_β hex
      omega
  have hcan_seq : IsCanonicalSeq ns (α ++ β) :=
    isCanonicalSeq_of_nodup_honors ns hXY_can hnd hmem hhon
  rw [setApplicable_iff_applySeq ns hXY_can hcan_seq hmem Φ, applySeq_append]
  obtain ⟨ΨX, hΨX⟩ := (setApplicable_iff_exists ns X Φ).mp hΦX
  obtain ⟨ΨY, hΨY⟩ := (setApplicable_iff_exists ns Y Φ).mp hΦY
  have hαX : applySeq ns α Φ = some ΨX := by rwa [← applySet_def]
  have hβY : applySeq ns β Φ = some ΨY := by rwa [← applySet_def]
  rw [hαX, Option.bind_some]
  refine applySeq_isSome_of_agree_comparable ns hβY ?_
  intro k ⟨τ, hτ, hkτ⟩
  have hτY : τ ∈ Y := (mem_execSort ns).mp hτ
  refine (applySet_node_val ns hX hΨX).2 k fun σ hσX hσk ↦ ?_
  exact (Namespace.incomp_def ns _ _).mp (hindep σ hσX τ hτY) (hσk ▸ hkτ)

/-- If `A` and `B` are canonical sets both applicable to `Φ` and `A \ B ∥ B \ A`, then `A ∪ B`
is canonical and applicable to `Φ`. -/
theorem prop_indepAB [DecidableEq N] [DecidableEq F] {A B : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) {Φ : Filesystem ns F}
    (hΦA : SetApplicable ns A Φ) (hΦB : SetApplicable ns B Φ)
    (hindep : SetIncomp ns (A \ B) (B \ A)) :
    IsCanonicalSet ns (A ∪ B) ∧ SetApplicable ns (A ∪ B) Φ := by
  have hAB : IsCanonicalSet ns (A ∪ B) := isCanonicalSet_union_of_setIncomp ns hA hB hindep
  refine ⟨hAB, ?_⟩
  let C := A ∩ B
  have href : Refluent ns A B := ⟨Φ, hΦA, hΦB⟩
  have hCA : SubCanonical ns C A := by
    refine (prop5_subCanonical_iff ns hA Finset.inter_subset_left).mpr ?_
    intro σ τ hσA hτC hex
    exact Finset.mem_inter.mpr ⟨hσA,
      prop_meet ns hB hA href.symm (Finset.mem_inter.mp hτC).2 (Finset.mem_union_right B hσA) hex⟩
  have hCB : SubCanonical ns C B := by
    refine (prop5_subCanonical_iff ns hB Finset.inter_subset_right).mpr ?_
    intro σ τ hσB hτC hex
    exact Finset.mem_inter.mpr ⟨prop_meet ns hA hB href (Finset.mem_inter.mp hτC).1
      (Finset.mem_union_right A hσB) hex, hσB⟩
  have hCAB : SubCanonical ns C (A ∪ B) := by
    have hsub : C ⊆ A ∪ B := Finset.inter_subset_left.trans Finset.subset_union_left
    refine (prop5_subCanonical_iff ns hAB hsub).mpr ?_
    intro σ τ hσAB hτC hex
    exact Finset.mem_inter.mpr
      ⟨prop_meet ns hA hB href (Finset.mem_inter.mp hτC).1 hσAB hex,
       prop_meet ns hB hA href.symm (Finset.mem_inter.mp hτC).2
         (Finset.union_comm A B ▸ hσAB) hex⟩
  obtain ⟨_, hAC_can⟩ := prop5_canonical_of_subCanonical ns hA hCA
  obtain ⟨_, hBC_can⟩ := prop5_canonical_of_subCanonical ns hB hCB
  have hsdiff_A : A \ C = A \ B := by
    ext x; simp only [C, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hsdiff_B : B \ C = B \ A := by
    ext x; simp only [C, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hsdiff_AB : (A ∪ B) \ C = (A \ B) ∪ (B \ A) := by
    ext x; simp only [C, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
  rw [hsdiff_A] at hAC_can
  rw [hsdiff_B] at hBC_can
  rw [setApplicable_def, applySet_subCanonical ns hAB hCAB Φ, hsdiff_AB]
  have hΦA' := hΦA
  rw [setApplicable_def, applySet_subCanonical ns hA hCA Φ, hsdiff_A, Option.isSome_iff_exists]
    at hΦA'
  obtain ⟨ΨA, hΨA⟩ := hΦA'
  rw [Option.bind_eq_some_iff] at hΨA
  obtain ⟨ΦC, hΦC, hΦ_AC⟩ := hΨA
  have hΦB' := hΦB
  rw [setApplicable_def, applySet_subCanonical ns hB hCB Φ, hsdiff_B, hΦC, Option.bind_some]
    at hΦB'
  have hΦC_AC : SetApplicable ns (A \ B) ΦC :=
    (setApplicable_iff_exists ns (A \ B) ΦC).mpr ⟨ΨA, hΦ_AC⟩
  have hΦC_BC : SetApplicable ns (B \ A) ΦC := by
    rw [setApplicable_def]; exact hΦB'
  have hΦC_union :=
    setApplicable_union_disjoint_of_setIncomp ns hAC_can hBC_can hindep hΦC_AC hΦC_BC
  rw [hΦC, Option.bind_some]
  exact (setApplicable_def ns ((A \ B) ∪ (B \ A)) ΦC).mp hΦC_union

/-! ### 4. The Fundamental Synchronization Theorem (`thm:merge`) -/

private theorem semEquiv_of_subCanonical [DecidableEq N] [DecidableEq F]
    {A B : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hsub : SubCanonical ns B A) :
    SemEquiv ns (execSort ns A) (execSort ns B ++ execSort ns (A \ B)) := by
  rw [semEquiv_def]
  intro Φ
  have hfun : applySet ns (A \ B) = applySeq ns (execSort ns (A \ B)) :=
    funext fun Ψ ↦ applySet_def ns (A \ B) Ψ
  rw [← applySet_def, applySet_subCanonical ns hA hsub Φ, applySeq_append, hfun,
    ← applySet_def]

/-- Fundamental Synchronization Theorem, part (a): `A ∘ (A \ M)⁻¹ ∘ (M \ A) ⊑ M`. -/
theorem thm_merge_a [DecidableEq N] [DecidableEq F] {A B M : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (href : Refluent ns A B)
    (hM : IsMerger ns A B M) :
    SemLe ns (execSort ns A ++ invSeq (execSort ns (A \ M)) ++ execSort ns (M \ A))
      (execSort ns M) := by
  obtain ⟨hsubA, hsubM⟩ := prop_thm_bc ns hA hB href hM
  have hM_can : IsCanonicalSet ns M := ((isMerger_def ns A B M).mp hM).1
  have hsdiff_A : A \ (A ∩ M) = A \ M := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hsdiff_M : M \ (A ∩ M) = M \ A := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have heqA := semEquiv_of_subCanonical ns hA hsubA
  have heqM := semEquiv_of_subCanonical ns hM_can hsubM
  rw [hsdiff_A] at heqA
  rw [hsdiff_M] at heqM
  let α₂ := execSort ns (A ∩ M)
  let α₁ := execSort ns (A \ M)
  let β' := execSort ns (M \ A)
  have h1 : SemEquiv ns (execSort ns A ++ invSeq α₁ ++ β')
      (α₂ ++ (α₁ ++ invSeq α₁) ++ β') := by
    have htmp := semEquiv_append_right ns (β := invSeq α₁ ++ β') heqA
    simpa [List.append_assoc, α₂, α₁, β'] using htmp
  have h2 : SemLe ns (α₂ ++ (α₁ ++ invSeq α₁) ++ β') (α₂ ++ [] ++ β') :=
    semLe_append_right ns (semLe_append_left ns (semLe_inv_nil ns α₁))
  have h3 : SemLe ns (α₂ ++ [] ++ β') (execSort ns M) := by
    have htmp : α₂ ++ [] ++ β' = α₂ ++ β' := by simp
    rw [htmp]
    exact ((semEquiv_iff_semLe ns _ _).mp (semEquiv_symm ns heqM)).1
  exact semLe_congr_left ns (semEquiv_symm ns h1) (semLe_trans ns h2 h3)

/-- Fundamental Synchronization Theorem, part (b): `B ∘ (B \ M)⁻¹ ∘ (M \ B) ⊑ M`. -/
theorem thm_merge_b [DecidableEq N] [DecidableEq F] {A B M : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (href : Refluent ns A B)
    (hM : IsMerger ns A B M) :
    SemLe ns (execSort ns B ++ invSeq (execSort ns (B \ M)) ++ execSort ns (M \ B))
      (execSort ns M) :=
  thm_merge_a ns hB hA href.symm hM.symm

private theorem mem_subCanonical_of_reflTransGen [DecidableEq N] [DecidableEq F]
    {S M : Finset (Cmd N F)} (hM : IsCanonicalSet ns M) (hsub : SubCanonical ns S M)
    {a b : Cmd N F}
    (h : Relation.ReflTransGen
      (fun x y ↦ x ∈ (M : Set (Cmd N F)) ∧ y ∈ (M : Set (Cmd N F)) ∧ ExecOrder ns x y) a b)
    (hb : b ∈ S) : a ∈ S := by
  have hclosed := (prop5_subCanonical_iff ns hM ((subCanonical_def ns S M).mp hsub).1).mp hsub
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hb
  | @head x w hstep _ ih => exact hclosed hstep.1 ih hstep.2.2

/-- Fundamental Synchronization Theorem, part (c): if both `A` and `B` are applicable to `Φ`, then
`M`, `A ∘ (A \ M)⁻¹ ∘ (M \ A)`, and `B ∘ (B \ M)⁻¹ ∘ (M \ B)` are all applicable to `Φ` and
produce the exact same filesystem `M Φ`. -/
theorem thm_merge_c [DecidableEq N] [DecidableEq F] {A B M : Finset (Cmd N F)}
    (hA : IsCanonicalSet ns A) (hB : IsCanonicalSet ns B) (hM : IsMerger ns A B M)
    {Φ : Filesystem ns F} (hΦA : SetApplicable ns A Φ) (hΦB : SetApplicable ns B Φ) :
    SetApplicable ns M Φ ∧
    (applySeq ns (execSort ns A ++ invSeq (execSort ns (A \ M)) ++
      execSort ns (M \ A)) Φ).isSome ∧
    (applySeq ns (execSort ns B ++ invSeq (execSort ns (B \ M)) ++
      execSort ns (M \ B)) Φ).isSome ∧
    applySeq ns (execSort ns A ++ invSeq (execSort ns (A \ M)) ++ execSort ns (M \ A)) Φ =
      applySet ns M Φ ∧
    applySeq ns (execSort ns B ++ invSeq (execSort ns (B \ M)) ++ execSort ns (M \ B)) Φ =
      applySet ns M Φ := by
  have href : Refluent ns A B := ⟨Φ, hΦA, hΦB⟩
  have hM_can : IsCanonicalSet ns M := ((isMerger_def ns A B M).mp hM).1
  have hM_sub : M ⊆ A ∪ B := ((isMerger_def ns A B M).mp hM).2.1
  let A₂ := A ∩ M
  let B₂ := B ∩ M
  obtain ⟨hA₂A, hA₂M⟩ := prop_thm_bc ns hA hB href hM
  obtain ⟨hB₂B, hB₂M⟩ := prop_thm_bc_right ns hA hB href hM
  have hA₂_can : IsCanonicalSet ns A₂ := (prop5_canonical_of_subCanonical ns hA hA₂A).1
  have hB₂_can : IsCanonicalSet ns B₂ := (prop5_canonical_of_subCanonical ns hB hB₂B).1
  have hΦA₂ : SetApplicable ns A₂ Φ := setApplicable_of_subCanonical ns hA hA₂A hΦA
  have hΦB₂ : SetApplicable ns B₂ Φ := setApplicable_of_subCanonical ns hB hB₂B hΦB
  have hindep : SetIncomp ns (A₂ \ B₂) (B₂ \ A₂) := by
    rw [setIncomp_def]
    intro σ hσ τ hτ
    rw [Namespace.incomp_def]
    intro hcomp
    have hσM : σ ∈ M := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hσ).1).2
    have hτM : τ ∈ M := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hτ).1).2
    have hconn := ((execConnected_def ns _).mp ((isCanonicalSet_def ns M).mp hM_can).2.2)
      hσM hτM hcomp
    rcases (chainConnected_def ns _ _ _).mp hconn with h1 | h2
    · exact (Finset.mem_sdiff.mp hσ).2
        (mem_subCanonical_of_reflTransGen ns hM_can hB₂M h1 (Finset.mem_sdiff.mp hτ).1)
    · exact (Finset.mem_sdiff.mp hτ).2
        (mem_subCanonical_of_reflTransGen ns hM_can hA₂M h2 (Finset.mem_sdiff.mp hσ).1)
  have hunion_M : A₂ ∪ B₂ = M := by
    ext x
    simp only [A₂, B₂, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨_, hxM⟩ | ⟨_, hxM⟩) <;> exact hxM
    · intro hxM
      rcases Finset.mem_union.mp (hM_sub hxM) with hxA | hxB
      · exact Or.inl ⟨hxA, hxM⟩
      · exact Or.inr ⟨hxB, hxM⟩
  have hΦM : SetApplicable ns M Φ := by
    rw [← hunion_M]
    exact (prop_indepAB ns hA₂_can hB₂_can hΦA₂ hΦB₂ hindep).2
  have hside : ∀ {X : Finset (Cmd N F)},
      IsCanonicalSet ns X → SetApplicable ns X Φ →
      SubCanonical ns (X ∩ M) X → SubCanonical ns (X ∩ M) M →
      applySeq ns (execSort ns X ++ invSeq (execSort ns (X \ M)) ++ execSort ns (M \ X)) Φ =
        applySet ns M Φ := by
    intro X hX hΦX hX₂X hX₂M
    have hsdiff_X : X \ (X ∩ M) = X \ M := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hsdiff_M : M \ (X ∩ M) = M \ X := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    obtain ⟨ΨX, hΨX⟩ := (setApplicable_iff_exists ns X Φ).mp hΦX
    obtain ⟨ΨM, hΨM⟩ := (setApplicable_iff_exists ns M Φ).mp hΦM
    have hX_split := applySet_subCanonical ns hX hX₂X Φ
    rw [hΨX, hsdiff_X] at hX_split
    obtain ⟨Φ₂, hΦ₂, hX₁⟩ := Option.bind_eq_some_iff.mp hX_split.symm
    have hM_split := applySet_subCanonical ns hM_can hX₂M Φ
    rw [hΨM, hsdiff_M, hΦ₂, Option.bind_some] at hM_split
    have hinv : applySeq ns (invSeq (execSort ns (X \ M))) ΨX = some Φ₂ := by
      rw [applySet_def] at hX₁
      exact applySeq_inv ns hX₁
    have hseq_X : applySeq ns (execSort ns X) Φ = some ΨX := by
      rwa [← applySet_def]
    have hseq_M' : applySeq ns (execSort ns (M \ X)) Φ₂ = some ΨM := by
      rw [applySet_def] at hM_split
      exact hM_split.symm
    rw [applySeq_append, applySeq_append, hseq_X, Option.bind_some, hinv, Option.bind_some,
      hseq_M', hΨM]
  have heqA := hside hA hΦA hA₂A hA₂M
  have heqB := hside hB hΦB hB₂B hB₂M
  refine ⟨hΦM, ?_, ?_, heqA, heqB⟩
  · rw [heqA]; exact (setApplicable_def ns M Φ).mp hΦM
  · rw [heqB]; exact (setApplicable_def ns M Φ).mp hΦM

end

end Papers.arxiv_2210_04565
