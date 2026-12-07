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

public import «Papers».arxiv_2210_04565.CanonicalSeq
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Extension.Well

import Mathlib.Data.Fintype.Card

/-!
# Canonical Command Sets, Initial Segments, and Clusters

This module formalizes Section 4.2 (Propositions 4 and 5, Definitions 4 and 5, and the structural
properties of `≪`-clusters) of Elod P. Csirmaz and Laszlo Csirmaz, *Data Synchronization: A
Complete Theoretical Solution for Filesystems* (`arXiv:2210.04565v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.04565».prop_canonical_set`: semantic equivalence of canonical sequences
  containing the same commands (`prop:canonical-set`).
- `Papers.«arxiv-2210.04565».IsCanonicalSet`: canonical command sets (`def:canonical-set`).
- `Papers.«arxiv-2210.04565».execSort`, `applySet`, `SetApplicable`: topological ordering of a
  finite command set honoring `≪`, set execution `A Φ`, and applicability.
- `Papers.«arxiv-2210.04565».SubCanonical`, `prop5_subCanonical_iff`: initial segments `B ⋐ A`
  (`def:subc`, `prop:5`) and preservation of canonicality.
- `Papers.«arxiv-2210.04565».clusterGraph`, `ClusterKind`, `IsClusterKind`,
  `cluster_existsUnique_kind`: connected components of `≪` inside a canonical set, classification
  into constructor/destructor/editor clusters, subtree/incomparability properties, and cluster
  rearrangement.

## Source correspondence

- `prop:canonical-set` (`data-sync.tex:891-900`): `prop_canonical_set`.
- `def:canonical-set` (`data-sync.tex:902-911`): `IsCanonicalSet`, `execSort`, `applySet`.
- `def:subc` (`data-sync.tex:935-939`): `SubCanonical`.
- `prop:5` (`data-sync.tex:941-957`): `prop5_subCanonical_iff`, `prop5_canonical_of_subCanonical`.
- Section 4.2 clusters (`data-sync.tex:959-976`): `clusterGraph`, `ClusterKind`, `IsClusterKind`,
  `cluster_classification`, `cluster_existsUnique_kind`, `cluster_subtree_topmost`,
  `cluster_subtree_connected`, `cluster_subtree_convex`, `distinct_clusters_incomp`,
  `cluster_constructor_execOrder_iff`, `cluster_destructor_execOrder_iff`,
  `subCanonical_of_cluster`.
-/

namespace Papers.arxiv_2210_04565

public section

variable {N F : Type*} (ns : Namespace N)

/-! ### 1. Equivalence of Permuted Canonical Sequences (`prop:canonical-set`) -/

theorem semEquiv_cons_congr {σ : Cmd N F} {α β : List (Cmd N F)}
    (h : SemEquiv ns α β) : SemEquiv ns (σ :: α) (σ :: β) := by
  rw [semEquiv_def] at h ⊢
  intro Φ
  simp only [applySeq_cons, h]

theorem semEquiv_append_left {α β γ : List (Cmd N F)}
    (h : SemEquiv ns β γ) : SemEquiv ns (α ++ β) (α ++ γ) := by
  rw [semEquiv_def] at h ⊢
  intro Φ
  simp only [applySeq_append, h]

theorem semEquiv_append_right {α α' β : List (Cmd N F)}
    (h : SemEquiv ns α α') : SemEquiv ns (α ++ β) (α' ++ β) := by
  rw [semEquiv_def] at h ⊢
  intro Φ
  simp only [applySeq_append, h]

private theorem semEquiv_move_to_front {σ : Cmd N F} {b₁ b₂ : List (Cmd N F)}
    (h : ∀ τ ∈ b₁, ns.Incomp τ.node σ.node) :
    SemEquiv ns (b₁ ++ [σ] ++ b₂) (σ :: (b₁ ++ b₂)) := by
  induction b₁ with
  | nil => simpa using semEquiv_refl ns (σ :: b₂)
  | cons τ rest ih =>
    have ih' := ih (fun x hx ↦ h x (List.mem_cons_of_mem τ hx))
    have hstep1 : SemEquiv ns ((τ :: rest) ++ [σ] ++ b₂) (τ :: σ :: (rest ++ b₂)) := by
      simpa [List.cons_append, List.append_assoc] using semEquiv_cons_congr ns ih'
    have hcomm : SemEquiv ns ([τ, σ] ++ (rest ++ b₂)) ([σ, τ] ++ (rest ++ b₂)) :=
      semEquiv_append_right ns (comm_of_incomp ns (h τ List.mem_cons_self))
    have hstep2 : SemEquiv ns (τ :: σ :: (rest ++ b₂)) (σ :: (τ :: rest ++ b₂)) := by
      simpa [List.cons_append] using hcomm
    exact semEquiv_trans ns hstep1 hstep2

private theorem execOrder_not_mem_head {σ : Cmd N F} {rest : List (Cmd N F)}
    (hcan : IsCanonicalSeq ns (σ :: rest)) :
    ∀ ω ∈ σ :: rest, ¬ ExecOrder ns ω σ := by
  have hhon := ((thm_canonical ns (σ :: rest)).mp hcan).2.2.1
  rw [honorsExecOrder_def] at hhon
  intro ω hω hex
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hω
  have hlt := hhon hi (Nat.zero_lt_succ rest.length) (by simpa using hex)
  omega

private theorem reflTransGen_idx_le {α : List (Cmd N F)} (hhon : HonorsExecOrder ns α)
    (hnodup : α.Nodup) {u v : Cmd N F}
    (h : Relation.ReflTransGen (fun a b ↦ a ∈ α ∧ b ∈ α ∧ ExecOrder ns a b) u v) :
    ∀ i j (hi : i < α.length) (hj : j < α.length), α[i] = u → α[j] = v → i ≤ j := by
  rw [honorsExecOrder_def] at hhon
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro i j hi hj hiu hjv
    have : α[i] = α[j] := hiu.trans hjv.symm
    exact Nat.le_of_eq ((List.Nodup.getElem_inj_iff hnodup).mp this)
  | @head u w hstep _ ih =>
    intro i j hi hj hiu hjv
    obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.mp hstep.2.1
    have hik : i < k := hhon hi hk (by simpa [hiu, hkw] using hstep.2.2)
    have hkj : k ≤ j := ih k j hk hj hkw hjv
    omega

private theorem reflTransGen_erase_min {S : Set (Cmd N F)} {σ u v : Cmd N F}
    (h : Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ ExecOrder ns a b) u v)
    (hu : u ≠ σ) (hv : v ≠ σ) (hmin : ∀ ω ∈ S, ¬ ExecOrder ns ω σ) :
    Relation.ReflTransGen (fun a b ↦ a ∈ S \ {σ} ∧ b ∈ S \ {σ} ∧ ExecOrder ns a b) u v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head u w hstep _ ih =>
    have hw : w ≠ σ := by
      intro hweq
      subst hweq
      exact hmin u hstep.1 hstep.2.2
    exact Relation.ReflTransGen.head ⟨⟨hstep.1, hu⟩, ⟨hstep.2.1, hw⟩, hstep.2.2⟩ (ih hw)

private theorem isCanonicalSeq_erase_min {α p q : List (Cmd N F)} {σ : Cmd N F}
    (hcan : IsCanonicalSeq ns α) (hsplit : α = p ++ [σ] ++ q)
    (hmin : ∀ ω ∈ α, ¬ ExecOrder ns ω σ) :
    IsCanonicalSeq ns (p ++ q) := by
  subst hsplit
  obtain ⟨hnn, hnodup, hhon, hconn⟩ := (thm_canonical ns _).mp hcan
  have hmem_pq : ∀ x ∈ p ++ q, x ∈ p ++ [σ] ++ q := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    tauto
  have hnodup_α : (p ++ [σ] ++ q).Nodup := List.Nodup.of_map Cmd.node hnodup
  have hσ_not_mem : σ ∉ p ++ q := by
    have h1 : (p ++ σ :: q).Nodup := by simpa [List.append_assoc] using hnodup_α
    exact (List.nodup_cons.mp (List.nodup_middle.mp h1)).1
  rw [thm_canonical]
  refine ⟨fun x hx ↦ hnn x (hmem_pq x hx), ?_, ?_, ?_⟩
  · have hsub : List.Sublist ((p ++ q).map Cmd.node) ((p ++ [σ] ++ q).map Cmd.node) := by
      simp only [List.map_append, List.map_cons, List.append_assoc, List.singleton_append]
      exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)
    exact hnodup.sublist hsub
  · rw [honorsExecOrder_def] at hhon ⊢
    intro i j hi hj hex
    let φ : Nat → Nat := fun k ↦ if k < p.length then k else k + 1
    have hφ_lt : ∀ k, k < (p ++ q).length → φ k < (p ++ [σ] ++ q).length := by
      intro k hk
      simp only [List.length_append, List.length_cons, List.length_nil] at hk ⊢
      dsimp only [φ]; split_ifs <;> omega
    have hget : ∀ k (hk : k < (p ++ q).length),
        (p ++ q)[k] = (p ++ [σ] ++ q)[φ k]'(hφ_lt k hk) := by
      intro k hk
      by_cases hk_lt : k < p.length
      · simp [φ, hk_lt, List.append_assoc, List.getElem_append_left]
      · simp only [φ, hk_lt, ↓reduceIte]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega)]
        congr 1; simp
    have hlt := hhon (hφ_lt i hi) (hφ_lt j hj)
      (by rw [← hget i hi, ← hget j hj]; exact hex)
    dsimp only [φ] at hlt
    split_ifs at hlt <;> omega
  · rw [execConnectedSeq_def, execConnected_def] at hconn ⊢
    intro u v hu hv hcomp
    have hu_ne : u ≠ σ := fun heq ↦ hσ_not_mem (heq ▸ hu)
    have hv_ne : v ≠ σ := fun heq ↦ hσ_not_mem (heq ▸ hv)
    have hS : {c : Cmd N F | c ∈ p ++ q} = {c : Cmd N F | c ∈ p ++ [σ] ++ q} \ {σ} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hc
        refine ⟨hmem_pq c hc, fun heq ↦ hσ_not_mem (heq ▸ hc)⟩
      · rintro ⟨hc, hne⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with (hc | rfl) | hc
        · exact List.mem_append_left q hc
        · exact (hne rfl).elim
        · exact List.mem_append_right p hc
    rw [chainConnected_def, hS]
    rcases (chainConnected_def ns _ _ _).mp
        (hconn (hmem_pq u hu) (hmem_pq v hv) hcomp) with h | h
    · exact Or.inl (reflTransGen_erase_min ns h hu_ne hv_ne hmin)
    · exact Or.inr (reflTransGen_erase_min ns h hv_ne hu_ne hmin)

private theorem prop_canonical_set_aux : ∀ (n : Nat) (α β : List (Cmd N F)),
    α.length = n → IsCanonicalSeq ns α → IsCanonicalSeq ns β →
    (∀ σ : Cmd N F, σ ∈ α ↔ σ ∈ β) → SemEquiv ns α β := by
  intro n
  induction n with
  | zero =>
    intro α β hlen _ hβ hmem
    have hα_nil : α = [] := List.eq_nil_of_length_eq_zero hlen
    subst hα_nil
    have hβ_nil : β = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦
      List.not_mem_nil ((hmem x).mpr hx)
    subst hβ_nil
    exact semEquiv_refl ns []
  | succ n ih =>
    intro α β hlen hα hβ hmem
    cases α with
    | nil => cases hlen
    | cons σ rest =>
      have hlen_rest : rest.length = n := by simpa using hlen
      have hmin : ∀ ω ∈ σ :: rest, ¬ ExecOrder ns ω σ := execOrder_not_mem_head ns hα
      have hσ_in_β : σ ∈ β := (hmem σ).mp List.mem_cons_self
      obtain ⟨b₁, b₂, hsplit⟩ := List.append_of_mem hσ_in_β
      have hβ_nodup : β.Nodup := List.Nodup.of_map Cmd.node (((thm_canonical ns β).mp hβ).2.1)
      have hmin_β : ∀ ω ∈ β, ¬ ExecOrder ns ω σ :=
        fun ω hω ↦ hmin ω ((hmem ω).mpr hω)
      have hhon_β := ((thm_canonical ns β).mp hβ).2.2.1
      have hconn_β := ((thm_canonical ns β).mp hβ).2.2.2
      have hincomp : ∀ τ ∈ b₁, ns.Incomp τ.node σ.node := by
        intro τ hτ
        rw [Namespace.incomp_def]
        intro hcomp
        have hτ_in_β : τ ∈ β := by rw [hsplit]; simp [hτ]
        rcases (chainConnected_def ns _ _ _).mp
            ((execConnected_def ns _).mp ((execConnectedSeq_def ns _).mp hconn_β)
              hτ_in_β hσ_in_β hcomp) with h | h
        · have hne : τ ≠ σ := by
            intro heq; subst heq
            rw [hsplit] at hβ_nodup
            have h1 : (b₁ ++ τ :: b₂).Nodup := by simpa [List.append_assoc] using hβ_nodup
            exact (List.nodup_cons.mp (List.nodup_middle.mp h1)).1 (List.mem_append_left b₂ hτ)
          rcases h.cases_tail with heq | ⟨ω, _, hstep⟩
          · exact hne heq.symm
          · exact hmin_β ω hstep.1 hstep.2.2
        · obtain ⟨i, hi, hget_i⟩ := List.mem_iff_getElem.mp hτ
          have hj : b₁.length < β.length := by rw [hsplit]; simp
          have hget_j : β[b₁.length] = σ := by simp [hsplit]
          have hi' : i < β.length := by rw [hsplit]; simp; omega
          have hget_i' : β[i] = τ := by
            have htmp : (b₁ ++ σ :: b₂)[i]'(by simpa [hsplit] using hi') = τ := by
              rw [List.getElem_append_left hi, hget_i]
            simpa [hsplit] using htmp
          have hle := reflTransGen_idx_le ns hhon_β hβ_nodup h b₁.length i hj hi' hget_j hget_i'
          omega
      have hrest_can : IsCanonicalSeq ns rest :=
        isCanonicalSeq_erase_min ns hα (show σ :: rest = [] ++ [σ] ++ rest by simp) hmin
      have hb_can : IsCanonicalSeq ns (b₁ ++ b₂) :=
        isCanonicalSeq_erase_min ns hβ (by simpa [List.append_assoc] using hsplit) hmin_β
      have hα_nodup : (σ :: rest).Nodup :=
        List.Nodup.of_map Cmd.node (((thm_canonical ns (σ :: rest)).mp hα).2.1)
      have hσ_not_rest : σ ∉ rest := (List.nodup_cons.mp hα_nodup).1
      have hσ_not_b12 : σ ∉ b₁ ++ b₂ := by
        rw [hsplit] at hβ_nodup
        have h1 : (b₁ ++ σ :: b₂).Nodup := by simpa [List.append_assoc] using hβ_nodup
        exact (List.nodup_cons.mp (List.nodup_middle.mp h1)).1
      have hmem_rest : ∀ x, x ∈ rest ↔ x ∈ b₁ ++ b₂ := by
        intro x
        by_cases hx : x = σ
        · subst hx; simp [hσ_not_rest, hσ_not_b12]
        · have h1 := hmem x
          rw [hsplit] at h1
          simp only [List.mem_cons, hx, false_or, List.mem_append] at h1 ⊢
          tauto
      have ih_eq := ih rest (b₁ ++ b₂) hlen_rest hrest_can hb_can hmem_rest
      have h1 : SemEquiv ns (σ :: rest) (σ :: (b₁ ++ b₂)) := semEquiv_cons_congr ns ih_eq
      have h2 : SemEquiv ns (b₁ ++ [σ] ++ b₂) (σ :: (b₁ ++ b₂)) :=
        semEquiv_move_to_front ns hincomp
      have h3 : SemEquiv ns β (σ :: (b₁ ++ b₂)) := by
        simpa [hsplit, List.append_assoc] using h2
      exact semEquiv_trans ns h1 (semEquiv_symm ns h3)

/-- Proposition 4 (`prop:canonical-set`): If two canonical sequences contain the exact same
commands, then they are semantically equivalent (`α Φ = β Φ` for every filesystem `Φ`). -/
theorem prop_canonical_set {α β : List (Cmd N F)}
    (hα : IsCanonicalSeq ns α) (hβ : IsCanonicalSeq ns β)
    (hmem : ∀ σ : Cmd N F, σ ∈ α ↔ σ ∈ β) : SemEquiv ns α β :=
  prop_canonical_set_aux ns α.length α β rfl hα hβ hmem

/-! ### 2. Canonical Sets and Topological Sort (`def:canonical-set`) -/

/-- Definition 4: A finite command set `A` is canonical if it contains no null commands, no two
distinct commands act on the same node, and `A` is `≪`-connected. -/
def IsCanonicalSet (A : Finset (Cmd N F)) : Prop :=
  (∀ σ ∈ A, ¬ σ.IsNull) ∧
  (∀ σ ∈ A, ∀ τ ∈ A, σ.node = τ.node → σ = τ) ∧
  ExecConnected ns (A : Set (Cmd N F))

theorem isCanonicalSet_def (A : Finset (Cmd N F)) :
    IsCanonicalSet ns A ↔
      (∀ σ ∈ A, ¬ σ.IsNull) ∧
      (∀ σ ∈ A, ∀ τ ∈ A, σ.node = τ.node → σ = τ) ∧
      ExecConnected ns (A : Set (Cmd N F)) := Iff.rfl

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

theorem execOrder_transGen_irrefl (σ : Cmd N F) :
    ¬ Relation.TransGen (ExecOrder ns) σ σ := by
  intro h
  rcases execOrder_transGen_dir ns h with ⟨_, _, hanc⟩ | ⟨_, _, hanc⟩
  · exact ns.isAnc_irrefl σ.node hanc
  · exact ns.isAnc_irrefl σ.node hanc

private def execRelOn (A : Finset (Cmd N F)) (x y : {σ : Cmd N F // σ ∈ A}) : Prop :=
  Relation.TransGen (ExecOrder ns) x.1 y.1

private instance execRelOn_isTrans (A : Finset (Cmd N F)) :
    IsTrans {σ : Cmd N F // σ ∈ A} (execRelOn ns A) :=
  ⟨fun _ _ _ h1 h2 ↦ Relation.TransGen.trans h1 h2⟩

private instance execRelOn_irrefl (A : Finset (Cmd N F)) :
    Std.Irrefl (execRelOn ns A) :=
  ⟨fun x h ↦ execOrder_transGen_irrefl ns x.1 h⟩

private theorem execRelOn_wf (A : Finset (Cmd N F)) : WellFounded (execRelOn ns A) :=
  Finite.wellFounded_of_trans_of_irrefl (execRelOn ns A)

@[instance_reducible]
private noncomputable def execSortOrder (A : Finset (Cmd N F)) :
    LinearOrder {σ : Cmd N F // σ ∈ A} :=
  @WellFounded.wellOrderExtension {σ : Cmd N F // σ ∈ A} (execRelOn ns A) (execRelOn_wf ns A)

/-- Topologically sort any finite set of commands into a duplicate-free list honoring `≪`. -/
noncomputable def execSort (A : Finset (Cmd N F)) : List (Cmd N F) := by
  classical
  let _lin := execSortOrder ns A
  exact (A.attach.sort (· ≤ ·)).map Subtype.val

theorem execSort_nodup (A : Finset (Cmd N F)) : (execSort ns A).Nodup := by
  classical
  dsimp only [execSort]
  exact (Finset.sort_nodup A.attach _).map Subtype.val_injective

@[simp] theorem mem_execSort {A : Finset (Cmd N F)} {σ : Cmd N F} :
    σ ∈ execSort ns A ↔ σ ∈ A := by
  classical
  dsimp only [execSort]
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨σ', h, heq⟩ ↦ heq ▸ h, fun h ↦ ⟨σ, h, rfl⟩⟩

theorem execSort_honors (A : Finset (Cmd N F)) : HonorsExecOrder ns (execSort ns A) := by
  classical
  rw [honorsExecOrder_def]
  intro i j hi hj hex
  let _ : LinearOrder {σ : Cmd N F // σ ∈ A} := execSortOrder ns A
  have _ : WellFounded (execRelOn ns A) := execRelOn_wf ns A
  let l := A.attach.sort (· ≤ ·)
  have hlen : (execSort ns A).length = l.length := by simp [execSort, l]
  have hi' : i < l.length := hlen ▸ hi
  have hj' : j < l.length := hlen ▸ hj
  have hget : ∀ k (hk : k < l.length), (execSort ns A)[k]'(hlen ▸ hk) = l[k].1 := by
    intro k hk; simp [execSort, l]
  rw [hget i hi', hget j hj'] at hex
  have hlt : l[i] < l[j] :=
    Prod.Lex.left _ _ (WellFounded.rank_lt_of_rel (Relation.TransGen.single hex))
  have hpw : l.Pairwise (· ≤ ·) := Finset.pairwise_sort A.attach _
  by_contra hij
  have hji : j ≤ i := by omega
  have hle : l[j] ≤ l[i] := by
    rcases Nat.eq_or_lt_of_le hji with rfl | hj_lt_i
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpw j i hj' hi' hj_lt_i
  exact not_lt_of_ge hle hlt

theorem execSort_map_node_nodup {A : Finset (Cmd N F)}
    (hinj : ∀ σ ∈ A, ∀ τ ∈ A, σ.node = τ.node → σ = τ) :
    ((execSort ns A).map Cmd.node).Nodup := by
  refine List.Nodup.map_on ?_ (execSort_nodup ns A)
  intro x hx y hy hxy
  rw [mem_execSort] at hx hy
  exact hinj x hx y hy hxy

theorem isCanonicalSeq_execSort {A : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) :
    IsCanonicalSeq ns (execSort ns A) := by
  obtain ⟨hnn, hinj, hconn⟩ := (isCanonicalSet_def ns A).mp hA
  rw [thm_canonical]
  refine ⟨fun σ hσ ↦ hnn σ ((mem_execSort ns).mp hσ), execSort_map_node_nodup ns hinj,
    execSort_honors ns A, ?_⟩
  rw [execConnectedSeq_def]
  have hset : {σ : Cmd N F | σ ∈ execSort ns A} = (A : Set (Cmd N F)) := by
    ext σ; simp [mem_execSort]
  rwa [hset]

theorem isCanonicalSet_of_isCanonicalSeq [DecidableEq N] [DecidableEq F] {α : List (Cmd N F)}
    (hα : IsCanonicalSeq ns α) : IsCanonicalSet ns α.toFinset := by
  obtain ⟨hnn, hnodup, _, hconn⟩ := (thm_canonical ns α).mp hα
  rw [isCanonicalSet_def]
  refine ⟨fun σ hσ ↦ hnn σ (List.mem_toFinset.mp hσ), ?_, ?_⟩
  · intro σ hσ τ hτ hnode
    rw [List.mem_toFinset] at hσ hτ
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hσ
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
    have hidx : i = j := by
      by_contra hne
      have hi_m : i < (α.map Cmd.node).length := by simpa using hi
      have hj_m : j < (α.map Cmd.node).length := by simpa using hj
      have hmap : (α.map Cmd.node)[i]'hi_m = (α.map Cmd.node)[j]'hj_m := by simpa using hnode
      exact hne ((List.Nodup.getElem_inj_iff hnodup).mp hmap)
    subst hidx; rfl
  · rw [execConnectedSeq_def] at hconn
    have hset : (α.toFinset : Set (Cmd N F)) = {σ : Cmd N F | σ ∈ α} := by
      ext σ; simp
    rwa [hset]

theorem isCanonicalSeq_of_nodup_honors {A : Finset (Cmd N F)} (hA : IsCanonicalSet ns A)
    {α : List (Cmd N F)} (hnodup : α.Nodup) (hmem : ∀ σ, σ ∈ α ↔ σ ∈ A)
    (hhon : HonorsExecOrder ns α) : IsCanonicalSeq ns α := by
  obtain ⟨hnn, hinj, hconn⟩ := (isCanonicalSet_def ns A).mp hA
  rw [thm_canonical]
  refine ⟨fun σ hσ ↦ hnn σ ((hmem σ).mp hσ), ?_, hhon, ?_⟩
  · refine List.Nodup.map_on ?_ hnodup
    intro x hx y hy hxy
    exact hinj x ((hmem x).mp hx) y ((hmem y).mp hy) hxy
  · rw [execConnectedSeq_def]
    have hset : {σ : Cmd N F | σ ∈ α} = (A : Set (Cmd N F)) := by
      ext σ; simp [hmem]
    rwa [hset]

/-- Execute a canonical command set `A` on `Φ` via its canonical topological ordering (`A Φ`). -/
noncomputable def applySet (A : Finset (Cmd N F)) (Φ : Filesystem ns F) :
    Option (Filesystem ns F) :=
  applySeq ns (execSort ns A) Φ

theorem applySet_def (A : Finset (Cmd N F)) (Φ : Filesystem ns F) :
    applySet ns A Φ = applySeq ns (execSort ns A) Φ := by rfl

theorem applySet_eq_applySeq {A : Finset (Cmd N F)} (hA : IsCanonicalSet ns A)
    {α : List (Cmd N F)} (hα : IsCanonicalSeq ns α)
    (hmem : ∀ σ, σ ∈ α ↔ σ ∈ A) (Φ : Filesystem ns F) :
    applySet ns A Φ = applySeq ns α Φ := by
  have h1 := prop_canonical_set ns (isCanonicalSeq_execSort ns hA) hα
    (fun σ ↦ (mem_execSort ns).trans (hmem σ).symm)
  exact (semEquiv_def ns _ _).mp h1 Φ

@[simp] theorem applySet_empty (Φ : Filesystem ns F) :
    applySet ns (∅ : Finset (Cmd N F)) Φ = some Φ := by
  have hnil : execSort ns (∅ : Finset (Cmd N F)) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro σ hσ
    exact Finset.notMem_empty σ ((mem_execSort ns).mp hσ)
  rw [applySet_def, hnil, applySeq_nil]

/-- A canonical set `A` is applicable to a filesystem `Φ` (`A Φ ≠ ⊥`) if executing its canonical
ordering succeeds. -/
def SetApplicable (A : Finset (Cmd N F)) (Φ : Filesystem ns F) : Prop :=
  (applySet ns A Φ).isSome

theorem setApplicable_def (A : Finset (Cmd N F)) (Φ : Filesystem ns F) :
    SetApplicable ns A Φ ↔ (applySet ns A Φ).isSome := Iff.rfl

theorem setApplicable_iff_exists (A : Finset (Cmd N F)) (Φ : Filesystem ns F) :
    SetApplicable ns A Φ ↔ ∃ Ψ : Filesystem ns F, applySet ns A Φ = some Ψ := by
  rw [setApplicable_def, Option.isSome_iff_exists]

theorem setApplicable_empty (Φ : Filesystem ns F) :
    SetApplicable ns (∅ : Finset (Cmd N F)) Φ := by
  rw [setApplicable_def, applySet_empty]
  rfl

theorem setApplicable_iff_applySeq {A : Finset (Cmd N F)} (hA : IsCanonicalSet ns A)
    {α : List (Cmd N F)} (hα : IsCanonicalSeq ns α)
    (hmem : ∀ σ, σ ∈ α ↔ σ ∈ A) (Φ : Filesystem ns F) :
    SetApplicable ns A Φ ↔ (applySeq ns α Φ).isSome := by
  rw [setApplicable_def, applySet_eq_applySeq ns hA hα hmem Φ]

theorem applySet_node_val {A : Finset (Cmd N F)} (hA : IsCanonicalSet ns A)
    {Φ Ψ : Filesystem ns F} (h : applySet ns A Φ = some Ψ) :
    (∀ σ ∈ A, Φ.val σ.node = σ.pre ∧ Ψ.val σ.node = σ.post) ∧
    (∀ k, (∀ σ ∈ A, σ.node ≠ k) → Ψ.val k = Φ.val k) := by
  have hcan := isCanonicalSeq_execSort ns hA
  have hnodup := ((thm_canonical ns _).mp hcan).2.1
  obtain ⟨h1, h2⟩ := applySeq_nodup_node_val ns hnodup h
  refine ⟨fun σ hσ ↦ h1 σ ((mem_execSort ns).mpr hσ),
    fun k hk ↦ h2 k (fun σ hσ ↦ hk σ ((mem_execSort ns).mp hσ))⟩

/-! ### 3. Initial Segments of Canonical Sets (`def:subc`, `prop:5`) -/

/-- Definition 5 (`def:subc`): `B ⋐ A` holds when `B ⊆ A` and `A ≡ B ∘ (A \ B)` for orderings of
`B` and `A \ B`. -/
def SubCanonical [DecidableEq N] [DecidableEq F] (B A : Finset (Cmd N F)) : Prop :=
  B ⊆ A ∧
  ∃ (β γ : List (Cmd N F)),
    β.Nodup ∧ (∀ σ, σ ∈ β ↔ σ ∈ B) ∧
    γ.Nodup ∧ (∀ σ, σ ∈ γ ↔ σ ∈ A \ B) ∧
    SemEquiv ns (execSort ns A) (β ++ γ)

theorem subCanonical_def [DecidableEq N] [DecidableEq F] (B A : Finset (Cmd N F)) :
    SubCanonical ns B A ↔
      B ⊆ A ∧
      ∃ (β γ : List (Cmd N F)),
        β.Nodup ∧ (∀ σ, σ ∈ β ↔ σ ∈ B) ∧
        γ.Nodup ∧ (∀ σ, σ ∈ γ ↔ σ ∈ A \ B) ∧
        SemEquiv ns (execSort ns A) (β ++ γ) := Iff.rfl

/-- Proposition 5 (`prop:5`, part 1): For a canonical set `A` and `B ⊆ A`, `B ⋐ A` if and only
if `B` is downward-closed under `≪` inside `A`. -/
theorem prop5_subCanonical_iff [DecidableEq N] [DecidableEq F]
    {A B : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hsub : B ⊆ A) :
    SubCanonical ns B A ↔ ∀ ⦃σ τ : Cmd N F⦄, σ ∈ A → τ ∈ B → ExecOrder ns σ τ → σ ∈ B := by
  rw [subCanonical_def]
  constructor
  · rintro ⟨_, β, γ, hβ_nd, hβ_mem, hγ_nd, hγ_mem, heq⟩ σ τ hσA hτB hex
    have hcanA := isCanonicalSeq_execSort ns hA
    have hnbA : NonBreaking ns (execSort ns A) := (isCanonicalSeq_def ns _).mp hcanA |>.2.2
    have hnb_split : NonBreaking ns (β ++ γ) :=
      nonBreaking_of_semLe ns hnbA ((semEquiv_iff_semLe ns _ _).mp heq).1
    have hmem_split : ∀ x, x ∈ β ++ γ ↔ x ∈ A := by
      intro x
      simp only [List.mem_append, hβ_mem, hγ_mem, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun hb ↦ hsub hb) (fun hc ↦ hc.1),
        fun ha ↦ by by_cases hx : x ∈ B <;> [exact Or.inl hx; exact Or.inr ⟨ha, hx⟩]⟩
    have hnd_split : (β ++ γ).Nodup := by
      refine List.nodup_append.mpr ⟨hβ_nd, hγ_nd, fun x hxβ y hxγ hyx ↦ ?_⟩
      subst hyx
      have hx1 : x ∈ B := (hβ_mem x).mp hxβ
      have hx2 : x ∈ A \ B := (hγ_mem x).mp hxγ
      exact (Finset.mem_sdiff.mp hx2).2 hx1
    obtain ⟨hnnA, hinjA, _⟩ := (isCanonicalSet_def ns A).mp hA
    have hcan_split : IsCanonicalSeq ns (β ++ γ) := by
      rw [isCanonicalSeq_def]
      refine ⟨fun x hx ↦ hnnA x ((hmem_split x).mp hx), ?_, hnb_split⟩
      refine List.Nodup.map_on ?_ hnd_split
      intro x hx y hy hxy
      exact hinjA x ((hmem_split x).mp hx) y ((hmem_split y).mp hy) hxy
    have hhon := ((thm_canonical ns (β ++ γ)).mp hcan_split).2.2.1
    rw [honorsExecOrder_def] at hhon
    obtain ⟨i, hi, hget_i⟩ := List.mem_iff_getElem.mp ((hmem_split σ).mpr hσA)
    obtain ⟨j, hjβ, hget_jβ⟩ := List.mem_iff_getElem.mp ((hβ_mem τ).mpr hτB)
    have hj : j < (β ++ γ).length := Nat.lt_of_lt_of_le hjβ (by simp)
    have hget_j : (β ++ γ)[j] = τ := by
      rw [List.getElem_append_left hjβ, hget_jβ]
    have hij := hhon hi hj (by simpa [hget_i, hget_j] using hex)
    have hi_β : i < β.length := Nat.lt_trans hij hjβ
    have hσ_in_β : σ ∈ β := by
      rw [← hget_i, List.getElem_append_left hi_β]
      exact List.getElem_mem hi_β
    exact (hβ_mem σ).mp hσ_in_β
  · intro hclosed
    refine ⟨hsub, execSort ns B, execSort ns (A \ B),
      execSort_nodup ns B, fun _ ↦ mem_execSort ns,
      execSort_nodup ns (A \ B), fun _ ↦ mem_execSort ns, ?_⟩
    let β := execSort ns B
    let γ := execSort ns (A \ B)
    have hmem_split : ∀ x, x ∈ β ++ γ ↔ x ∈ A := by
      intro x
      simp only [β, γ, List.mem_append, mem_execSort, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun hb ↦ hsub hb) (fun hc ↦ hc.1),
        fun ha ↦ by by_cases hx : x ∈ B <;> [exact Or.inl hx; exact Or.inr ⟨ha, hx⟩]⟩
    have hnd_split : (β ++ γ).Nodup := by
      refine List.nodup_append.mpr ⟨execSort_nodup ns B, execSort_nodup ns (A \ B),
        fun x hxβ y hxγ hyx ↦ ?_⟩
      subst hyx
      rw [mem_execSort] at hxβ hxγ
      exact (Finset.mem_sdiff.mp hxγ).2 hxβ
    have hhon_split : HonorsExecOrder ns (β ++ γ) := by
      rw [honorsExecOrder_def]
      intro i j hi hj hex
      have hhonβ := execSort_honors ns B
      have hhonγ := execSort_honors ns (A \ B)
      rw [honorsExecOrder_def] at hhonβ hhonγ
      by_cases hi_b : i < β.length <;> by_cases hj_b : j < β.length
      · rw [List.getElem_append_left hi_b, List.getElem_append_left hj_b] at hex
        exact hhonβ hi_b hj_b hex
      · omega
      · exfalso
        have hi_g : i - β.length < γ.length := by simp at hi; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi_b),
          List.getElem_append_left hj_b] at hex
        have hσ_mem : γ[i - β.length] ∈ A \ B :=
          (mem_execSort ns).mp (List.getElem_mem hi_g)
        have hτ_mem : β[j] ∈ B := (mem_execSort ns).mp (List.getElem_mem hj_b)
        exact (Finset.mem_sdiff.mp hσ_mem).2
          (hclosed (Finset.mem_sdiff.mp hσ_mem).1 hτ_mem hex)
      · have hi_g : i - β.length < γ.length := by simp at hi; omega
        have hj_g : j - β.length < γ.length := by simp at hj; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi_b),
          List.getElem_append_right (Nat.le_of_not_lt hj_b)] at hex
        have hlt := hhonγ hi_g hj_g hex
        omega
    have hcan_split : IsCanonicalSeq ns (β ++ γ) :=
      isCanonicalSeq_of_nodup_honors ns hA hnd_split hmem_split hhon_split
    exact prop_canonical_set ns (isCanonicalSeq_execSort ns hA) hcan_split
      (fun x ↦ (mem_execSort ns).trans (hmem_split x).symm)

private theorem chainConnected_restrict_closed {S T : Set (Cmd N F)}
    (hclosed : ∀ ⦃σ τ : Cmd N F⦄, σ ∈ S → τ ∈ T → ExecOrder ns σ τ → σ ∈ T)
    {u v : Cmd N F} (hu : u ∈ T) (hv : v ∈ T)
    (hconn : ChainConnected ns S u v) : ChainConnected ns T u v := by
  have helper : ∀ ⦃a b : Cmd N F⦄,
      Relation.ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ ExecOrder ns x y) a b →
      b ∈ T → Relation.ReflTransGen (fun x y ↦ x ∈ T ∧ y ∈ T ∧ ExecOrder ns x y) a b := by
    intro a b h hbT
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a w hstep _ ih =>
      have hrestT := ih
      have hwT : w ∈ T := by
        cases hrestT using Relation.ReflTransGen.head_induction_on with
        | refl => exact hbT
        | @head _ _ hstep' _ => exact hstep'.1
      have haT : a ∈ T := hclosed hstep.1 hwT hstep.2.2
      exact Relation.ReflTransGen.head ⟨haT, hwT, hstep.2.2⟩ hrestT
  rw [chainConnected_def] at hconn ⊢
  rcases hconn with h | h
  · exact Or.inl (helper h hv)
  · exact Or.inr (helper h hu)

private theorem chainConnected_restrict_compl {S T : Set (Cmd N F)}
    (hclosed : ∀ ⦃σ τ : Cmd N F⦄, σ ∈ S → τ ∈ T → ExecOrder ns σ τ → σ ∈ T)
    {u v : Cmd N F} (hu : u ∈ S \ T) (hv : v ∈ S \ T)
    (hconn : ChainConnected ns S u v) : ChainConnected ns (S \ T) u v := by
  have helper : ∀ ⦃a b : Cmd N F⦄,
      Relation.ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ ExecOrder ns x y) a b →
      a ∈ S \ T →
      Relation.ReflTransGen (fun x y ↦ x ∈ S \ T ∧ y ∈ S \ T ∧ ExecOrder ns x y) a b := by
    intro a b h haST
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a w hstep _ ih =>
      have hwT : w ∉ T := fun hw ↦ haST.2 (hclosed hstep.1 hw hstep.2.2)
      have hwST : w ∈ S \ T := ⟨hstep.2.1, hwT⟩
      exact Relation.ReflTransGen.head ⟨haST, hwST, hstep.2.2⟩ (ih hwST)
  rw [chainConnected_def] at hconn ⊢
  rcases hconn with h | h
  · exact Or.inl (helper h hu)
  · exact Or.inr (helper h hv)

/-- Proposition 5 (`prop:5`, part 2): If `B ⋐ A` for a canonical set `A`, then both `B` and
`A \ B` are canonical sets. -/
theorem prop5_canonical_of_subCanonical [DecidableEq N] [DecidableEq F]
    {A B : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hsub : SubCanonical ns B A) :
    IsCanonicalSet ns B ∧ IsCanonicalSet ns (A \ B) := by
  have hBA : B ⊆ A := hsub.1
  have hclosed := (prop5_subCanonical_iff ns hA hBA).mp hsub
  obtain ⟨hnn, hinj, hconn⟩ := (isCanonicalSet_def ns A).mp hA
  rw [execConnected_def] at hconn
  refine ⟨?_, ?_⟩
  · refine ⟨fun σ hσ ↦ hnn σ (hBA hσ), fun σ hσ τ hτ ↦ hinj σ (hBA hσ) τ (hBA hτ), ?_⟩
    rw [execConnected_def]
    intro σ τ hσ hτ hcomp
    exact chainConnected_restrict_closed ns
      (fun a b ha hb hex ↦ hclosed ha hb hex) hσ hτ (hconn (hBA hσ) (hBA hτ) hcomp)
  · refine ⟨fun σ hσ ↦ hnn σ (Finset.mem_sdiff.mp hσ).1,
      fun σ hσ τ hτ ↦ hinj σ (Finset.mem_sdiff.mp hσ).1 τ (Finset.mem_sdiff.mp hτ).1, ?_⟩
    rw [execConnected_def]
    intro σ τ hσ hτ hcomp
    have hset : ((A \ B : Finset (Cmd N F)) : Set (Cmd N F)) =
        (A : Set (Cmd N F)) \ (B : Set (Cmd N F)) := by
      ext x; simp
    rw [hset] at hσ hτ ⊢
    exact chainConnected_restrict_compl ns (fun a b ha hb hex ↦ hclosed ha hb hex)
      hσ hτ (hconn hσ.1 hτ.1 hcomp)

theorem subCanonical_trans [DecidableEq N] [DecidableEq F]
    {A B C : Finset (Cmd N F)} (hA : IsCanonicalSet ns A)
    (hCB : SubCanonical ns C B) (hBA : SubCanonical ns B A) :
    SubCanonical ns C A := by
  have hB : IsCanonicalSet ns B := (prop5_canonical_of_subCanonical ns hA hBA).1
  have hclBA := (prop5_subCanonical_iff ns hA hBA.1).mp hBA
  have hclCB := (prop5_subCanonical_iff ns hB hCB.1).mp hCB
  have hCA : C ⊆ A := hCB.1.trans hBA.1
  refine (prop5_subCanonical_iff ns hA hCA).mpr fun σ τ hσA hτC hex ↦ ?_
  have hσB : σ ∈ B := hclBA hσA (hCB.1 hτC) hex
  exact hclCB hσB hτC hex

theorem applySet_subCanonical [DecidableEq N] [DecidableEq F]
    {A B : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hsub : SubCanonical ns B A)
    (Φ : Filesystem ns F) :
    applySet ns A Φ = (applySet ns B Φ).bind (applySet ns (A \ B)) := by
  obtain ⟨hB, hAB⟩ := prop5_canonical_of_subCanonical ns hA hsub
  have hclosed := (prop5_subCanonical_iff ns hA hsub.1).mp hsub
  have heq : SemEquiv ns (execSort ns A) (execSort ns B ++ execSort ns (A \ B)) := by
    let β := execSort ns B
    let γ := execSort ns (A \ B)
    have hmem_split : ∀ x, x ∈ β ++ γ ↔ x ∈ A := by
      intro x
      simp only [β, γ, List.mem_append, mem_execSort, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun hb ↦ hsub.1 hb) (fun hc ↦ hc.1),
        fun ha ↦ by by_cases hx : x ∈ B <;> [exact Or.inl hx; exact Or.inr ⟨ha, hx⟩]⟩
    have hnd_split : (β ++ γ).Nodup := by
      refine List.nodup_append.mpr ⟨execSort_nodup ns B, execSort_nodup ns (A \ B),
        fun x hxβ y hxγ hyx ↦ ?_⟩
      subst hyx
      rw [mem_execSort] at hxβ hxγ
      exact (Finset.mem_sdiff.mp hxγ).2 hxβ
    have hhon_split : HonorsExecOrder ns (β ++ γ) := by
      rw [honorsExecOrder_def]
      intro i j hi hj hex
      have hhonβ := execSort_honors ns B
      have hhonγ := execSort_honors ns (A \ B)
      rw [honorsExecOrder_def] at hhonβ hhonγ
      by_cases hi_b : i < β.length <;> by_cases hj_b : j < β.length
      · rw [List.getElem_append_left hi_b, List.getElem_append_left hj_b] at hex
        exact hhonβ hi_b hj_b hex
      · omega
      · exfalso
        have hi_g : i - β.length < γ.length := by simp at hi; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi_b),
          List.getElem_append_left hj_b] at hex
        have hσ_mem : γ[i - β.length] ∈ A \ B :=
          (mem_execSort ns).mp (List.getElem_mem hi_g)
        have hτ_mem : β[j] ∈ B := (mem_execSort ns).mp (List.getElem_mem hj_b)
        exact (Finset.mem_sdiff.mp hσ_mem).2
          (hclosed (Finset.mem_sdiff.mp hσ_mem).1 hτ_mem hex)
      · have hi_g : i - β.length < γ.length := by simp at hi; omega
        have hj_g : j - β.length < γ.length := by simp at hj; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt hi_b),
          List.getElem_append_right (Nat.le_of_not_lt hj_b)] at hex
        have hlt := hhonγ hi_g hj_g hex
        omega
    have hcan_split := isCanonicalSeq_of_nodup_honors ns hA hnd_split hmem_split hhon_split
    exact prop_canonical_set ns (isCanonicalSeq_execSort ns hA) hcan_split
      (fun x ↦ (mem_execSort ns).trans (hmem_split x).symm)
  calc
    applySet ns A Φ = applySeq ns (execSort ns A) Φ := rfl
    _ = applySeq ns (execSort ns B ++ execSort ns (A \ B)) Φ :=
        (semEquiv_def ns _ _).mp heq Φ
    _ = (applySet ns B Φ).bind (applySet ns (A \ B)) := applySeq_append ns _ _ Φ

theorem setApplicable_of_subCanonical [DecidableEq N] [DecidableEq F]
    {A B : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hsub : SubCanonical ns B A)
    {Φ : Filesystem ns F} (hΦ : SetApplicable ns A Φ) :
    SetApplicable ns B Φ := by
  rw [setApplicable_def, applySet_subCanonical ns hA hsub] at hΦ
  rw [Option.isSome_iff_exists] at hΦ
  obtain ⟨Ψ, hΨ⟩ := hΦ
  rw [Option.bind_eq_some_iff] at hΨ
  obtain ⟨Φ₁, h1, _⟩ := hΨ
  exact (setApplicable_iff_exists ns B Φ).mpr ⟨Φ₁, h1⟩

/-! ### 4. Clusters in a Canonical Set (`data-sync.tex:959-976`) -/

/-- Undirected `≪`-connection graph on a canonical command set `A`, whose connected components
are the clusters of `A`. -/
def clusterGraph (A : Finset (Cmd N F)) : SimpleGraph ↑A where
  Adj u v := ExecOrder ns u.1 v.1 ∨ ExecOrder ns v.1 u.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ h.elim (ExecOrder.irrefl ns x.1) (ExecOrder.irrefl ns x.1)⟩

@[simp] theorem clusterGraph_adj {A : Finset (Cmd N F)} (u v : ↑A) :
    (clusterGraph ns A).Adj u v ↔ ExecOrder ns u.1 v.1 ∨ ExecOrder ns v.1 u.1 := Iff.rfl

/-- Classification of clusters into constructor, destructor, or single-element editor clusters. -/
inductive ClusterKind
  | constructor
  | destructor
  | editor
  deriving DecidableEq, Repr

/-- An editor command is a non-null transient command (necessarily `⟨n, f₁, f₂⟩` on files). -/
def Cmd.IsEditor (σ : Cmd N F) : Prop :=
  ¬ σ.IsNull ∧ σ.pre.type = .file ∧ σ.post.type = .file

theorem Cmd.isEditor_def (σ : Cmd N F) :
    σ.IsEditor ↔ ¬ σ.IsNull ∧ σ.pre.type = .file ∧ σ.post.type = .file := Iff.rfl

theorem cmd_trichotomy {σ : Cmd N F} (hnn : ¬ σ.IsNull) :
    σ.IsConstructor ∨ σ.IsDestructor ∨ σ.IsEditor := by
  by_cases hs : σ.IsStructural
  · rcases (Cmd.isStructural_iff_constructor_or_destructor σ).mp hs with hc | hd
    · exact Or.inl hc
    · exact Or.inr (Or.inl hd)
  · right; right
    rw [Cmd.isStructural_def, not_not] at hs
    have htr : σ.IsTransient := (Cmd.isTransient_def σ).mpr hs
    refine ⟨hnn, ?_, ?_⟩
    · by_contra hf
      exact hnn (Cmd.isNull_of_isTransient_not_file htr hf)
    · rw [← hs]
      by_contra hf
      exact hnn (Cmd.isNull_of_isTransient_not_file htr hf)

private theorem clusterGraph_walk_kind {A : Finset (Cmd N F)} {u v : ↑A}
    (w : (clusterGraph ns A).Walk u v) :
    (u.1.IsConstructor → v.1.IsConstructor) ∧ (u.1.IsDestructor → v.1.IsDestructor) ∧
    (u.1.IsEditor → u = v) := by
  induction w with
  | nil => exact ⟨id, id, fun _ ↦ rfl⟩
  | @cons u x v hux _ ih =>
    have hcon_ux : u.1.IsConstructor → x.1.IsConstructor := by
      intro hu
      rcases hux with hex | hex <;>
        rcases ExecOrder.same_dir_or_destr ns hex with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exfalso; rw [Cmd.isConstructor_def] at hu; rw [Cmd.isDestructor_def] at h1; omega
      · exact h2
      · exfalso; rw [Cmd.isConstructor_def] at hu; rw [Cmd.isDestructor_def] at h2; omega
      · exact h1
    have hdes_ux : u.1.IsDestructor → x.1.IsDestructor := by
      intro hu
      rcases hux with hex | hex <;>
        rcases ExecOrder.same_dir_or_destr ns hex with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact h2
      · exfalso; rw [Cmd.isDestructor_def] at hu; rw [Cmd.isConstructor_def] at h1; omega
      · exact h1
      · exfalso; rw [Cmd.isDestructor_def] at hu; rw [Cmd.isConstructor_def] at h2; omega
    have hed_ux : ¬ u.1.IsEditor := by
      intro hed
      have hst : u.1.IsStructural := by
        rcases hux with hex | hex
        · exact ExecOrder.isStructural_left ns hex
        · exact ExecOrder.isStructural_right ns hex
      rw [Cmd.isStructural_def] at hst
      exact hst (hed.2.1.trans hed.2.2.symm)
    exact ⟨fun hu ↦ ih.1 (hcon_ux hu), fun hu ↦ ih.2.1 (hdes_ux hu),
      fun hu ↦ (hed_ux hu).elim⟩

/-- Every cluster of a canonical set `A` is either a constructor cluster, a destructor cluster, or
a single-element editor cluster. -/
theorem cluster_classification {A : Finset (Cmd N F)} (hA : IsCanonicalSet ns A)
    (C : (clusterGraph ns A).ConnectedComponent) :
    (∀ u ∈ C.supp, u.1.IsConstructor) ∨
    (∀ u ∈ C.supp, u.1.IsDestructor) ∨
    (∃ u : ↑A, C.supp = {u} ∧ u.1.IsEditor) := by
  obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
  rcases cmd_trichotomy (hA.1 u₀.1 u₀.2) with hc | hd | he
  · left
    intro u hu
    obtain ⟨w⟩ := C.reachable_of_mem_supp hu₀ hu
    exact (clusterGraph_walk_kind ns w).1 hc
  · right; left
    intro u hu
    obtain ⟨w⟩ := C.reachable_of_mem_supp hu₀ hu
    exact (clusterGraph_walk_kind ns w).2.1 hd
  · right; right
    refine ⟨u₀, ?_, he⟩
    ext u
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hu
      obtain ⟨w⟩ := C.reachable_of_mem_supp hu₀ hu
      exact ((clusterGraph_walk_kind ns w).2.2 he).symm
    · rintro rfl; exact hu₀

/-- Predicate stating that cluster `C` of `A` has `ClusterKind` `k`. -/
def IsClusterKind {A : Finset (Cmd N F)} (C : (clusterGraph ns A).ConnectedComponent) :
    ClusterKind → Prop
  | .constructor => ∀ u ∈ C.supp, u.1.IsConstructor
  | .destructor => ∀ u ∈ C.supp, u.1.IsDestructor
  | .editor => ∃ u : ↑A, C.supp = {u} ∧ u.1.IsEditor

/-- Every cluster of a canonical set `A` has a unique classification `ClusterKind`. -/
theorem cluster_existsUnique_kind {A : Finset (Cmd N F)} (hA : IsCanonicalSet ns A)
    (C : (clusterGraph ns A).ConnectedComponent) : ∃! k : ClusterKind, IsClusterKind ns C k := by
  obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
  have hnot_cd : ∀ {σ : Cmd N F}, ¬ (σ.IsConstructor ∧ σ.IsDestructor) := by
    intro σ ⟨hc, hd⟩
    rw [Cmd.isConstructor_def] at hc; rw [Cmd.isDestructor_def] at hd; omega
  have hnot_ce : ∀ {σ : Cmd N F}, ¬ (σ.IsConstructor ∧ σ.IsEditor) := by
    intro σ ⟨hc, he⟩
    rw [Cmd.isConstructor_def, he.2.1, he.2.2] at hc; omega
  have hnot_de : ∀ {σ : Cmd N F}, ¬ (σ.IsDestructor ∧ σ.IsEditor) := by
    intro σ ⟨hd, he⟩
    rw [Cmd.isDestructor_def, he.2.1, he.2.2] at hd; omega
  rcases cluster_classification ns hA C with hc | hd | he
  · refine ⟨.constructor, hc, fun k hk ↦ ?_⟩
    cases k with
    | constructor => rfl
    | destructor => exact (hnot_cd ⟨hc u₀ hu₀, hk u₀ hu₀⟩).elim
    | editor =>
      obtain ⟨u, hsupp, hu⟩ := hk
      have heq : u₀ = u := by simpa [hsupp] using hu₀
      exact (hnot_ce ⟨hc u₀ hu₀, heq ▸ hu⟩).elim
  · refine ⟨.destructor, hd, fun k hk ↦ ?_⟩
    cases k with
    | constructor => exact (hnot_cd ⟨hk u₀ hu₀, hd u₀ hu₀⟩).elim
    | destructor => rfl
    | editor =>
      obtain ⟨u, hsupp, hu⟩ := hk
      have heq : u₀ = u := by simpa [hsupp] using hu₀
      exact (hnot_de ⟨hd u₀ hu₀, heq ▸ hu⟩).elim
  · refine ⟨.editor, he, fun k hk ↦ ?_⟩
    obtain ⟨u, hsupp, hu⟩ := he
    have huC : u ∈ C.supp := by simp [hsupp]
    cases k with
    | constructor => exact (hnot_ce ⟨hk u huC, hu⟩).elim
    | destructor => exact (hnot_de ⟨hk u huC, hu⟩).elim
    | editor => rfl

private theorem reachable_of_chainConnected {A : Finset (Cmd N F)} {u v : ↑A}
    (hconn : ChainConnected ns (A : Set (Cmd N F)) u.1 v.1) :
    (clusterGraph ns A).Reachable u v := by
  have helper : ∀ ⦃a b : Cmd N F⦄,
      Relation.ReflTransGen (fun x y ↦ x ∈ (A : Set (Cmd N F)) ∧ y ∈ (A : Set (Cmd N F)) ∧
        ExecOrder ns x y) a b →
      ∀ (ha : a ∈ A) (hb : b ∈ A), (clusterGraph ns A).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b h ha hb
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact SimpleGraph.Reachable.refl _
    | @head x y hstep _ ih =>
      have hadj : (clusterGraph ns A).Adj ⟨x, ha⟩ ⟨y, hstep.2.1⟩ := Or.inl hstep.2.2
      exact (SimpleGraph.Adj.reachable hadj).trans (ih hstep.2.1)
  rw [chainConnected_def] at hconn
  rcases hconn with h | h
  · exact helper h u.2 v.2
  · exact (helper h v.2 u.2).symm

private theorem transGen_execOrder_of_sub {S : Set (Cmd N F)} {u v : Cmd N F}
    (h : Relation.TransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ ExecOrder ns a b) u v) :
    Relation.TransGen (ExecOrder ns) u v := by
  induction h with
  | single h1 => exact Relation.TransGen.single h1.2.2
  | tail _ hbc ih => exact Relation.TransGen.tail ih hbc.2.2

private theorem clusterGraph_adj_parent {A : Finset (Cmd N F)} {a b : ↑A}
    (hab : (clusterGraph ns A).Adj a b) :
    ns.parent a.1.node = some b.1.node ∨ ns.parent b.1.node = some a.1.node := by
  rcases hab with hex | hex <;>
    rcases ExecOrder.same_dir_or_destr ns hex with ⟨_, _, hp⟩ | ⟨_, _, hp⟩
  · exact Or.inl hp
  · exact Or.inr hp
  · exact Or.inr hp
  · exact Or.inl hp

private theorem clusterGraph_walk_down {A : Finset (Cmd N F)}
    {C : (clusterGraph ns A).ConnectedComponent} {r : ↑A}
    (hmin : ∀ x ∈ C.supp, ¬ ns.IsAnc x.1.node r.1.node)
    {a u : ↑A} (w : (clusterGraph ns A).Walk a u)
    (ha : a ∈ C.supp) (hra : ns.IsAncEq r.1.node a.1.node) :
    ns.IsAncEq r.1.node u.1.node := by
  induction w with
  | nil => exact hra
  | @cons a b _ hab _ ih =>
    have hb : b ∈ C.supp := C.mem_supp_of_adj_mem_supp ha hab
    have hrb : ns.IsAncEq r.1.node b.1.node := by
      rcases clusterGraph_adj_parent ns hab with hp | hp
      · rw [Namespace.isAncEq_def] at hra
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hra with heq | hanc
        · exfalso
          apply hmin b hb
          rw [← heq]
          exact ns.isAnc_of_parent hp
        · obtain ⟨p, hrp, hpa⟩ := ns.isAnc_iff_exists_parent_bot.mp ((ns.isAnc_def _ _).mpr hanc)
          have hpb : p = b.1.node := Option.some.inj (hpa.symm.trans hp)
          exact hpb ▸ hrp
      · exact ns.isAncEq_trans hra (ns.isAncEq_of_parent hp)
    exact ih hb hrb

/-- Every cluster `C` of a canonical set `A` has a unique topmost element `r ∈ C.supp` such that
`r.node ≼ u.node` for every `u ∈ C.supp` (and `r.node`'s parent is not in `C`). -/
theorem cluster_subtree_topmost {A : Finset (Cmd N F)} (hA : IsCanonicalSet ns A)
    (C : (clusterGraph ns A).ConnectedComponent) :
    ∃! r : ↑A, r ∈ C.supp ∧ ∀ u ∈ C.supp, ns.IsAncEq r.1.node u.1.node := by
  obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
  let S : Set N := (fun u : ↑A ↦ u.1.node) '' C.supp
  have hS_ne : S.Nonempty := ⟨u₀.1.node, u₀, hu₀, rfl⟩
  obtain ⟨nr, ⟨r, hr, hreq⟩, hmin_S⟩ := ns.isAnc_wf.has_min S hS_ne
  have hmin : ∀ x ∈ C.supp, ¬ ns.IsAnc x.1.node r.1.node := by
    intro x hx hanc
    exact hmin_S x.1.node ⟨x, hx, rfl⟩ (hreq ▸ hanc)
  refine ⟨r, ⟨hr, fun u hu ↦ ?_⟩, ?_⟩
  · obtain ⟨w⟩ := C.reachable_of_mem_supp hr hu
    exact clusterGraph_walk_down ns hmin w hr (ns.isAncEq_refl _)
  · rintro r' ⟨hr', hanc'⟩
    have h1 : ns.IsAncEq r'.1.node r.1.node := hanc' r hr
    have h2 : ns.IsAncEq r.1.node r'.1.node := by
      obtain ⟨w⟩ := C.reachable_of_mem_supp hr hr'
      exact clusterGraph_walk_down ns hmin w hr (ns.isAncEq_refl _)
    have hnode : r'.1.node = r.1.node := ns.isAncEq_antisymm h1 h2
    exact Subtype.ext (hA.2.1 r'.1 r'.2 r.1 r.2 hnode)

/-- Nodes of commands within a cluster `C` are connected in the namespace forest graph inside `C`.
-/
theorem cluster_subtree_connected {A : Finset (Cmd N F)}
    (C : (clusterGraph ns A).ConnectedComponent) {u v : ↑A} (hu : u ∈ C.supp) (hv : v ∈ C.supp) :
    ∃ p : ns.toSimpleGraph.Walk u.1.node v.1.node,
      ∀ x ∈ p.support, ∃ w ∈ C.supp, w.1.node = x := by
  obtain ⟨w⟩ := C.reachable_of_mem_supp hu hv
  have walk_map : ∀ {a b : ↑A}, (clusterGraph ns A).Walk a b → a ∈ C.supp →
      ∃ p : ns.toSimpleGraph.Walk a.1.node b.1.node,
        ∀ x ∈ p.support, ∃ z ∈ C.supp, z.1.node = x := by
    intro a b w' ha
    induction w' with
    | nil =>
      refine ⟨SimpleGraph.Walk.nil, fun x hx ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact ⟨_, ha, hx.symm⟩
    | @cons a c b hac _ ih =>
      have hc : c ∈ C.supp := C.mem_supp_of_adj_mem_supp ha hac
      obtain ⟨p, hp⟩ := ih hc
      have hadj : ns.toSimpleGraph.Adj a.1.node c.1.node := by
        rw [Namespace.toSimpleGraph_adj]
        exact clusterGraph_adj_parent ns hac
      refine ⟨SimpleGraph.Walk.cons hadj p, fun x hx ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨a, ha, rfl⟩
      · exact hp x hx'
  exact walk_map w hu

/-- Nodes of commands within a cluster `C` are convex along ancestor paths in `N`. -/
theorem cluster_subtree_convex {A : Finset (Cmd N F)} (hA : IsCanonicalSet ns A)
    (C : (clusterGraph ns A).ConnectedComponent) {u v : ↑A} (hu : u ∈ C.supp) (hv : v ∈ C.supp)
    {x : N} (hux : ns.IsAncEq u.1.node x) (hxv : ns.IsAncEq x v.1.node) :
    ∃ w ∈ C.supp, w.1.node = x := by
  by_cases hxu : x = u.1.node
  · exact ⟨u, hu, hxu.symm⟩
  · by_cases hxv_eq : x = v.1.node
    · exact ⟨v, hv, hxv_eq.symm⟩
    · have hlt1 : ns.IsAnc u.1.node x := (ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hux, Ne.symm hxu⟩
      have hlt2 : ns.IsAnc x v.1.node := (ns.isAnc_iff_isAncEq_and_ne).mpr ⟨hxv, hxv_eq⟩
      have hcomp : ns.Comparable u.1.node v.1.node :=
        (ns.comparable_def _ _).mpr (Or.inl (ns.isAncEq_trans hux hxv))
      have hconn := (execConnected_def ns _).mp hA.2.2
      obtain ⟨ω, hω, hωx⟩ := chainConnected_between ns (hconn u.2 v.2 hcomp) hlt1 hlt2
      let w : ↑A := ⟨ω, hω⟩
      have hcomp_uw : ns.Comparable u.1.node w.1.node :=
        (ns.comparable_def _ _).mpr (Or.inl (by rw [hωx]; exact hux))
      have hreach : (clusterGraph ns A).Reachable u w :=
        reachable_of_chainConnected ns (hconn u.2 w.2 hcomp_uw)
      exact ⟨w, (C.mem_supp_iff _).mpr ((SimpleGraph.ConnectedComponent.eq.mpr hreach.symm).trans
        ((C.mem_supp_iff _).mp hu)), hωx⟩

/-- Distinct clusters of a canonical set act on pairwise incomparable nodes (so in particular their
topmost elements are pairwise incomparable). -/
theorem distinct_clusters_incomp {A : Finset (Cmd N F)} (hA : IsCanonicalSet ns A)
    {C₁ C₂ : (clusterGraph ns A).ConnectedComponent} (hne : C₁ ≠ C₂)
    {u v : ↑A} (hu : u ∈ C₁.supp) (hv : v ∈ C₂.supp) :
    ns.Incomp u.1.node v.1.node := by
  rw [Namespace.incomp_def]
  intro hcomp
  have hconn := (execConnected_def ns _).mp hA.2.2
  have hreach := reachable_of_chainConnected ns (hconn u.2 v.2 hcomp)
  have heq : (clusterGraph ns A).connectedComponentMk u =
      (clusterGraph ns A).connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.sound hreach
  rw [(C₁.mem_supp_iff u).mp hu, (C₂.mem_supp_iff v).mp hv] at heq
  exact hne heq

/-- In a constructor cluster of a canonical set `A`, `≪` coincides with the parent relation. -/
theorem cluster_constructor_execOrder_iff {A : Finset (Cmd N F)} (hA : IsCanonicalSet ns A)
    {C : (clusterGraph ns A).ConnectedComponent} (hcon : ∀ w ∈ C.supp, w.1.IsConstructor)
    {u v : ↑A} (hu : u ∈ C.supp) (hv : v ∈ C.supp) :
    ExecOrder ns u.1 v.1 ↔ ns.parent v.1.node = some u.1.node := by
  constructor
  · intro hex
    rcases ExecOrder.same_dir_or_destr ns hex with ⟨hd, _⟩ | ⟨_, _, hp⟩
    · exfalso
      have hc := hcon u hu
      rw [Cmd.isConstructor_def] at hc; rw [Cmd.isDestructor_def] at hd; omega
    · exact hp
  · intro hp
    have hcomp : ns.Comparable u.1.node v.1.node :=
      (ns.comparable_def _ _).mpr (Or.inl (ns.isAncEq_of_parent hp))
    have hconn := (execConnected_def ns _).mp hA.2.2
    rcases (chainConnected_def ns _ _ _).mp (hconn u.2 v.2 hcomp) with h | h
    · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with heq | htr
      · exact (ns.parent_ne_self hp (congrArg Cmd.node heq).symm).elim
      · cases htr using Relation.TransGen.head_induction_on with
        | single hstep => exact hstep.2.2
        | @head _ w hstep hrest =>
          rcases ExecOrder.same_dir_or_destr ns hstep.2.2 with ⟨hd, _⟩ | ⟨_, hw_con, hpw⟩
          · exfalso
            have hc := hcon u hu
            rw [Cmd.isConstructor_def] at hc; rw [Cmd.isDestructor_def] at hd; omega
          · rcases execOrder_transGen_dir ns (transGen_execOrder_of_sub ns hrest)
                with ⟨hd, _⟩ | ⟨_, _, hanc⟩
            · exfalso
              rw [Cmd.isConstructor_def] at hw_con; rw [Cmd.isDestructor_def] at hd; omega
            · exfalso
              obtain ⟨q, hwq, hqv⟩ := ns.isAnc_iff_exists_parent_bot.mp hanc
              have hqu : q = u.1.node := Option.some.inj (hqv.symm.trans hp)
              exact ns.isAnc_irrefl u.1.node
                (ns.isAnc_of_isAnc_of_isAncEq (ns.isAnc_of_parent hpw) (hqu ▸ hwq))
    · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with heq | htr
      · exact (ns.parent_ne_self hp (congrArg Cmd.node heq)).elim
      · rcases execOrder_transGen_dir ns (transGen_execOrder_of_sub ns htr)
            with ⟨hd, _⟩ | ⟨_, _, hanc⟩
        · exfalso
          have hc := hcon v hv
          rw [Cmd.isConstructor_def] at hc; rw [Cmd.isDestructor_def] at hd; omega
        · exfalso
          exact ns.isAnc_irrefl u.1.node (ns.isAnc_trans (ns.isAnc_of_parent hp) hanc)

/-- In a destructor cluster of a canonical set `A`, `≪` is the reverse of the parent relation. -/
theorem cluster_destructor_execOrder_iff {A : Finset (Cmd N F)} (hA : IsCanonicalSet ns A)
    {C : (clusterGraph ns A).ConnectedComponent} (hdes : ∀ w ∈ C.supp, w.1.IsDestructor)
    {u v : ↑A} (hu : u ∈ C.supp) (hv : v ∈ C.supp) :
    ExecOrder ns u.1 v.1 ↔ ns.parent u.1.node = some v.1.node := by
  constructor
  · intro hex
    rcases ExecOrder.same_dir_or_destr ns hex with ⟨_, _, hp⟩ | ⟨hc, _⟩
    · exact hp
    · exfalso
      have hd := hdes u hu
      rw [Cmd.isDestructor_def] at hd; rw [Cmd.isConstructor_def] at hc; omega
  · intro hp
    have hcomp : ns.Comparable u.1.node v.1.node :=
      (ns.comparable_def _ _).mpr (Or.inr (ns.isAncEq_of_parent hp))
    have hconn := (execConnected_def ns _).mp hA.2.2
    rcases (chainConnected_def ns _ _ _).mp (hconn u.2 v.2 hcomp) with h | h
    · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with heq | htr
      · exact (ns.parent_ne_self hp (congrArg Cmd.node heq)).elim
      · cases htr using Relation.TransGen.head_induction_on with
        | single hstep => exact hstep.2.2
        | @head _ w hstep hrest =>
          rcases ExecOrder.same_dir_or_destr ns hstep.2.2 with ⟨_, hw_des, hpw⟩ | ⟨hc, _⟩
          · rcases execOrder_transGen_dir ns (transGen_execOrder_of_sub ns hrest)
                with ⟨_, _, hanc⟩ | ⟨hc, _⟩
            · exfalso
              have hvw : v.1.node = w.node := Option.some.inj (hp.symm.trans hpw)
              exact ns.isAnc_irrefl w.node (hvw ▸ hanc)
            · exfalso
              rw [Cmd.isDestructor_def] at hw_des; rw [Cmd.isConstructor_def] at hc; omega
          · exfalso
            have hd := hdes u hu
            rw [Cmd.isDestructor_def] at hd; rw [Cmd.isConstructor_def] at hc; omega
    · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h with heq | htr
      · exact (ns.parent_ne_self hp (congrArg Cmd.node heq).symm).elim
      · rcases execOrder_transGen_dir ns (transGen_execOrder_of_sub ns htr)
            with ⟨_, _, hanc⟩ | ⟨hc, _⟩
        · exfalso
          exact ns.isAnc_irrefl u.1.node (ns.isAnc_trans hanc (ns.isAnc_of_parent hp))
        · exfalso
          have hd := hdes v hv
          rw [Cmd.isDestructor_def] at hd; rw [Cmd.isConstructor_def] at hc; omega

/-- Finite command set corresponding to a cluster `C` of `A`. -/
noncomputable def clusterFinset (A : Finset (Cmd N F))
    (C : (clusterGraph ns A).ConnectedComponent) : Finset (Cmd N F) := by
  classical
  exact A.filter (fun σ ↦ ∃ h : σ ∈ A, ⟨σ, h⟩ ∈ C.supp)

@[simp] theorem mem_clusterFinset {A : Finset (Cmd N F)}
    {C : (clusterGraph ns A).ConnectedComponent} {σ : Cmd N F} :
    σ ∈ clusterFinset ns A C ↔ ∃ h : σ ∈ A, ⟨σ, h⟩ ∈ C.supp := by
  classical
  simp [clusterFinset]

/-- Any union of clusters in a canonical set `A` can be moved to the front (`B ⋐ A`), allowing
clusters to be freely rearranged. -/
theorem subCanonical_of_cluster_union [DecidableEq N] [DecidableEq F]
    {A B : Finset (Cmd N F)} (hA : IsCanonicalSet ns A) (hsub : B ⊆ A)
    (hclosed : ∀ (u v : ↑A), (clusterGraph ns A).Adj u v → (u.1 ∈ B ↔ v.1 ∈ B)) :
    SubCanonical ns B A := by
  refine (prop5_subCanonical_iff ns hA hsub).mpr ?_
  intro σ τ hσA hτB hex
  have hadj : (clusterGraph ns A).Adj ⟨σ, hσA⟩ ⟨τ, hsub hτB⟩ := Or.inl hex
  exact (hclosed ⟨σ, hσA⟩ ⟨τ, hsub hτB⟩ hadj).mpr hτB

/-- Any single cluster of a canonical set `A` can be moved to the front (`C ⋐ A`). -/
theorem subCanonical_of_cluster [DecidableEq N] [DecidableEq F]
    {A : Finset (Cmd N F)} (hA : IsCanonicalSet ns A)
    (C : (clusterGraph ns A).ConnectedComponent) :
    SubCanonical ns (clusterFinset ns A C) A := by
  have hsub : clusterFinset ns A C ⊆ A := fun σ hσ ↦ ((mem_clusterFinset ns).mp hσ).1
  refine subCanonical_of_cluster_union ns hA hsub fun u v hadj ↦ ?_
  simp only [mem_clusterFinset]
  constructor
  · rintro ⟨_, hu⟩
    exact ⟨v.2, C.mem_supp_of_adj_mem_supp hu hadj⟩
  · rintro ⟨_, hv⟩
    exact ⟨u.2, C.mem_supp_of_adj_mem_supp hv hadj.symm⟩

end

end Papers.arxiv_2210_04565
