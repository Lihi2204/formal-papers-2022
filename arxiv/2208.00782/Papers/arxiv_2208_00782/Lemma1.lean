module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Břetislav Šopík, Tomáš Strenáčik, "Tree
   edit distance for hierarchical data compatible with HMIL paradigm", arXiv:2208.00782,
   https://arxiv.org/abs/2208.00782. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00782.EditSeq

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Proof of Lemma 1 and Equivalence of Sequence and Mapping Edit Distances

Completes the proof of **Lemma 1** (`main.tex:414–416`) and derives equation (8)
(`distance_def_mapping`, `main.tex:419`) of Šopík and Strenáčik (`arXiv:2208.00782`).

## Main results

- `exists_delEditSeq`, `exists_insEditSeq`: exact-cost leaf-only edit sequences deleting or
  inserting any valid RLT.
- `lemma_1_exists_editSeq`: for every edit distance mapping `(M, T₁, T₂)`, there exists a
  schema-preserving edit sequence `S` transforming `T₁` to `T₂` with `γ(S) = γ(M)`.
- `lemma_1`: combined statement of Lemma 1 (`main.tex:414–416`).
- `isLeast_editDist_seq`, `isLeast_editDist_mapping`: both the sequence minimum (equation (5))
  and mapping minimum (equation (8)) are attained and equal to `editDist γ T₁ T₂`.
- `editDist_eq_sInf_mappingCost`: `d(T₁, T₂) = min_M γ(M)` (equation (8)).
-/

public section

namespace Papers.arxiv_2208_00782

universe u

section TreeSeqCombinators

variable {Num : Type u}

private def TreeStep.cast {A A' B B' : RLT Num} (h₁ : A = A') (h₂ : B = B')
    (s : TreeStep A B) : TreeStep A' B' :=
  h₁ ▸ h₂ ▸ s

private theorem TreeStep.cost_cast (γ : CostFunction Num) {A A' B B' : RLT Num}
    (h₁ : A = A') (h₂ : B = B') (s : TreeStep A B) :
    (s.cast h₁ h₂).cost γ = s.cost γ := by
  subst h₁; subst h₂; rfl

private def TreeSeq.cast {A A' B B' : RLT Num} (h₁ : A = A') (h₂ : B = B')
    (S : TreeSeq A B) : TreeSeq A' B' :=
  h₁ ▸ h₂ ▸ S

private theorem TreeSeq.cost_cast (γ : CostFunction Num) {A A' B B' : RLT Num}
    (h₁ : A = A') (h₂ : B = B') (S : TreeSeq A B) :
    (S.cast h₁ h₂).cost γ = S.cost γ := by
  subst h₁; subst h₂; rfl

/-- Lift a `TreeSeq` on child `i` into an Object node. -/
private def TreeSeq.mapObjChildAux {A c' : RLT Num} : TreeSeq A c' →
    ∀ (cs : List (String × RawRLT Num)) (h : (RawRLT.object cs).IsValid)
      (i : Fin cs.length) (_ : A.raw = (cs[i.val]).2),
      TreeSeq ⟨.object cs, h⟩
        ⟨.object (cs.set i.val ((cs[i.val]).1, c'.raw)), isValid_object_set h i c'.valid⟩
  | .nil A, cs, h, i, hA =>
    have heq : cs = cs.set i.val ((cs[i.val]).1, A.raw) := by
      rw [hA, Prod.mk.eta, List.set_getElem_self]
    (TreeSeq.nil ⟨.object cs, h⟩).cast rfl (RLT.ext (congrArg RawRLT.object heq))
  | @TreeSeq.cons _ A B C s rest, cs, h, i, hA =>
    let cs₁ := cs.set i.val ((cs[i.val]).1, B.raw)
    have h₁ : (RawRLT.object cs₁).IsValid := isValid_object_set h i B.valid
    let i₁ : Fin cs₁.length := ⟨i.val, by simp [cs₁]⟩
    have hB : B.raw = (cs₁[i₁.val]).2 := by simp [cs₁, i₁]
    let s' : TreeStep ⟨.object cs, h⟩ ⟨.object cs₁, h₁⟩ :=
      .objChild cs h i (s.cast (RLT.ext hA) rfl)
    let rest' := rest.mapObjChildAux cs₁ h₁ i₁ hB
    have htree : (⟨.object (cs₁.set i₁.val ((cs₁[i₁.val]).1, C.raw)),
        isValid_object_set h₁ i₁ C.valid⟩ : RLT Num) =
        ⟨.object (cs.set i.val ((cs[i.val]).1, C.raw)), isValid_object_set h i C.valid⟩ :=
      RLT.ext (congrArg RawRLT.object (by simp [cs₁, i₁, List.set_set]))
    .cons s' (rest'.cast rfl htree)

private theorem TreeSeq.cost_mapObjChildAux (γ : CostFunction Num) {A c' : RLT Num}
    (S : TreeSeq A c') (cs : List (String × RawRLT Num)) (h : (RawRLT.object cs).IsValid)
    (i : Fin cs.length) (hA : A.raw = (cs[i.val]).2) :
    (S.mapObjChildAux cs h i hA).cost γ = S.cost γ := by
  induction S generalizing cs h i with
  | nil A =>
    simp only [TreeSeq.mapObjChildAux, TreeSeq.cost_cast, TreeSeq.cost_nil]
  | cons s rest ih =>
    simp only [TreeSeq.mapObjChildAux, TreeSeq.cost_cons, TreeStep.cost_objChild,
      TreeSeq.cost_cast, TreeStep.cost_cast, ih]

/-- Lift a `TreeSeq` on child `i` into a Bag node. -/
private def TreeSeq.mapBagChildAux {A c' : RLT Num} : TreeSeq A c' →
    ∀ (cs : List (RawRLT Num)) (h : (RawRLT.bag cs).IsValid)
      (i : Fin cs.length) (_ : A.raw = cs[i.val]),
      TreeSeq ⟨.bag cs, h⟩ ⟨.bag (cs.set i.val c'.raw), isValid_bag_set h i c'.valid⟩
  | .nil A, cs, h, i, hA =>
    have heq : cs = cs.set i.val A.raw := by rw [hA, List.set_getElem_self]
    (TreeSeq.nil ⟨.bag cs, h⟩).cast rfl (RLT.ext (congrArg RawRLT.bag heq))
  | @TreeSeq.cons _ A B C s rest, cs, h, i, hA =>
    let cs₁ := cs.set i.val B.raw
    have h₁ : (RawRLT.bag cs₁).IsValid := isValid_bag_set h i B.valid
    let i₁ : Fin cs₁.length := ⟨i.val, by simp [cs₁]⟩
    have hB : B.raw = cs₁[i₁.val] := by simp [cs₁, i₁]
    let s' : TreeStep ⟨.bag cs, h⟩ ⟨.bag cs₁, h₁⟩ :=
      .bagChild cs h i (s.cast (RLT.ext hA) rfl)
    let rest' := rest.mapBagChildAux cs₁ h₁ i₁ hB
    have htree : (⟨.bag (cs₁.set i₁.val C.raw), isValid_bag_set h₁ i₁ C.valid⟩ : RLT Num) =
        ⟨.bag (cs.set i.val C.raw), isValid_bag_set h i C.valid⟩ :=
      RLT.ext (congrArg RawRLT.bag (by simp [cs₁, i₁, List.set_set]))
    .cons s' (rest'.cast rfl htree)

private theorem TreeSeq.cost_mapBagChildAux (γ : CostFunction Num) {A c' : RLT Num}
    (S : TreeSeq A c') (cs : List (RawRLT Num)) (h : (RawRLT.bag cs).IsValid)
    (i : Fin cs.length) (hA : A.raw = cs[i.val]) :
    (S.mapBagChildAux cs h i hA).cost γ = S.cost γ := by
  induction S generalizing cs h i with
  | nil A =>
    simp only [TreeSeq.mapBagChildAux, TreeSeq.cost_cast, TreeSeq.cost_nil]
  | cons s rest ih =>
    simp only [TreeSeq.mapBagChildAux, TreeSeq.cost_cons, TreeStep.cost_bagChild,
      TreeSeq.cost_cast, TreeStep.cost_cast, ih]

/-- The single-node root leaf obtained by stripping all children of a valid RLT. -/
private def RLT.rootLeaf : RLT Num → RLT Num
  | ⟨.value v, _⟩ => RLT.value v
  | ⟨.object _, _⟩ => ⟨.object [], .object [] List.nodup_nil (by simp)⟩
  | ⟨.bag _, _⟩ => ⟨.bag [], .bag [] (by simp)⟩

private theorem RLT.rootLeaf_isLeaf (A : RLT Num) : A.rootLeaf.isLeaf := by
  rcases A with ⟨r, h⟩
  cases r <;> trivial

private theorem RLT.rootLeaf_raw_isLeaf (A : RLT Num) : A.rootLeaf.raw.isLeaf := by
  rcases A with ⟨r, h⟩
  cases r <;> trivial

private theorem RLT.rootLeaf_rootLabel (A : RLT Num) : A.rootLeaf.rootLabel = A.rootLabel := by
  rcases A with ⟨r, h⟩
  cases r <;> rfl

private theorem RLT.rootLeaf_raw_rootLabel (A : RLT Num) :
    A.rootLeaf.raw.rootLabel = A.raw.rootLabel := by
  rcases A with ⟨r, h⟩
  cases r <;> rfl

/-- Reduce any non-empty RLT `A` to its root leaf `A.rootLeaf` by bottom-up leaf deletions, with
cost `delTreeCost γ A.raw - γ.delCost A.rootLabel`. -/
private theorem exists_treeSeq_to_rootLeaf (γ : CostFunction Num) :
    ∀ A : RLT Num, ∃ S : TreeSeq A A.rootLeaf,
      S.cost γ = delTreeCost γ A.raw - γ.delCost A.rootLabel := by
  intro ⟨r, hr⟩
  induction hsz : r.size using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    cases r with
    | value v =>
      cases hr
      refine ⟨TreeSeq.nil (RLT.value v), ?_⟩
      change (0 : ℝ) = _
      simp
    | object cs =>
      suffices ∀ (l : List (String × RawRLT Num)) (hl : (RawRLT.object l).IsValid),
          (∀ p ∈ l, p.2.size < n) →
          ∃ S : TreeSeq ⟨.object l, hl⟩ ⟨.object [], .object [] List.nodup_nil (by simp)⟩,
            S.cost γ = ∑ i : Fin l.length, delTreeCost γ (l[i.val]).2 by
        obtain ⟨S, hS⟩ := this cs hr (fun p hp ↦ hsz ▸ RawRLT.size_lt_object hp)
        dsimp only [RLT.rootLeaf]
        refine ⟨S, ?_⟩
        rw [hS, delTreeCost_object]
        simp
      intro l
      induction l with
      | nil =>
        intro hl _
        exact ⟨TreeSeq.nil _, by simp⟩
      | cons hd tl ihtl =>
        intro hl hlt
        have hhd_val : hd.2.IsValid := by cases hl with | object _ _ hcs => exact hcs _ (by simp)
        have htl_val : (RawRLT.object tl).IsValid := by
          cases hl with
          | object _ hnd hcs =>
            exact .object tl (List.nodup_cons.mp hnd).2 fun p hp ↦ hcs p (List.mem_cons_of_mem _ hp)
        obtain ⟨S_hd, hS_hd⟩ := ih hd.2.size (hlt hd (by simp)) hd.2 hhd_val rfl
        let i0 : Fin (hd :: tl).length := ⟨0, Nat.zero_lt_succ _⟩
        let S1 := S_hd.mapObjChildAux (hd :: tl) hl i0 rfl
        let cs1 := (hd :: tl).set 0 (hd.1, (RLT.rootLeaf ⟨hd.2, hhd_val⟩).raw)
        have h1 : (RawRLT.object cs1).IsValid := isValid_object_set hl i0 (RLT.rootLeaf _).valid
        let sdel : TreeStep ⟨.object cs1, h1⟩ ⟨.object tl, htl_val⟩ :=
          (TreeStep.objDelLeaf cs1 h1 ⟨0, by simp [cs1]⟩ (by
            simpa [cs1] using RLT.rootLeaf_raw_isLeaf ⟨hd.2, hhd_val⟩)).cast rfl
            (RLT.ext (by simp [cs1]))
        obtain ⟨S_tl, hS_tl⟩ := ihtl htl_val (fun p hp ↦ hlt p (List.mem_cons_of_mem _ hp))
        refine ⟨S1.append (.cons sdel S_tl), ?_⟩
        rw [TreeSeq.cost_append, TreeSeq.cost_mapObjChildAux, hS_hd, TreeSeq.cost_cons, hS_tl]
        have hsdel_cost : sdel.cost γ = γ.delCost hd.2.rootLabel := by
          dsimp only [sdel]
          rw [TreeStep.cost_cast, TreeStep.cost_objDelLeaf]
          simpa [cs1] using
            congrArg γ.delCost (RLT.rootLeaf_raw_rootLabel ⟨hd.2, hhd_val⟩)
        rw [hsdel_cost]
        have hsucc := Fin.sum_univ_succ (n := tl.length)
          (f := fun i : Fin (tl.length + 1) ↦ delTreeCost γ ((hd :: tl)[i.val]).2)
        have hsum_eq : ∑ i : Fin (hd :: tl).length, delTreeCost γ ((hd :: tl)[i.val]).2 =
            delTreeCost γ hd.2 + ∑ i : Fin tl.length, delTreeCost γ (tl[i.val]).2 := hsucc
        rw [hsum_eq, RLT.rootLabel_mk]
        linarith
    | bag cs =>
      suffices ∀ (l : List (RawRLT Num)) (hl : (RawRLT.bag l).IsValid),
          (∀ c ∈ l, c.size < n) →
          ∃ S : TreeSeq ⟨.bag l, hl⟩ ⟨.bag [], .bag [] (by simp)⟩,
            S.cost γ = ∑ i : Fin l.length, delTreeCost γ l[i.val] by
        obtain ⟨S, hS⟩ := this cs hr (fun c hc ↦ hsz ▸ RawRLT.size_lt_bag hc)
        dsimp only [RLT.rootLeaf]
        refine ⟨S, ?_⟩
        rw [hS, delTreeCost_bag]
        simp
      intro l
      induction l with
      | nil =>
        intro hl _
        exact ⟨TreeSeq.nil _, by simp⟩
      | cons hd tl ihtl =>
        intro hl hlt
        have hhd_val : hd.IsValid := by cases hl with | bag _ hcs => exact hcs _ (by simp)
        have htl_val : (RawRLT.bag tl).IsValid := by
          cases hl with
          | bag _ hcs => exact .bag tl fun c hc ↦ hcs c (List.mem_cons_of_mem _ hc)
        obtain ⟨S_hd, hS_hd⟩ := ih hd.size (hlt hd (by simp)) hd hhd_val rfl
        let i0 : Fin (hd :: tl).length := ⟨0, Nat.zero_lt_succ _⟩
        let S1 := S_hd.mapBagChildAux (hd :: tl) hl i0 rfl
        let cs1 := (hd :: tl).set 0 (RLT.rootLeaf ⟨hd, hhd_val⟩).raw
        have h1 : (RawRLT.bag cs1).IsValid := isValid_bag_set hl i0 (RLT.rootLeaf _).valid
        let sdel : TreeStep ⟨.bag cs1, h1⟩ ⟨.bag tl, htl_val⟩ :=
          (TreeStep.bagDelLeaf cs1 h1 ⟨0, by simp [cs1]⟩ (by
            simpa [cs1] using RLT.rootLeaf_raw_isLeaf ⟨hd, hhd_val⟩)).cast rfl
            (RLT.ext (by simp [cs1]))
        obtain ⟨S_tl, hS_tl⟩ := ihtl htl_val (fun c hc ↦ hlt c (List.mem_cons_of_mem _ hc))
        refine ⟨S1.append (.cons sdel S_tl), ?_⟩
        rw [TreeSeq.cost_append, TreeSeq.cost_mapBagChildAux, hS_hd, TreeSeq.cost_cons, hS_tl]
        have hsdel_cost : sdel.cost γ = γ.delCost hd.rootLabel := by
          dsimp only [sdel]
          rw [TreeStep.cost_cast, TreeStep.cost_bagDelLeaf]
          simpa [cs1] using
            congrArg γ.delCost (RLT.rootLeaf_raw_rootLabel ⟨hd, hhd_val⟩)
        rw [hsdel_cost]
        have hsucc := Fin.sum_univ_succ (n := tl.length)
          (f := fun i : Fin (tl.length + 1) ↦ delTreeCost γ (hd :: tl)[i.val])
        have hsum_eq : ∑ i : Fin (hd :: tl).length, delTreeCost γ (hd :: tl)[i.val] =
            delTreeCost γ hd + ∑ i : Fin tl.length, delTreeCost γ tl[i.val] := hsucc
        rw [hsum_eq, RLT.rootLabel_mk]
        linarith

/-- Build any non-empty RLT `B` from its root leaf `B.rootLeaf` by top-down leaf insertions, with
cost `insTreeCost γ B.raw - γ.insCost B.rootLabel`. -/
private theorem exists_treeSeq_from_rootLeaf (γ : CostFunction Num) :
    ∀ B : RLT Num, ∃ S : TreeSeq B.rootLeaf B,
      S.cost γ = insTreeCost γ B.raw - γ.insCost B.rootLabel := by
  intro ⟨r, hr⟩
  induction hsz : r.size using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    cases r with
    | value v =>
      cases hr
      refine ⟨TreeSeq.nil (RLT.value v), ?_⟩
      change (0 : ℝ) = _
      simp
    | object cs =>
      suffices ∀ (l : List (String × RawRLT Num)) (hl : (RawRLT.object l).IsValid),
          (∀ p ∈ l, p.2.size < n) →
          ∃ S : TreeSeq ⟨.object [], .object [] List.nodup_nil (by simp)⟩ ⟨.object l, hl⟩,
            S.cost γ = ∑ i : Fin l.length, insTreeCost γ (l[i.val]).2 by
        obtain ⟨S, hS⟩ := this cs hr (fun p hp ↦ hsz ▸ RawRLT.size_lt_object hp)
        dsimp only [RLT.rootLeaf]
        refine ⟨S, ?_⟩
        rw [hS, insTreeCost_object]
        simp
      intro l
      induction l with
      | nil =>
        intro hl _
        exact ⟨TreeSeq.nil _, by simp⟩
      | cons hd tl ihtl =>
        intro hl hlt
        have hnd : hd.1 ∉ tl.map Prod.fst := by
          cases hl with | object _ hnd _ => exact (List.nodup_cons.mp hnd).1
        have hhd_val : hd.2.IsValid := by cases hl with | object _ _ hcs => exact hcs _ (by simp)
        have htl_val : (RawRLT.object tl).IsValid := by
          cases hl with
          | object _ hnd hcs =>
            exact .object tl (List.nodup_cons.mp hnd).2 fun p hp ↦ hcs p (List.mem_cons_of_mem _ hp)
        obtain ⟨S_tl, hS_tl⟩ := ihtl htl_val (fun p hp ↦ hlt p (List.mem_cons_of_mem _ hp))
        let leaf := RLT.rootLeaf ⟨hd.2, hhd_val⟩
        let cs1 := (hd.1, leaf.raw) :: tl
        have h1 : (RawRLT.object cs1).IsValid :=
          isValid_object_insertIdx htl_val (Nat.zero_le _) hnd leaf.valid
        let sins : TreeStep ⟨.object tl, htl_val⟩ ⟨.object cs1, h1⟩ :=
          TreeStep.objInsLeaf tl htl_val 0 (Nat.zero_le _) hd.1 hnd leaf (RLT.rootLeaf_isLeaf _)
        obtain ⟨S_hd, hS_hd⟩ := ih hd.2.size (hlt hd (by simp)) hd.2 hhd_val rfl
        let S2 := S_hd.mapObjChildAux cs1 h1 ⟨0, Nat.zero_lt_succ _⟩ rfl
        have htree : (⟨.object (cs1.set 0 (hd.1, hd.2)),
            isValid_object_set h1 ⟨0, Nat.zero_lt_succ _⟩ hhd_val⟩ : RLT Num) =
            ⟨.object (hd :: tl), hl⟩ := RLT.ext (by simp [cs1])
        refine ⟨S_tl.append (.cons sins (S2.cast rfl htree)), ?_⟩
        rw [TreeSeq.cost_append, hS_tl, TreeSeq.cost_cons, TreeSeq.cost_cast,
          TreeSeq.cost_mapObjChildAux, hS_hd]
        have hsins_cost : sins.cost γ = γ.insCost hd.2.rootLabel :=
          congrArg γ.insCost (RLT.rootLeaf_raw_rootLabel ⟨hd.2, hhd_val⟩)
        rw [hsins_cost]
        have hsucc := Fin.sum_univ_succ (n := tl.length)
          (f := fun i : Fin (tl.length + 1) ↦ insTreeCost γ ((hd :: tl)[i.val]).2)
        have hsum_eq : ∑ i : Fin (hd :: tl).length, insTreeCost γ ((hd :: tl)[i.val]).2 =
            insTreeCost γ hd.2 + ∑ i : Fin tl.length, insTreeCost γ (tl[i.val]).2 := hsucc
        rw [hsum_eq, RLT.rootLabel_mk]
        linarith
    | bag cs =>
      suffices ∀ (l : List (RawRLT Num)) (hl : (RawRLT.bag l).IsValid),
          (∀ c ∈ l, c.size < n) →
          ∃ S : TreeSeq ⟨.bag [], .bag [] (by simp)⟩ ⟨.bag l, hl⟩,
            S.cost γ = ∑ i : Fin l.length, insTreeCost γ l[i.val] by
        obtain ⟨S, hS⟩ := this cs hr (fun c hc ↦ hsz ▸ RawRLT.size_lt_bag hc)
        dsimp only [RLT.rootLeaf]
        refine ⟨S, ?_⟩
        rw [hS, insTreeCost_bag]
        simp
      intro l
      induction l with
      | nil =>
        intro hl _
        exact ⟨TreeSeq.nil _, by simp⟩
      | cons hd tl ihtl =>
        intro hl hlt
        have hhd_val : hd.IsValid := by cases hl with | bag _ hcs => exact hcs _ (by simp)
        have htl_val : (RawRLT.bag tl).IsValid := by
          cases hl with
          | bag _ hcs => exact .bag tl fun c hc ↦ hcs c (List.mem_cons_of_mem _ hc)
        obtain ⟨S_tl, hS_tl⟩ := ihtl htl_val (fun c hc ↦ hlt c (List.mem_cons_of_mem _ hc))
        let leaf := RLT.rootLeaf ⟨hd, hhd_val⟩
        let cs1 := leaf.raw :: tl
        have h1 : (RawRLT.bag cs1).IsValid :=
          isValid_bag_insertIdx htl_val (Nat.zero_le _) leaf.valid
        let sins : TreeStep ⟨.bag tl, htl_val⟩ ⟨.bag cs1, h1⟩ :=
          TreeStep.bagInsLeaf tl htl_val 0 (Nat.zero_le _) leaf (RLT.rootLeaf_isLeaf _)
        obtain ⟨S_hd, hS_hd⟩ := ih hd.size (hlt hd (by simp)) hd hhd_val rfl
        let S2 := S_hd.mapBagChildAux cs1 h1 ⟨0, Nat.zero_lt_succ _⟩ rfl
        have htree : (⟨.bag (cs1.set 0 hd),
            isValid_bag_set h1 ⟨0, Nat.zero_lt_succ _⟩ hhd_val⟩ : RLT Num) =
            ⟨.bag (hd :: tl), hl⟩ := RLT.ext (by simp [cs1])
        refine ⟨S_tl.append (.cons sins (S2.cast rfl htree)), ?_⟩
        rw [TreeSeq.cost_append, hS_tl, TreeSeq.cost_cons, TreeSeq.cost_cast,
          TreeSeq.cost_mapBagChildAux, hS_hd]
        have hsins_cost : sins.cost γ = γ.insCost hd.rootLabel :=
          congrArg γ.insCost (RLT.rootLeaf_raw_rootLabel ⟨hd, hhd_val⟩)
        rw [hsins_cost]
        have hsucc := Fin.sum_univ_succ (n := tl.length)
          (f := fun i : Fin (tl.length + 1) ↦ insTreeCost γ (hd :: tl)[i.val])
        have hsum_eq : ∑ i : Fin (hd :: tl).length, insTreeCost γ (hd :: tl)[i.val] =
            insTreeCost γ hd + ∑ i : Fin tl.length, insTreeCost γ tl[i.val] := hsucc
        rw [hsum_eq, RLT.rootLabel_mk]
        linarith

/-- Delete an entire non-empty tree `A` to `none` (`Λ`) with exact cost `delTreeCost γ A.raw`. -/
theorem exists_delEditSeq (γ : CostFunction Num) (A : RLT Num) :
    ∃ S : EditSeq (some A) none, S.cost γ = delTreeCost γ A.raw := by
  obtain ⟨S, hS⟩ := exists_treeSeq_to_rootLeaf γ A
  refine ⟨S.prependEditSeq (.cons (.delRoot A.rootLeaf (RLT.rootLeaf_isLeaf A)) (.nil trivial)), ?_⟩
  rw [TreeSeq.cost_prependEditSeq, hS, EditSeq.cost_cons, EditStep.cost_delRoot,
    RLT.rootLeaf_rootLabel]
  have hnil : EditSeq.cost γ (EditSeq.nil (T₁ := none) (T₂ := none) trivial) = 0 := rfl
  rw [hnil]
  linarith

/-- Insert an entire non-empty tree `B` from `none` (`Λ`) with exact cost `insTreeCost γ B.raw`. -/
theorem exists_insEditSeq (γ : CostFunction Num) (B : RLT Num) :
    ∃ S : EditSeq none (some B), S.cost γ = insTreeCost γ B.raw := by
  obtain ⟨S, hS⟩ := exists_treeSeq_from_rootLeaf γ B
  refine ⟨.cons (.insRoot B.rootLeaf (RLT.rootLeaf_isLeaf B))
    (S.prependEditSeq (.nil (optRLTEquiv_equivalence Num |>.refl (some B)))), ?_⟩
  rw [EditSeq.cost_cons, EditStep.cost_insRoot, TreeSeq.cost_prependEditSeq, hS,
    EditSeq.cost_nil, RLT.rootLeaf_rootLabel]
  linarith

/-- Concatenate an edit sequence `T₁ → none` with an edit sequence `none → T₂`. -/
private def EditSeq.appendViaNone {T₁ T₂ : Option (RLT Num)} :
    EditSeq T₁ none → EditSeq none T₂ → EditSeq T₁ T₂
  | .nil h, S₂ => by
    cases T₁ with
    | none => exact S₂
    | some _ => cases h
  | .cons s rest, S₂ => .cons s (rest.appendViaNone S₂)

private theorem EditSeq.cost_appendViaNone (γ : CostFunction Num) {T₁ T₂ : Option (RLT Num)} :
    ∀ (S₁ : EditSeq T₁ none) (S₂ : EditSeq none T₂),
      (S₁.appendViaNone S₂).cost γ = S₁.cost γ + S₂.cost γ
  | .nil h, S₂ => by
    cases T₁ with
    | none => simp [EditSeq.appendViaNone, EditSeq.cost]
    | some _ => cases h
  | .cons s rest, S₂ => by
    simp only [EditSeq.appendViaNone, EditSeq.cost, EditSeq.cost_appendViaNone γ rest S₂]
    linarith

end TreeSeqCombinators

section PruneAndAppend

variable {Num : Type u}

/-- Delete dropped Object children and transform kept Object children in a suffix `cs` after a
fixed prefix `pref`. -/
private theorem exists_pruneTransformObj (γ : CostFunction Num) :
    ∀ (cs pref : List (String × RawRLT Num))
      (h : (RawRLT.object (pref ++ cs)).IsValid)
      (target : Fin cs.length → Option (RLT Num))
      (w : Fin cs.length → ℝ),
      (∀ i : Fin cs.length, match target i with
        | some c' => ∃ S : TreeSeq ⟨(cs[i.val]).2,
            by cases h with | object _ _ hcs =>
              exact hcs _ (List.mem_append_right _ (List.getElem_mem i.isLt))⟩ c',
            S.cost γ = w i
        | none => w i = delTreeCost γ (cs[i.val]).2) →
      ∃ (hkept : (RawRLT.object (pref ++ (List.finRange cs.length).filterMap (fun i ↦
          (target i).map fun c' ↦ ((cs[i.val]).1, c'.raw)))).IsValid)
        (S : TreeSeq ⟨.object (pref ++ cs), h⟩
          ⟨.object (pref ++ (List.finRange cs.length).filterMap (fun i ↦
            (target i).map fun c' ↦ ((cs[i.val]).1, c'.raw))), hkept⟩),
        S.cost γ = ∑ i : Fin cs.length, w i := by
  intro cs
  induction cs with
  | nil =>
    intro pref h target w _
    have hkept : (RawRLT.object (pref ++ (List.finRange [].length).filterMap (fun i ↦
        (target i).map fun c' ↦ ((([] : List (String × RawRLT Num))[i.val]).1, c'.raw)))).IsValid :=
      by simpa using h
    refine ⟨hkept,
      (TreeSeq.nil ⟨.object (pref ++ []), h⟩).cast rfl (RLT.ext (by simp)),
      by simp [TreeSeq.cost_cast]⟩
  | cons hd tl ih =>
    intro pref h target w hstep
    have hhd_val : hd.2.IsValid := by
      cases h with | object _ _ hcs => exact hcs _ (by simp)
    have hfm : (List.finRange (hd :: tl).length).filterMap (fun i ↦
        (target i).map fun c' ↦ (((hd :: tl)[i.val]).1, c'.raw)) =
        match target ⟨0, Nat.zero_lt_succ _⟩ with
        | some c' => (hd.1, c'.raw) :: (List.finRange tl.length).filterMap (fun j ↦
            (target j.succ).map fun c'' ↦ ((tl[j.val]).1, c''.raw))
        | none => (List.finRange tl.length).filterMap (fun j ↦
            (target j.succ).map fun c'' ↦ ((tl[j.val]).1, c''.raw)) := by
      change (List.finRange (tl.length + 1)).filterMap (fun i : Fin (tl.length + 1) ↦
          (target i).map fun c' ↦ (((hd :: tl)[i.val]).1, c'.raw)) = _
      rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
      have hzero : (0 : Fin (tl.length + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := rfl
      rw [hzero]
      cases target ⟨0, Nat.zero_lt_succ _⟩ <;> rfl
    have hsum : ∑ i : Fin (hd :: tl).length, w i =
        w ⟨0, Nat.zero_lt_succ _⟩ + ∑ j : Fin tl.length, w j.succ :=
      Fin.sum_univ_succ (n := tl.length) (f := w)
    cases h0 : target ⟨0, Nat.zero_lt_succ _⟩ with
    | none =>
      have hw0 : w ⟨0, Nat.zero_lt_succ _⟩ = delTreeCost γ hd.2 := by
        have hs0 := hstep ⟨0, Nat.zero_lt_succ _⟩
        rw [h0] at hs0
        exact hs0
      obtain ⟨S_hd, hS_hd⟩ := exists_treeSeq_to_rootLeaf γ ⟨hd.2, hhd_val⟩
      let idx : Fin (pref ++ hd :: tl).length := ⟨pref.length, by simp⟩
      have hget : hd.2 = ((pref ++ hd :: tl)[idx.val]).2 := by simp [idx]
      let S1 := S_hd.mapObjChildAux (pref ++ hd :: tl) h idx hget
      let cs1 := (pref ++ hd :: tl).set pref.length (hd.1, (RLT.rootLeaf ⟨hd.2, hhd_val⟩).raw)
      have h1 : (RawRLT.object cs1).IsValid := by
        have hset_eq : (pref ++ hd :: tl).set idx.val (((pref ++ hd :: tl)[idx.val]).1,
            (RLT.rootLeaf ⟨hd.2, hhd_val⟩).raw) = cs1 := by simp [cs1, idx]
        rw [← hset_eq]
        exact isValid_object_set h idx (RLT.rootLeaf _).valid
      have herase : cs1.eraseIdx pref.length = pref ++ tl := by
        simp [cs1, List.set_append_right, List.eraseIdx_append_of_length_le]
      have htl_valid : (RawRLT.object (pref ++ tl)).IsValid := by
        rw [← herase]
        exact isValid_object_eraseIdx h1 ⟨pref.length, by simp [cs1]⟩
      let sdel : TreeStep ⟨.object cs1, h1⟩ ⟨.object (pref ++ tl), htl_valid⟩ :=
        (TreeStep.objDelLeaf cs1 h1 ⟨pref.length, by simp [cs1]⟩ (by
          simpa [cs1, List.getElem_set_self] using RLT.rootLeaf_raw_isLeaf ⟨hd.2, hhd_val⟩)).cast
          rfl (RLT.ext (congrArg RawRLT.object herase))
      obtain ⟨hkept_tl, S_tl, hS_tl⟩ := ih pref htl_valid (fun j ↦ target j.succ) (fun j ↦ w j.succ)
        (fun j ↦ by
          have hsj := hstep j.succ
          simpa using hsj)
      have hfm' : pref ++ (List.finRange (hd :: tl).length).filterMap (fun i ↦
          (target i).map fun c' ↦ (((hd :: tl)[i.val]).1, c'.raw)) =
          pref ++ (List.finRange tl.length).filterMap (fun j ↦
            (target j.succ).map fun c'' ↦ ((tl[j.val]).1, c''.raw)) := by
        rw [hfm, h0]
      have hS1_eq : (⟨.object ((pref ++ hd :: tl).set idx.val (((pref ++ hd :: tl)[idx.val]).1,
          (RLT.rootLeaf ⟨hd.2, hhd_val⟩).raw)), isValid_object_set h idx (RLT.rootLeaf _).valid⟩ :
          RLT Num) = ⟨.object cs1, h1⟩ := RLT.ext (by simp [cs1, idx])
      refine ⟨hfm' ▸ hkept_tl,
        ((S1.cast rfl hS1_eq).append (.cons sdel S_tl)).cast rfl
          (RLT.ext (congrArg RawRLT.object hfm'.symm)), ?_⟩
      rw [TreeSeq.cost_cast, TreeSeq.cost_append, TreeSeq.cost_cast,
        TreeSeq.cost_mapObjChildAux, hS_hd, TreeSeq.cost_cons, hS_tl]
      have hsdel_cost : sdel.cost γ = γ.delCost hd.2.rootLabel := by
        dsimp only [sdel]
        rw [TreeStep.cost_cast, TreeStep.cost_objDelLeaf]
        simpa [cs1, List.getElem_set_self] using
          congrArg γ.delCost (RLT.rootLeaf_raw_rootLabel ⟨hd.2, hhd_val⟩)
      rw [hsdel_cost, hsum, hw0, RLT.rootLabel_mk]
      linarith
    | some c' =>
      have hs0 := hstep ⟨0, Nat.zero_lt_succ _⟩
      rw [h0] at hs0
      obtain ⟨S_hd, hS_hd⟩ := hs0
      let idx : Fin (pref ++ hd :: tl).length := ⟨pref.length, by simp⟩
      have hget : hd.2 = ((pref ++ hd :: tl)[idx.val]).2 := by simp [idx]
      let S1 := S_hd.mapObjChildAux (pref ++ hd :: tl) h idx hget
      have hset_eq : (pref ++ hd :: tl).set idx.val (((pref ++ hd :: tl)[idx.val]).1, c'.raw) =
          (pref ++ [(hd.1, c'.raw)]) ++ tl := by
        simp [idx, List.set_append_right]
      have h1 : (RawRLT.object ((pref ++ [(hd.1, c'.raw)]) ++ tl)).IsValid := by
        rw [← hset_eq]
        exact isValid_object_set h idx c'.valid
      obtain ⟨hkept_tl, S_tl, hS_tl⟩ := ih (pref ++ [(hd.1, c'.raw)]) h1
        (fun j ↦ target j.succ) (fun j ↦ w j.succ)
        (fun j ↦ by
          have hsj := hstep j.succ
          simpa using hsj)
      have hfm' : (pref ++ [(hd.1, c'.raw)]) ++ (List.finRange tl.length).filterMap (fun j ↦
          (target j.succ).map fun c'' ↦ ((tl[j.val]).1, c''.raw)) =
          pref ++ (List.finRange (hd :: tl).length).filterMap (fun i ↦
            (target i).map fun c'' ↦ (((hd :: tl)[i.val]).1, c''.raw)) := by
        rw [hfm, h0, List.append_assoc, List.singleton_append]
      have hS1_eq : (⟨.object ((pref ++ hd :: tl).set idx.val (((pref ++ hd :: tl)[idx.val]).1,
          c'.raw)), isValid_object_set h idx c'.valid⟩ : RLT Num) =
          ⟨.object ((pref ++ [(hd.1, c'.raw)]) ++ tl), h1⟩ :=
        RLT.ext (congrArg RawRLT.object hset_eq)
      refine ⟨hfm' ▸ hkept_tl,
        ((S1.cast rfl hS1_eq).append S_tl).cast rfl (RLT.ext (congrArg RawRLT.object hfm')), ?_⟩
      rw [TreeSeq.cost_cast, TreeSeq.cost_append, TreeSeq.cost_cast,
        TreeSeq.cost_mapObjChildAux, hS_hd, hS_tl, hsum]

/-- Append a list of new Object children `extra` to `base` with exact insertion cost. -/
private theorem exists_appendInsObj (γ : CostFunction Num) :
    ∀ (extra base : List (String × RawRLT Num))
      (hbase : (RawRLT.object base).IsValid)
      (hfull : (RawRLT.object (base ++ extra)).IsValid),
      ∃ S : TreeSeq ⟨.object base, hbase⟩ ⟨.object (base ++ extra), hfull⟩,
        S.cost γ = ∑ i : Fin extra.length, insTreeCost γ (extra[i.val]).2 := by
  intro extra
  induction extra with
  | nil =>
    intro base hbase hfull
    exact ⟨(TreeSeq.nil ⟨.object base, hbase⟩).cast rfl (RLT.ext (by simp)),
      by simp [TreeSeq.cost_cast]⟩
  | cons hd tl ih =>
    intro base hbase hfull
    have hnd_full : ((base ++ hd :: tl).map Prod.fst).Nodup := by
      cases hfull with | object _ hnd _ => exact hnd
    have hfresh : hd.1 ∉ base.map Prod.fst := by
      rw [List.map_append, List.map_cons, List.nodup_append] at hnd_full
      intro hmem
      exact hnd_full.2.2 hd.1 hmem hd.1 (by simp) rfl
    have hhd_val : hd.2.IsValid := by
      cases hfull with | object _ _ hcs => exact hcs _ (by simp)
    let leaf := RLT.rootLeaf ⟨hd.2, hhd_val⟩
    let cs1 := base.insertIdx base.length (hd.1, leaf.raw)
    have h1 : (RawRLT.object cs1).IsValid :=
      isValid_object_insertIdx hbase (le_refl _) hfresh leaf.valid
    let sins : TreeStep ⟨.object base, hbase⟩ ⟨.object cs1, h1⟩ :=
      TreeStep.objInsLeaf base hbase base.length (le_refl _) hd.1 hfresh leaf
        (RLT.rootLeaf_isLeaf _)
    obtain ⟨S_hd, hS_hd⟩ := exists_treeSeq_from_rootLeaf γ ⟨hd.2, hhd_val⟩
    have hcs1_eq : cs1 = base ++ [(hd.1, leaf.raw)] := by
      simp [cs1, List.insertIdx_length_self]
    let idx : Fin cs1.length := ⟨base.length, by rw [hcs1_eq]; simp⟩
    have hget : leaf.raw = (cs1[idx.val]).2 := by simp [idx, cs1]
    let S_lift := S_hd.mapObjChildAux cs1 h1 idx hget
    have hset_eq : cs1.set idx.val ((cs1[idx.val]).1, hd.2) = base ++ [hd] := by
      simp [hcs1_eq, idx, List.set_append_right]
    have hbase2 : (RawRLT.object (base ++ [hd])).IsValid := by
      rw [← hset_eq]
      exact isValid_object_set h1 idx hhd_val
    have hfull2 : (RawRLT.object ((base ++ [hd]) ++ tl)).IsValid := by
      simpa [List.append_assoc] using hfull
    obtain ⟨S_tl, hS_tl⟩ := ih (base ++ [hd]) hbase2 hfull2
    have hlift_eq : (⟨.object (cs1.set idx.val ((cs1[idx.val]).1, hd.2)),
        isValid_object_set h1 idx hhd_val⟩ : RLT Num) = ⟨.object (base ++ [hd]), hbase2⟩ :=
      RLT.ext (congrArg RawRLT.object hset_eq)
    have hend_eq : (⟨.object ((base ++ [hd]) ++ tl), hfull2⟩ : RLT Num) =
        ⟨.object (base ++ hd :: tl), hfull⟩ := RLT.ext (by simp [List.append_assoc])
    refine ⟨.cons sins (((S_lift.cast rfl hlift_eq).append S_tl).cast rfl hend_eq), ?_⟩
    rw [TreeSeq.cost_cons, TreeSeq.cost_cast, TreeSeq.cost_append, TreeSeq.cost_cast,
      TreeSeq.cost_mapObjChildAux, hS_hd, hS_tl]
    have hsins : sins.cost γ = γ.insCost hd.2.rootLabel := by
      simpa [sins, leaf, RLT.rootLabel_eq_raw] using
        congrArg γ.insCost (RLT.rootLeaf_raw_rootLabel ⟨hd.2, hhd_val⟩)
    rw [hsins]
    have hsucc := Fin.sum_univ_succ (n := tl.length)
      (f := fun i : Fin (tl.length + 1) ↦ insTreeCost γ ((hd :: tl)[i.val]).2)
    have hsum_eq : ∑ i : Fin (hd :: tl).length, insTreeCost γ ((hd :: tl)[i.val]).2 =
        insTreeCost γ hd.2 + ∑ i : Fin tl.length, insTreeCost γ (tl[i.val]).2 := hsucc
    rw [hsum_eq, RLT.rootLabel_mk]
    linarith

/-- Delete dropped Bag children and transform kept Bag children in a suffix `cs` after a fixed
prefix `pref`. -/
private theorem exists_pruneTransformBag (γ : CostFunction Num) :
    ∀ (cs pref : List (RawRLT Num))
      (h : (RawRLT.bag (pref ++ cs)).IsValid)
      (target : Fin cs.length → Option (RLT Num))
      (w : Fin cs.length → ℝ),
      (∀ i : Fin cs.length, match target i with
        | some c' => ∃ S : TreeSeq ⟨cs[i.val],
            by cases h with | bag _ hcs =>
              exact hcs _ (List.mem_append_right _ (List.getElem_mem i.isLt))⟩ c',
            S.cost γ = w i
        | none => w i = delTreeCost γ cs[i.val]) →
      ∃ (hkept : (RawRLT.bag (pref ++ (List.finRange cs.length).filterMap (fun i ↦
          (target i).map RLT.raw))).IsValid)
        (S : TreeSeq ⟨.bag (pref ++ cs), h⟩
          ⟨.bag (pref ++ (List.finRange cs.length).filterMap (fun i ↦
            (target i).map RLT.raw)), hkept⟩),
        S.cost γ = ∑ i : Fin cs.length, w i := by
  intro cs
  induction cs with
  | nil =>
    intro pref h target w _
    have hkept : (RawRLT.bag (pref ++ (List.finRange [].length).filterMap (fun i ↦
        (target i).map RLT.raw))).IsValid := by simpa using h
    refine ⟨hkept,
      (TreeSeq.nil ⟨.bag (pref ++ []), h⟩).cast rfl (RLT.ext (by simp)),
      by simp [TreeSeq.cost_cast]⟩
  | cons hd tl ih =>
    intro pref h target w hstep
    have hhd_val : hd.IsValid := by
      cases h with | bag _ hcs => exact hcs _ (by simp)
    have hfm : (List.finRange (hd :: tl).length).filterMap (fun i ↦
        (target i).map RLT.raw) =
        match target ⟨0, Nat.zero_lt_succ _⟩ with
        | some c' => c'.raw :: (List.finRange tl.length).filterMap (fun j ↦
            (target j.succ).map RLT.raw)
        | none => (List.finRange tl.length).filterMap (fun j ↦
            (target j.succ).map RLT.raw) := by
      change (List.finRange (tl.length + 1)).filterMap (fun i : Fin (tl.length + 1) ↦
          (target i).map RLT.raw) = _
      rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
      have hzero : (0 : Fin (tl.length + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := rfl
      rw [hzero]
      cases target ⟨0, Nat.zero_lt_succ _⟩ <;> rfl
    have hsum : ∑ i : Fin (hd :: tl).length, w i =
        w ⟨0, Nat.zero_lt_succ _⟩ + ∑ j : Fin tl.length, w j.succ :=
      Fin.sum_univ_succ (n := tl.length) (f := w)
    cases h0 : target ⟨0, Nat.zero_lt_succ _⟩ with
    | none =>
      have hw0 : w ⟨0, Nat.zero_lt_succ _⟩ = delTreeCost γ hd := by
        have hs0 := hstep ⟨0, Nat.zero_lt_succ _⟩
        rw [h0] at hs0
        exact hs0
      obtain ⟨S_hd, hS_hd⟩ := exists_treeSeq_to_rootLeaf γ ⟨hd, hhd_val⟩
      let idx : Fin (pref ++ hd :: tl).length := ⟨pref.length, by simp⟩
      have hget : hd = (pref ++ hd :: tl)[idx.val] := by simp [idx]
      let S1 := S_hd.mapBagChildAux (pref ++ hd :: tl) h idx hget
      let cs1 := (pref ++ hd :: tl).set pref.length (RLT.rootLeaf ⟨hd, hhd_val⟩).raw
      have h1 : (RawRLT.bag cs1).IsValid := isValid_bag_set h idx (RLT.rootLeaf _).valid
      have herase : cs1.eraseIdx pref.length = pref ++ tl := by
        simp [cs1, List.set_append_right, List.eraseIdx_append_of_length_le]
      have htl_valid : (RawRLT.bag (pref ++ tl)).IsValid := by
        rw [← herase]
        exact isValid_bag_eraseIdx h1 ⟨pref.length, by simp [cs1]⟩
      let sdel : TreeStep ⟨.bag cs1, h1⟩ ⟨.bag (pref ++ tl), htl_valid⟩ :=
        (TreeStep.bagDelLeaf cs1 h1 ⟨pref.length, by simp [cs1]⟩ (by
          simpa [cs1, List.getElem_set_self] using RLT.rootLeaf_raw_isLeaf ⟨hd, hhd_val⟩)).cast
          rfl (RLT.ext (congrArg RawRLT.bag herase))
      obtain ⟨hkept_tl, S_tl, hS_tl⟩ := ih pref htl_valid (fun j ↦ target j.succ) (fun j ↦ w j.succ)
        (fun j ↦ by
          have hsj := hstep j.succ
          simpa using hsj)
      have hfm' : pref ++ (List.finRange (hd :: tl).length).filterMap (fun i ↦
          (target i).map RLT.raw) =
          pref ++ (List.finRange tl.length).filterMap (fun j ↦ (target j.succ).map RLT.raw) := by
        rw [hfm, h0]
      refine ⟨hfm' ▸ hkept_tl,
        (S1.append (.cons sdel S_tl)).cast rfl (RLT.ext (congrArg RawRLT.bag hfm'.symm)), ?_⟩
      rw [TreeSeq.cost_cast, TreeSeq.cost_append, TreeSeq.cost_mapBagChildAux,
        hS_hd, TreeSeq.cost_cons, hS_tl]
      have hsdel_cost : sdel.cost γ = γ.delCost hd.rootLabel := by
        dsimp only [sdel]
        rw [TreeStep.cost_cast, TreeStep.cost_bagDelLeaf]
        simpa [cs1, List.getElem_set_self] using
          congrArg γ.delCost (RLT.rootLeaf_raw_rootLabel ⟨hd, hhd_val⟩)
      rw [hsdel_cost, hsum, hw0, RLT.rootLabel_mk]
      linarith
    | some c' =>
      have hs0 := hstep ⟨0, Nat.zero_lt_succ _⟩
      rw [h0] at hs0
      obtain ⟨S_hd, hS_hd⟩ := hs0
      let idx : Fin (pref ++ hd :: tl).length := ⟨pref.length, by simp⟩
      have hget : hd = (pref ++ hd :: tl)[idx.val] := by simp [idx]
      let S1 := S_hd.mapBagChildAux (pref ++ hd :: tl) h idx hget
      have hset_eq : (pref ++ hd :: tl).set idx.val c'.raw = (pref ++ [c'.raw]) ++ tl := by
        simp [idx, List.set_append_right]
      have h1 : (RawRLT.bag ((pref ++ [c'.raw]) ++ tl)).IsValid := by
        rw [← hset_eq]
        exact isValid_bag_set h idx c'.valid
      obtain ⟨hkept_tl, S_tl, hS_tl⟩ := ih (pref ++ [c'.raw]) h1
        (fun j ↦ target j.succ) (fun j ↦ w j.succ)
        (fun j ↦ by
          have hsj := hstep j.succ
          simpa using hsj)
      have hfm' : (pref ++ [c'.raw]) ++ (List.finRange tl.length).filterMap (fun j ↦
          (target j.succ).map RLT.raw) =
          pref ++ (List.finRange (hd :: tl).length).filterMap (fun i ↦
            (target i).map RLT.raw) := by
        rw [hfm, h0, List.append_assoc, List.singleton_append]
      have hS1_eq : (⟨.bag ((pref ++ hd :: tl).set idx.val c'.raw),
          isValid_bag_set h idx c'.valid⟩ : RLT Num) = ⟨.bag ((pref ++ [c'.raw]) ++ tl), h1⟩ :=
        RLT.ext (congrArg RawRLT.bag hset_eq)
      refine ⟨hfm' ▸ hkept_tl,
        ((S1.cast rfl hS1_eq).append S_tl).cast rfl (RLT.ext (congrArg RawRLT.bag hfm')), ?_⟩
      rw [TreeSeq.cost_cast, TreeSeq.cost_append, TreeSeq.cost_cast,
        TreeSeq.cost_mapBagChildAux, hS_hd, hS_tl, hsum]

/-- Append a list of new Bag children `extra` to `base` with exact insertion cost. -/
private theorem exists_appendInsBag (γ : CostFunction Num) :
    ∀ (extra base : List (RawRLT Num))
      (hbase : (RawRLT.bag base).IsValid)
      (hfull : (RawRLT.bag (base ++ extra)).IsValid),
      ∃ S : TreeSeq ⟨.bag base, hbase⟩ ⟨.bag (base ++ extra), hfull⟩,
        S.cost γ = ∑ i : Fin extra.length, insTreeCost γ extra[i.val] := by
  intro extra
  induction extra with
  | nil =>
    intro base hbase hfull
    exact ⟨(TreeSeq.nil ⟨.bag base, hbase⟩).cast rfl (RLT.ext (by simp)),
      by simp [TreeSeq.cost_cast]⟩
  | cons hd tl ih =>
    intro base hbase hfull
    have hhd_val : hd.IsValid := by
      cases hfull with | bag _ hcs => exact hcs _ (by simp)
    let leaf := RLT.rootLeaf ⟨hd, hhd_val⟩
    let cs1 := base.insertIdx base.length leaf.raw
    have h1 : (RawRLT.bag cs1).IsValid :=
      isValid_bag_insertIdx hbase (le_refl _) leaf.valid
    let sins : TreeStep ⟨.bag base, hbase⟩ ⟨.bag cs1, h1⟩ :=
      TreeStep.bagInsLeaf base hbase base.length (le_refl _) leaf (RLT.rootLeaf_isLeaf _)
    obtain ⟨S_hd, hS_hd⟩ := exists_treeSeq_from_rootLeaf γ ⟨hd, hhd_val⟩
    have hcs1_eq : cs1 = base ++ [leaf.raw] := by simp [cs1, List.insertIdx_length_self]
    let idx : Fin cs1.length := ⟨base.length, by rw [hcs1_eq]; simp⟩
    have hget : leaf.raw = cs1[idx.val] := by simp [idx, cs1]
    let S_lift := S_hd.mapBagChildAux cs1 h1 idx hget
    have hset_eq : cs1.set idx.val hd = base ++ [hd] := by
      simp [hcs1_eq, idx, List.set_append_right]
    have hbase2 : (RawRLT.bag (base ++ [hd])).IsValid := by
      rw [← hset_eq]
      exact isValid_bag_set h1 idx hhd_val
    have hfull2 : (RawRLT.bag ((base ++ [hd]) ++ tl)).IsValid := by
      simpa [List.append_assoc] using hfull
    obtain ⟨S_tl, hS_tl⟩ := ih (base ++ [hd]) hbase2 hfull2
    have hlift_eq : (⟨.bag (cs1.set idx.val hd), isValid_bag_set h1 idx hhd_val⟩ : RLT Num) =
        ⟨.bag (base ++ [hd]), hbase2⟩ := RLT.ext (congrArg RawRLT.bag hset_eq)
    have hend_eq : (⟨.bag ((base ++ [hd]) ++ tl), hfull2⟩ : RLT Num) =
        ⟨.bag (base ++ hd :: tl), hfull⟩ := RLT.ext (by simp [List.append_assoc])
    refine ⟨.cons sins (((S_lift.cast rfl hlift_eq).append S_tl).cast rfl hend_eq), ?_⟩
    rw [TreeSeq.cost_cons, TreeSeq.cost_cast, TreeSeq.cost_append, TreeSeq.cost_cast,
      TreeSeq.cost_mapBagChildAux, hS_hd, hS_tl]
    have hsins : sins.cost γ = γ.insCost hd.rootLabel := by
      simpa [sins, leaf, RLT.rootLabel_eq_raw] using
        congrArg γ.insCost (RLT.rootLeaf_raw_rootLabel ⟨hd, hhd_val⟩)
    rw [hsins]
    have hsucc := Fin.sum_univ_succ (n := tl.length)
      (f := fun i : Fin (tl.length + 1) ↦ insTreeCost γ (hd :: tl)[i.val])
    have hsum_eq : ∑ i : Fin (hd :: tl).length, insTreeCost γ (hd :: tl)[i.val] =
        insTreeCost γ hd + ∑ i : Fin tl.length, insTreeCost γ tl[i.val] := hsucc
    rw [hsum_eq, RLT.rootLabel_mk]
    linarith

/-- Helper: bijection between `Fin (kept ++ extra).length` and `Fin n` when `kept` lists images
of matched indices of a partial bijection `P` and `extra` lists the unmatched right indices. -/
private theorem exists_equiv_of_filterMap_append {m n : ℕ}
    (P : Finset (Fin m × Fin n))
    (h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2) :
    let keptIdx : List (Fin n) := (List.finRange m).filterMap fun i ↦
      if h : ∃ j, (i, j) ∈ P then some (Classical.choose h) else none
    let extraIdx : List (Fin n) := (List.finRange n).filter fun j ↦ j ∉ P.image Prod.snd
    ∃ σ : Fin (keptIdx ++ extraIdx).length ≃ Fin n,
      ∀ k : Fin (keptIdx ++ extraIdx).length, (keptIdx ++ extraIdx)[k.val] = σ k := by
  intro keptIdx extraIdx
  have hkept_nodup : keptIdx.Nodup := by
    refine List.Nodup.filterMap ?_ (List.nodup_finRange m)
    intro i₁ i₂ j h1 h2
    simp only [Option.mem_def] at h1 h2
    split_ifs at h1 with hm1
    injection h1 with hj1
    split_ifs at h2 with hm2
    injection h2 with hj2
    have hp1 : (i₁, j) ∈ P := hj1 ▸ Classical.choose_spec hm1
    have hp2 : (i₂, j) ∈ P := hj2 ▸ Classical.choose_spec hm2
    exact (h11 _ hp1 _ hp2).mpr rfl
  have hextra_nodup : extraIdx.Nodup := (List.nodup_finRange n).filter _
  have hkept_mem : ∀ j : Fin n, j ∈ keptIdx ↔ j ∈ P.image Prod.snd := by
    intro j
    simp only [keptIdx, List.mem_filterMap, List.mem_finRange, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hm
      injection hi with hj
      exact ⟨(i, j), hj ▸ Classical.choose_spec hm, rfl⟩
    · rintro ⟨⟨i, j'⟩, hij, rfl⟩
      have hm : ∃ j, (i, j) ∈ P := ⟨j', hij⟩
      refine ⟨i, ?_⟩
      simp only [hm, dite_true, Option.some.injEq]
      exact (h11 _ (Classical.choose_spec hm) _ hij).mp rfl
  have hextra_mem : ∀ j : Fin n, j ∈ extraIdx ↔ j ∉ P.image Prod.snd := by
    intro j
    simp [extraIdx]
  have hdisj : ∀ a ∈ keptIdx, ∀ b ∈ extraIdx, a ≠ b := by
    intro a ha b hb hab
    exact (hextra_mem b).mp hb ((hkept_mem b).mp (hab ▸ ha))
  have hnd : (keptIdx ++ extraIdx).Nodup := List.nodup_append.mpr ⟨hkept_nodup, hextra_nodup, hdisj⟩
  have hmem_all : ∀ j : Fin n, j ∈ keptIdx ++ extraIdx := by
    intro j
    rw [List.mem_append, hkept_mem, hextra_mem]
    exact em _
  let f : Fin (keptIdx ++ extraIdx).length → Fin n := fun k ↦ (keptIdx ++ extraIdx)[k.val]
  have hinj : Function.Injective f := by
    intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨k, hk, hval⟩ := List.mem_iff_getElem.mp (hmem_all j)
    exact ⟨⟨k, hk⟩, hval⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun _ ↦ rfl⟩

end PruneAndAppend

section Lemma1Proof

variable {Num : Type u}

/-- Helper: a list whose first components match a nodup-keyed list via a bijection has nodup first
components. -/
private theorem nodup_map_fst_of_equiv {α β : Type*}
    {l₁ l₂ : List (α × β)} (hnd₂ : (l₂.map Prod.fst).Nodup)
    (σ : Fin l₁.length ≃ Fin l₂.length)
    (hkey : ∀ k : Fin l₁.length, (l₁[k.val]).1 = (l₂[(σ k).val]).1) :
    (l₁.map Prod.fst).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  simp only [List.getElem_map] at hab
  let a' : Fin l₁.length := ⟨a.val, by simpa using a.isLt⟩
  let b' : Fin l₁.length := ⟨b.val, by simpa using b.isLt⟩
  have hkey_eq : (l₂[(σ a').val]).1 = (l₂[(σ b').val]).1 := by
    rw [← hkey a', ← hkey b']
    exact hab
  have hinj := List.nodup_iff_injective_getElem.mp hnd₂
  have hfin_eq : (⟨(σ a').val, by simp⟩ : Fin (l₂.map Prod.fst).length) =
      ⟨(σ b').val, by simp⟩ := hinj (by simpa [List.getElem_map] using hkey_eq)
  have hσ_eq : σ a' = σ b' :=
    Fin.ext (congrArg (fun x : Fin (l₂.map Prod.fst).length ↦ x.val) hfin_eq)
  exact Fin.ext (congrArg (fun x : Fin l₁.length ↦ x.val) (σ.injective hσ_eq))

/-- Helper: reindex the sum over unmatched right children filtered from `List.finRange n`. -/
private theorem sum_extra_unmatched {α : Type*} {m n : ℕ} (P : Finset (Fin m × Fin n))
    (g : Fin n → α) (f : α → ℝ) :
    let extraIdx := (List.finRange n).filter fun j ↦ j ∉ P.image Prod.snd
    let extra := extraIdx.map g
    ∑ k : Fin extra.length, f extra[k.val] =
      ∑ j ∈ Finset.univ \ P.image Prod.snd, f (g j) := by
  classical
  intro extraIdx extra
  have hnd_ex : extraIdx.Nodup := (List.nodup_finRange n).filter _
  refine Finset.sum_bij (fun k _ ↦ extraIdx[k.val]'(by simpa [extra] using k.isLt))
    ?_ ?_ ?_ ?_
  · intro k _
    have hmem : extraIdx[k.val]'(by simpa [extra] using k.isLt) ∈ extraIdx := List.getElem_mem _
    rw [List.mem_filter] at hmem
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using hmem.2⟩
  · intro a _ b _ hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_ex).mp hab)
  · intro j hj
    rw [Finset.mem_sdiff] at hj
    have hmem : j ∈ extraIdx := List.mem_filter.mpr
      ⟨List.mem_finRange j, by simpa using hj.2⟩
    obtain ⟨k, hk, hval⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨k, by simpa [extra] using hk⟩, Finset.mem_univ _, hval⟩
  · intro k _
    simp [extra]

/-- Helper: split a sum over `Fin m` into matched pairs `P` and unmatched left indices. -/
private theorem sum_matched_unmatched {m n : ℕ} (P : Finset (Fin m × Fin n))
    (h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2)
    (w : Fin m → ℝ) (fM : Fin m → Fin n → ℝ) (fU : Fin m → ℝ)
    (hM : ∀ ij ∈ P, w ij.1 = fM ij.1 ij.2)
    (hU : ∀ i, i ∉ P.image Prod.fst → w i = fU i) :
    ∑ i : Fin m, w i =
      (∑ ij ∈ P, fM ij.1 ij.2) + (∑ i ∈ Finset.univ \ P.image Prod.fst, fU i) := by
  classical
  have hpart := (Finset.sum_sdiff (s₁ := P.image Prod.fst) (s₂ := Finset.univ)
    (Finset.subset_univ _) (f := w)).symm
  rw [hpart, add_comm]
  congr 1
  · rw [Finset.sum_image]
    · exact Finset.sum_congr rfl fun ij hij ↦ hM ij hij
    · intro a ha b hb hfst
      exact Prod.ext hfst ((h11 a ha b hb).mp hfst)
  · exact Finset.sum_congr rfl fun i hi ↦ hU i (Finset.mem_sdiff.mp hi).2

/-- Shared helper combining the `filterMap` of matched children and `filter` of unmatched right
indices into a bijection `σ : Fin (kept ++ extra).length ≃ Fin n` with elementwise relation `R`. -/
private theorem exists_equiv_filterMap_append_rel {α β : Type*} {m n : ℕ}
    (P : Finset (Fin m × Fin n))
    (h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2)
    (target : Fin m → Option α)
    (hdom : ∀ i : Fin m, (target i).isSome ↔ ∃ j, (i, j) ∈ P)
    (g : Fin n → β) (f : Fin m → α → β)
    (R : β → β → Prop)
    (hrefl : ∀ x, R x x)
    (hrel : ∀ i j, (i, j) ∈ P → ∀ a, target i = some a → R (f i a) (g j)) :
    let kept : List β := (List.finRange m).filterMap fun i ↦ (target i).map (f i)
    let extra : List β := ((List.finRange n).filter fun j ↦ j ∉ P.image Prod.snd).map g
    ∃ σ : Fin (kept ++ extra).length ≃ Fin n,
      ∀ k : Fin (kept ++ extra).length, R (kept ++ extra)[k.val] (g (σ k)) := by
  classical
  intro kept extra
  let extraIdx := (List.finRange n).filter fun j ↦ j ∉ P.image Prod.snd
  let keptIdx : List (Fin n) := (List.finRange m).filterMap fun i ↦
    if h : ∃ j, (i, j) ∈ P then some (Classical.choose h) else none
  have hkept_len : kept.length = keptIdx.length := by
    have hmap_len : ∀ l : List (Fin m),
        (l.filterMap fun i ↦ (target i).map (f i)).length =
        (l.filterMap fun i ↦ if h : ∃ j, (i, j) ∈ P then some (Classical.choose h)
          else none).length := by
      intro l
      induction l with
      | nil => rfl
      | cons a b ihb =>
        by_cases hm : ∃ j, (a, j) ∈ P
        · obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp ((hdom a).mpr hm)
          simp only [List.filterMap_cons, hval, Option.map_some, hm, dite_true, List.length_cons]
          exact congrArg Nat.succ ihb
        · have hnone : target a = none := by
            cases ht : target a with
            | none => rfl
            | some v => exact absurd ((hdom a).mp (by simp [ht])) hm
          simp only [List.filterMap_cons, hnone, Option.map_none, hm, dite_false]
          exact ihb
    exact hmap_len _
  have hkept_get : ∀ k : Fin kept.length,
      R kept[k.val] (g (keptIdx[k.val]'(hkept_len ▸ k.isLt))) := by
    have hgen : ∀ (l : List (Fin m)) (k : ℕ)
        (hk1 : k < (l.filterMap fun i ↦ (target i).map (f i)).length)
        (hk2 : k < (l.filterMap fun i ↦
          if h : ∃ j, (i, j) ∈ P then some (Classical.choose h) else none).length),
        R ((l.filterMap fun i ↦ (target i).map (f i))[k])
          (g ((l.filterMap fun i ↦
            if h : ∃ j, (i, j) ∈ P then some (Classical.choose h) else none)[k])) := by
      intro l
      induction l with
      | nil => intro k hk1; simp at hk1
      | cons a b ihb =>
        intro k hk1 hk2
        by_cases hm : ∃ j, (a, j) ∈ P
        · obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp ((hdom a).mpr hm)
          simp only [List.filterMap_cons, hval, Option.map_some, hm, dite_true] at hk1 hk2 ⊢
          cases k with
          | zero =>
            simp only [List.getElem_cons_zero]
            exact hrel a (Classical.choose hm) (Classical.choose_spec hm) val hval
          | succ k' =>
            simp only [List.getElem_cons_succ]
            exact ihb k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)
        · have hnone : target a = none := by
            cases ht : target a with
            | none => rfl
            | some v => exact absurd ((hdom a).mp (by simp [ht])) hm
          simp only [List.filterMap_cons, hnone, Option.map_none, hm, dite_false] at hk1 hk2 ⊢
          exact ihb k hk1 hk2
    intro k
    exact hgen (List.finRange m) k.val k.isLt (hkept_len ▸ k.isLt)
  obtain ⟨σ0, hσ0⟩ := exists_equiv_of_filterMap_append P h11
  have hlen_eq : (kept ++ extra).length = (keptIdx ++ extraIdx).length := by
    simp [hkept_len, extra, extraIdx]
  refine ⟨(finCongr hlen_eq).trans σ0, fun k ↦ ?_⟩
  let j : Fin n := (keptIdx ++ extraIdx)[k.val]'(hlen_eq ▸ k.isLt)
  have hσk : ((finCongr hlen_eq).trans σ0) k = j := (hσ0 (finCongr hlen_eq k)).symm
  rw [hσk]
  by_cases hlt : k.val < kept.length
  · have hlt' : k.val < keptIdx.length := hkept_len ▸ hlt
    have hj_eq : j = keptIdx[k.val]'hlt' := List.getElem_append_left hlt'
    simp only [List.getElem_append_left hlt, hj_eq]
    exact hkept_get ⟨k.val, hlt⟩
  · have hge : kept.length ≤ k.val := Nat.le_of_not_lt hlt
    have hge' : keptIdx.length ≤ k.val := hkept_len ▸ hge
    have hsub : k.val - keptIdx.length < extraIdx.length := by
      have hk : k.val < keptIdx.length + extraIdx.length := by
        rw [← List.length_append, ← hlen_eq]
        exact k.isLt
      omega
    have hj_eq : j = extraIdx[k.val - keptIdx.length]'hsub := List.getElem_append_right hge'
    simp only [List.getElem_append_right hge, hj_eq, extra, List.getElem_map, hkept_len]
    exact hrefl _

/-- Object-node inductive step for `exists_treeSeq_of_root_mem`. -/
private theorem exists_treeSeq_of_root_mem_object (γ : CostFunction Num)
    {cs₁ cs₂ : List (String × RawRLT Num)}
    (hr₁ : (RawRLT.object cs₁).IsValid) (hr₂ : (RawRLT.object cs₂).IsValid)
    (M : EditMapping (some ⟨.object cs₁, hr₁⟩) (some ⟨.object cs₂, hr₂⟩))
    (hroot : ([], []) ∈ M.pairs)
    (hchild_ih : ∀ (i : Fin cs₁.length) (j : Fin cs₂.length),
      (i, j) ∈ M.objChildPairs →
      ∃ (c' : RLT Num)
        (S : TreeSeq ⟨(cs₁[i.val]).2,
          by cases hr₁ with | object _ _ h => exact h _ (List.getElem_mem i.isLt)⟩ c'),
        RLTEquiv c' ⟨(cs₂[j.val]).2,
          by cases hr₂ with | object _ _ h => exact h _ (List.getElem_mem j.isLt)⟩ ∧
        S.cost γ = (M.restrictObjChild i j).cost γ) :
    ∃ (B' : RLT Num) (S : TreeSeq ⟨.object cs₁, hr₁⟩ B'),
      RLTEquiv B' ⟨.object cs₂, hr₂⟩ ∧ S.cost γ = M.cost γ := by
  classical
  have hcs₁ : ∀ p ∈ cs₁, p.2.IsValid := by cases hr₁ with | object _ _ h => exact h
  have hcs₂ : ∀ p ∈ cs₂, p.2.IsValid := by cases hr₂ with | object _ _ h => exact h
  have hnd₂ : (cs₂.map Prod.fst).Nodup := by cases hr₂ with | object _ h _ => exact h
  let P := M.objChildPairs
  have h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2 := by
    intro p₁ hp₁ p₂ hp₂
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    have h12 := M.one_to_one _ h1 _ h2
    exact ⟨fun hfst ↦ Fin.ext (List.cons.inj (h12.mp (by rw [hfst]))).1,
      fun hsnd ↦ Fin.ext (List.cons.inj (h12.mpr (by rw [hsnd]))).1⟩
  let target : Fin cs₁.length → Option (RLT Num) := fun i ↦
    if hm : ∃ j, (i, j) ∈ P then
      some (Classical.choose (hchild_ih i (Classical.choose hm) (Classical.choose_spec hm)))
    else none
  let w : Fin cs₁.length → ℝ := fun i ↦
    if hm : ∃ j, (i, j) ∈ P then
      (M.restrictObjChild i (Classical.choose hm)).cost γ
    else delTreeCost γ (cs₁[i.val]).2
  have hstep : ∀ i : Fin cs₁.length, match target i with
      | some c' => ∃ S : TreeSeq ⟨(cs₁[i.val]).2, hcs₁ _ (List.getElem_mem i.isLt)⟩ c',
          S.cost γ = w i
      | none => w i = delTreeCost γ (cs₁[i.val]).2 := by
    intro i
    by_cases hm : ∃ j, (i, j) ∈ P
    · simp only [target, w, hm, dite_true]
      obtain ⟨S, _, hScost⟩ :=
        Classical.choose_spec (hchild_ih i (Classical.choose hm) (Classical.choose_spec hm))
      exact ⟨S, hScost⟩
    · simp only [target, w, hm, dite_false]
  obtain ⟨hkept, S1, hS1⟩ := exists_pruneTransformObj γ cs₁ [] hr₁ target w hstep
  let kept := (List.finRange cs₁.length).filterMap (fun i ↦
    (target i).map fun c' ↦ ((cs₁[i.val]).1, c'.raw))
  let extra : List (String × RawRLT Num) :=
    ((List.finRange cs₂.length).filter fun j ↦ j ∉ P.image Prod.snd).map fun j ↦ cs₂[j.val]
  obtain ⟨σ, hfull_match⟩ := exists_equiv_filterMap_append_rel P h11 target
    (fun i ↦ by by_cases hm : ∃ j, (i, j) ∈ P <;> simp [target, hm])
    (fun j ↦ cs₂[j.val]) (fun i c' ↦ ((cs₁[i.val]).1, c'.raw))
    (fun p q ↦ p.1 = q.1 ∧ RawRLT.Equiv p.2 q.2)
    (fun _ ↦ ⟨rfl, RawRLT.Equiv.refl _⟩)
    (fun i j hij a ha ↦ by
      have hm : ∃ j', (i, j') ∈ P := ⟨j, hij⟩
      have hj : Classical.choose hm = j := (h11 _ (Classical.choose_spec hm) _ hij).mp rfl
      simp only [target, hm, dite_true, Option.some.injEq] at ha
      subst ha
      obtain ⟨_, heq_c, _⟩ :=
        Classical.choose_spec (hchild_ih i (Classical.choose hm) (Classical.choose_spec hm))
      exact ⟨M.objChildPairs_key_eq hij, hj ▸ heq_c⟩)
  have hfull_valid : (RawRLT.object (kept ++ extra)).IsValid := by
    refine .object _ (nodup_map_fst_of_equiv hnd₂ σ fun k ↦ (hfull_match k).1) ?_
    intro p hp
    rw [List.mem_append] at hp
    rcases hp with hk | he
    · cases hkept with | object _ _ hcs => exact hcs p (by simpa [kept] using hk)
    · rw [List.mem_map] at he
      obtain ⟨j, _, rfl⟩ := he
      exact hcs₂ _ (List.getElem_mem j.isLt)
  have hkept' : (RawRLT.object kept).IsValid := by simpa [kept] using hkept
  obtain ⟨S2, hS2⟩ := exists_appendInsObj γ extra kept hkept' hfull_valid
  have hS1_end : (⟨.object ([] ++ kept), hkept⟩ : RLT Num) = ⟨.object kept, hkept'⟩ :=
    RLT.ext (by simp)
  refine ⟨⟨.object (kept ++ extra), hfull_valid⟩,
    (S1.cast rfl hS1_end).append S2,
    RawRLT.Equiv.object σ (fun k ↦ (hfull_match k).1) (fun k ↦ (hfull_match k).2), ?_⟩
  rw [TreeSeq.cost_append, TreeSeq.cost_cast, hS1, hS2, M.cost_eq_sum_objChildren γ hroot]
  have hw_sum : ∑ i : Fin cs₁.length, w i =
      (∑ ij ∈ P, (M.restrictObjChild ij.1 ij.2).cost γ) +
      (∑ i ∈ Finset.univ \ P.image Prod.fst, delTreeCost γ (cs₁[i.val]).2) := by
    refine sum_matched_unmatched P h11 w
      (fun i j ↦ (M.restrictObjChild i j).cost γ) (fun i ↦ delTreeCost γ (cs₁[i.val]).2) ?_ ?_
    · intro ij hij
      have hm : ∃ j, (ij.1, j) ∈ P := ⟨ij.2, hij⟩
      have hj : Classical.choose hm = ij.2 := (h11 _ (Classical.choose_spec hm) _ hij).mp rfl
      have hcongr : ∀ {j₁ j₂ : Fin cs₂.length}, j₁ = j₂ →
          (M.restrictObjChild ij.1 j₁).cost γ = (M.restrictObjChild ij.1 j₂).cost γ := by
        rintro j₁ _ rfl; rfl
      simp only [w, hm, dite_true]
      exact hcongr hj
    · intro i hi
      have hnot : ¬∃ j, (i, j) ∈ P := fun ⟨j, hj⟩ ↦ hi (Finset.mem_image.mpr ⟨(i, j), hj, rfl⟩)
      simp only [w, hnot, dite_false]
  have hextra_sum : ∑ k : Fin extra.length, insTreeCost γ (extra[k.val]).2 =
      ∑ j ∈ Finset.univ \ P.image Prod.snd, insTreeCost γ (cs₂[j.val]).2 :=
    sum_extra_unmatched P (fun j ↦ cs₂[j.val]) (fun p ↦ insTreeCost γ p.2)
  rw [hw_sum, hextra_sum]

/-- Bag-node inductive step for `exists_treeSeq_of_root_mem`. -/
private theorem exists_treeSeq_of_root_mem_bag (γ : CostFunction Num)
    {cs₁ cs₂ : List (RawRLT Num)}
    (hr₁ : (RawRLT.bag cs₁).IsValid) (hr₂ : (RawRLT.bag cs₂).IsValid)
    (M : EditMapping (some ⟨.bag cs₁, hr₁⟩) (some ⟨.bag cs₂, hr₂⟩))
    (hroot : ([], []) ∈ M.pairs)
    (hchild_ih : ∀ (i : Fin cs₁.length) (j : Fin cs₂.length),
      (i, j) ∈ M.bagChildPairs →
      ∃ (c' : RLT Num)
        (S : TreeSeq ⟨cs₁[i.val],
          by cases hr₁ with | bag _ h => exact h _ (List.getElem_mem i.isLt)⟩ c'),
        RLTEquiv c' ⟨cs₂[j.val],
          by cases hr₂ with | bag _ h => exact h _ (List.getElem_mem j.isLt)⟩ ∧
        S.cost γ = (M.restrictBagChild i j).cost γ) :
    ∃ (B' : RLT Num) (S : TreeSeq ⟨.bag cs₁, hr₁⟩ B'),
      RLTEquiv B' ⟨.bag cs₂, hr₂⟩ ∧ S.cost γ = M.cost γ := by
  classical
  have hcs₁ : ∀ c ∈ cs₁, c.IsValid := by cases hr₁ with | bag _ h => exact h
  have hcs₂ : ∀ c ∈ cs₂, c.IsValid := by cases hr₂ with | bag _ h => exact h
  let P := M.bagChildPairs
  have h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2 := by
    intro p₁ hp₁ p₂ hp₂
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    have h12 := M.one_to_one _ h1 _ h2
    exact ⟨fun hfst ↦ Fin.ext (List.cons.inj (h12.mp (by rw [hfst]))).1,
      fun hsnd ↦ Fin.ext (List.cons.inj (h12.mpr (by rw [hsnd]))).1⟩
  let target : Fin cs₁.length → Option (RLT Num) := fun i ↦
    if hm : ∃ j, (i, j) ∈ P then
      some (Classical.choose (hchild_ih i (Classical.choose hm) (Classical.choose_spec hm)))
    else none
  let w : Fin cs₁.length → ℝ := fun i ↦
    if hm : ∃ j, (i, j) ∈ P then
      (M.restrictBagChild i (Classical.choose hm)).cost γ
    else delTreeCost γ cs₁[i.val]
  have hstep : ∀ i : Fin cs₁.length, match target i with
      | some c' => ∃ S : TreeSeq ⟨cs₁[i.val], hcs₁ _ (List.getElem_mem i.isLt)⟩ c',
          S.cost γ = w i
      | none => w i = delTreeCost γ cs₁[i.val] := by
    intro i
    by_cases hm : ∃ j, (i, j) ∈ P
    · simp only [target, w, hm, dite_true]
      obtain ⟨S, _, hScost⟩ :=
        Classical.choose_spec (hchild_ih i (Classical.choose hm) (Classical.choose_spec hm))
      exact ⟨S, hScost⟩
    · simp only [target, w, hm, dite_false]
  obtain ⟨hkept, S1, hS1⟩ := exists_pruneTransformBag γ cs₁ [] hr₁ target w hstep
  let kept := (List.finRange cs₁.length).filterMap (fun i ↦ (target i).map RLT.raw)
  let extra : List (RawRLT Num) :=
    ((List.finRange cs₂.length).filter fun j ↦ j ∉ P.image Prod.snd).map fun j ↦ cs₂[j.val]
  obtain ⟨σ, hfull_match⟩ := exists_equiv_filterMap_append_rel P h11 target
    (fun i ↦ by by_cases hm : ∃ j, (i, j) ∈ P <;> simp [target, hm])
    (fun j ↦ cs₂[j.val]) (fun _ c' ↦ c'.raw)
    RawRLT.Equiv RawRLT.Equiv.refl
    (fun i j hij a ha ↦ by
      have hm : ∃ j', (i, j') ∈ P := ⟨j, hij⟩
      have hj : Classical.choose hm = j := (h11 _ (Classical.choose_spec hm) _ hij).mp rfl
      simp only [target, hm, dite_true, Option.some.injEq] at ha
      subst ha
      obtain ⟨_, heq_c, _⟩ :=
        Classical.choose_spec (hchild_ih i (Classical.choose hm) (Classical.choose_spec hm))
      exact hj ▸ heq_c)
  have hfull_valid : (RawRLT.bag (kept ++ extra)).IsValid := by
    refine .bag _ fun c hc ↦ ?_
    rw [List.mem_append] at hc
    rcases hc with hk | he
    · cases hkept with | bag _ hcs => exact hcs c (by simpa [kept] using hk)
    · rw [List.mem_map] at he
      obtain ⟨j, _, rfl⟩ := he
      exact hcs₂ _ (List.getElem_mem j.isLt)
  have hkept' : (RawRLT.bag kept).IsValid := by simpa [kept] using hkept
  obtain ⟨S2, hS2⟩ := exists_appendInsBag γ extra kept hkept' hfull_valid
  have hS1_end : (⟨.bag ([] ++ kept), hkept⟩ : RLT Num) = ⟨.bag kept, hkept'⟩ :=
    RLT.ext (by simp)
  refine ⟨⟨.bag (kept ++ extra), hfull_valid⟩,
    (S1.cast rfl hS1_end).append S2,
    RawRLT.Equiv.bag σ hfull_match, ?_⟩
  rw [TreeSeq.cost_append, TreeSeq.cost_cast, hS1, hS2, M.cost_eq_sum_bagChildren γ hroot]
  have hw_sum : ∑ i : Fin cs₁.length, w i =
      (∑ ij ∈ P, (M.restrictBagChild ij.1 ij.2).cost γ) +
      (∑ i ∈ Finset.univ \ P.image Prod.fst, delTreeCost γ cs₁[i.val]) := by
    refine sum_matched_unmatched P h11 w
      (fun i j ↦ (M.restrictBagChild i j).cost γ) (fun i ↦ delTreeCost γ cs₁[i.val]) ?_ ?_
    · intro ij hij
      have hm : ∃ j, (ij.1, j) ∈ P := ⟨ij.2, hij⟩
      have hj : Classical.choose hm = ij.2 := (h11 _ (Classical.choose_spec hm) _ hij).mp rfl
      have hcongr : ∀ {j₁ j₂ : Fin cs₂.length}, j₁ = j₂ →
          (M.restrictBagChild ij.1 j₁).cost γ = (M.restrictBagChild ij.1 j₂).cost γ := by
        rintro j₁ _ rfl; rfl
      simp only [w, hm, dite_true]
      exact hcongr hj
    · intro i hi
      have hnot : ¬∃ j, (i, j) ∈ P := fun ⟨j, hj⟩ ↦ hi (Finset.mem_image.mpr ⟨(i, j), hj, rfl⟩)
      simp only [w, hnot, dite_false]
  have hextra_sum : ∑ k : Fin extra.length, insTreeCost γ extra[k.val] =
      ∑ j ∈ Finset.univ \ P.image Prod.snd, insTreeCost γ cs₂[j.val] :=
    sum_extra_unmatched P (fun j ↦ cs₂[j.val]) (fun c ↦ insTreeCost γ c)
  rw [hw_sum, hextra_sum]

/-- Core inductive construction for Lemma 1 (Part 2): any root-preserving mapping `M` between
non-empty valid RLTs `A` and `B` is realized by a `TreeSeq A B'` with `RLTEquiv B' B` and exact
cost `M.cost γ`. -/
private theorem exists_treeSeq_of_root_mem (γ : CostFunction Num) :
    ∀ (A B : RLT Num) (M : EditMapping (some A) (some B)),
      ([], []) ∈ M.pairs →
      ∃ (B' : RLT Num) (S : TreeSeq A B'), RLTEquiv B' B ∧ S.cost γ = M.cost γ := by
  intro ⟨r₁, hr₁⟩
  induction hsz : r₁.size using Nat.strong_induction_on generalizing r₁ with
  | _ n ih =>
    intro ⟨r₂, hr₂⟩ M hroot
    have hrt := M.same_type ([], []) hroot
    cases r₁ with
    | value v₁ =>
      cases r₂ with
      | value v₂ =>
        cases hr₁; cases hr₂
        have hτ : v₁.dataType = v₂.dataType := by
          simpa using hrt.2
        refine ⟨RLT.value v₂, TreeSeq.cons (.relabel v₁ v₂ hτ) (.nil _),
          RawRLT.Equiv.refl _, ?_⟩
        rw [M.cost_eq_value_of_root_mem γ hroot]
        change γ.cost (some (.value v₁)) (some (.value v₂)) + 0 = _
        rw [add_zero]
      | object _ => simp at hrt
      | bag _ => simp at hrt
    | object cs₁ =>
      cases r₂ with
      | value _ => simp at hrt
      | bag _ => simp at hrt
      | object cs₂ =>
        refine exists_treeSeq_of_root_mem_object γ hr₁ hr₂ M hroot fun i j hij ↦ ?_
        have hcs₁ : ∀ p ∈ cs₁, p.2.IsValid := by cases hr₁ with | object _ _ h => exact h
        have hcs₂ : ∀ p ∈ cs₂, p.2.IsValid := by cases hr₂ with | object _ _ h => exact h
        exact ih (cs₁[i.val]).2.size (hsz ▸ RawRLT.size_lt_object (List.getElem_mem i.isLt))
          (cs₁[i.val]).2 (hcs₁ _ (List.getElem_mem i.isLt)) rfl
          ⟨(cs₂[j.val]).2, hcs₂ _ (List.getElem_mem j.isLt)⟩
          (M.restrictObjChild i j) (M.nil_mem_pairs_restrictObjChild hij)
    | bag cs₁ =>
      cases r₂ with
      | value _ => simp at hrt
      | object _ => simp at hrt
      | bag cs₂ =>
        refine exists_treeSeq_of_root_mem_bag γ hr₁ hr₂ M hroot fun i j hij ↦ ?_
        have hcs₁ : ∀ c ∈ cs₁, c.IsValid := by cases hr₁ with | bag _ h => exact h
        have hcs₂ : ∀ c ∈ cs₂, c.IsValid := by cases hr₂ with | bag _ h => exact h
        exact ih cs₁[i.val].size (hsz ▸ RawRLT.size_lt_bag (List.getElem_mem i.isLt))
          cs₁[i.val] (hcs₁ _ (List.getElem_mem i.isLt)) rfl
          ⟨cs₂[j.val], hcs₂ _ (List.getElem_mem j.isLt)⟩
          (M.restrictBagChild i j) (M.nil_mem_pairs_restrictBagChild hij)

/-- **Lemma 1 (Part 2)** of Šopík–Strenáčik (`main.tex:414–416`): for any edit distance mapping
`(M, T₁, T₂)`, there exists a schema-preserving edit sequence `S` transforming `T₁` to `T₂` such
that `γ(S) = γ(M)`. -/
theorem lemma_1_exists_editSeq (γ : CostFunction Num) {T₁ T₂ : Option (RLT Num)}
    (M : EditMapping T₁ T₂) : ∃ S : EditSeq T₁ T₂, S.cost γ = M.cost γ := by
  cases T₁ with
  | none =>
    cases T₂ with
    | none =>
      rw [M.eq_empty_none_none, EditMapping.cost_empty_none_none]
      exact ⟨.nil trivial, rfl⟩
    | some B =>
      rw [M.eq_empty_of_left_none, EditMapping.cost_empty_none_some]
      exact exists_insEditSeq γ B
  | some A =>
    cases T₂ with
    | none =>
      rw [M.eq_empty_of_right_none, EditMapping.cost_empty_some_none]
      exact exists_delEditSeq γ A
    | some B =>
      by_cases hroot : ([], []) ∈ M.pairs
      · obtain ⟨B', S, heq, hcost⟩ := exists_treeSeq_of_root_mem γ A B M hroot
        refine ⟨S.prependEditSeq (.nil heq), ?_⟩
        rw [TreeSeq.cost_prependEditSeq, hcost]
        have hnil : EditSeq.cost γ (EditSeq.nil (T₁ := some B') (T₂ := some B) heq) = 0 := rfl
        rw [hnil, add_zero]
      · have hempty : M.pairs = ∅ := M.eq_empty_of_root_not_mem hroot
        rw [M.cost_eq_cost_empty_of_pairs_eq_empty γ hempty, EditMapping.cost_empty_some_some]
        obtain ⟨S1, hS1⟩ := exists_delEditSeq γ A
        obtain ⟨S2, hS2⟩ := exists_insEditSeq γ B
        refine ⟨S1.appendViaNone S2, ?_⟩
        rw [EditSeq.cost_appendViaNone, hS1, hS2]

/-- **Lemma 1** of Šopík–Strenáčik (`main.tex:414–416`): every edit sequence
`S` transforming `T₁` to `T₂` satisfies `γ(M_S) ≤ γ(S)` for its induced mapping `M_S`, and every
edit distance mapping `(M, T₁, T₂)` is achieved by an edit sequence `S` with `γ(S) = γ(M)`. -/
theorem lemma_1 (γ : CostFunction Num) (T₁ T₂ : Option (RLT Num)) :
    (∀ S : EditSeq T₁ T₂, S.toMapping.cost γ ≤ S.cost γ) ∧
    (∀ M : EditMapping T₁ T₂, ∃ S : EditSeq T₁ T₂, S.cost γ = M.cost γ) :=
  ⟨fun S ↦ lemma_1_mapping_le_seq γ S, fun M ↦ lemma_1_exists_editSeq γ M⟩

/-- The finite set of all mapping costs `{ γ(M) | M : EditMapping T₁ T₂ }` has a minimum
element. -/
private theorem exists_min_mappingCost (γ : CostFunction Num) (T₁ T₂ : Option (RLT Num)) :
    ∃ M₀ : EditMapping T₁ T₂, ∀ M : EditMapping T₁ T₂, M₀.cost γ ≤ M.cost γ := by
  classical
  let universePairs := (optPositions T₁ ×ˢ optPositions T₂).powerset
  let validPairs := universePairs.filter fun s ↦ ∃ M : EditMapping T₁ T₂, M.pairs = s
  have hne : validPairs.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      EditMapping.empty T₁ T₂, rfl⟩⟩
  let toMap : ∀ s ∈ validPairs, EditMapping T₁ T₂ := fun s hs ↦
    Classical.choose (Finset.mem_filter.mp hs).2
  have htoMap_pairs : ∀ s (hs : s ∈ validPairs), (toMap s hs).pairs = s := fun s hs ↦
    Classical.choose_spec (Finset.mem_filter.mp hs).2
  let costs : Finset ℝ := validPairs.attach.image fun s ↦ (toMap s.1 s.2).cost γ
  have hcosts_ne : costs.Nonempty := hne.attach.image _
  have hmin_mem : costs.min' hcosts_ne ∈ costs := Finset.min'_mem costs hcosts_ne
  rw [Finset.mem_image] at hmin_mem
  obtain ⟨⟨s₀, hs₀⟩, _, hs₀_eq⟩ := hmin_mem
  refine ⟨toMap s₀ hs₀, fun M ↦ ?_⟩
  have hM_mem : M.pairs ∈ validPairs := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun p hp ↦
      Finset.mem_product.mpr (M.mem_positions p hp), M, rfl⟩
  have hM_eq : toMap M.pairs hM_mem = M := EditMapping.ext (htoMap_pairs M.pairs hM_mem)
  rw [hs₀_eq]
  refine Finset.min'_le costs (M.cost γ) ?_
  exact Finset.mem_image.mpr ⟨⟨M.pairs, hM_mem⟩, Finset.mem_attach _ _, by rw [hM_eq]⟩

/-- The minimum edit distance `editDist γ T₁ T₂` is attained as the least element of the set of
edit distance mapping costs (Section 3.4, equation (8)). -/
theorem isLeast_editDist_mapping (γ : CostFunction Num) (T₁ T₂ : Option (RLT Num)) :
    IsLeast { c : ℝ | ∃ M : EditMapping T₁ T₂, M.cost γ = c } (editDist γ T₁ T₂) := by
  obtain ⟨M₀, hM₀⟩ := exists_min_mappingCost γ T₁ T₂
  have hleast_seq : IsLeast { c : ℝ | ∃ S : EditSeq T₁ T₂, S.cost γ = c } (M₀.cost γ) := by
    refine ⟨?_, ?_⟩
    · exact lemma_1_exists_editSeq γ M₀
    · rintro c ⟨S, rfl⟩
      exact le_trans (hM₀ S.toMapping) (lemma_1_mapping_le_seq γ S)
  have heq : editDist γ T₁ T₂ = M₀.cost γ := by
    rw [editDist_eq_sInf_seqCost]
    exact hleast_seq.csInf_eq
  rw [heq]
  exact ⟨⟨M₀, rfl⟩, fun _ ⟨M, hM⟩ ↦ hM ▸ hM₀ M⟩

/-- The minimum edit distance `editDist γ T₁ T₂` is attained as the least element of the set of
schema-preserving edit sequence costs (Section 3.3, equation (5)). -/
theorem isLeast_editDist_seq (γ : CostFunction Num) (T₁ T₂ : Option (RLT Num)) :
    IsLeast { c : ℝ | ∃ S : EditSeq T₁ T₂, S.cost γ = c } (editDist γ T₁ T₂) := by
  have hmap := isLeast_editDist_mapping γ T₁ T₂
  obtain ⟨M₀, hM₀⟩ := hmap.1
  refine ⟨?_, ?_⟩
  · obtain ⟨S₀, hS₀⟩ := lemma_1_exists_editSeq γ M₀
    exact ⟨S₀, hS₀.trans hM₀⟩
  · rintro c ⟨S, rfl⟩
    exact le_trans (hmap.2 ⟨S.toMapping, rfl⟩) (lemma_1_mapping_le_seq γ S)

/-- **Equation (8)** (`distance_def_mapping`, `main.tex:419`): the sequence-based edit distance
equals the minimum cost over all edit distance mappings `(M, T₁, T₂)`. -/
theorem editDist_eq_sInf_mappingCost (γ : CostFunction Num) (T₁ T₂ : Option (RLT Num)) :
    editDist γ T₁ T₂ = sInf { c : ℝ | ∃ M : EditMapping T₁ T₂, M.cost γ = c } :=
  (isLeast_editDist_mapping γ T₁ T₂).csInf_eq.symm

end Lemma1Proof

end Papers.arxiv_2208_00782
