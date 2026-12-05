module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01301.ET0L

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Full Trio Closure of Finite-Index ET0L Systems

This module completes the proof that `et0lFinIdxFamily` is a full trio (Rozenberg–Vermeir 1978,
cited in Section 3, `main.tex:460, 465`), proving closure under inverse weak codings via an
explicit single-emit unpacking ET0L construction with index bound `2 * k + 1` and combining it
with `et0lFinIdx_hom` and `et0lFinIdx_interReg` from `ET0L.lean`.

## Main results

- `Papers.arxiv_2212_01301.et0lFinIdx_invWeakCoding`: closure of `et0lFinIdxFamily` under
  inverse weak codings.
- `Papers.arxiv_2212_01301.isFullTrio_et0lFinIdxFamily`: `et0lFinIdxFamily` is a full trio.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

section InvWeakCoding

private lemma weakCoding_split {α β : Type} {h : Language.Hom β α} (hh : IsWeakCoding h)
    {w : List β} {v₁ v₂ : List α} (heq : h w = v₁ ++ v₂) :
    ∃ w₁ w₂ : List β, w = w₁ ++ w₂ ∧ h w₁ = v₁ ∧ h w₂ = v₂ := by
  induction w generalizing v₁ with
  | nil =>
    simp only [Language.Hom.map_nil] at heq
    have ⟨hv1, hv2⟩ := List.append_eq_nil_iff.mp heq.symm
    exact ⟨[], [], rfl, by simp [hv1], by simp [hv2]⟩
  | cons b w ih =>
    cases v₁ with
    | nil => exact ⟨[], b :: w, rfl, by simp, by simpa using heq⟩
    | cons a v₁' =>
      rw [Language.Hom.map_cons] at heq
      have hlen := isWeakCoding_iff.mp hh b
      cases hb : h [b] with
      | nil =>
        rw [hb, List.nil_append] at heq
        obtain ⟨w₁, w₂, rfl, hw1, hw2⟩ := ih heq
        exact ⟨b :: w₁, w₂, rfl, by rw [Language.Hom.map_cons, hb, List.nil_append, hw1], hw2⟩
      | cons c rest =>
        rw [hb] at hlen
        have hrest : rest = [] := by cases rest <;> simp_all
        subst hrest
        rw [hb, List.singleton_append, List.cons_append] at heq
        injection heq with hca htail
        subst hca
        obtain ⟨w₁, w₂, rfl, hw1, hw2⟩ := ih htail
        exact ⟨b :: w₁, w₂, rfl, by rw [Language.Hom.map_cons, hb, hw1]; rfl, hw2⟩

private lemma weakCoding_split_singleton {α β : Type} {h : Language.Hom β α} (hh : IsWeakCoding h)
    {w : List β} {a : α} (heq : h w = [a]) :
    ∃ (e₁ : List β) (b : β) (e₂ : List β),
      w = e₁ ++ b :: e₂ ∧ (∀ x ∈ e₁, h [x] = []) ∧ h [b] = [a] ∧ (∀ x ∈ e₂, h [x] = []) := by
  induction w with
  | nil => simp at heq
  | cons x w ih =>
    rw [Language.Hom.map_cons] at heq
    have hlen := isWeakCoding_iff.mp hh x
    cases hx : h [x] with
    | nil =>
      rw [hx, List.nil_append] at heq
      obtain ⟨e₁, b, e₂, rfl, he1, hb, he2⟩ := ih heq
      refine ⟨x :: e₁, b, e₂, rfl, ?_, hb, he2⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact he1 y hy'
    | cons c rest =>
      rw [hx] at hlen
      have hrest : rest = [] := by cases rest <;> simp_all
      subst hrest
      rw [hx, List.singleton_append] at heq
      injection heq with hca hw_nil
      subst hca
      have hw_er : ∀ y ∈ w, h [y] = [] := by
        clear ih hx hlen
        induction w with
        | nil => intro _ hm; cases hm
        | cons y ys ihy =>
          rw [Language.Hom.map_cons] at hw_nil
          have ⟨hy0, hys0⟩ := List.append_eq_nil_iff.mp hw_nil
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hy0
          · exact ihy hys0 z hz'
      exact ⟨[], x, w, rfl, (fun _ hm => by cases hm), hx, hw_er⟩

private lemma weakCoding_all_erased {α β : Type} {h : Language.Hom β α}
    {w : List β} (hw : h w = []) : ∀ x ∈ w, h [x] = [] := by
  induction w with
  | nil => intro _ hm; cases hm
  | cons x w ih =>
    rw [Language.Hom.map_cons] at hw
    have ⟨hx, hw'⟩ := List.append_eq_nil_iff.mp hw
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx
    · exact ih hw' y hy'

private lemma weakCoding_eq_nil_of_all_erased {α β : Type} {h : Language.Hom β α}
    {w : List β} (he : ∀ x ∈ w, h [x] = []) : h w = [] := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [Language.Hom.map_cons, he x List.mem_cons_self, List.nil_append]
    exact ih fun y hy => he y (List.mem_cons_of_mem _ hy)

private abbrev InvRhsIdx {N T α : Type} (G : ET0LSystem N T α) :=
  Unit ⊕ Σ (t : T) (A : N), { u // u ∈ G.rules t A }

private def invRhsOf {N T α : Type} {G : ET0LSystem N T α} : InvRhsIdx G → List (N ⊕ α)
  | Sum.inl () => G.start
  | Sum.inr ⟨_, _, u⟩ => u.1

private abbrev InvNT {N T α : Type} (G : ET0LSystem N T α) :=
  N ⊕ Σ (idx : InvRhsIdx G), Fin ((invRhsOf idx).length + 1)

private noncomputable def invWeakCodingET0L {N T α β : Type} [Fintype β] [DecidableEq α]
    [DecidableEq β] (G : ET0LSystem N T α)
    [DecidableEq (InvNT G)] (h : Language.Hom β α) : ET0LSystem (InvNT G) (Option T) β where
  rules tOpt nt :=
    match tOpt, nt with
    | none, Sum.inl A => {[Sum.inl (Sum.inl A)]}
    | none, Sum.inr ⟨idx, pos⟩ =>
      let stay : Finset (List (InvNT G ⊕ β)) := {[Sum.inl (Sum.inr ⟨idx, pos⟩)]}
      let ins : Finset (List (InvNT G ⊕ β)) :=
        (Finset.univ.filter (fun b : β => h [b] = [])).image fun b =>
          [Sum.inr b, Sum.inl (Sum.inr ⟨idx, pos⟩)]
      let adv : Finset (List (InvNT G ⊕ β)) :=
        if hp : pos.1 < (invRhsOf idx).length then
          let nextPos : Fin ((invRhsOf idx).length + 1) := ⟨pos.1 + 1, by omega⟩
          match (invRhsOf idx)[pos.1]'hp with
          | Sum.inl B => {[Sum.inl (Sum.inl B), Sum.inl (Sum.inr ⟨idx, nextPos⟩)]}
          | Sum.inr a =>
            (Finset.univ.filter (fun b : β => h [b] = [a])).image fun b =>
              [Sum.inr b, Sum.inl (Sum.inr ⟨idx, nextPos⟩)]
        else {[]}
      stay ∪ ins ∪ adv
    | some t, Sum.inl A =>
      (G.rules t A).attach.image fun u =>
        [Sum.inl (Sum.inr ⟨Sum.inr ⟨t, A, u⟩, ⟨0, Nat.zero_lt_succ _⟩⟩)]
    | some _, Sum.inr _ => ∅
  start := [Sum.inl (Sum.inr ⟨Sum.inl (), ⟨0, Nat.zero_lt_succ _⟩⟩)]

private def invProjSym {N T α β : Type} {G : ET0LSystem N T α} (h : Language.Hom β α) :
    InvNT G ⊕ β → List (N ⊕ α)
  | Sum.inr b => (h [b]).map Sum.inr
  | Sum.inl (Sum.inl A) => [Sum.inl A]
  | Sum.inl (Sum.inr ⟨idx, pos⟩) => (invRhsOf idx).drop pos.1

private def invProj {N T α β : Type} {G : ET0LSystem N T α} (h : Language.Hom β α)
    (s : List (InvNT G ⊕ β)) : List (N ⊕ α) :=
  s.flatMap (invProjSym h)

private lemma invProj_append {N T α β : Type} {G : ET0LSystem N T α} (h : Language.Hom β α)
    (s₁ s₂ : List (InvNT G ⊕ β)) :
    invProj h (s₁ ++ s₂) = invProj h s₁ ++ invProj h s₂ := by
  simp [invProj, List.flatMap_append]

private lemma invProj_map_inr {N T α β : Type} {G : ET0LSystem N T α} (h : Language.Hom β α)
    (w : List β) :
    invProj (G := G) h (w.map Sum.inr) = (h w).map Sum.inr := by
  induction w with
  | nil => simp [invProj]
  | cons b w ih =>
    have hbw : h (b :: w) = h [b] ++ h w := Language.Hom.map_cons h b w
    simp only [List.map_cons, invProj, List.flatMap_cons, invProjSym, hbw, List.map_append]
    rw [← invProj, ih]

private lemma invProj_tableStep_none {N T α β : Type} [Fintype β] [DecidableEq α] [DecidableEq β]
    {G : ET0LSystem N T α} [DecidableEq (InvNT G)]
    {h : Language.Hom β α} {s₁ s₂ : List (InvNT G ⊕ β)}
    (hst : (invWeakCodingET0L G h).TableStep none s₁ s₂) :
    invProj h s₂ = invProj h s₁ := by
  classical
  induction hst with
  | nil => rfl
  | @consNT nt u s₁ s₂ hr _ ih =>
    rw [invProj_append, ih]
    simp only [invProj, List.flatMap_cons]
    congr 1
    cases nt with
    | inl A =>
      simp only [invWeakCodingET0L, Finset.mem_singleton] at hr
      subst hr
      simp [invProjSym]
    | inr ip =>
      rcases ip with ⟨idx, pos⟩
      simp only [invWeakCodingET0L, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases hr with (rfl | ⟨b, hb, rfl⟩) | hadv
      · simp [invProjSym]
      · simp [invProjSym, hb]
      · split_ifs at hadv with hp
        · cases hsym : (invRhsOf idx)[pos.1]'hp with
          | inl B =>
            simp only [hsym, Finset.mem_singleton] at hadv
            subst hadv
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, invProjSym]
            rw [List.drop_eq_getElem_cons hp, hsym]; rfl
          | inr a =>
            simp only [hsym, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hadv
            rcases hadv with ⟨b, hb, rfl⟩
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, invProjSym, hb]
            rw [List.drop_eq_getElem_cons hp, hsym]; rfl
        · simp only [Finset.mem_singleton] at hadv
          subst hadv
          have hge : (invRhsOf idx).length ≤ pos.1 := not_lt.mp hp
          simp [invProjSym, List.drop_eq_nil_of_le hge]
  | consTerm _ ih =>
    simp only [invProj, List.flatMap_cons] at ih ⊢
    rw [ih]

private lemma invProj_tableStep_some {N T α β : Type} [Fintype β] [DecidableEq α] [DecidableEq β]
    {G : ET0LSystem N T α} [DecidableEq (InvNT G)]
    {h : Language.Hom β α} {t : T} {s₁ s₂ : List (InvNT G ⊕ β)}
    (hst : (invWeakCodingET0L G h).TableStep (some t) s₁ s₂) :
    G.TableStep t (invProj h s₁) (invProj h s₂) := by
  classical
  induction hst with
  | nil => exact ET0LSystem.TableStep.nil
  | @consNT nt u s₁ s₂ hr _ ih =>
    rw [invProj_append]
    simp only [invProj, List.flatMap_cons]
    cases nt with
    | inl A =>
      simp only [invWeakCodingET0L, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hr
      rcases hr with ⟨v, hv, rfl⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, invProjSym,
        invRhsOf, List.drop_zero]
      exact ET0LSystem.TableStep.consNT hv ih
    | inr _ => simp [invWeakCodingET0L] at hr
  | @consTerm b s₁ s₂ _ ih =>
    simp only [invProj, List.flatMap_cons, invProjSym]
    exact ET0LSystem.TableStep.append (ET0LSystem.TableStep.map_inr G t (h [b])) ih

private lemma invWeakCodingET0L_tableStep_none_refl {N T α β : Type} [Fintype β] [DecidableEq α]
    [DecidableEq β] (G : ET0LSystem N T α) [DecidableEq (InvNT G)]
      (h : Language.Hom β α) (s : List (InvNT G ⊕ β)) :
    (invWeakCodingET0L G h).TableStep none s s := by
  classical
  induction s with
  | nil => exact ET0LSystem.TableStep.nil
  | cons x s ih =>
    cases x with
    | inr b => exact ET0LSystem.TableStep.consTerm ih
    | inl nt =>
      have hr : [Sum.inl nt] ∈ (invWeakCodingET0L G h).rules none nt := by
        cases nt with
        | inl A => simp [invWeakCodingET0L]
        | inr ip => rcases ip with ⟨idx, pos⟩; simp [invWeakCodingET0L]
      simpa using ET0LSystem.TableStep.consNT hr ih

/-- Multi-step derivation using only table `none` (`t_step`) with bounded nonterminal count. -/
private inductive InvStepNone {N T α β : Type} [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : ET0LSystem N T α) [DecidableEq (InvNT G)]
      (h : Language.Hom β α)
    (k : ℕ) : List (InvNT G ⊕ β) → List (InvNT G ⊕ β) → Prop
  | refl {s : List (InvNT G ⊕ β)} : et0lNTCount s ≤ k → InvStepNone G h k s s
  | step {s₁ s₂ s₃ : List (InvNT G ⊕ β)} :
      et0lNTCount s₁ ≤ k →
      (invWeakCodingET0L G h).TableStep none s₁ s₂ →
      InvStepNone G h k s₂ s₃ →
      InvStepNone G h k s₁ s₃

private lemma invStepNone_toDerivIdx {N T α β : Type} [Fintype β] [DecidableEq α] [DecidableEq β]
    {G : ET0LSystem N T α} [DecidableEq (InvNT G)]
    {h : Language.Hom β α} {k : ℕ} {s₁ s₂ : List (InvNT G ⊕ β)}
    (hd : InvStepNone G h k s₁ s₂) : (invWeakCodingET0L G h).DerivIdx k s₁ s₂ := by
  induction hd with
  | refl hc => exact ET0LSystem.DerivIdx.refl hc
  | step hc hst _ ih => exact ET0LSystem.DerivIdx.step hc hst ih

private lemma invStepNone_trans {N T α β : Type} [Fintype β] [DecidableEq α] [DecidableEq β]
    {G : ET0LSystem N T α} [DecidableEq (InvNT G)]
    {h : Language.Hom β α} {k : ℕ} {s₁ s₂ s₃ : List (InvNT G ⊕ β)}
    (h₁ : InvStepNone G h k s₁ s₂) (h₂ : InvStepNone G h k s₂ s₃) :
    InvStepNone G h k s₁ s₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hc hst _ ih => exact InvStepNone.step hc hst (ih h₂)

private lemma invStepNone_frame {N T α β : Type} [Fintype β] [DecidableEq α] [DecidableEq β]
    {G : ET0LSystem N T α} [DecidableEq (InvNT G)]
    {h : Language.Hom β α} {k M : ℕ} {pre mid₁ mid₂ suf : List (InvNT G ⊕ β)}
    (hd : InvStepNone G h k mid₁ mid₂)
    (hM : et0lNTCount pre + k + et0lNTCount suf ≤ M) :
    InvStepNone G h M (pre ++ mid₁ ++ suf) (pre ++ mid₂ ++ suf) := by
  induction hd with
  | refl hc =>
    refine InvStepNone.refl ?_
    simp only [et0lNTCount_append]; omega
  | step hc hst _ ih =>
    refine InvStepNone.step (by simp only [et0lNTCount_append]; omega) ?_ ih
    exact ET0LSystem.TableStep.append
      (ET0LSystem.TableStep.append (invWeakCodingET0L_tableStep_none_refl G h pre) hst)
      (invWeakCodingET0L_tableStep_none_refl G h suf)

private lemma invStepNone_emit_erased {N T α β : Type} [Fintype β] [DecidableEq α] [DecidableEq β]
    {G : ET0LSystem N T α} [DecidableEq (InvNT G)]
    {h : Language.Hom β α} (idx : InvRhsIdx G) (pos : Fin ((invRhsOf idx).length + 1))
    (e : List β) (he : ∀ b ∈ e, h [b] = []) :
    InvStepNone G h 1 [Sum.inl (Sum.inr ⟨idx, pos⟩)]
      (e.map Sum.inr ++ [Sum.inl (Sum.inr ⟨idx, pos⟩)]) := by
  classical
  induction e with
  | nil => exact InvStepNone.refl (by simp [et0lNTCount_cons_inl, et0lNTCount_nil])
  | cons b e ih =>
    have hb : h [b] = [] := he b List.mem_cons_self
    have hrest := ih (fun x hx => he x (List.mem_cons_of_mem _ hx))
    have hrule : [Sum.inr b, Sum.inl (Sum.inr ⟨idx, pos⟩)] ∈
        (invWeakCodingET0L G h).rules none (Sum.inr ⟨idx, pos⟩) := by
      simp only [invWeakCodingET0L, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨b, hb, rfl⟩)
    have hst : (invWeakCodingET0L G h).TableStep none
        [Sum.inl (Sum.inr ⟨idx, pos⟩)] [Sum.inr b, Sum.inl (Sum.inr ⟨idx, pos⟩)] := by
      simpa using ET0LSystem.TableStep.consNT hrule ET0LSystem.TableStep.nil
    have hfr := invStepNone_frame (M := 1) (pre := [Sum.inr b]) (suf := []) hrest
      (by simp [et0lNTCount_cons_inr, et0lNTCount_nil])
    simp only [List.append_nil] at hfr
    exact InvStepNone.step (by simp [et0lNTCount_cons_inl, et0lNTCount_nil]) hst hfr

/-- Exact parallel derivation tree along table sequence `ts` from `s` to `v`. -/
private inductive ET0LDerivTree {N T α : Type} (G : ET0LSystem N T α) :
    List T → List (N ⊕ α) → List α → Type
  | nil : ET0LDerivTree G [] [] []
  | consTerm0 (a : α) {s v} (rest : ET0LDerivTree G [] s v) :
      ET0LDerivTree G [] (Sum.inr a :: s) (a :: v)
  | nilStep (t : T) (ts : List T) : ET0LDerivTree G (t :: ts) [] []
  | consTermStep (t : T) (ts : List T) (a : α) {s v}
      (rest : ET0LDerivTree G (t :: ts) s v) :
      ET0LDerivTree G (t :: ts) (Sum.inr a :: s) (a :: v)
  | consNTStep (t : T) (ts : List T) (A : N) (u : List (N ⊕ α))
      (hu : u ∈ G.rules t A) {vu s v}
      (sub : ET0LDerivTree G ts u vu)
      (rest : ET0LDerivTree G (t :: ts) s v) :
      ET0LDerivTree G (t :: ts) (Sum.inl A :: s) (vu ++ v)

private def ET0LDerivTree.append {N T α : Type} {G : ET0LSystem N T α} :
    ∀ {ts s₁ s₂ v₁ v₂},
      ET0LDerivTree G ts s₁ v₁ → ET0LDerivTree G ts s₂ v₂ →
      ET0LDerivTree G ts (s₁ ++ s₂) (v₁ ++ v₂)
  | _, _, _, _, _, .nil, T₂ => T₂
  | _, _, _, _, _, .consTerm0 a r, T₂ => .consTerm0 a (r.append T₂)
  | _, _, _, _, _, .nilStep _ _, T₂ => T₂
  | _, _, _, _, _, .consTermStep t ts a r, T₂ => .consTermStep t ts a (r.append T₂)
  | _, _, _, _, _, .consNTStep t ts A u hu sub r, T₂ =>
      (List.append_assoc _ _ _).symm ▸
        ET0LDerivTree.consNTStep t ts A u hu sub (r.append T₂)

private def ET0LDerivTree.nilWrap {N T α : Type} {G : ET0LSystem N T α} :
    (ts : List T) → ET0LDerivTree G ts [] []
  | [] => .nil
  | t :: ts => .nilStep t ts

private def ET0LDerivTree.consTermWrap {N T α : Type} {G : ET0LSystem N T α} :
    ∀ (ts : List T) (a : α) {s v},
      ET0LDerivTree G ts s v → ET0LDerivTree G ts (Sum.inr a :: s) (a :: v)
  | [], a, _, _, r => .consTerm0 a r
  | t :: ts, a, _, _, r => .consTermStep t ts a r

private def ET0LDerivTree.nextSent {N T α : Type} {G : ET0LSystem N T α} {t : T} {ts : List T} :
    ∀ {s v}, ET0LDerivTree G (t :: ts) s v → List (N ⊕ α)
  | _, _, .nilStep _ _ => []
  | _, _, .consTermStep _ _ a r => Sum.inr a :: r.nextSent
  | _, _, .consNTStep _ _ _ u _ _ r => u ++ r.nextSent

private def ET0LDerivTree.nextTree {N T α : Type} {G : ET0LSystem N T α} {t : T} {ts : List T} :
    ∀ {s v} (tr : ET0LDerivTree G (t :: ts) s v), ET0LDerivTree G ts tr.nextSent v
  | _, _, .nilStep _ _ => .nilWrap ts
  | _, _, .consTermStep _ _ a r => .consTermWrap ts a r.nextTree
  | _, _, .consNTStep _ _ _ _ _ sub r => sub.append r.nextTree

private def ET0LDerivTree.IdxBound {N T α : Type} {G : ET0LSystem N T α} (k : ℕ) :
    ∀ {ts s v}, ET0LDerivTree G ts s v → Prop
  | [], s, _, _ => et0lNTCount s ≤ k
  | _ :: _, s, _, tr => et0lNTCount s ≤ k ∧ ET0LDerivTree.IdxBound k tr.nextTree

private lemma ET0LDerivTree.splitAppend {N T α : Type} {G : ET0LSystem N T α} :
    ∀ {ts s₁ s₂ v} (tr : ET0LDerivTree G ts (s₁ ++ s₂) v),
      ∃ v₁ v₂, ∃ h : v = v₁ ++ v₂,
        ∃ (tr₁ : ET0LDerivTree G ts s₁ v₁) (tr₂ : ET0LDerivTree G ts s₂ v₂),
          tr₁.append tr₂ = h ▸ tr := by
  intro ts s₁
  induction s₁ with
  | nil =>
    intro s₂ v tr
    cases ts with
    | nil => exact ⟨[], v, rfl, .nil, tr, rfl⟩
    | cons t ts => exact ⟨[], v, rfl, .nilStep t ts, tr, rfl⟩
  | cons x s₁ ih =>
    intro s₂ v tr
    cases tr with
    | @consTerm0 a _ v' rest =>
      obtain ⟨v₁, v₂, rfl, tr₁, tr₂, hT⟩ := ih rest
      exact ⟨a :: v₁, v₂, rfl, .consTerm0 a tr₁, tr₂,
        by simpa [ET0LDerivTree.append] using congrArg (ET0LDerivTree.consTerm0 a) hT⟩
    | @consTermStep t ts a _ v' rest =>
      obtain ⟨v₁, v₂, rfl, tr₁, tr₂, hT⟩ := ih rest
      exact ⟨a :: v₁, v₂, rfl, .consTermStep t ts a tr₁, tr₂,
        by simpa [ET0LDerivTree.append] using congrArg (ET0LDerivTree.consTermStep t ts a) hT⟩
    | @consNTStep t ts A u hu vu _ v' sub rest =>
      obtain ⟨v₁, v₂, rfl, tr₁, tr₂, hT⟩ := ih rest
      refine ⟨vu ++ v₁, v₂, (List.append_assoc vu v₁ v₂).symm,
        .consNTStep t ts A u hu sub tr₁, tr₂, ?_⟩
      dsimp only [ET0LDerivTree.append]
      rw [hT]

private lemma ET0LDerivTree.of_tableStep {N T α : Type} {G : ET0LSystem N T α} {t : T} {ts : List T}
    {s₁ s₂ : List (N ⊕ α)} {v : List α}
    (hst : G.TableStep t s₁ s₂) (tr₂ : ET0LDerivTree G ts s₂ v) :
    ∃ (tr₁ : ET0LDerivTree G (t :: ts) s₁ v) (hn : tr₁.nextSent = s₂),
      hn ▸ tr₁.nextTree = tr₂ := by
  induction hst generalizing v with
  | nil =>
    cases tr₂ with
    | nil => exact ⟨ET0LDerivTree.nilStep t [], rfl, rfl⟩
    | nilStep t' ts' => exact ⟨ET0LDerivTree.nilStep t (t' :: ts'), rfl, rfl⟩
  | @consNT A u s₁ s₂ hr _ ih =>
    obtain ⟨v₁, v₂, hv, tru, trs₂, hT⟩ := ET0LDerivTree.splitAppend tr₂
    subst hv
    obtain ⟨trr, hnr, hTr⟩ := ih trs₂
    refine ⟨ET0LDerivTree.consNTStep t ts A u hr tru trr,
      by simp [ET0LDerivTree.nextSent, hnr], ?_⟩
    subst hnr
    change trr.nextTree = trs₂ at hTr
    change tru.append trs₂ = tr₂ at hT
    change tru.append trr.nextTree = tr₂
    rw [hTr]
    exact hT
  | @consTerm a s₁ s₂ _ ih =>
    cases ts with
    | nil =>
      generalize hsrc : (Sum.inr a :: s₂ : List (N ⊕ α)) = src at tr₂
      cases tr₂ with
      | nil => cases hsrc
      | @consTerm0 a' _ v' rest =>
        injection hsrc with ha htail
        have ha' : a' = a := (Sum.inr.inj ha).symm; subst a'; subst htail
        obtain ⟨trr, hnr, hTr⟩ := ih rest
        refine ⟨ET0LDerivTree.consTermStep t [] a trr, by simp [ET0LDerivTree.nextSent, hnr], ?_⟩
        subst hnr
        change trr.nextTree = rest at hTr
        change ET0LDerivTree.consTerm0 a trr.nextTree = ET0LDerivTree.consTerm0 a rest
        rw [hTr]
    | cons t' ts' =>
      generalize hsrc : (Sum.inr a :: s₂ : List (N ⊕ α)) = src at tr₂
      cases tr₂ with
      | nilStep => cases hsrc
      | @consTermStep _ _ a' _ v' rest =>
        injection hsrc with ha htail
        have ha' : a' = a := (Sum.inr.inj ha).symm; subst a'; subst htail
        obtain ⟨trr, hnr, hTr⟩ := ih rest
        refine ⟨ET0LDerivTree.consTermStep t (t' :: ts') a trr,
          by simp [ET0LDerivTree.nextSent, hnr], ?_⟩
        subst hnr
        change trr.nextTree = rest at hTr
        change ET0LDerivTree.consTermStep t' ts' a trr.nextTree =
          ET0LDerivTree.consTermStep t' ts' a rest
        rw [hTr]
      | consNTStep => cases hsrc

private lemma ET0LDerivTree.of_derivIdx {N T α : Type} {G : ET0LSystem N T α} {k : ℕ}
    {s : List (N ⊕ α)} {v : List α} (hd : G.DerivIdx k s (v.map Sum.inr)) :
    ∃ (ts : List T) (tr : ET0LDerivTree G ts s v), tr.IdxBound k := by
  generalize hdst : v.map (Sum.inr : α → N ⊕ α) = dst at hd
  induction hd with
  | @refl s hc =>
    subst hdst
    have h0 : ∀ w : List α, ∃ tr : ET0LDerivTree G [] (w.map Sum.inr) w, tr.IdxBound k := by
      intro w
      induction w with
      | nil => exact ⟨.nil, by simp [ET0LDerivTree.IdxBound, et0lNTCount_nil]⟩
      | cons a w ih =>
        obtain ⟨tr, _⟩ := ih
        exact ⟨.consTerm0 a tr,
          by simp [ET0LDerivTree.IdxBound, et0lNTCount_cons_inr, et0lNTCount_map_inr]⟩
    obtain ⟨tr, hT⟩ := h0 v
    exact ⟨[], tr, hT⟩
  | @step t s₁ s₂ _ hc hst hrest ih =>
    obtain ⟨ts, tr₂, hT₂⟩ := ih hdst
    obtain ⟨tr₁, hn, hT₁⟩ := ET0LDerivTree.of_tableStep hst tr₂
    refine ⟨t :: ts, tr₁, hc, ?_⟩
    cases hn
    simpa [hT₁] using hT₂

/-- Alignment of an `ET0LDerivTree` with an `invWeakCodingET0L` sentential form (containing only
`orig` nonterminals and terminals `β`) and a target word `w : List β`. -/
private inductive InvAlignTree {N T α β : Type} {G : ET0LSystem N T α} (h : Language.Hom β α) :
    ∀ {ts s v}, ET0LDerivTree G ts s v → List (InvNT G ⊕ β) → List β → Prop
  | nil : InvAlignTree h ET0LDerivTree.nil [] []
  | nilStep {t ts} : InvAlignTree h (ET0LDerivTree.nilStep t ts) [] []
  | consErase {b : β} {ts s v} {tr : ET0LDerivTree G ts s v} {s' w} :
      h [b] = [] → InvAlignTree h tr s' w →
      InvAlignTree h tr (Sum.inr b :: s') (b :: w)
  | consTerm0 {a : α} {b : β} {s v} {rest : ET0LDerivTree G [] s v} {s' w} :
      h [b] = [a] → InvAlignTree h rest s' w →
      InvAlignTree h (ET0LDerivTree.consTerm0 a rest) (Sum.inr b :: s') (b :: w)
  | consTermStep {t ts a b s v} {rest : ET0LDerivTree G (t :: ts) s v} {s' w} :
      h [b] = [a] → InvAlignTree h rest s' w →
      InvAlignTree h (ET0LDerivTree.consTermStep t ts a rest) (Sum.inr b :: s') (b :: w)
  | consNTStep {t ts A u hu vu s v} {sub : ET0LDerivTree G ts u vu}
      {rest : ET0LDerivTree G (t :: ts) s v} {wA s' w} :
      h wA = vu → InvAlignTree h rest s' w →
      InvAlignTree h (ET0LDerivTree.consNTStep t ts A u hu sub rest)
        (Sum.inl (Sum.inl A) :: s') (wA ++ w)

private lemma invAlignTree_eqRec_v {N T α β : Type} {G : ET0LSystem N T α} {h : Language.Hom β α}
    {ts s v₁ v₂} (hv : v₁ = v₂) {tr : ET0LDerivTree G ts s v₁} {s' w}
    (ha : InvAlignTree h tr s' w) :
    InvAlignTree h (hv ▸ tr) s' w := by
  subst hv; exact ha

private lemma invAlignTree_append {N T α β : Type} {G : ET0LSystem N T α} {h : Language.Hom β α}
    {ts s₁ s₂ v₁ v₂} {tr₁ : ET0LDerivTree G ts s₁ v₁} {tr₂ : ET0LDerivTree G ts s₂ v₂}
    {s₁' s₂' w₁ w₂}
    (h₁ : InvAlignTree h tr₁ s₁' w₁) (h₂ : InvAlignTree h tr₂ s₂' w₂) :
    InvAlignTree h (tr₁.append tr₂) (s₁' ++ s₂') (w₁ ++ w₂) := by
  induction h₁ with
  | nil => simpa [ET0LDerivTree.append] using h₂
  | nilStep => simpa [ET0LDerivTree.append] using h₂
  | consErase hb _ ih => exact InvAlignTree.consErase hb (ih h₂)
  | consTerm0 hb _ ih => exact InvAlignTree.consTerm0 hb (ih h₂)
  | consTermStep hb _ ih => exact InvAlignTree.consTermStep hb (ih h₂)
  | @consNTStep t ts A u hu vu s v sub rest wA s' w hwA _ ih =>
    rw [List.append_assoc wA w w₂]
    exact invAlignTree_eqRec_v (List.append_assoc vu v v₂).symm
      (InvAlignTree.consNTStep (hu := hu) (sub := sub) hwA (ih h₂))

private lemma invAlignTree_ntCount {N T α β : Type} {G : ET0LSystem N T α} {h : Language.Hom β α}
    {ts s v} {tr : ET0LDerivTree G ts s v} {s' w} (ha : InvAlignTree h tr s' w) :
    et0lNTCount s' = et0lNTCount s := by
  induction ha with
  | nil => simp [et0lNTCount_nil]
  | nilStep => simp [et0lNTCount_nil]
  | consErase _ _ ih => simpa [et0lNTCount_cons_inr] using ih
  | consTerm0 _ _ ih => simpa [et0lNTCount_cons_inr] using ih
  | consTermStep _ _ ih => simpa [et0lNTCount_cons_inr] using ih
  | consNTStep _ _ ih => simpa [et0lNTCount_cons_inl] using ih

private lemma invAlignTree_nil_ts_aux {N T α β : Type} {G : ET0LSystem N T α}
    {h : Language.Hom β α} {ts s v} {tr : ET0LDerivTree G ts s v} {s' w}
    (ha : InvAlignTree h tr s' w) (hts : ts = []) :
    s' = w.map Sum.inr := by
  induction ha with
  | nil => rfl
  | nilStep => cases hts
  | consErase _ _ ih => simp [ih hts]
  | consTerm0 _ _ ih => simp [ih hts]
  | consTermStep => cases hts
  | consNTStep => cases hts

private lemma invAlignTree_nil_ts {N T α β : Type} {G : ET0LSystem N T α} {h : Language.Hom β α}
    {s v} {tr : ET0LDerivTree G [] s v} {s' w} (ha : InvAlignTree h tr s' w) :
    s' = w.map Sum.inr :=
  invAlignTree_nil_ts_aux ha rfl

private lemma unpack_emit_tree {N T α β : Type} [Fintype β] [DecidableEq α] [DecidableEq β]
    {G : ET0LSystem N T α} [DecidableEq (InvNT G)]
    {h : Language.Hom β α} (hh : IsWeakCoding h) (idx : InvRhsIdx G) (ts : List T) :
    ∀ (p : ℕ) (hp : p ≤ (invRhsOf idx).length) (s : List (N ⊕ α))
      (hs : s = (invRhsOf idx).drop p) (w : List β) (v : List α)
      (tr : ET0LDerivTree G ts s v),
      h w = v →
      ∃ s' : List (InvNT G ⊕ β),
        InvAlignTree h tr s' w ∧
        InvStepNone G h (et0lNTCount s + 1)
          [Sum.inl (Sum.inr ⟨idx, ⟨p, by omega⟩⟩)] s' := by
  classical
  intro p hp
  generalize hd : (invRhsOf idx).length - p = rem
  induction rem generalizing p with
  | zero =>
    intro s hs w v tr hwv
    have hpeq : p = (invRhsOf idx).length := by omega
    have hdrop : (invRhsOf idx).drop p = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop] at hs
    subst hs
    have halign0 : v = [] ∧ InvAlignTree h tr [] [] := by
      cases tr with
      | nil => exact ⟨rfl, InvAlignTree.nil⟩
      | nilStep => exact ⟨rfl, InvAlignTree.nilStep⟩
    rcases halign0 with ⟨rfl, hA0⟩
    have he := weakCoding_all_erased hwv
    have h1 := invStepNone_emit_erased (G := G) (h := h) idx ⟨p, by omega⟩ w he
    have hfin_rule : [] ∈ (invWeakCodingET0L G h).rules none (Sum.inr ⟨idx, ⟨p, by omega⟩⟩) := by
      simp [invWeakCodingET0L, hpeq]
    have hfin_step : (invWeakCodingET0L G h).TableStep none
        [Sum.inl (Sum.inr ⟨idx, ⟨p, by omega⟩⟩)] [] := by
      simpa using ET0LSystem.TableStep.consNT hfin_rule ET0LSystem.TableStep.nil
    have hfin : InvStepNone G h 1 [Sum.inl (Sum.inr ⟨idx, ⟨p, by omega⟩⟩)] [] :=
      InvStepNone.step (by simp [et0lNTCount_cons_inl, et0lNTCount_nil]) hfin_step
        (InvStepNone.refl (by simp [et0lNTCount_nil]))
    have hfr := invStepNone_frame (M := 1) (pre := w.map Sum.inr) (suf := []) hfin
      (by simp [et0lNTCount_map_inr, et0lNTCount_nil])
    simp only [List.append_nil] at hfr
    refine ⟨w.map Sum.inr, ?_, by simpa [et0lNTCount_nil] using invStepNone_trans h1 hfr⟩
    clear h1 hfin_rule hfin_step hfin hfr hwv
    induction w with
    | nil => exact hA0
    | cons b w ihw =>
      exact InvAlignTree.consErase (he b List.mem_cons_self)
        (ihw fun x hx => he x (List.mem_cons_of_mem _ hx))
  | succ rem ih =>
    intro s hs w v tr hwv
    have hlt : p < (invRhsOf idx).length := by omega
    have hdrop : (invRhsOf idx).drop p = (invRhsOf idx)[p]'hlt :: (invRhsOf idx).drop (p + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hdrop] at hs
    cases hsym : (invRhsOf idx)[p]'hlt with
    | inr a =>
      rw [hsym] at hs
      subst hs
      have hdecomp : ∃ (v₂ : List α) (hv : v = a :: v₂)
          (tr_r : ET0LDerivTree G ts ((invRhsOf idx).drop (p + 1)) v₂),
          ∀ (b : β) (s_r : List (InvNT G ⊕ β)) (w_r : List β),
            h [b] = [a] → InvAlignTree h tr_r s_r w_r →
            InvAlignTree h tr (Sum.inr b :: s_r) (b :: w_r) := by
        cases tr with
        | @consTerm0 _ _ v₂ rest =>
          exact ⟨v₂, rfl, rest, fun _ _ _ hb hr => InvAlignTree.consTerm0 hb hr⟩
        | @consTermStep _ _ _ _ v₂ rest =>
          exact ⟨v₂, rfl, rest, fun _ _ _ hb hr => InvAlignTree.consTermStep hb hr⟩
      rcases hdecomp with ⟨v₂, rfl, tr_r, hwrap⟩
      have hwv' : h w = [a] ++ v₂ := hwv
      obtain ⟨w₁, w₂, rfl, hw1, hw2⟩ := weakCoding_split hh hwv'
      obtain ⟨e₁, b, e₂, rfl, he1, hb, he2⟩ := weakCoding_split_singleton hh hw1
      have he2_nil : h e₂ = [] := weakCoding_eq_nil_of_all_erased he2
      obtain ⟨s_rest, halign_rest, hsteps_rest⟩ :=
        ih (p + 1) (by omega) (by omega) ((invRhsOf idx).drop (p + 1)) rfl (e₂ ++ w₂) v₂ tr_r
          (by rw [Language.Hom.map_append, he2_nil, List.nil_append, hw2])
      let M := et0lNTCount (Sum.inr a :: (invRhsOf idx).drop (p + 1)) + 1
      have hM_eq : M = et0lNTCount ((invRhsOf idx).drop (p + 1)) + 1 := by
        simp [M, et0lNTCount_cons_inr]
      have h1 := invStepNone_frame (M := M) (pre := []) (suf := [])
        (invStepNone_emit_erased (G := G) (h := h) idx ⟨p, by omega⟩ e₁ he1)
        (by simp [et0lNTCount_nil]; omega)
      simp only [List.nil_append, List.append_nil] at h1
      have hrule_adv : [Sum.inr b, Sum.inl (Sum.inr ⟨idx, ⟨p + 1, by omega⟩⟩)] ∈
          (invWeakCodingET0L G h).rules none (Sum.inr ⟨idx, ⟨p, by omega⟩⟩) := by
        simp only [invWeakCodingET0L, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, hlt, ↓reduceDIte, hsym]
        exact Or.inr ⟨b, hb, rfl⟩
      have hst_adv : (invWeakCodingET0L G h).TableStep none
          [Sum.inl (Sum.inr ⟨idx, ⟨p, by omega⟩⟩)]
          [Sum.inr b, Sum.inl (Sum.inr ⟨idx, ⟨p + 1, by omega⟩⟩)] := by
        simpa using ET0LSystem.TableStep.consNT hrule_adv ET0LSystem.TableStep.nil
      have h2_mid : InvStepNone G h M
          [Sum.inl (Sum.inr ⟨idx, ⟨p, by omega⟩⟩)] (Sum.inr b :: s_rest) :=
        InvStepNone.step (by simp [et0lNTCount_cons_inl, et0lNTCount_nil]; omega) hst_adv
          (by
            have hfr := invStepNone_frame (M := M) (pre := [Sum.inr b]) (suf := []) hsteps_rest
              (by simp [et0lNTCount_cons_inr, et0lNTCount_nil]; omega)
            simpa using hfr)
      have h2 := invStepNone_frame (M := M) (pre := e₁.map Sum.inr) (suf := []) h2_mid
        (by simp [et0lNTCount_map_inr, et0lNTCount_nil])
      simp only [List.append_nil] at h2
      refine ⟨e₁.map Sum.inr ++ (Sum.inr b :: s_rest), ?_, invStepNone_trans h1 h2⟩
      have ha_e1 : ∀ l : List β, (∀ x ∈ l, h [x] = []) →
          InvAlignTree h tr (l.map Sum.inr ++ (Sum.inr b :: s_rest))
            ((l ++ b :: e₂) ++ w₂) := by
        intro l hl
        induction l with
        | nil => simpa using hwrap b s_rest (e₂ ++ w₂) hb halign_rest
        | cons x xs ihx =>
          simpa using InvAlignTree.consErase (hl x List.mem_cons_self)
            (ihx fun y hy => hl y (List.mem_cons_of_mem _ hy))
      exact ha_e1 e₁ he1
    | inl B =>
      rw [hsym] at hs
      subst hs
      cases tr with
      | @consNTStep t' ts' _ u hu vu _ v₂ sub rest =>
        obtain ⟨w₁, w₂, rfl, hw1, hw2⟩ := weakCoding_split hh hwv
        obtain ⟨s_rest, halign_rest, hsteps_rest⟩ :=
          ih (p + 1) (by omega) (by omega) ((invRhsOf idx).drop (p + 1)) rfl w₂ v₂ rest hw2
        let M := et0lNTCount (Sum.inl B :: (invRhsOf idx).drop (p + 1)) + 1
        have hM_eq : M = et0lNTCount ((invRhsOf idx).drop (p + 1)) + 2 := by
          simp [M, et0lNTCount_cons_inl]
        have hrule_adv : [Sum.inl (Sum.inl B), Sum.inl (Sum.inr ⟨idx, ⟨p + 1, by omega⟩⟩)] ∈
            (invWeakCodingET0L G h).rules none (Sum.inr ⟨idx, ⟨p, by omega⟩⟩) := by
          simp [invWeakCodingET0L, hlt, hsym]
        have hst_adv : (invWeakCodingET0L G h).TableStep none
            [Sum.inl (Sum.inr ⟨idx, ⟨p, by omega⟩⟩)]
            [Sum.inl (Sum.inl B), Sum.inl (Sum.inr ⟨idx, ⟨p + 1, by omega⟩⟩)] := by
          simpa using ET0LSystem.TableStep.consNT hrule_adv ET0LSystem.TableStep.nil
        have hfr := invStepNone_frame (M := M) (pre := [Sum.inl (Sum.inl B)]) (suf := [])
          hsteps_rest (by simp [et0lNTCount_cons_inl, et0lNTCount_nil]; omega)
        simp only [List.append_nil] at hfr
        refine ⟨Sum.inl (Sum.inl B) :: s_rest,
          InvAlignTree.consNTStep hw1 halign_rest,
          InvStepNone.step (by simp [et0lNTCount_cons_inl, et0lNTCount_nil]) hst_adv hfr⟩

private lemma invWeakCodingET0L_step_build_aux {N T α β : Type} [Fintype β] [DecidableEq α]
    [DecidableEq β] {G : ET0LSystem N T α} [DecidableEq (InvNT G)]
    {h : Language.Hom β α} (hh : IsWeakCoding h) {ts0 : List T}
    {s : List (N ⊕ α)} {v : List α} {tr : ET0LDerivTree G ts0 s v}
    {s' : List (InvNT G ⊕ β)} {w : List β}
    (ha : InvAlignTree h tr s' w) :
    ∀ (t : T) (ts : List T) (hts : ts0 = t :: ts),
      let tr' : ET0LDerivTree G (t :: ts) s v := hts ▸ tr
      ∃ mid s₂' : List (InvNT G ⊕ β),
        (invWeakCodingET0L G h).TableStep (some t) s' mid ∧
        et0lNTCount mid = et0lNTCount s ∧
        InvAlignTree h tr'.nextTree s₂' w ∧
        InvStepNone G h (et0lNTCount s + et0lNTCount tr'.nextSent) mid s₂' := by
  classical
  induction ha with
  | nil => intro _ _ hts; cases hts
  | @nilStep t' ts' =>
    intro t ts hts
    cases hts
    refine ⟨[], [], ET0LSystem.TableStep.nil, by simp [et0lNTCount_nil], ?_,
      InvStepNone.refl (by simp [ET0LDerivTree.nextSent, et0lNTCount_nil])⟩
    cases ts' with
    | nil => exact InvAlignTree.nil
    | cons _ _ => exact InvAlignTree.nilStep
  | @consErase b _ s_ _ tr_ _ _ hb _ ih =>
    intro t ts hts
    obtain ⟨mid, s₂', hst, hcm, ha₂, hsteps⟩ := ih t ts hts
    refine ⟨Sum.inr b :: mid, Sum.inr b :: s₂',
      ET0LSystem.TableStep.consTerm hst,
      by simpa [et0lNTCount_cons_inr] using hcm,
      InvAlignTree.consErase hb ha₂, ?_⟩
    have hfr := invStepNone_frame
      (M := et0lNTCount s_ + et0lNTCount (hts ▸ tr_ : ET0LDerivTree G (t :: ts) s_ _).nextSent)
      (pre := [Sum.inr b]) (suf := []) hsteps
      (by simp [et0lNTCount_cons_inr, et0lNTCount_nil])
    simpa using hfr
  | consTerm0 => intro _ _ hts; cases hts
  | @consTermStep t' ts' a b s_r v_r rest s_r' w_r hb _ ih =>
    intro t ts hts
    cases hts
    obtain ⟨mid, s₂', hst, hcm, ha₂, hsteps⟩ := ih t' ts' rfl
    refine ⟨Sum.inr b :: mid, Sum.inr b :: s₂',
      ET0LSystem.TableStep.consTerm hst,
      by simpa [et0lNTCount_cons_inr] using hcm, ?_, ?_⟩
    · cases ts' with
      | nil => exact InvAlignTree.consTerm0 hb ha₂
      | cons t₂ ts₂ => exact InvAlignTree.consTermStep hb ha₂
    · have hfr := invStepNone_frame
        (M := et0lNTCount (Sum.inr a :: s_r) + et0lNTCount (Sum.inr a :: rest.nextSent))
        (pre := [Sum.inr b]) (suf := []) hsteps
        (by simp [et0lNTCount_cons_inr, et0lNTCount_nil])
      simpa [ET0LDerivTree.nextSent] using hfr
  | @consNTStep t' ts' A u hu vu s_r v_r sub rest wA s_r' w_r hwA _ ih =>
    intro t ts hts
    cases hts
    obtain ⟨mid_r, s₂_r', hst_r, hcm_r, ha₂_r, hsteps_r⟩ := ih t' ts' rfl
    let idx : InvRhsIdx G := Sum.inr ⟨t', A, ⟨u, hu⟩⟩
    obtain ⟨s₂_u', ha₂_u, hsteps_u⟩ :=
      unpack_emit_tree hh idx ts' 0 (Nat.zero_le _) u rfl wA vu sub hwA
    have hrule : [Sum.inl (Sum.inr ⟨idx, ⟨0, Nat.zero_lt_succ _⟩⟩)] ∈
        (invWeakCodingET0L G h).rules (some t') (Sum.inl A) := by
      simp only [invWeakCodingET0L, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨u, hu, rfl⟩
    have hst_all : (invWeakCodingET0L G h).TableStep (some t')
        (Sum.inl (Sum.inl A) :: s_r')
        (Sum.inl (Sum.inr ⟨idx, ⟨0, Nat.zero_lt_succ _⟩⟩) :: mid_r) := by
      simpa using ET0LSystem.TableStep.consNT hrule hst_r
    let M := et0lNTCount (Sum.inl A :: s_r) + et0lNTCount (u ++ rest.nextSent)
    have hM_eq : M = et0lNTCount s_r + 1 + et0lNTCount u + et0lNTCount rest.nextSent := by
      simp [M, et0lNTCount_cons_inl, et0lNTCount_append]; omega
    have h1 := invStepNone_frame (M := M) (pre := []) (suf := mid_r) hsteps_u
      (by simp [et0lNTCount_nil, hcm_r]; omega)
    simp only [List.nil_append, List.singleton_append] at h1
    have hc_u' : et0lNTCount s₂_u' = et0lNTCount u := invAlignTree_ntCount ha₂_u
    have h2 := invStepNone_frame (M := M) (pre := s₂_u') (suf := []) hsteps_r
      (by simp [hc_u', et0lNTCount_nil]; omega)
    simp only [List.append_nil] at h2
    refine ⟨Sum.inl (Sum.inr ⟨idx, ⟨0, Nat.zero_lt_succ _⟩⟩) :: mid_r,
      s₂_u' ++ s₂_r',
      hst_all,
      by simp [et0lNTCount_cons_inl, hcm_r],
      invAlignTree_append ha₂_u ha₂_r,
      invStepNone_trans h1 h2⟩

private lemma invWeakCodingET0L_step_build {N T α β : Type} [Fintype β] [DecidableEq α]
    [DecidableEq β] {G : ET0LSystem N T α} [DecidableEq (InvNT G)]
    {h : Language.Hom β α} (hh : IsWeakCoding h) {t : T} {ts : List T}
    {s : List (N ⊕ α)} {v : List α} {tr : ET0LDerivTree G (t :: ts) s v}
    {s' : List (InvNT G ⊕ β)} {w : List β}
    (ha : InvAlignTree h tr s' w) :
    ∃ mid s₂' : List (InvNT G ⊕ β),
      (invWeakCodingET0L G h).TableStep (some t) s' mid ∧
      et0lNTCount mid = et0lNTCount s ∧
      InvAlignTree h tr.nextTree s₂' w ∧
      InvStepNone G h (et0lNTCount s + et0lNTCount tr.nextSent) mid s₂' :=
  invWeakCodingET0L_step_build_aux hh ha t ts rfl

private lemma invWeakCodingET0L_complete_aux {N T α β : Type} [Fintype β] [DecidableEq α]
    [DecidableEq β] {G : ET0LSystem N T α} [DecidableEq (InvNT G)]
    {h : Language.Hom β α} (hh : IsWeakCoding h) {k : ℕ} :
    ∀ {ts : List T} {s : List (N ⊕ α)} {v : List α} (tr : ET0LDerivTree G ts s v),
      tr.IdxBound k →
      ∀ {s' : List (InvNT G ⊕ β)} {w : List β},
        InvAlignTree h tr s' w →
        (invWeakCodingET0L G h).DerivIdx (2 * k + 1) s' (w.map Sum.inr) := by
  intro ts
  induction ts with
  | nil =>
    intro s v tr hT s' w ha
    have hs' := invAlignTree_nil_ts ha
    subst hs'
    exact ET0LSystem.DerivIdx.refl (by simp [et0lNTCount_map_inr])
  | cons t ts ih =>
    intro s v tr hT s' w ha
    rcases hT with ⟨hc1, hTnext⟩
    have hc2 : et0lNTCount tr.nextSent ≤ k := by
      cases ts with
      | nil => exact hTnext
      | cons _ _ => exact hTnext.1
    obtain ⟨mid, s₂', hst, _, ha₂, hsteps⟩ := invWeakCodingET0L_step_build hh ha
    have hrest := ih tr.nextTree hTnext ha₂
    have hsteps_idx : (invWeakCodingET0L G h).DerivIdx (2 * k + 1) mid s₂' :=
      (invStepNone_toDerivIdx hsteps).mono (by omega)
    have hcs' : et0lNTCount s' ≤ 2 * k + 1 := by
      rw [invAlignTree_ntCount ha]; omega
    exact ET0LSystem.DerivIdx.step hcs' hst (hsteps_idx.trans hrest)

/-- `et0lFinIdxFamily` is closed under inverse weak codings. -/
theorem et0lFinIdx_invWeakCoding {α β : Type} [Finite α] [Finite β]
    {L : Language α} {h : Language.Hom β α}
    (hL : L ∈ et0lFinIdxFamily.mem α) (hh : IsWeakCoding h) :
    L.preimage h ∈ et0lFinIdxFamily.mem β := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  rcases mem_et0lFinIdxFamily_iff.mp hL with ⟨N, T, _, _, G, hfin, rfl⟩
  rcases ET0LSystem.isFiniteIndex_iff.mp hfin with ⟨k, hk⟩
  have hk' : ∀ w ∈ G.lang, G.DerivIdx k G.start (w.map Sum.inr) :=
    ET0LSystem.hasIndex_iff.mp hk
  let _ : Fintype N := Fintype.ofFinite N
  let _ : Fintype T := Fintype.ofFinite T
  let G' := invWeakCodingET0L G h
  have hsound : ∀ {s₁ s₂ : List (InvNT G ⊕ β)}, G'.Deriv s₁ s₂ →
      G.Deriv (invProj h s₁) (invProj h s₂) := by
    intro s₁ s₂ hd
    induction hd with
    | refl _ => exact ET0LSystem.Deriv.refl _
    | @step tOpt s₁ s₂ s₃ hst _ ih =>
      cases tOpt with
      | none => rw [← invProj_tableStep_none hst]; exact ih
      | some t => exact ET0LSystem.Deriv.step (invProj_tableStep_some hst) ih
  have hcomp : ∀ w : List β, h w ∈ G.lang → G'.DerivIdx (2 * k + 1) G'.start (w.map Sum.inr) := by
    intro w hw
    obtain ⟨ts, tr, hT⟩ := ET0LDerivTree.of_derivIdx (hk' (h w) hw)
    have hc0 : et0lNTCount G.start ≤ k := by
      cases ts with
      | nil => exact hT
      | cons _ _ => exact hT.1
    obtain ⟨s₀', ha₀, hsteps₀⟩ :=
      unpack_emit_tree hh (Sum.inl ()) ts 0 (Nat.zero_le _) G.start rfl w (h w) tr rfl
    have h0_idx : G'.DerivIdx (2 * k + 1) G'.start s₀' :=
      (invStepNone_toDerivIdx hsteps₀).mono (by omega)
    exact h0_idx.trans (invWeakCodingET0L_complete_aux hh tr hT ha₀)
  have hlang : G'.lang = G.lang.preimage h := by
    ext w
    rw [ET0LSystem.mem_lang, Language.mem_preimage, ET0LSystem.mem_lang]
    constructor
    · intro hd
      have h1 := hsound hd
      have hstart : invProj (G := G) h G'.start = G.start := by
        simp [G', invWeakCodingET0L, invProj, invProjSym, invRhsOf]
      rwa [hstart, invProj_map_inr] at h1
    · intro hw
      exact (hcomp w (ET0LSystem.mem_lang.mpr hw)).toDeriv
  rw [mem_et0lFinIdxFamily_iff]
  refine ⟨InvNT G, Option T, inferInstance, inferInstance, G',
    ET0LSystem.isFiniteIndex_iff.mpr ⟨2 * k + 1, ET0LSystem.hasIndex_iff.mpr fun w hw => ?_⟩, hlang⟩
  rw [hlang, Language.mem_preimage] at hw
  exact hcomp w hw

/-- `et0lFinIdxFamily` is a full trio (Rozenberg–Vermeir 1978, `main.tex:460, 465`). -/
theorem isFullTrio_et0lFinIdxFamily : IsFullTrio et0lFinIdxFamily :=
  isFullTrio_of_weakCoding_interReg
    (fun hL _ => et0lFinIdx_hom hL _)
    (fun hL hg => et0lFinIdx_invWeakCoding hL hg)
    (fun hL hR => et0lFinIdx_interReg hL hR)

end InvWeakCoding

end Papers.arxiv_2212_01301
