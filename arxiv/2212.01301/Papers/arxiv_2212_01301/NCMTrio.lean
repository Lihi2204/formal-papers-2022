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

public import Papers.arxiv_2212_01301.CounterMachines

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-!
# Full Trio Closure of `ncmFamily`

This module proves that the family `ncmFamily` of reversal-bounded multicounter languages is a
full trio: closed under intersection with regular languages (`ncmFamily_interReg`), arbitrary
homomorphisms (`ncmFamily_hom`), and inverse homomorphisms (`ncmFamily_invHom`).
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

/-- `ncmFamily` is closed under intersection with regular languages (DFA product). -/
theorem ncmFamily_interReg {α : Type} [Finite α] {L R : Language α}
    (hL : L ∈ ncmFamily.mem α) (hR : R.IsRegular) :
    L ⊓ R ∈ ncmFamily.mem α := by
  rcases mem_ncmFamily_iff.mp hL with ⟨Q, hQ, k, M, rfl⟩
  obtain ⟨S, hS, dfa, hdfa⟩ := IsRegular.iff_dfa.mp hR
  let M' : NCM (Q × S) α k :=
    { revBound := M.revBound
      start := (M.start, dfa.start)
      accept := { qs | qs.1 ∈ M.accept ∧ qs.2 ∈ dfa.accept }
      Tr := fun qs inp z qs' ops =>
        M.Tr qs.1 inp z qs'.1 ops ∧
        match inp with
        | none => qs'.2 = qs.2
        | some a => qs'.2 = dfa.tr qs.2 a }
  have hiff : ∀ (w : List α) (c₁ c₂ : NCMConfig Q k) (s₁ s₂ : S),
      M'.Steps ⟨(c₁.state, s₁), c₁.cnt, c₁.dir, c₁.rev⟩ w
          ⟨(c₂.state, s₂), c₂.cnt, c₂.dir, c₂.rev⟩ ↔
        M.Steps c₁ w c₂ ∧ dfa.mtr s₁ w = s₂ := by
    intro w c₁ c₂ s₁ s₂
    constructor
    · intro h
      generalize he1 :
        (⟨(c₁.state, s₁), c₁.cnt, c₁.dir, c₁.rev⟩ : NCMConfig (Q × S) k) = cfg₁ at h
      generalize he2 :
        (⟨(c₂.state, s₂), c₂.cnt, c₂.dir, c₂.rev⟩ : NCMConfig (Q × S) k) = cfg₂ at h
      induction h generalizing c₁ c₂ s₁ s₂ with
      | refl _ =>
        have hEq := he1.trans he2.symm
        cases c₁; cases c₂
        simp only [NCMConfig.mk.injEq, Prod.mk.injEq] at hEq
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := hEq
        exact ⟨.refl _, FLTS.mtr_nil_eq⟩
      | @step cfg₁' cmid cend inp w' h1 h2 ih =>
        subst he1; subst he2
        rcases h1 with ⟨ops, ⟨htrM, htrS⟩, hops⟩
        let cm : NCMConfig Q k := ⟨cmid.state.1, cmid.cnt, cmid.dir, cmid.rev⟩
        obtain ⟨hM, hS⟩ := ih cm c₂ cmid.state.2 s₂ (by cases cmid; rfl) rfl
        refine ⟨.step ⟨ops, htrM, hops⟩ hM, ?_⟩
        cases inp with
        | none => simpa [htrS] using hS
        | some a =>
          rw [Option.toList_some, FLTS.mtr_append_eq]
          have h1' : dfa.mtr s₁ [a] = dfa.tr s₁ a := by simp [FLTS.mtr]
          rw [h1', ← htrS]; exact hS
    · rintro ⟨hM, hS⟩
      induction hM generalizing s₁ with
      | refl c =>
        rw [FLTS.mtr_nil_eq] at hS; subst hS; exact .refl _
      | @step c₁ c_m c₂ inp w' h1 _ ih =>
        rcases h1 with ⟨ops, htrM, hops⟩
        cases inp with
        | none =>
          have hstep' : M'.Step ⟨(c₁.state, s₁), c₁.cnt, c₁.dir, c₁.rev⟩ none
              ⟨(c_m.state, s₁), c_m.cnt, c_m.dir, c_m.rev⟩ :=
            ⟨ops, ⟨htrM, rfl⟩, hops⟩
          exact .step hstep' (ih s₁ hS)
        | some a =>
          rw [Option.toList_some, FLTS.mtr_append_eq] at hS
          have h1' : dfa.mtr s₁ [a] = dfa.tr s₁ a := by simp [FLTS.mtr]
          rw [h1'] at hS
          have hstep' : M'.Step ⟨(c₁.state, s₁), c₁.cnt, c₁.dir, c₁.rev⟩ (some a)
              ⟨(c_m.state, dfa.tr s₁ a), c_m.cnt, c_m.dir, c_m.rev⟩ :=
            ⟨ops, ⟨htrM, rfl⟩, hops⟩
          exact .step hstep' (ih (dfa.tr s₁ a) hS)
  refine mem_ncmFamily_iff.mpr ⟨Q × S, inferInstance, k, M', ?_⟩
  ext w
  rw [← hdfa]
  change (w ∈ M.language ∧ dfa.mtr dfa.start w ∈ dfa.accept) ↔ w ∈ M'.language
  rw [NCM.mem_language_iff, NCM.mem_language_iff]
  constructor
  · rintro ⟨⟨c, hst, hacc⟩, hdfa_acc⟩
    refine ⟨⟨(c.state, dfa.mtr dfa.start w), c.cnt, c.dir, c.rev⟩, ?_, hacc, hdfa_acc⟩
    exact (hiff w M.initConfig c dfa.start (dfa.mtr dfa.start w)).mpr ⟨hst, rfl⟩
  · rintro ⟨c, hst, haccM, haccS⟩
    let c₀ : NCMConfig Q k := ⟨c.state.1, c.cnt, c.dir, c.rev⟩
    have hc : (⟨(c₀.state, c.state.2), c₀.cnt, c₀.dir, c₀.rev⟩ : NCMConfig (Q × S) k) = c := by
      cases c; rfl
    obtain ⟨hM, hS⟩ := (hiff w M.initConfig c₀ dfa.start c.state.2).mp (hc.symm ▸ hst)
    exact ⟨⟨c₀, hM, haccM⟩, hS ▸ haccS⟩

/-- `ncmFamily` is closed under arbitrary language homomorphisms. -/
theorem ncmFamily_hom : IsHomClosed ncmFamily := by
  rw [isHomClosed_iff]
  intro α β _ _ L hL h
  rcases mem_ncmFamily_iff.mp hL with ⟨Q, hQ, k, M, rfl⟩
  let Buf : Type := Option ((a : α) × Fin (h [a]).length)
  have : Finite Buf := inferInstance
  let nextBuf (a : α) (j : Fin (h [a]).length) : Buf :=
    if hlt : j.1 + 1 < (h [a]).length then some ⟨a, ⟨j.1 + 1, hlt⟩⟩ else none
  let M' : NCM (Q × Buf) β k :=
    { revBound := M.revBound
      start := (M.start, none)
      accept := { s | s.1 ∈ M.accept ∧ s.2 = none }
      Tr := fun s inp z s' ops =>
        match s.2 with
        | none =>
            (inp = none ∧ s'.2 = none ∧ M.Tr s.1 none z s'.1 ops) ∨
            (∃ a : α, h [a] = [] ∧ inp = none ∧ s'.2 = none ∧ M.Tr s.1 (some a) z s'.1 ops) ∨
            (∃ (a : α) (hpos : 0 < (h [a]).length),
              inp = some ((h [a])[0]'hpos) ∧
              s'.2 = nextBuf a ⟨0, hpos⟩ ∧
              M.Tr s.1 (some a) z s'.1 ops)
        | some ⟨a, j⟩ =>
            s'.1 = s.1 ∧ inp = some ((h [a])[j]) ∧ s'.2 = nextBuf a j ∧ ops = fun _ => .stay }
  have hbuf_drain : ∀ (a : α) (j : Fin (h [a]).length) (c : NCMConfig Q k),
      (∀ i, c.rev i ≤ M.revBound) →
      M'.Steps ⟨(c.state, some ⟨a, j⟩), c.cnt, c.dir, c.rev⟩ ((h [a]).drop j.1)
        ⟨(c.state, none), c.cnt, c.dir, c.rev⟩ := by
    intro a j c hrev
    have haux : ∀ (rem : ℕ) (j : Fin (h [a]).length), (h [a]).length - j.1 = rem →
        M'.Steps ⟨(c.state, some ⟨a, j⟩), c.cnt, c.dir, c.rev⟩ ((h [a]).drop j.1)
          ⟨(c.state, none), c.cnt, c.dir, c.rev⟩ := by
      intro rem
      induction rem with
      | zero => intro j hj; omega
      | succ rem ih =>
        intro j hj
        have hdrop : (h [a]).drop j.1 = (h [a])[j] :: (h [a]).drop (j.1 + 1) :=
          (List.cons_getElem_drop_succ (h := j.2)).symm
        rw [hdrop]
        have hstep : M'.Step ⟨(c.state, some ⟨a, j⟩), c.cnt, c.dir, c.rev⟩ (some (h [a])[j])
            ⟨(c.state, nextBuf a j), c.cnt, c.dir, c.rev⟩ :=
          ⟨fun _ => .stay, ⟨rfl, rfl, rfl, rfl⟩, fun i => ⟨rfl, rfl, hrev i⟩⟩
        by_cases hlt : j.1 + 1 < (h [a]).length
        · have hnb : nextBuf a j = some ⟨a, ⟨j.1 + 1, hlt⟩⟩ := by simp [nextBuf, hlt]
          rw [hnb] at hstep
          exact .step hstep (ih ⟨j.1 + 1, hlt⟩ (by dsimp only; omega))
        · have hnb : nextBuf a j = none := by simp [nextBuf, hlt]
          have hd0 : (h [a]).drop (j.1 + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
          rw [hnb] at hstep; rw [hd0]
          exact .step hstep (.refl _)
    exact haux ((h [a]).length - j.1) j rfl
  have hcomp : ∀ {c₁ c₂ : NCMConfig Q k} {w : List α},
      M.Steps c₁ w c₂ →
      M'.Steps ⟨(c₁.state, none), c₁.cnt, c₁.dir, c₁.rev⟩ (h w)
        ⟨(c₂.state, none), c₂.cnt, c₂.dir, c₂.rev⟩ := by
    intro c₁ c₂ w hst
    induction hst with
    | refl c => rw [Language.Hom.map_nil]; exact .refl _
    | @step c₁ c_m c₂ inp w' h1 _ ih =>
      rcases h1 with ⟨ops, htr, hops⟩
      cases inp with
      | none =>
        have hstep1 : M'.Step ⟨(c₁.state, none), c₁.cnt, c₁.dir, c₁.rev⟩ none
            ⟨(c_m.state, none), c_m.cnt, c_m.dir, c_m.rev⟩ :=
          ⟨ops, Or.inl ⟨rfl, rfl, htr⟩, hops⟩
        exact .step hstep1 ih
      | some a =>
        rw [Option.toList_some, List.singleton_append, Language.Hom.map_cons]
        by_cases hnil : h [a] = []
        · rw [hnil, List.nil_append]
          have hstep1 : M'.Step ⟨(c₁.state, none), c₁.cnt, c₁.dir, c₁.rev⟩ none
              ⟨(c_m.state, none), c_m.cnt, c_m.dir, c_m.rev⟩ :=
            ⟨ops, Or.inr (Or.inl ⟨a, hnil, rfl, rfl, htr⟩), hops⟩
          exact .step hstep1 ih
        · have hpos : 0 < (h [a]).length := List.length_pos_of_ne_nil hnil
          have hcons : h [a] = (h [a])[0]'hpos :: (h [a]).drop 1 := by
            simpa using (List.cons_getElem_drop_succ (l := h [a]) (n := 0) (h := hpos)).symm
          have hstep1 : M'.Step ⟨(c₁.state, none), c₁.cnt, c₁.dir, c₁.rev⟩
              (some ((h [a])[0]'hpos))
              ⟨(c_m.state, nextBuf a ⟨0, hpos⟩), c_m.cnt, c_m.dir, c_m.rev⟩ :=
            ⟨ops, Or.inr (Or.inr ⟨a, hpos, rfl, rfl, htr⟩), hops⟩
          rw [hcons, List.cons_append]
          by_cases hlt1 : 1 < (h [a]).length
          · have hnb : nextBuf a ⟨0, hpos⟩ = some ⟨a, ⟨1, hlt1⟩⟩ := by simp [nextBuf, hlt1]
            rw [hnb] at hstep1
            have hdrain := hbuf_drain a ⟨1, hlt1⟩ c_m (fun i => (hops i).2.2)
            exact .step hstep1 (hdrain.trans ih)
          · have hnb : nextBuf a ⟨0, hpos⟩ = none := by simp [nextBuf, hlt1]
            have hd1 : (h [a]).drop 1 = [] := List.drop_eq_nil_iff.mpr (by omega)
            rw [hnb] at hstep1; rw [hd1, List.nil_append]
            exact .step hstep1 ih
  have hsound : ∀ {cfg₁ cfg₂ : NCMConfig (Q × Buf) k} {u : List β},
      M'.Steps cfg₁ u cfg₂ → cfg₂.state.2 = none →
      match cfg₁.state.2 with
      | none =>
          ∃ w : List α, h w = u ∧
            M.Steps ⟨cfg₁.state.1, cfg₁.cnt, cfg₁.dir, cfg₁.rev⟩ w
              ⟨cfg₂.state.1, cfg₂.cnt, cfg₂.dir, cfg₂.rev⟩
      | some ⟨a, j⟩ =>
          ∃ u' : List β, u = (h [a]).drop j.1 ++ u' ∧
            ∃ w : List α, h w = u' ∧
              M.Steps ⟨cfg₁.state.1, cfg₁.cnt, cfg₁.dir, cfg₁.rev⟩ w
                ⟨cfg₂.state.1, cfg₂.cnt, cfg₂.dir, cfg₂.rev⟩ := by
    intro cfg₁ cfg₂ u hst
    induction hst with
    | refl c =>
      intro h2
      rw [h2]
      exact ⟨[], by simp, .refl _⟩
    | @step cfg₁ cfg_m cfg₂ inp u' h1 _ ih =>
      intro h2
      have hih := ih h2
      rcases h1 with ⟨ops, htr, hops⟩
      cases hb1 : cfg₁.state.2 with
      | none =>
        simp only [M', hb1] at htr
        rcases htr with ⟨rfl, hbm, hMtr⟩ | ⟨a, hnil, rfl, hbm, hMtr⟩ |
          ⟨a, hpos, rfl, hbm, hMtr⟩
        · rw [hbm] at hih
          rcases hih with ⟨w, rfl, hw⟩
          exact ⟨w, by simp, .step (inp := none) ⟨ops, hMtr, hops⟩ hw⟩
        · rw [hbm] at hih
          rcases hih with ⟨w, rfl, hw⟩
          refine ⟨a :: w, ?_, .step (inp := some a) ⟨ops, hMtr, hops⟩ hw⟩
          rw [Language.Hom.map_cons, hnil, List.nil_append]; simp
        · rw [hbm] at hih
          have hcons : h [a] = (h [a])[0]'hpos :: (h [a]).drop 1 := by
            simpa using (List.cons_getElem_drop_succ (l := h [a]) (n := 0) (h := hpos)).symm
          by_cases hlt1 : 1 < (h [a]).length
          · have hnb : nextBuf a ⟨0, hpos⟩ = some ⟨a, ⟨1, hlt1⟩⟩ := by simp [nextBuf, hlt1]
            rw [hnb] at hih
            rcases hih with ⟨u'', hu', w, rfl, hw⟩
            refine ⟨a :: w, ?_, .step (inp := some a) ⟨ops, hMtr, hops⟩ hw⟩
            rw [Language.Hom.map_cons, hu', Option.toList_some, List.singleton_append]
            exact congrArg (· ++ h w) hcons
          · have hnb : nextBuf a ⟨0, hpos⟩ = none := by simp [nextBuf, hlt1]
            have hd1 : (h [a]).drop 1 = [] := List.drop_eq_nil_iff.mpr (by omega)
            rw [hnb] at hih
            rcases hih with ⟨w, rfl, hw⟩
            refine ⟨a :: w, ?_, .step (inp := some a) ⟨ops, hMtr, hops⟩ hw⟩
            rw [Language.Hom.map_cons, Option.toList_some, List.singleton_append]
            have hsingle : h [a] = [(h [a])[0]'hpos] := by rw [hd1] at hcons; exact hcons
            exact congrArg (· ++ h w) hsingle
      | some p =>
        rcases p with ⟨a, j⟩
        simp only [M', hb1] at htr
        rcases htr with ⟨hqm, rfl, hbm, rfl⟩
        have hdrop : (h [a]).drop j.1 = (h [a])[j] :: (h [a]).drop (j.1 + 1) :=
          (List.cons_getElem_drop_succ (h := j.2)).symm
        have hcfg_eq : (⟨cfg_m.state.1, cfg_m.cnt, cfg_m.dir, cfg_m.rev⟩ : NCMConfig Q k) =
            ⟨cfg₁.state.1, cfg₁.cnt, cfg₁.dir, cfg₁.rev⟩ := by
          ext i
          · exact hqm
          · exact (hops i).1
          · exact (Prod.mk.inj (hops i).2.1).1
          · exact (Prod.mk.inj (hops i).2.1).2
        rw [hbm] at hih
        by_cases hlt : j.1 + 1 < (h [a]).length
        · have hnb : nextBuf a j = some ⟨a, ⟨j.1 + 1, hlt⟩⟩ := by simp [nextBuf, hlt]
          rw [hnb] at hih
          rcases hih with ⟨u'', hu', w, rfl, hw⟩
          exact ⟨h w, by rw [hu', Option.toList_some, List.singleton_append, hdrop]; rfl,
            w, rfl, hcfg_eq ▸ hw⟩
        · have hnb : nextBuf a j = none := by simp [nextBuf, hlt]
          have hd0 : (h [a]).drop (j.1 + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
          rw [hnb] at hih
          rcases hih with ⟨w, rfl, hw⟩
          exact ⟨h w, by rw [Option.toList_some, List.singleton_append, hdrop, hd0]; rfl,
            w, rfl, hcfg_eq ▸ hw⟩
  refine mem_ncmFamily_iff.mpr ⟨Q × Buf, inferInstance, k, M', ?_⟩
  ext u
  rw [NCM.mem_language_iff]
  change (∃ w ∈ M.language, h w = u) ↔
    ∃ c : NCMConfig (Q × Buf) k, M'.Steps M'.initConfig u c ∧ c.state ∈ M'.accept
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases NCM.mem_language_iff.mp hw with ⟨c, hst, hacc⟩
    exact ⟨⟨(c.state, none), c.cnt, c.dir, c.rev⟩, hcomp hst, hacc, rfl⟩
  · rintro ⟨c, hst, hacc, hb⟩
    have hs := hsound hst hb
    simp only [NCM.initConfig_state, M'] at hs
    rcases hs with ⟨w, rfl, hw⟩
    exact ⟨w, NCM.mem_language_iff.mpr ⟨⟨c.state.1, c.cnt, c.dir, c.rev⟩, hw, hacc⟩, rfl⟩

/-- `ncmFamily` is closed under inverse language homomorphisms. -/
theorem ncmFamily_invHom {α β : Type} [Finite α] [Finite β] {L : Language β}
    (hL : L ∈ ncmFamily.mem β) (h : Language.Hom α β) :
    L.preimage h ∈ ncmFamily.mem α := by
  rcases mem_ncmFamily_iff.mp hL with ⟨Q, hQ, k, M, rfl⟩
  let Buf : Type := Option ((a : α) × Fin (h [a]).length)
  have : Finite Buf := inferInstance
  let nextBuf (a : α) (j : Fin (h [a]).length) : Buf :=
    if hlt : j.1 + 1 < (h [a]).length then some ⟨a, ⟨j.1 + 1, hlt⟩⟩ else none
  let M' : NCM (Q × Buf) α k :=
    { revBound := M.revBound
      start := (M.start, none)
      accept := { s | s.1 ∈ M.accept ∧ s.2 = none }
      Tr := fun s inp z s' ops =>
        match s.2 with
        | none =>
            (inp = none ∧ s'.2 = none ∧ M.Tr s.1 none z s'.1 ops) ∨
            (∃ a : α, inp = some a ∧ s'.1 = s.1 ∧ ops = (fun _ => .stay) ∧
              s'.2 = if hpos : 0 < (h [a]).length then some ⟨a, ⟨0, hpos⟩⟩ else none)
        | some ⟨a, j⟩ =>
            inp = none ∧
            ((s'.2 = some ⟨a, j⟩ ∧ M.Tr s.1 none z s'.1 ops) ∨
             (s'.2 = nextBuf a j ∧ M.Tr s.1 (some ((h [a])[j])) z s'.1 ops)) }
  have hnil_steps : ∀ {x₁ x₂ : NCMConfig Q k} {z : List β},
      M.Steps x₁ z x₂ → z = [] →
      M'.Steps ⟨(x₁.state, none), x₁.cnt, x₁.dir, x₁.rev⟩ []
        ⟨(x₂.state, none), x₂.cnt, x₂.dir, x₂.rev⟩ := by
    intro x₁ x₂ z hz
    induction hz with
    | refl _ => intro _; exact .refl _
    | @step x₁ x_m x₂ inpx zx hx1 _ ihx =>
      intro hzx
      cases inpx with
      | some _ => simp at hzx
      | none =>
        rcases hx1 with ⟨opsx, htrx, hopsx⟩
        have hstepx : M'.Step ⟨(x₁.state, none), x₁.cnt, x₁.dir, x₁.rev⟩ none
            ⟨(x_m.state, none), x_m.cnt, x_m.dir, x_m.rev⟩ :=
          ⟨opsx, Or.inl ⟨rfl, rfl, htrx⟩, hopsx⟩
        exact .step hstepx (ihx (by simpa using hzx))
  have hfeed : ∀ (a : α) (j : Fin (h [a]).length) (c₁ c₂ : NCMConfig Q k),
      M.Steps c₁ ((h [a]).drop j.1) c₂ →
      M'.Steps ⟨(c₁.state, some ⟨a, j⟩), c₁.cnt, c₁.dir, c₁.rev⟩ []
        ⟨(c₂.state, none), c₂.cnt, c₂.dir, c₂.rev⟩ := by
    intro a j c₁ c₂ hst
    have haux : ∀ (rem : ℕ) (j : Fin (h [a]).length) (c₁ c₂ : NCMConfig Q k) (v : List β),
        (h [a]).length - j.1 = rem → v = (h [a]).drop j.1 → M.Steps c₁ v c₂ →
        M'.Steps ⟨(c₁.state, some ⟨a, j⟩), c₁.cnt, c₁.dir, c₁.rev⟩ []
          ⟨(c₂.state, none), c₂.cnt, c₂.dir, c₂.rev⟩ := by
      intro rem
      induction rem with
      | zero => intro j _ _ _ hj; omega
      | succ rem ih =>
        intro j c₁ c₂ v hj hv hM
        induction hM generalizing j with
        | refl c =>
          have hne : (h [a]).drop j.1 ≠ [] := by
            intro hnil
            have := List.drop_eq_nil_iff.mp hnil
            omega
          exact absurd hv.symm hne
        | @step c₁ c_m c₂ inp v' h1 h2 ihM =>
          rcases h1 with ⟨ops, htr, hops⟩
          cases inp with
          | none =>
            have hstep' : M'.Step ⟨(c₁.state, some ⟨a, j⟩), c₁.cnt, c₁.dir, c₁.rev⟩ none
                ⟨(c_m.state, some ⟨a, j⟩), c_m.cnt, c_m.dir, c_m.rev⟩ :=
              ⟨ops, ⟨rfl, Or.inl ⟨rfl, htr⟩⟩, hops⟩
            exact .step hstep' (ihM j hj (by simpa using hv))
          | some b =>
            have hdrop : (h [a]).drop j.1 = (h [a])[j] :: (h [a]).drop (j.1 + 1) :=
              (List.cons_getElem_drop_succ (h := j.2)).symm
            rw [hdrop, Option.toList_some, List.singleton_append] at hv
            injection hv with hb hv'
            subst hb
            have hstep' : M'.Step ⟨(c₁.state, some ⟨a, j⟩), c₁.cnt, c₁.dir, c₁.rev⟩ none
                ⟨(c_m.state, nextBuf a j), c_m.cnt, c_m.dir, c_m.rev⟩ :=
              ⟨ops, ⟨rfl, Or.inr ⟨rfl, htr⟩⟩, hops⟩
            by_cases hlt : j.1 + 1 < (h [a]).length
            · have hnb : nextBuf a j = some ⟨a, ⟨j.1 + 1, hlt⟩⟩ := by simp [nextBuf, hlt]
              rw [hnb] at hstep'
              exact .step hstep' (ih ⟨j.1 + 1, hlt⟩ c_m c₂ v' (by dsimp only; omega) hv' h2)
            · have hnb : nextBuf a j = none := by simp [nextBuf, hlt]
              have hd0 : (h [a]).drop (j.1 + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
              rw [hd0] at hv'; subst hv'
              rw [hnb] at hstep'
              exact .step hstep' (hnil_steps h2 rfl)
    exact haux ((h [a]).length - j.1) j c₁ c₂ ((h [a]).drop j.1) rfl rfl hst
  have hsteps_split : ∀ {c₁ c₂ : NCMConfig Q k} {v₁ v₂ : List β},
      M.Steps c₁ (v₁ ++ v₂) c₂ →
      ∃ c_m : NCMConfig Q k, M.Steps c₁ v₁ c_m ∧ M.Steps c_m v₂ c₂ := by
    intro c₁ c₂ v₁ v₂ hM
    generalize hv : v₁ ++ v₂ = v at hM
    induction hM generalizing v₁ with
    | refl c =>
      rcases List.append_eq_nil_iff.mp hv with ⟨rfl, rfl⟩
      exact ⟨c, .refl _, .refl _⟩
    | @step c₁ c_m c₂ inp v' h1 h2 ih =>
      cases inp with
      | none =>
        have hv' : v₁ ++ v₂ = v' := by simpa using hv
        obtain ⟨c_mid, hL, hR⟩ := ih hv'
        exact ⟨c_mid, .step h1 hL, hR⟩
      | some b =>
        cases v₁ with
        | nil =>
          have hv' : v₂ = b :: v' := by simpa using hv
          exact ⟨c₁, .refl _, hv' ▸ .step h1 h2⟩
        | cons b' v₁' =>
          simp only [Option.toList_some, List.cons_append] at hv
          injection hv with hb hv'
          subst hb
          obtain ⟨c_mid, hL, hR⟩ := ih hv'
          exact ⟨c_mid, .step h1 hL, hR⟩
  have hcomp : ∀ (w : List α) (c₁ c₂ : NCMConfig Q k),
      (∀ i, c₁.rev i ≤ M.revBound) → M.Steps c₁ (h w) c₂ →
      M'.Steps ⟨(c₁.state, none), c₁.cnt, c₁.dir, c₁.rev⟩ w
        ⟨(c₂.state, none), c₂.cnt, c₂.dir, c₂.rev⟩ := by
    intro w
    induction w with
    | nil =>
      intro c₁ c₂ _ hM
      rw [Language.Hom.map_nil] at hM
      exact hnil_steps hM rfl
    | cons a w ih =>
      intro c₁ c₂ hrev1 hM
      rw [Language.Hom.map_cons] at hM
      obtain ⟨c_m, hMa, hMw⟩ := hsteps_split hM
      have hrev_m : ∀ i, c_m.rev i ≤ M.revBound := by
        have haux : ∀ {x₁ x₂ : NCMConfig Q k} {z : List β},
            M.Steps x₁ z x₂ → (∀ i, x₁.rev i ≤ M.revBound) → ∀ i, x₂.rev i ≤ M.revBound := by
          intro x₁ x₂ z hst
          induction hst with
          | refl _ => exact id
          | @step _ _ _ _ _ hx1 _ ihx =>
            intro _; rcases hx1 with ⟨_, _, hops⟩; exact ihx fun i => (hops i).2.2
        exact haux hMa hrev1
      by_cases hpos : 0 < (h [a]).length
      · have hstep_in : M'.Step ⟨(c₁.state, none), c₁.cnt, c₁.dir, c₁.rev⟩ (some a)
            ⟨(c₁.state, some ⟨a, ⟨0, hpos⟩⟩), c₁.cnt, c₁.dir, c₁.rev⟩ :=
          ⟨fun _ => .stay, Or.inr ⟨a, rfl, rfl, rfl, by simp [hpos]⟩, fun i => ⟨rfl, rfl, hrev1 i⟩⟩
        have hdrop0 : (h [a]).drop 0 = h [a] := rfl
        have hfeed_a := hfeed a ⟨0, hpos⟩ c₁ c_m (hdrop0.symm ▸ hMa)
        have hrest := ih c_m c₂ hrev_m hMw
        exact .step hstep_in (by simpa using hfeed_a.trans hrest)
      · have hnil : h [a] = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hstep_in : M'.Step ⟨(c₁.state, none), c₁.cnt, c₁.dir, c₁.rev⟩ (some a)
            ⟨(c₁.state, none), c₁.cnt, c₁.dir, c₁.rev⟩ :=
          ⟨fun _ => .stay, Or.inr ⟨a, rfl, rfl, rfl, by simp [hpos]⟩, fun i => ⟨rfl, rfl, hrev1 i⟩⟩
        rw [hnil, List.nil_append] at hM
        exact .step hstep_in (ih c₁ c₂ hrev1 hM)
  have hsound : ∀ {cfg₁ cfg₂ : NCMConfig (Q × Buf) k} {w : List α},
      M'.Steps cfg₁ w cfg₂ → cfg₂.state.2 = none →
      match cfg₁.state.2 with
      | none =>
          M.Steps ⟨cfg₁.state.1, cfg₁.cnt, cfg₁.dir, cfg₁.rev⟩ (h w)
            ⟨cfg₂.state.1, cfg₂.cnt, cfg₂.dir, cfg₂.rev⟩
      | some ⟨a, j⟩ =>
          M.Steps ⟨cfg₁.state.1, cfg₁.cnt, cfg₁.dir, cfg₁.rev⟩ ((h [a]).drop j.1 ++ h w)
            ⟨cfg₂.state.1, cfg₂.cnt, cfg₂.dir, cfg₂.rev⟩ := by
    intro cfg₁ cfg₂ w hst
    induction hst with
    | refl c => intro h2; rw [h2, Language.Hom.map_nil]; exact .refl _
    | @step cfg₁ cfg_m cfg₂ inp w' h1 _ ih =>
      intro h2
      have hih := ih h2
      rcases h1 with ⟨ops, htr, hops⟩
      cases hb1 : cfg₁.state.2 with
      | none =>
        simp only [M', hb1] at htr
        rcases htr with ⟨rfl, hbm, hMtr⟩ | ⟨a, rfl, hqm, rfl, hbm⟩
        · rw [hbm] at hih
          exact .step (inp := none) ⟨ops, hMtr, hops⟩ hih
        · have hcfg_eq : (⟨cfg_m.state.1, cfg_m.cnt, cfg_m.dir, cfg_m.rev⟩ : NCMConfig Q k) =
              ⟨cfg₁.state.1, cfg₁.cnt, cfg₁.dir, cfg₁.rev⟩ := by
            ext i
            · exact hqm
            · exact (hops i).1
            · exact (Prod.mk.inj (hops i).2.1).1
            · exact (Prod.mk.inj (hops i).2.1).2
          rw [Option.toList_some, List.singleton_append, Language.Hom.map_cons]
          by_cases hpos : 0 < (h [a]).length
          · simp only [hpos, ↓reduceDIte] at hbm
            rw [hbm] at hih
            simpa [hcfg_eq] using hih
          · simp only [hpos, ↓reduceDIte] at hbm
            have hnil : h [a] = [] := List.eq_nil_of_length_eq_zero (by omega)
            rw [hbm] at hih
            rw [hnil, List.nil_append]
            exact hcfg_eq ▸ hih
      | some p =>
        rcases p with ⟨a, j⟩
        simp only [M', hb1] at htr
        rcases htr with ⟨rfl, ⟨hbm, hMtr⟩ | ⟨hbm, hMtr⟩⟩
        · rw [hbm] at hih
          exact .step (inp := none) ⟨ops, hMtr, hops⟩ hih
        · rw [hbm] at hih
          have hdrop : (h [a]).drop j.1 = (h [a])[j] :: (h [a]).drop (j.1 + 1) :=
            (List.cons_getElem_drop_succ (h := j.2)).symm
          rw [Option.toList_none, List.nil_append]
          dsimp only
          rw [hdrop, List.cons_append]
          by_cases hlt : j.1 + 1 < (h [a]).length
          · have hnb : nextBuf a j = some ⟨a, ⟨j.1 + 1, hlt⟩⟩ := by simp [nextBuf, hlt]
            rw [hnb] at hih
            exact .step (inp := some ((h [a])[j])) ⟨ops, hMtr, hops⟩ hih
          · have hnb : nextBuf a j = none := by simp [nextBuf, hlt]
            rw [hnb] at hih
            have hd0 : (h [a]).drop (j.1 + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
            rw [hd0, List.nil_append]
            exact .step (inp := some ((h [a])[j])) ⟨ops, hMtr, hops⟩ hih
  refine mem_ncmFamily_iff.mpr ⟨Q × Buf, inferInstance, k, M', ?_⟩
  ext w
  rw [Language.mem_preimage, NCM.mem_language_iff, NCM.mem_language_iff]
  constructor
  · rintro ⟨c, hst, hacc⟩
    exact ⟨⟨(c.state, none), c.cnt, c.dir, c.rev⟩,
      hcomp w M.initConfig c (fun _ => Nat.zero_le _) hst, hacc, rfl⟩
  · rintro ⟨c, hst, hacc, hb⟩
    have hs := hsound hst hb
    simp only [NCM.initConfig_state, M'] at hs
    exact ⟨⟨c.state.1, c.cnt, c.dir, c.rev⟩, hs, hacc⟩

/-- `ncmFamily` is a full trio (closed under homomorphisms, inverse homomorphisms, and
intersection with regular languages). -/
theorem isFullTrio_ncmFamily : IsFullTrio ncmFamily :=
  ⟨ncmFamily_hom, fun hL h => ncmFamily_invHom hL h, fun hL hR => ncmFamily_interReg hL hR⟩

end Papers.arxiv_2212_01301
