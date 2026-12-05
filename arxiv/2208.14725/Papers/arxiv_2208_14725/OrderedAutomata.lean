module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Dassow, Bianca Truthe, "On the
   Generative Capacity of Contextual Grammars with Strictly Locally Testable Selection
   Languages", arXiv:2208.14725, https://arxiv.org/abs/2208.14725, DOI:
   https://doi.org/10.4204/EPTCS.367.5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14725.Defs

import CslibFrontier.Computability.Languages.RegularLanguage
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered Automata Inclusions (`DEF ⊆ ORD`, `SLT 1 ⊆ ORD`, `ORD ⊆ NC`, `SUF ⊆ PS`)

This module proves the automaton-theoretic inclusions in Figure 1 of Dassow and Truthe
(`arXiv:2208.14725`, `main.tex:467-568`):

- `def_subset_ord`: every definite language is accepted by an ordered DFA (reverse-lexicographic
  shift register on `Lex (Fin k → WithBot ↑U)`).
- `slt1_subset_ord`: every strictly locally 1-testable language is accepted by an 8-state
  ordered DFA (filling the omitted proof of the inclusion half of Lemma `l-ord`, `main.tex:488`).
- `ord_subset_nc`: every ordered language is non-counting (monotone iteration stabilization).
- `suf_subset_ps`: every regular suffix-closed language is power-separating (DFA pigeonhole).
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language

variable {α : Type*}

/-! ## Reverse-Lexicographic Shift Register for `DEF ⊆ ORD` -/

/-- Reverse-lexicographic vector of length `k` over `WithBot β`, where `⊥` pads missing
prefix positions and coordinate `0` stores the most recent input symbol. -/
private abbrev RevVec (k : ℕ) (β : Type*) := Lex (Fin k → WithBot β)

private def shiftLeftVec {k : ℕ} {β : Type*} (v : RevVec k β) (a : β) : RevVec k β :=
  toLex (fun i : Fin k ↦
    if h : i.1 = 0 then (a : WithBot β)
    else ofLex v ⟨i.1 - 1, by omega⟩)

private theorem monotone_shiftLeftVec {k : ℕ} {β : Type*} [LinearOrder β] (a : β) :
    Monotone (fun v : RevVec k β ↦ shiftLeftVec v a) := by
  intro u v huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_refl _
  · rcases hlt with ⟨i, hi_eq, hi_lt⟩
    by_cases hik : i.1 + 1 < k
    · apply le_of_lt
      refine ⟨⟨i.1 + 1, hik⟩, ?_, ?_⟩
      · intro j hj
        have hj' : j.1 < i.1 + 1 := hj
        change (if h : j.1 = 0 then (a : WithBot β) else ofLex u ⟨j.1 - 1, by omega⟩) =
          (if h : j.1 = 0 then (a : WithBot β) else ofLex v ⟨j.1 - 1, by omega⟩)
        split_ifs with h0
        · rfl
        · exact hi_eq ⟨j.1 - 1, by omega⟩ (by change j.1 - 1 < i.1; omega)
      · change (if h : i.1 + 1 = 0 then (a : WithBot β) else ofLex u ⟨i.1 + 1 - 1, by omega⟩) <
          (if h : i.1 + 1 = 0 then (a : WithBot β) else ofLex v ⟨i.1 + 1 - 1, by omega⟩)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
        exact hi_lt
    · have hEq : shiftLeftVec u a = shiftLeftVec v a := by
        apply toLex_inj.mpr
        funext j
        have hj' : j.1 < k := j.2
        split_ifs with h0
        · rfl
        · exact hi_eq ⟨j.1 - 1, by omega⟩ (by change j.1 - 1 < i.1; omega)
      exact le_of_eq hEq

/-- Inclusion `DEF ⊆ ORD` (`\cite{HolTru15-ncma}` in Figure 1): every definite language is
accepted by an ordered DFA via the reverse-lexicographic shift register. -/
theorem def_subset_ord : (DEF (α := α)) ⊆ ORD := by
  classical
  intro L hL
  rw [mem_def_iff] at hL
  rw [mem_ord_iff]
  rcases hL with ⟨U, hU⟩
  rcases isDefiniteOn_iff.mp hU with ⟨A, B, hA, hB, rfl⟩
  let L₀ : Language α :=
    (((A : Set (List α)) ∪ {w : List α | ∃ u ∈ alphabetStar U, ∃ b ∈ B, w = u ++ b} :
      Set (List α)) : Language α)
  let k : ℕ := (A ∪ B).sup List.length + 1
  have hkA : ∀ w ∈ A, w.length < k := fun w hw ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := List.length) (Finset.mem_union_left B hw))
  have hkB : ∀ w ∈ B, w.length < k := fun w hw ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := List.length) (Finset.mem_union_right A hw))
  have hOver : OverAlphabet U L₀ :=
    isDefiniteOn_overAlphabet (isDefiniteOn_iff.mpr ⟨A, B, hA, hB, rfl⟩)
  let e : (↑U) ≃ Fin (Fintype.card ↑U) := Fintype.equivFin (↑U)
  let enc (w : List ↑U) : RevVec k (Fin (Fintype.card ↑U)) :=
    toLex (fun i : Fin k ↦
      if h : i.1 < w.length then ((e (w[w.length - 1 - i.1]'(by omega))) : WithBot _) else ⊥)
  let M : DFA (↑U) (RevVec k (Fin (Fintype.card ↑U))) :=
    { step := fun v a ↦ shiftLeftVec v (e a)
      start := enc []
      accept := {v | ∃ w : List ↑U, enc w = v ∧ w.map Subtype.val ∈ L₀} }
  have heval : ∀ w : List ↑U, M.evalFrom M.start w = enc w := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
      rw [DFA.evalFrom_of_append, ih]
      change shiftLeftVec (enc w) (e a) = enc (w ++ [a])
      apply toLex_inj.mpr
      funext i
      dsimp only [shiftLeftVec, enc, ofLex_toLex]
      by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceDIte, List.length_append, List.length_singleton, Nat.zero_lt_succ,
          Nat.add_sub_cancel, Nat.sub_zero, List.getElem_append_right (le_refl _),
          Nat.sub_self, List.getElem_singleton]
      · simp only [h0, ↓reduceDIte, List.length_append, List.length_singleton]
        by_cases hi : i.1 - 1 < w.length
        · have hi' : i.1 < w.length + 1 := by omega
          simp only [hi, hi', ↓reduceDIte]
          congr 2
          rw [List.getElem_append_left (by omega)]
          congr 1
          omega
        · have hi' : ¬ i.1 < w.length + 1 := by omega
          simp only [hi, hi', ↓reduceDIte]
  have _ : Fintype (WithBot (Fin (Fintype.card ↑U))) := inferInstanceAs (Fintype (Option _))
  refine ⟨U, isOrderedOn_iff.mpr ⟨hOver, RevVec k (Fin (Fintype.card ↑U)),
    Fintype.ofEquiv _ toLex, inferInstance, M, fun a ↦ monotone_shiftLeftVec (e a), ?_⟩⟩
  ext w
  constructor
  · intro hw
    let u : List ↑U :=
      w.pmap (fun a ha ↦ ⟨a, ha⟩) (mem_alphabetStar.mp (overAlphabet_iff.mp hOver w hw))
    have hmap : u.map Subtype.val = w := by
      have haux : ∀ (l : List α) (hl : ∀ a ∈ l, a ∈ U),
          (l.pmap (fun a ha ↦ (⟨a, ha⟩ : ↑U)) hl).map Subtype.val = l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.pmap, List.map_cons]
          exact congrArg (List.cons x) (ih (fun a ha ↦ hl a (List.mem_cons_of_mem x ha)))
      exact haux w (mem_alphabetStar.mp (overAlphabet_iff.mp hOver w hw))
    refine ⟨u, ?_, hmap⟩
    change M.evalFrom M.start u ∈ M.accept
    rw [heval u]
    exact ⟨u, rfl, hmap ▸ hw⟩
  · rintro ⟨u, hu, rfl⟩
    change M.evalFrom M.start u ∈ M.accept at hu
    rw [heval u] at hu
    rcases hu with ⟨v, hvEq, hvL⟩
    have hcoord : ∀ i : Fin k,
        (if h : i.1 < v.length then
            ((e (v[v.length - 1 - i.1]'(by omega))) : WithBot (Fin (Fintype.card ↑U)))
          else ⊥) =
        (if h : i.1 < u.length then
            ((e (u[u.length - 1 - i.1]'(by omega))) : WithBot (Fin (Fintype.card ↑U)))
          else ⊥) :=
      fun i ↦ congrFun (toLex_inj.mp hvEq) i
    by_cases hlt : v.length < k
    · have hlenEq : v.length = u.length := by
        by_contra hne
        by_cases hvu : v.length < u.length
        · have h := hcoord ⟨v.length, hlt⟩
          simp [hvu] at h
        · have huv : u.length < v.length := by omega
          have h := hcoord ⟨u.length, by omega⟩
          simp [huv] at h
      have huvEq : v = u := by
        apply List.ext_getElem hlenEq
        intro j hj1 hj2
        have h := hcoord ⟨v.length - 1 - j, by omega⟩
        simp only [show v.length - 1 - j < v.length by omega, ↓reduceDIte,
          show v.length - 1 - j < u.length by omega, WithBot.coe_inj] at h
        have h' := e.injective h
        have hidx1 : v.length - 1 - (v.length - 1 - j) = j := by omega
        have hidx2 : u.length - 1 - (v.length - 1 - j) = j := by omega
        simpa [hidx1, hidx2] using h'
      exact huvEq ▸ hvL
    · have hvge : k ≤ v.length := Nat.le_of_not_lt hlt
      have huge : k ≤ u.length := by
        by_contra hult
        have h := hcoord ⟨u.length, by omega⟩
        simp [show u.length < v.length by omega] at h
      rcases hvL with hvA | ⟨p, hpU, b, hbB, hvEqb⟩
      · have hblt := hkA _ hvA
        simp only [List.length_map] at hblt
        omega
      · have hblt : b.length < k := hkB b hbB
        have hsuff : ∀ j (hj : j < b.length),
            (u.map Subtype.val)[u.length - b.length + j]'(by simp; omega) = b[j] := by
          intro j hj
          have hi : b.length - 1 - j < k := by omega
          have h := hcoord ⟨b.length - 1 - j, hi⟩
          simp only [show b.length - 1 - j < v.length by omega, ↓reduceDIte,
            show b.length - 1 - j < u.length by omega, WithBot.coe_inj] at h
          have hval := congrArg Subtype.val (e.injective h)
          have hvidx : v.length - 1 - (b.length - 1 - j) = v.length - b.length + j := by omega
          have huidx : u.length - 1 - (b.length - 1 - j) = u.length - b.length + j := by omega
          have hbv : (v.map Subtype.val)[v.length - b.length + j]'(by simp; omega) = b[j] := by
            have hplen : p.length = v.length - b.length := by
              have hlen := congrArg List.length hvEqb
              simp only [List.length_map, List.length_append] at hlen
              omega
            have hget : (p ++ b)[p.length + j]'(by simp; omega) = b[j] := by
              rw [List.getElem_append_right (Nat.le_add_right _ _)]
              simp
            simp [hvEqb, hplen]
          rw [List.getElem_map] at hbv ⊢
          rw [← hbv]
          simpa [hvidx, huidx] using hval.symm
        have hdropEq : (u.map Subtype.val).drop (u.length - b.length) = b := by
          apply List.ext_getElem
          · simp only [List.length_drop, List.length_map]; omega
          · intro j hj1 hj2
            rw [List.getElem_drop]
            exact hsuff j hj2
        refine Or.inr ⟨(u.map Subtype.val).take (u.length - b.length), ?_, b, hbB, ?_⟩
        · apply mem_alphabetStar.mpr
          intro a ha
          have ha' := List.mem_of_mem_take ha
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha'
          exact c.2
        · exact (List.take_append_drop (u.length - b.length) (u.map Subtype.val)).symm.trans
            (by rw [hdropEq])

/-! ## 8-State Ordered DFA for `SLT 1 ⊆ ORD` (Lemma `l-ord`) -/

/-- Inclusion half of **Lemma 2.6 (`l-ord`, `main.tex:488-491`)**: `SLT 1 ⊆ ORD`, proved via
an explicit 8-state ordered DFA (`Fin 8`) with `DeadLow < MidE < MidI < MidIE < FirstRej <
FirstAcc < S0 < DeadHigh`. -/
theorem slt1_subset_ord : (SLT (α := α) 1) ⊆ ORD := by
  classical
  intro L hL
  rw [mem_slt_iff] at hL
  rw [mem_ord_iff]
  rcases hL with ⟨U, hSLT⟩
  rcases isSLTOn_iff.mp hSLT with ⟨_, hOver, B, I, E, F, hB, hI, hE, hF, rfl⟩
  let L₀ := sltLanguage 1 (B : Set (List α)) (I : Set (List α))
    (E : Set (List α)) (F : Set (List α))
  let fStep (a : ↑U) : Fin 8 :=
    if [a.1] ∈ I then
      if [a.1] ∈ E then 3 else 2
    else
      if [a.1] ∈ E then 1 else 0
  let gStep (a : ↑U) : Fin 8 :=
    if [a.1] ∈ B then
      if [a.1] ∈ E then 5 else 4
    else
      7
  let stepFn (s : Fin 8) (a : ↑U) : Fin 8 :=
    if s.1 ≤ 1 then 0
    else if s.1 ≤ 5 then fStep a
    else if s.1 = 6 then gStep a
    else 7
  have hf_le : ∀ a : ↑U, (fStep a).1 ≤ 3 := by
    intro a; simp only [fStep]; split_ifs <;> decide
  have hg_ge : ∀ a : ↑U, 4 ≤ (gStep a).1 := by
    intro a; simp only [gStep]; split_ifs <;> decide
  have hmono : ∀ a : ↑U, Monotone (fun s : Fin 8 ↦ stepFn s a) := by
    intro a s t hst
    change (stepFn s a).1 ≤ (stepFn t a).1
    have hfl := hf_le a
    have hgg := hg_ge a
    have hle : s.1 ≤ t.1 := hst
    simp only [stepFn]
    split_ifs <;> omega
  let M : DFA (↑U) (Fin 8) :=
    { step := stepFn
      start := 6
      accept := {s : Fin 8 | (s = 6 ∧ ([] : List α) ∈ F) ∨ s = 5 ∨ s = 1 ∨ s = 3} }
  have hdeadLow : ∀ w : List ↑U, M.evalFrom 0 w = 0 := by
    intro w; induction w with | nil => rfl | cons a as ih => exact ih
  have hdeadHigh : ∀ w : List ↑U, M.evalFrom 7 w = 7 := by
    intro w; induction w with | nil => rfl | cons a as ih => exact ih
  have heval_nonempty : ∀ (a : ↑U) (w : List ↑U),
      M.evalFrom M.start (a :: w) ∈ M.accept ↔
        (a :: w).map Subtype.val ∈ L₀ := by
    intro a w
    cases w with
    | nil =>
      change gStep a ∈ M.accept ↔ [a.1] ∈ L₀
      rw [mem_sltLanguage_of_ge (show 1 ≤ ([a.1] : List α).length by simp)]
      simp only [List.take_succ_cons, List.take_zero, List.length_singleton, Nat.sub_self,
        List.drop_zero, M, gStep, Set.mem_ofPred_eq, Finset.mem_coe]
      constructor
      · intro hacc
        split_ifs at hacc with h1 h2
        · exact ⟨h1, fun j hj1 hj2 ↦ by omega, h2⟩
        · simp at hacc
        · simp at hacc
      · rintro ⟨h1, _, h2⟩
        simp [h1, h2]
    | cons b ws =>
      have hmid : ∀ (l : List ↑U) (last : ↑U),
          (M.evalFrom (gStep a) (l ++ [last]) = fStep last ∧
            ([a.1] ∈ B ∧ ∀ c ∈ l, [c.1] ∈ I)) ∨
          (M.evalFrom (gStep a) (l ++ [last]) = 7 ∧ [a.1] ∉ B) ∨
          (M.evalFrom (gStep a) (l ++ [last]) = 0 ∧ [a.1] ∈ B ∧ ∃ c ∈ l, [c.1] ∉ I) := by
        intro l
        induction l using List.reverseRecOn with
        | nil =>
          intro last
          by_cases haB : [a.1] ∈ B
          · left
            refine ⟨?_, haB, fun c hc ↦ False.elim (List.not_mem_nil hc)⟩
            have hgle : (gStep a).1 = 4 ∨ (gStep a).1 = 5 := by
              simp only [gStep, haB, ↓reduceIte]; split_ifs <;> decide
            change stepFn (gStep a) last = fStep last
            simp only [stepFn]
            rcases hgle with h | h <;> simp [h]
          · right; left
            have hg7 : gStep a = 7 := by simp [gStep, haB]
            refine ⟨?_, haB⟩
            change M.evalFrom (gStep a) [last] = 7
            rw [hg7]
            exact hdeadHigh [last]
        | append_singleton l x ih =>
          intro last
          have h1 := ih x
          rw [DFA.evalFrom_of_append]
          rcases h1 with ⟨heq, haB, hlI⟩ | ⟨heq, haB⟩ | ⟨heq, haB, c, hcl, hcI⟩
          · rw [heq]
            by_cases hxI : [x.1] ∈ I
            · left
              refine ⟨?_, haB, fun c hc ↦ ?_⟩
              · change stepFn (fStep x) last = fStep last
                have hfl : (fStep x).1 = 2 ∨ (fStep x).1 = 3 := by
                  simp only [fStep, hxI, ↓reduceIte]; split_ifs <;> decide
                simp only [stepFn]
                rcases hfl with h | h <;> simp [h]
              · rcases List.mem_append.mp hc with h | h
                · exact hlI c h
                · simp only [List.mem_singleton] at h; exact h ▸ hxI
            · right; right
              refine ⟨?_, haB, x, by simp, hxI⟩
              change stepFn (fStep x) last = 0
              have hfl : (fStep x).1 = 0 ∨ (fStep x).1 = 1 := by
                simp only [fStep, hxI, ↓reduceIte]; split_ifs <;> decide
              simp only [stepFn]
              rcases hfl with h | h <;> simp [h]
          · right; left
            rw [heq]
            exact ⟨hdeadHigh [last], haB⟩
          · right; right
            rw [heq]
            exact ⟨hdeadLow [last], haB, c, List.mem_append_left [x] hcl, hcI⟩
      have hne : b :: ws ≠ [] := List.cons_ne_nil b ws
      let l : List ↑U := (b :: ws).dropLast
      let last : ↑U := (b :: ws).getLast hne
      have hlEq : l ++ [last] = b :: ws := List.dropLast_append_getLast hne
      have hlen : 1 ≤ ((a :: (b :: ws)).map Subtype.val).length := by simp
      rw [mem_sltLanguage_of_ge hlen]
      change M.evalFrom (gStep a) (b :: ws) ∈ M.accept ↔ _
      rw [← hlEq]
      rcases hmid l last with ⟨heq, haB, hlI⟩ | ⟨heq, haB⟩ | ⟨heq, haB, c, hcl, hcI⟩
      · rw [heq]
        have hfAcc : fStep last ∈ M.accept ↔ [last.1] ∈ E := by
          simp only [M, fStep, Set.mem_ofPred_eq]
          by_cases hI : [last.1] ∈ I <;> by_cases hE : [last.1] ∈ E <;> simp [hI, hE]
        rw [hfAcc]
        constructor
        · intro hlastE
          refine ⟨by simpa using haB, ?_, ?_⟩
          · intro j hj1 hj2
            have hjm : j - 1 < l.length := by
              have hlen_eq : ((a :: (l ++ [last])).map Subtype.val).length = l.length + 2 := by
                simp
              rw [hlen_eq] at hj2
              omega
            have hdrop : (((a :: (l ++ [last])).map Subtype.val).drop j).take 1 =
                [(l[j - 1]'hjm).1] := by
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.map_cons, List.drop_succ_cons, List.map_append,
                  Nat.add_sub_cancel]
                rw [List.drop_append_of_le_length (by simp; omega)]
                have hget : (l.map Subtype.val).drop j' =
                    (l[j']'hjm).1 :: (l.map Subtype.val).drop (j' + 1) := by
                  rw [← List.cons_getElem_drop_succ (h := by simp; omega)]
                  simp
                rw [hget]
                rfl
            rw [hdrop]
            exact Finset.mem_coe.mpr (hlI _ (List.getElem_mem hjm))
          · have hlast : ((a :: (l ++ [last])).map Subtype.val).drop
                (((a :: (l ++ [last])).map Subtype.val).length - 1) = [last.1] := by
              have hlen1 : ((a :: (l ++ [last])).map Subtype.val).length - 1 =
                  (a.1 :: l.map Subtype.val).length := by simp
              rw [hlen1, List.map_cons, List.map_append, List.map_singleton]
              have hcons : a.1 :: (l.map Subtype.val ++ [last.1]) =
                  (a.1 :: l.map Subtype.val) ++ [last.1] := rfl
              rw [hcons, List.drop_left]
            rw [hlast]
            exact Finset.mem_coe.mpr hlastE
        · rintro ⟨_, _, hE_mem⟩
          have hlast : ((a :: (l ++ [last])).map Subtype.val).drop
              (((a :: (l ++ [last])).map Subtype.val).length - 1) = [last.1] := by
            have hlen1 : ((a :: (l ++ [last])).map Subtype.val).length - 1 =
                (a.1 :: l.map Subtype.val).length := by simp
            rw [hlen1, List.map_cons, List.map_append, List.map_singleton]
            have hcons : a.1 :: (l.map Subtype.val ++ [last.1]) =
                (a.1 :: l.map Subtype.val) ++ [last.1] := rfl
            rw [hcons, List.drop_left]
          rw [hlast] at hE_mem
          exact Finset.mem_coe.mp hE_mem
      · rw [heq]
        constructor
        · intro h7; simp [M] at h7
        · rintro ⟨hB_mem, _, _⟩
          exact False.elim (haB (by simpa using hB_mem))
      · rw [heq]
        constructor
        · intro h0; simp [M] at h0
        · rintro ⟨_, hI_mem, _⟩
          obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp hcl
          have hj1 : 1 ≤ j' + 1 := Nat.succ_le_succ (Nat.zero_le _)
          have hj2 : (j' + 1) + 1 < ((a :: (l ++ [last])).map Subtype.val).length := by
            simp; omega
          have hmem := hI_mem (j' + 1) hj1 hj2
          have hdrop : (((a :: (l ++ [last])).map Subtype.val).drop (j' + 1)).take 1 =
              [(l[j']'hj').1] := by
            simp only [List.map_cons, List.drop_succ_cons, List.map_append]
            rw [List.drop_append_of_le_length (by simp; omega)]
            have hget : (l.map Subtype.val).drop j' =
                (l[j']'hj').1 :: (l.map Subtype.val).drop (j' + 1) := by
              rw [← List.cons_getElem_drop_succ (h := by simp; omega)]
              simp
            rw [hget]
            rfl
          rw [hdrop] at hmem
          exact False.elim (hcI (Finset.mem_coe.mp hmem))
  refine ⟨U, isOrderedOn_iff.mpr ⟨hOver, Fin 8, inferInstance, inferInstance, M, hmono, ?_⟩⟩
  ext w
  constructor
  · intro hw
    let u : List ↑U :=
      w.pmap (fun a ha ↦ ⟨a, ha⟩) (mem_alphabetStar.mp (overAlphabet_iff.mp hOver w hw))
    have hmap : u.map Subtype.val = w := by
      have haux : ∀ (l : List α) (hl : ∀ a ∈ l, a ∈ U),
          (l.pmap (fun a ha ↦ (⟨a, ha⟩ : ↑U)) hl).map Subtype.val = l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.pmap, List.map_cons]
          exact congrArg (List.cons x) (ih (fun a ha ↦ hl a (List.mem_cons_of_mem x ha)))
      exact haux w (mem_alphabetStar.mp (overAlphabet_iff.mp hOver w hw))
    refine ⟨u, ?_, hmap⟩
    rcases hu_eq : u with _ | ⟨a, as⟩
    · have hw_nil : w = [] := by rw [← hmap, hu_eq]; rfl
      subst hw_nil
      have hwF : ([] : List α) ∈ F := by
        have := (mem_sltLanguage_of_lt (show ([] : List α).length < 1 by simp)).mp hw
        exact Finset.mem_coe.mp this
      change (6 : Fin 8) ∈ M.accept
      exact Or.inl ⟨rfl, hwF⟩
    · have hmap' : (a :: as).map Subtype.val = w := hu_eq ▸ hmap
      exact (heval_nonempty a as).mpr (hmap'.symm ▸ hw)
  · rintro ⟨u, hu, rfl⟩
    cases u with
    | nil =>
      have h6 : (6 : Fin 8) ∈ M.accept := hu
      have hFnil : ([] : List α) ∈ F := by
        simp only [M, Set.mem_ofPred_eq] at h6
        rcases h6 with ⟨_, h⟩ | h | h | h
        · exact h
        · simp at h
        · simp at h
        · simp at h
      exact (mem_sltLanguage_of_lt (show ([] : List α).length < 1 by simp)).mpr
        (Finset.mem_coe.mpr hFnil)
    | cons a as =>
      exact (heval_nonempty a as).mp hu

/-! ## `ORD ⊆ NC` and `SUF ⊆ PS` -/

private theorem monotone_iter_stabilizes {σ : Type*} [Fintype σ] [LinearOrder σ]
    {f : σ → σ} (hf : Monotone f) (s : σ) :
    f^[Fintype.card σ] s = f^[Fintype.card σ + 1] s := by
  have hstep_inc : s ≤ f s → ∀ n, f^[n] s ≤ f^[n + 1] s := by
    intro h n
    induction n with
    | zero => exact h
    | succ n ih =>
      simpa [Function.iterate_succ_apply'] using hf ih
  have hstep_dec : f s ≤ s → ∀ n, f^[n + 1] s ≤ f^[n] s := by
    intro h n
    induction n with
    | zero => exact h
    | succ n ih =>
      simpa [Function.iterate_succ_apply'] using hf ih
  have hmono_iter : ∀ n m : ℕ, n ≤ m → (s ≤ f s → f^[n] s ≤ f^[m] s) ∧
      (f s ≤ s → f^[m] s ≤ f^[n] s) := by
    intro n m hnm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    constructor
    · intro h
      induction d with
      | zero => simp
      | succ d ih => exact le_trans (ih (Nat.le_add_right n d)) (hstep_inc h (n + d))
    · intro h
      induction d with
      | zero => simp
      | succ d ih => exact le_trans (hstep_dec h (n + d)) (ih (Nat.le_add_right n d))
  have hex : ∃ i j : Fin (Fintype.card σ + 1), i < j ∧ f^[i.1] s = f^[j.1] s := by
    have hnotinj : ¬ Function.Injective (fun i : Fin (Fintype.card σ + 1) ↦ f^[i.1] s) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp at hcard
    rw [Function.not_injective_iff] at hnotinj
    rcases hnotinj with ⟨i, j, hij, hne⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, hij⟩
    · exact ⟨j, i, hgt, hij.symm⟩
  rcases hex with ⟨i, j, hij, hEq⟩
  have h1 : f^[i.1] s = f^[i.1 + 1] s := by
    rcases le_total s (f s) with hinc | hdec
    · apply le_antisymm
      · exact (hmono_iter i.1 (i.1 + 1) (Nat.le_succ _)).1 hinc
      · rw [hEq]
        exact (hmono_iter (i.1 + 1) j.1 hij).1 hinc
    · apply le_antisymm
      · rw [hEq]
        exact (hmono_iter (i.1 + 1) j.1 hij).2 hdec
      · exact (hmono_iter i.1 (i.1 + 1) (Nat.le_succ _)).2 hdec
  have hstab : ∀ d : ℕ, f^[i.1 + d] s = f^[i.1] s := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      calc
        f^[i.1 + (d + 1)] s = f (f^[i.1 + d] s) := by
          rw [← Nat.add_assoc, Function.iterate_succ_apply']
        _ = f (f^[i.1] s) := by rw [ih]
        _ = f^[i.1 + 1] s := (Function.iterate_succ_apply' f i.1 s).symm
        _ = f^[i.1] s := h1.symm
  have hi_le : i.1 ≤ Fintype.card σ := Nat.le_of_lt_succ i.2
  have hA : f^[Fintype.card σ] s = f^[i.1] s := by
    simpa [Nat.add_sub_of_le hi_le] using hstab (Fintype.card σ - i.1)
  have hB : f^[Fintype.card σ + 1] s = f^[i.1] s := by
    simpa [Nat.add_sub_of_le (Nat.le_succ_of_le hi_le)] using hstab (Fintype.card σ + 1 - i.1)
  rw [hA, hB]

theorem ord_subset_nc : (ORD (α := α)) ⊆ NC := by
  classical
  intro L hL
  rw [mem_ord_iff] at hL
  rw [mem_nc_iff]
  rcases hL with ⟨U, hOrd⟩
  rcases isOrderedOn_iff.mp hOrd with ⟨hOver, σ, hfin, hlin, M, hmono, rfl⟩
  have hreg : (Language.map Subtype.val M.accepts).IsRegular :=
    Cslib.Language.IsRegular.map Subtype.val ⟨σ, hfin, M, rfl⟩
  let N : ℕ := Fintype.card σ + 1
  refine ⟨U, isNonCountingOn_iff.mpr ⟨isRegularOn_iff.mpr ⟨hOver, hreg⟩, N, by omega,
    fun x y z ↦ ?_⟩⟩
  by_cases hxyz : x ∈ alphabetStar U ∧ y ∈ alphabetStar U ∧ z ∈ alphabetStar U
  · rcases hxyz with ⟨hxU, hyU, hzU⟩
    let lift (w : List α) (hw : w ∈ alphabetStar U) : List ↑U :=
      w.pmap (fun a ha ↦ ⟨a, ha⟩) (mem_alphabetStar.mp hw)
    have hlift_map : ∀ w hw, (lift w hw).map Subtype.val = w := by
      intro w hw
      have haux : ∀ (l : List α) (hl : ∀ a ∈ l, a ∈ U),
          (l.pmap (fun a ha ↦ (⟨a, ha⟩ : ↑U)) hl).map Subtype.val = l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a as ih =>
          simp only [List.pmap, List.map_cons]
          exact congrArg (List.cons a) (ih (fun c hc ↦ hl c (List.mem_cons_of_mem a hc)))
      exact haux w (mem_alphabetStar.mp hw)
    let xu := lift x hxU
    let yu := lift y hyU
    let zu := lift z hzU
    have hpow_map : ∀ n, (wordPow yu n).map Subtype.val = wordPow y n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [wordPow_succ, wordPow_succ, List.map_append, hlift_map y hyU, ih]
    have hmem_iff : ∀ u : List ↑U,
        u.map Subtype.val ∈ Language.map Subtype.val M.accepts ↔
          M.evalFrom M.start u ∈ M.accept := by
      intro u
      constructor
      · rintro ⟨v, hv, hvu⟩
        have hEq : v = u := List.map_injective_iff.mpr Subtype.val_injective hvu
        exact hEq ▸ hv
      · intro hu
        exact ⟨u, hu, rfl⟩
    have h1 : x ++ wordPow y N ++ z = (xu ++ wordPow yu N ++ zu).map Subtype.val := by
      rw [List.map_append, List.map_append, hlift_map x hxU, hpow_map N, hlift_map z hzU]
    have h2 : x ++ wordPow y (N + 1) ++ z = (xu ++ wordPow yu (N + 1) ++ zu).map Subtype.val := by
      rw [List.map_append, List.map_append, hlift_map x hxU, hpow_map (N + 1), hlift_map z hzU]
    rw [h1, h2, hmem_iff, hmem_iff]
    have hf_mono : Monotone (fun s : σ ↦ M.evalFrom s yu) := by
      clear h1 h2
      induction yu with
      | nil => exact fun _ _ h ↦ h
      | cons a as ih =>
        intro s t hst
        exact ih (hmono a hst)
    have heval_pow : ∀ (s : σ) (n : ℕ),
        M.evalFrom s (wordPow yu n) = (fun q ↦ M.evalFrom q yu)^[n] s := by
      intro s n
      induction n generalizing s with
      | zero => simp
      | succ n ih =>
        rw [wordPow_succ, DFA.evalFrom_of_append, ih, Function.iterate_succ_apply]
    have hstab := monotone_iter_stabilizes hf_mono (M.evalFrom M.start xu)
    have hstab' : (fun q ↦ M.evalFrom q yu)^[N] (M.evalFrom M.start xu) =
        (fun q ↦ M.evalFrom q yu)^[N + 1] (M.evalFrom M.start xu) := by
      change (fun q ↦ M.evalFrom q yu)^[Fintype.card σ + 1] (M.evalFrom M.start xu) =
        (fun q ↦ M.evalFrom q yu)^[Fintype.card σ + 2] (M.evalFrom M.start xu)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstab]
    simp only [DFA.evalFrom_of_append, heval_pow, hstab']
  · have hnot1 : x ++ wordPow y N ++ z ∉ Language.map Subtype.val M.accepts := by
      intro hmem
      have hU := overAlphabet_iff.mp hOver _ hmem
      rw [append_mem_alphabetStar, append_mem_alphabetStar] at hU
      apply hxyz
      refine ⟨hU.1.1, mem_alphabetStar.mpr (fun a ha ↦
        mem_alphabetStar.mp hU.1.2 a (mem_wordPow_iff.mpr ⟨by omega, ha⟩)), hU.2⟩
    have hnot2 : x ++ wordPow y (N + 1) ++ z ∉ Language.map Subtype.val M.accepts := by
      intro hmem
      have hU := overAlphabet_iff.mp hOver _ hmem
      rw [append_mem_alphabetStar, append_mem_alphabetStar] at hU
      apply hxyz
      refine ⟨hU.1.1, mem_alphabetStar.mpr (fun a ha ↦
        mem_alphabetStar.mp hU.1.2 a (mem_wordPow_iff.mpr ⟨by omega, ha⟩)), hU.2⟩
    exact iff_of_false hnot1 hnot2

/-- Inclusion `SUF ⊆ PS` (`\cite{HolTru15-ncma}` in Figure 1): by DFA pigeonhole and
suffix closure, any `x^N ∈ L` (`N = |σ| + 1`) can be pumped arbitrarily high and thus forces
`x^n ∈ L` for all `n`. -/
theorem suf_subset_ps : (SUF (α := α)) ⊆ PS := by
  classical
  intro L hL
  rw [mem_suf_iff] at hL
  rw [mem_ps_iff]
  rcases hL with ⟨U, hSuf⟩
  rcases isSuffixClosedOn_iff.mp hSuf with ⟨hRegOn, hsuf⟩
  rcases isRegularOn_iff.mp hRegOn with ⟨hOver, hreg⟩
  obtain ⟨σ, hfin, M, hM⟩ := hreg
  let N : ℕ := Fintype.card σ + 1
  refine ⟨U, isPowerSeparatingOn_iff.mpr ⟨isRegularOn_iff.mpr ⟨hOver, ⟨σ, hfin, M, hM⟩⟩,
    N, by omega, fun x ↦ ?_⟩⟩
  by_cases hxN : wordPow x N ∈ L
  · right
    intro n _
    have hnotinj : ¬ Function.Injective
        (fun i : Fin (Fintype.card σ + 1) ↦ M.evalFrom M.start (wordPow x i.1)) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp at hcard
    rw [Function.not_injective_iff] at hnotinj
    rcases hnotinj with ⟨i, j, hij, hne⟩
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hne.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)
    let d : ℕ := j.1 - i.1
    have hd : 1 ≤ d := by omega
    have hstep : ∀ t : ℕ, M.evalFrom M.start (wordPow x (i.1 + t * d)) =
        M.evalFrom M.start (wordPow x i.1) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hidx : i.1 + (t + 1) * d = (i.1 + t * d) + d := by ring
        rw [hidx, wordPow_add, DFA.evalFrom_of_append, ih, ← DFA.evalFrom_of_append,
          ← wordPow_add]
        have hjEq : i.1 + d = j.1 := by omega
        rw [hjEq]
        exact hij.symm
    have hbig : wordPow x (N + n * d) ∈ L := by
      rw [← hM]
      change M.evalFrom M.start (wordPow x (N + n * d)) ∈ M.accept
      have hiN : i.1 ≤ N := by omega
      have hsplit : N + n * d = (i.1 + n * d) + (N - i.1) := by omega
      rw [hsplit, wordPow_add, DFA.evalFrom_of_append, hstep n, ← DFA.evalFrom_of_append,
        ← wordPow_add, Nat.add_sub_of_le hiN]
      rw [← hM] at hxN
      exact hxN
    have hle : n ≤ N + n * d := by
      have : n ≤ n * d := Nat.le_mul_of_pos_right n (by omega)
      omega
    have hEq : wordPow x (N + n * d) = wordPow x (N + n * d - n) ++ wordPow x n := by
      rw [← wordPow_add, Nat.sub_add_cancel hle]
    exact hsuf _ _ (hEq ▸ hbig)
  · left
    intro n hn hmem
    have hEq : wordPow x n = wordPow x (n - N) ++ wordPow x N := by
      rw [← wordPow_add, Nat.sub_add_cancel hn]
    exact hxN (hsuf _ _ (hEq ▸ hmem))

end Papers.arxiv_2208_14725
