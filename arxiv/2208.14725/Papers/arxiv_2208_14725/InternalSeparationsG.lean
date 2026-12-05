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

import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith

/-!
# Internal Contextual Grammars: Commutative vs. Power-Separating (Figure 3, Part G)

This module proves the upper-hierarchy separation `IC COMM \ IC PS ≠ ∅` needed for Figure 3
(`th-ic-struct-hier`, `main.tex:1165-1180`) of Dassow and Truthe (`arXiv:2208.14725`):

- `ic_comm_not_ps`: `∃ L, L ∈ IC COMM ∧ L ∉ IC PS`.
-/

public section

namespace Papers.arxiv_2208_14725

open Cslib.Language
open scoped Computability

variable {α : Type*}

private theorem wordPow_singleton_mem_alphabetStar {U : Finset α} {x : α} (hx : x ∈ U) (n : ℕ) :
    wordPow [x] n ∈ alphabetStar U := by
  rw [wordPow_singleton]
  exact mem_alphabetStar.mpr (fun z hz ↦ (List.mem_replicate.mp hz).2 ▸ hx)

/-- Helper: `{x^{2k} | k ≥ 0} = ({[x, x]}∗)`. -/
private theorem kstar_double_eq (x : α) :
    (({[x, x]} : Language α)∗) = {w : List α | ∃ k : ℕ, w = wordPow [x] (2 * k)} := by
  ext w
  simp only [Language.mem_kstar]
  constructor
  · rintro ⟨L, rfl, hL⟩
    induction L with
    | nil => exact ⟨0, by simp [wordPow_zero]⟩
    | cons u us ih =>
      have hu : u = [x, x] := hL u (List.mem_cons_self)
      obtain ⟨k, hk⟩ := ih (fun v hv ↦ hL v (List.mem_cons_of_mem _ hv))
      refine ⟨k + 1, ?_⟩
      rw [List.flatten_cons, hu, hk, show 2 * (k + 1) = 1 + 1 + 2 * k by omega,
        wordPow_add, wordPow_add, wordPow_one]
      simp
  · rintro ⟨k, rfl⟩
    refine ⟨List.replicate k [x, x], ?_, fun u hu ↦ (List.mem_replicate.mp hu).2⟩
    induction k with
    | zero => simp [wordPow_zero]
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, ← ih, show 2 * (k + 1) = 1 + 1 + 2 * k by omega,
        wordPow_add, wordPow_add, wordPow_one]
      simp

/-! ## `IC COMM \ IC PS ≠ ∅` -/

/-- Helper: `{a^{2n} | n ≥ 1} ∈ COMM`. -/
private theorem even_pos_mem_comm {V : Finset α} {a : α} (haV : a ∈ V) :
    IsCommutativeOn V ({w : List α | ∃ n : ℕ, 1 ≤ n ∧ w = wordPow [a] (2 * n)} : Language α) := by
  classical
  let S : Language α := {w : List α | ∃ n : ℕ, 1 ≤ n ∧ w = wordPow [a] (2 * n)}
  have hO : OverAlphabet V S := overAlphabet_iff.mpr (fun w hw ↦ by
    rcases hw with ⟨n, _, rfl⟩; exact wordPow_singleton_mem_alphabetStar haV (2 * n))
  have hEq : S = ({[a, a]} : Language α) * (({[a, a]} : Language α)∗) := by
    ext w
    rw [kstar_double_eq]
    constructor
    · rintro ⟨n, hn, rfl⟩
      refine ⟨[a, a], rfl, wordPow [a] (2 * (n - 1)), ⟨n - 1, rfl⟩, ?_⟩
      rw [show 2 * n = 1 + 1 + 2 * (n - 1) by omega, wordPow_add, wordPow_add, wordPow_one]; simp
    · rintro ⟨_, rfl, _, ⟨k, rfl⟩, rfl⟩
      refine ⟨k + 1, by omega, ?_⟩
      rw [show 2 * (k + 1) = 1 + 1 + 2 * k by omega, wordPow_add, wordPow_add, wordPow_one]; simp
  have hReg : S.IsRegular := by
    rw [hEq]
    exact Cslib.Language.IsRegular.mul (isRegular_singleton [a, a])
      (Cslib.Language.IsRegular.kstar (isRegular_singleton [a, a]))
  refine isCommutativeOn_iff.mpr ⟨isRegularOn_iff.mpr ⟨hO, hReg⟩, fun w1 w2 hperm hw1 ↦ ?_⟩
  rcases hw1 with ⟨n, hn, rfl⟩
  refine ⟨n, hn, ?_⟩
  rw [wordPow_singleton] at hperm ⊢
  exact List.perm_replicate.mp hperm.symm

/-- Helper: `{[x, y], [y, x]} ∈ COMM`. -/
private theorem pair_mem_comm {V : Finset α} {x y : α} (hxV : x ∈ V) (hyV : y ∈ V) :
    IsCommutativeOn V ({w : List α | w = [x, y] ∨ w = [y, x]} : Language α) := by
  classical
  have hO : OverAlphabet V ({w : List α | w = [x, y] ∨ w = [y, x]} : Language α) :=
    overAlphabet_iff.mpr (fun w hw ↦ by
      rcases hw with rfl | rfl <;>
        exact mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> first | exact hxV | exact hyV))
  have hFin : ({w : List α | w = [x, y] ∨ w = [y, x]} : Set (List α)).Finite :=
    (Set.finite_singleton [x, y]).union (Set.finite_singleton [y, x])
  refine isCommutativeOn_iff.mpr ⟨isRegularOn_iff.mpr ⟨hO, isRegular_of_finite hFin⟩,
    fun w1 w2 hperm hw1 ↦ ?_⟩
  have h2 : ∀ (p q : α), ([p, q] : List α).Perm w2 → w2 = [p, q] ∨ w2 = [q, p] := by
    intro p q hp
    have hlen : w2.length = 2 := hp.length_eq.symm
    match w2, hlen with
    | [u, v], _ =>
      by_cases hup : u = p
      · subst hup
        have hv : [q].Perm [v] := (List.perm_cons u).mp hp
        have hvq : v = q := by simpa using List.Perm.eq_singleton hv.symm
        exact Or.inl (by simp [hvq])
      · have huq : u = q := by
          have := hp.mem_iff.mpr List.mem_cons_self; simp at this
          exact this.resolve_left hup
        subst huq
        have hp2 : ([u, p] : List α).Perm [u, v] := (List.Perm.swap p u []).trans hp
        have hvp : v = p := by
          simpa using List.Perm.eq_singleton ((List.perm_cons u).mp hp2).symm
        exact Or.inr (by simp [hvp])
  rcases hw1 with rfl | rfl
  · exact h2 x y hperm
  · exact (h2 y x hperm).symm

/-- Helper: construct the commutative witness language for `IC COMM \ IC PS` along with its
two-branch invariant and generator families. -/
private theorem commNotPS_witness_lang [DecidableEq α] {a b c d e f : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    ∃ L : Language α, L ∈ IC COMM ∧
      (∀ w ∈ L,
        (d ∉ w → f ∉ w ∧ w.count a = w.count b ∧ w.count c = w.count e ∧
          ∀ m : ℕ, w = [c] ++ wordPow [a] m ++ [e] ++ wordPow [b] m → Even m) ∧
        (d ∈ w → w.count d = w.count a ∧
          ∃ u v : List α, w = u ++ [e] ++ v ∧ b ∉ u ∧ f ∉ u ∧ a ∉ v ∧ d ∉ v)) ∧
      (∀ n : ℕ, 1 ≤ n → wordPow [a] n ++ wordPow [b] n ∈ L) ∧
      (∀ n : ℕ, 1 ≤ n → [c] ++ wordPow [a] (2 * n) ++ [e] ++ wordPow [b] (2 * n) ∈ L) ∧
      (∀ m k : ℕ, 1 ≤ m →
        wordPow [d] m ++ wordPow [a] m ++ [e] ++ wordPow [b] k ++ [f] ∈ L) := by
  let V : Finset α := {a, b, c, d, e, f}
  have haV : a ∈ V := by simp [V]
  have hbV : b ∈ V := by simp [V]
  have hcV : c ∈ V := by simp [V]
  have hdV : d ∈ V := by simp [V]
  have heV : e ∈ V := by simp [V]
  have hfV : f ∈ V := by simp [V]
  let S1 : Language α := {w : List α | w = [a, b] ∨ w = [b, a]}
  let S2 : Language α := {w : List α | ∃ n : ℕ, 1 ≤ n ∧ w = wordPow [a] (2 * n)}
  let S3 : Language α := {w : List α | w = [d, a] ∨ w = [a, d]}
  let S4 : Language α := {[f]}
  let p1 : SelectionPair α := ⟨S1, [([a], [b])]⟩
  let p2 : SelectionPair α := ⟨S2, [([c], [e])]⟩
  let p3 : SelectionPair α := ⟨S3, [([d], [a])]⟩
  let p4 : SelectionPair α := ⟨S4, [([b], [])]⟩
  let G : ContextualGrammar α := ⟨V, [p1, p2, p3, p4], [[a, b], [d, a, e, f]]⟩
  have hS1 : IsCommutativeOn V S1 := pair_mem_comm haV hbV
  have hS2 : IsCommutativeOn V S2 := even_pos_mem_comm haV
  have hS3 : IsCommutativeOn V S3 := pair_mem_comm hdV haV
  have hS4 : IsCommutativeOn V S4 := by
    have hO : OverAlphabet V S4 := overAlphabet_iff.mpr (fun w hw ↦ by
      have : w = [f] := hw; subst this
      exact mem_alphabetStar.mpr (fun z hz ↦ by
        simp only [List.mem_singleton] at hz; exact hz ▸ hfV))
    refine isCommutativeOn_iff.mpr ⟨isRegularOn_iff.mpr ⟨hO, isRegular_singleton [f]⟩,
      fun w1 w2 hperm hw1 ↦ ?_⟩
    have : w1 = [f] := hw1; subst this
    exact List.Perm.eq_singleton hperm.symm
  have hValid : ValidGrammar COMM G := by
    rw [validGrammar_iff]
    refine ⟨fun w hw ↦ ?_, fun q hq ↦ ?_⟩
    · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;>
        exact mem_alphabetStar.mpr (fun z hz ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl <;>
            first | exact haV | exact hbV | exact hdV | exact heV | exact hfV)
    · simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · refine ⟨(isRegularOn_iff.mp (isCommutativeOn_iff.mp hS1).1).1, mem_comm_iff.mpr ⟨V, hS1⟩,
          fun ctx hctx ↦ ?_⟩
        simp only [p1, List.mem_singleton] at hctx; subst hctx
        exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ haV),
          mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ hbV)⟩
      · refine ⟨(isRegularOn_iff.mp (isCommutativeOn_iff.mp hS2).1).1, mem_comm_iff.mpr ⟨V, hS2⟩,
          fun ctx hctx ↦ ?_⟩
        simp only [p2, List.mem_singleton] at hctx; subst hctx
        exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ hcV),
          mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ heV)⟩
      · refine ⟨(isRegularOn_iff.mp (isCommutativeOn_iff.mp hS3).1).1, mem_comm_iff.mpr ⟨V, hS3⟩,
          fun ctx hctx ↦ ?_⟩
        simp only [p3, List.mem_singleton] at hctx; subst hctx
        exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ hdV),
          mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ haV)⟩
      · refine ⟨(isRegularOn_iff.mp (isCommutativeOn_iff.mp hS4).1).1, mem_comm_iff.mpr ⟨V, hS4⟩,
          fun ctx hctx ↦ ?_⟩
        simp only [p4, List.mem_singleton] at hctx; subst hctx
        exact ⟨mem_alphabetStar.mpr (fun z hz ↦ by
            simp only [List.mem_singleton] at hz; exact hz ▸ hbV),
          nil_mem_alphabetStar V⟩
  -- Core two-branch induction invariant on `intLanguage G`!
  have hInv : ∀ w ∈ intLanguage G,
      (d ∉ w → f ∉ w ∧ w.count a = w.count b ∧ w.count c = w.count e ∧
        ∀ m : ℕ, w = [c] ++ wordPow [a] m ++ [e] ++ wordPow [b] m → Even m) ∧
      (d ∈ w → w.count d = w.count a ∧
        ∃ u v : List α, w = u ++ [e] ++ v ∧ b ∉ u ∧ f ∉ u ∧ a ∉ v ∧ d ∉ v) := by
    apply intLanguage_induction
    · intro x hx
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · refine ⟨fun _ ↦ ⟨by simp [haf.symm, hbf.symm], by simp [hab, hab.symm],
            by simp [hac, hbc, hae, hbe], fun m hEq ↦ ?_⟩,
          fun hd ↦ by simp [had.symm, hbd.symm] at hd⟩
        have h0 := congrArg List.head? hEq
        simp only [List.head?_cons, List.cons_append, Option.some.injEq] at h0
        exact False.elim (hac h0)
      · refine ⟨fun hnd ↦ False.elim (hnd (by simp)), fun _ ↦ ⟨by simp [had, had.symm, hde.symm,
            hdf.symm, hae.symm, haf.symm], [d, a], [f], by simp, by simp [hbd, hab.symm],
            by simp [hdf.symm, haf.symm], by simp [haf], by simp [hdf]⟩⟩
    · intro x y _ hxI hstep
      rcases hxI with ⟨hI1, hI2⟩
      rw [intStep_iff] at hstep
      rcases hstep with ⟨x1, x2, x3, hxEq, q, hq, hx2S, ctx, hctx, rfl⟩
      have hcnt : ∀ z : α, (x1 ++ ctx.1 ++ x2 ++ ctx.2 ++ x3).count z =
          x.count z + ctx.1.count z + ctx.2.count z := fun z ↦ by
        have h1 := congrArg (List.count z) hxEq; simp only [List.count_append] at h1 ⊢; omega
      -- Split `x = u ++ [e] ++ v` (`b, f ∉ u`, `a, d ∉ v`) against `x = x1 ++ x2 ++ x3`
      -- when `e ∉ x2` (either `x2` is wholly inside `u`, or wholly inside `v`!).
      have hsplit_e : ∀ {u v : List α}, x = u ++ [e] ++ v → e ∉ x2 →
          (∃ u3 : List α, u = x1 ++ x2 ++ u3 ∧ x3 = u3 ++ [e] ++ v) ∨
          (∃ v1 : List α, v = v1 ++ x2 ++ x3 ∧ x1 = u ++ [e] ++ v1) := by
        intro u v hxuv hne2
        by_cases h1 : (x1 ++ x2).length ≤ u.length
        · left
          refine ⟨u.drop (x1 ++ x2).length, ?_, ?_⟩
          · have htk := congrArg (List.take (x1 ++ x2).length) (hxEq.symm.trans hxuv)
            rw [List.take_left, List.append_assoc u, List.take_append_of_le_length h1] at htk
            conv_lhs => rw [← List.take_append_drop (x1 ++ x2).length u, ← htk]
          · have hdr := congrArg (List.drop (x1 ++ x2).length) (hxEq.symm.trans hxuv)
            rw [List.drop_left, List.append_assoc u, List.drop_append_of_le_length h1] at hdr
            simpa [List.append_assoc] using hdr
        · right
          have hu_lt : u.length < x1.length := by
            by_contra hge
            have hidx : u.length - x1.length < x2.length := by
              simp only [List.length_append] at h1; omega
            have hge2 : x[u.length]'(by rw [hxuv]; simp) = e := by
              have hg := congrArg (fun l ↦ l[u.length]?)
                (show x = u ++ (e :: v) by simpa [List.append_assoc] using hxuv)
              rw [List.getElem?_eq_getElem (by rw [hxuv]; simp),
                List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
                Option.some.injEq] at hg
              exact hg
            have hg := congrArg (fun l ↦ l[u.length]?)
              (show x = x1 ++ (x2 ++ x3) by simpa [List.append_assoc] using hxEq)
            rw [List.getElem?_eq_getElem (by rw [hxuv]; simp), hge2,
              List.getElem?_append_right (by omega), List.getElem?_append_left hidx,
              List.getElem?_eq_getElem hidx, Option.some.injEq] at hg
            exact hne2 (hg ▸ List.getElem_mem hidx)
          refine ⟨x1.drop (u.length + 1), ?_, ?_⟩
          · have hdr := congrArg (List.drop (u.length + 1)) (hxuv.symm.trans hxEq)
            have hL : (u ++ [e] ++ v).drop (u.length + 1) = v := by
              rw [show u.length + 1 = (u ++ [e]).length by simp, List.drop_left]
            rw [hL, List.append_assoc x1, List.drop_append_of_le_length (by omega)] at hdr
            simpa [List.append_assoc] using hdr
          · have htk := congrArg (List.take (u.length + 1)) (hxuv.symm.trans hxEq)
            have hL : (u ++ [e] ++ v).take (u.length + 1) = u ++ [e] := by
              rw [show u.length + 1 = (u ++ [e]).length by simp, List.take_left]
            rw [hL, List.append_assoc x1, List.take_append_of_le_length (by omega)] at htk
            conv_lhs => rw [← List.take_append_drop (u.length + 1) x1, ← htk]
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · -- `p1`: `x2 ∈ {[a, b], [b, a]}`, `ctx = ([a], [b])`
        simp only [p1, List.mem_singleton] at hctx; subst hctx
        have hdx_iff : d ∈ x1 ++ [a] ++ x2 ++ [b] ++ x3 ↔ d ∈ x := by
          rw [hxEq]; simp [had.symm, hbd.symm]
        constructor
        · intro hnd
          have hndx : d ∉ x := fun h ↦ hnd (hdx_iff.mpr h)
          obtain ⟨hfx, habx, hcex, heven⟩ := hI1 hndx
          refine ⟨by rw [hxEq] at hfx; simpa [haf.symm, hbf.symm] using hfx,
            by rw [hcnt a, hcnt b]; simp [hab, hab.symm]; omega,
            by rw [hcnt c, hcnt e]; simpa [hac, hbc, hae, hbe] using hcex,
            fun m hEq ↦ ?_⟩
          -- If `x1 ++ [a] ++ x2 ++ [b] ++ x3 = [c] ++ a^m ++ [e] ++ b^m`, then
          -- `x2 ∈ {[a, b], [b, a]}` cannot be a factor since `e` separates `a` and `b`.
          exfalso
          have hnoAB : ∀ (u1 u2 : α), (u1 = a ∧ u2 = b ∨ u1 = b ∧ u2 = a) →
              ∀ p q : List α, [c] ++ wordPow [a] m ++ [e] ++ wordPow [b] m = p ++ [u1, u2] ++ q →
              False := by
            intro u1 u2 hu12 p' q' hE
            have hlt1 : p'.length < ([c] ++ wordPow [a] m ++ [e] ++ wordPow [b] m).length := by
              rw [hE]; simp
            have hlt2 : p'.length + 1 <
                ([c] ++ wordPow [a] m ++ [e] ++ wordPow [b] m).length := by rw [hE]; simp
            have h0 : ([c] ++ wordPow [a] m ++ [e] ++ wordPow [b] m)[p'.length]'hlt1 = u1 := by
              have hg := congrArg (fun l ↦ l[p'.length]?)
                (show [c] ++ wordPow [a] m ++ [e] ++ wordPow [b] m = p' ++ (u1 :: u2 :: q') by
                  simpa [List.append_assoc] using hE)
              rw [List.getElem?_eq_getElem hlt1, List.getElem?_append_right (le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hg
              exact hg
            have h1 : ([c] ++ wordPow [a] m ++ [e] ++ wordPow [b] m)[p'.length + 1]'hlt2 = u2 := by
              have hg := congrArg (fun l ↦ l[p'.length + 1]?)
                (show [c] ++ wordPow [a] m ++ [e] ++ wordPow [b] m = p' ++ (u1 :: u2 :: q') by
                  simpa [List.append_assoc] using hE)
              rw [List.getElem?_eq_getElem hlt2, List.getElem?_append_right (Nat.le_succ _),
                show p'.length + 1 - p'.length = 1 by omega, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.some.injEq] at hg
              exact hg
            have hw_at : ∀ i (hi : i < ([c] ++ wordPow [a] m ++ [e] ++ wordPow [b] m).length),
                ([c] ++ wordPow [a] m ++ [e] ++ wordPow [b] m)[i]'hi =
                  if i = 0 then c else if i < m + 1 then a else if i = m + 1 then e else b := by
              intro i hi
              by_cases hi0 : i = 0
              · subst hi0; simp
              · by_cases hi1 : i < m + 1
                · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
                    List.getElem_append_left (by simp [wordPow_singleton]; omega),
                    List.getElem_append_right (by simp; omega)]
                  simp [wordPow_singleton, hi0, hi1]
                · by_cases hi2 : i = m + 1
                  · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
                      List.getElem_append_right (by simp [wordPow_singleton]; omega)]
                    simp only [hi2, show m + 1 ≠ 0 by omega, lt_self_iff_false, ↓reduceIte,
                      List.length_append, List.length_singleton, wordPow_singleton,
                      List.length_replicate, show m + 1 - (1 + m) = 0 by omega,
                      List.getElem_cons_zero]
                  · rw [List.getElem_append_right (by simp [wordPow_singleton]; omega)]
                    simp [wordPow_singleton, hi0, hi1, hi2]
            rw [hw_at] at h0 h1
            rcases hu12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · split_ifs at h0 h1
              all_goals
                first
                | omega
                | exact hac h0.symm | exact hae h0.symm | exact hab h0.symm
                | exact hbe h1.symm | exact hab h1
            · split_ifs at h0 h1
              all_goals
                first
                | omega
                | exact hbc h0.symm | exact hbe h0.symm | exact hab h0
                | exact hab h1.symm
          rcases hx2S with rfl | rfl
          · exact hnoAB a b (Or.inl ⟨rfl, rfl⟩) (x1 ++ [a]) ([b] ++ x3)
              (by simpa [List.append_assoc] using hEq.symm)
          · exact hnoAB b a (Or.inr ⟨rfl, rfl⟩) (x1 ++ [a]) ([b] ++ x3)
              (by simpa [List.append_assoc] using hEq.symm)
        · -- `d ∈ y` ⇒ `d ∈ x`, so `x = u ++ [e] ++ v` with `b ∉ u` and `a ∉ v`: `p1` CANNOT fire!
          intro hdy
          exfalso
          obtain ⟨_, u, v, hxuv, hbu, _, hav, _⟩ := hI2 (hdx_iff.mp hdy)
          have hne2 : e ∉ x2 := by
            rcases hx2S with rfl | rfl <;> simp [hae.symm, hbe.symm]
          rcases hsplit_e hxuv hne2 with ⟨u3, rfl, _⟩ | ⟨v1, rfl, _⟩
          · exact hbu (by rcases hx2S with rfl | rfl <;> simp)
          · exact hav (by rcases hx2S with rfl | rfl <;> simp)
      · -- `p2`: `x2 = a^{2n}` (`n ≥ 1`), `ctx = ([c], [e])`
        simp only [p2, List.mem_singleton] at hctx; subst hctx
        rcases hx2S with ⟨n, hn, rfl⟩
        have hdx_iff : d ∈ x1 ++ [c] ++ wordPow [a] (2 * n) ++ [e] ++ x3 ↔ d ∈ x := by
          rw [hxEq]; simp [hcd.symm, hde]
        constructor
        · intro hnd
          have hndx : d ∉ x := fun h ↦ hnd (hdx_iff.mpr h)
          obtain ⟨hfx, habx, hcex, _⟩ := hI1 hndx
          refine ⟨by rw [hxEq] at hfx; simpa [hcf.symm, hef.symm] using hfx,
            by rw [hcnt a, hcnt b]; simpa [hac.symm, hae.symm, hbc.symm, hbe.symm] using habx,
            by rw [hcnt c, hcnt e]; simp [hce, hce.symm]; omega,
            fun m hEq ↦ ?_⟩
          -- Since `c` occurs at index `0` and `e` at index `m + 1` in `[c] ++ a^m ++ [e] ++ b^m`,
          -- `x1 = []` (as `w.count c = 1`), and `x2 = a^{2n}` spans `a^m` (as `w.count e = 1`),
          -- so `m = 2 * n`, which is EVEN!!
          have hcc_w : (x1 ++ [c] ++ wordPow [a] (2 * n) ++ [e] ++ x3).count c = 1 := by
            rw [hEq]; simp [wordPow_singleton, List.count_replicate, hac, hce.symm, hbc]
          have hce_w : (x1 ++ [c] ++ wordPow [a] (2 * n) ++ [e] ++ x3).count e = 1 := by
            rw [hEq]; simp [wordPow_singleton, List.count_replicate, hce, hae, hbe]
          have hc_x1 : c ∉ x1 := List.count_eq_zero.mp (by
            simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte]
              at hcc_w; omega)
          have hx1_nil : x1 = [] := by
            cases x1 with
            | nil => rfl
            | cons z zs =>
              exfalso
              have h0 := congrArg List.head? hEq
              simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h0
              exact hc_x1 (h0 ▸ List.mem_cons_self)
          subst hx1_nil
          have htw := congrArg (List.takeWhile (· ≠ e))
            (show [c] ++ wordPow [a] (2 * n) ++ [e] ++ x3 = [c] ++ wordPow [a] m ++ [e] ++
                wordPow [b] m by simpa [List.append_assoc] using hEq)
          have hL : ([c] ++ wordPow [a] (2 * n) ++ [e] ++ x3).takeWhile (· ≠ e) =
              [c] ++ wordPow [a] (2 * n) := by
            rw [List.append_assoc ([c] ++ wordPow [a] (2 * n)),
              List.takeWhile_append_of_pos (fun z hz ↦ by
                simp only [decide_eq_true_eq, List.mem_append, List.mem_singleton,
                  wordPow_singleton, List.mem_replicate] at hz ⊢
                rcases hz with rfl | ⟨_, rfl⟩
                · exact hce
                · exact hae)]
            simp
          have hR : ([c] ++ wordPow [a] m ++ [e] ++ wordPow [b] m).takeWhile (· ≠ e) =
              [c] ++ wordPow [a] m := by
            rw [List.append_assoc ([c] ++ wordPow [a] m),
              List.takeWhile_append_of_pos (fun z hz ↦ by
                simp only [decide_eq_true_eq, List.mem_append, List.mem_singleton,
                  wordPow_singleton, List.mem_replicate] at hz ⊢
                rcases hz with rfl | ⟨_, rfl⟩
                · exact hce
                · exact hae)]
            simp
          rw [hL, hR] at htw
          have hlen := congrArg List.length htw
          simp only [List.length_append, List.length_singleton, wordPow_singleton,
            List.length_replicate] at hlen
          exact ⟨n, by omega⟩
        · intro hdy
          obtain ⟨hdax, u, v, hxuv, hbu, hfu, hav, hdv⟩ := hI2 (hdx_iff.mp hdy)
          have hne2 : e ∉ wordPow [a] (2 * n) := by
            simp [wordPow_singleton, List.mem_replicate, hae.symm]
          have hne_v : ∀ v1 : List α, v ≠ v1 ++ wordPow [a] (2 * n) ++ x3 := by
            intro v1 hEq
            have : a ∈ v := by
              rw [hEq, show 2 * n = (2 * n - 1) + 1 by omega, wordPow_succ]; simp
            exact hav this
          rcases hsplit_e hxuv hne2 with ⟨u3, rfl, rfl⟩ | ⟨v1, hveq, _⟩
          · refine ⟨by rw [hcnt d, hcnt a]; simpa [hcd, hde.symm, hac.symm, hae.symm] using hdax,
              x1 ++ [c] ++ wordPow [a] (2 * n) ++ [e] ++ u3, v, by simp [List.append_assoc],
              fun hb ↦ ?_, fun hf ↦ ?_, hav, hdv⟩
            · simp only [List.mem_append, List.mem_singleton, wordPow_singleton,
                List.mem_replicate] at hb
              rcases hb with (((h | h) | ⟨_, h⟩) | h) | h
              · exact hbu (by simp [h])
              · exact hbc h
              · exact hab h.symm
              · exact hbe h
              · exact hbu (by simp [h])
            · simp only [List.mem_append, List.mem_singleton, wordPow_singleton,
                List.mem_replicate] at hf
              rcases hf with (((h | h) | ⟨_, h⟩) | h) | h
              · exact hfu (by simp [h])
              · exact hcf h.symm
              · exact haf h.symm
              · exact hef h.symm
              · exact hfu (by simp [h])
          · exact False.elim (hne_v v1 hveq)
      · -- `p3`: `x2 ∈ {[d, a], [a, d]}`, `ctx = ([d], [a])`
        simp only [p3, List.mem_singleton] at hctx; subst hctx
        have hd_y : d ∈ x1 ++ [d] ++ x2 ++ [a] ++ x3 := by simp
        have hd_x : d ∈ x := by rw [hxEq]; rcases hx2S with rfl | rfl <;> simp
        refine ⟨fun hnd ↦ False.elim (hnd hd_y), fun _ ↦ ?_⟩
        obtain ⟨hdax, u, v, hxuv, hbu, hfu, hav, hdv⟩ := hI2 hd_x
        have hne2 : e ∉ x2 := by rcases hx2S with rfl | rfl <;> simp [hde.symm, hae.symm]
        rcases hsplit_e hxuv hne2 with ⟨u3, rfl, rfl⟩ | ⟨v1, hveq, _⟩
        · refine ⟨by rw [hcnt d, hcnt a]; simp [had, had.symm]; omega,
            x1 ++ [d] ++ x2 ++ [a] ++ u3, v, by simp [List.append_assoc],
            fun hb ↦ ?_, fun hf ↦ ?_, hav, hdv⟩
          · simp only [List.mem_append, List.mem_singleton] at hb
            rcases hb with (((h | h) | h) | h) | h
            · exact hbu (by simp [h])
            · exact hbd h
            · exact hbu (by simp [h])
            · exact hab h.symm
            · exact hbu (by simp [h])
          · simp only [List.mem_append, List.mem_singleton] at hf
            rcases hf with (((h | h) | h) | h) | h
            · exact hfu (by simp [h])
            · exact hdf h.symm
            · exact hfu (by simp [h])
            · exact haf h.symm
            · exact hfu (by simp [h])
        · exfalso; exact hdv (by rw [hveq]; rcases hx2S with rfl | rfl <;> simp)
      · -- `p4`: `x2 = [f]`, `ctx = ([b], [])`
        simp only [p4, List.mem_singleton] at hctx; subst hctx
        have hx2f : x2 = [f] := hx2S; subst hx2f
        have hfx : f ∈ x := by rw [hxEq]; simp
        have hdx : d ∈ x := by
          by_contra hnd; exact (hI1 hnd).1 hfx
        have hdy : d ∈ x1 ++ [b] ++ [f] ++ [] ++ x3 := by
          rw [hxEq] at hdx
          simp only [List.mem_append, List.mem_singleton] at hdx ⊢
          rcases hdx with (h | h) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
          · exact False.elim (hdf h)
          · exact Or.inr h
        refine ⟨fun hnd ↦ False.elim (hnd hdy), fun _ ↦ ?_⟩
        obtain ⟨hdax, u, v, hxuv, hbu, hfu, hav, hdv⟩ := hI2 hdx
        have hne2 : e ∉ ([f] : List α) := by simp [hef]
        rcases hsplit_e hxuv hne2 with ⟨u3, hueq, _⟩ | ⟨v1, rfl, rfl⟩
        · exfalso; exact hfu (by rw [hueq]; simp)
        · refine ⟨by rw [hcnt d, hcnt a]; simpa [hbd, hab.symm] using hdax,
            u, v1 ++ [b] ++ [f] ++ [] ++ x3, by simp [List.append_assoc], hbu, hfu,
            fun ha ↦ ?_, fun hd ↦ ?_⟩
          · simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at ha
            rcases ha with ((h | h) | h) | h
            · exact hav (by simp [h])
            · exact hab h
            · exact haf h
            · exact hav (by simp [h])
          · simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hd
            rcases hd with ((h | h) | h) | h
            · exact hdv (by simp [h])
            · exact hbd h.symm
            · exact hdf h
            · exact hdv (by simp [h])
  -- Witness generators in `intLanguage G`:
  have hgen_ab : ∀ n : ℕ, 1 ≤ n → wordPow [a] n ++ wordPow [b] n ∈ intLanguage G := by
    intro n hn
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction r with
    | zero => exact axiom_mem_intLanguage (by simp [G])
    | succ r ih =>
      have hsp : wordPow [a] (1 + r) ++ wordPow [b] (1 + r) =
          wordPow [a] r ++ [a, b] ++ wordPow [b] r := by
        rw [Nat.add_comm 1 r, wordPow_succ_right [a], wordPow_succ [b]]; simp [List.append_assoc]
      have hrew : wordPow [a] (1 + (r + 1)) ++ wordPow [b] (1 + (r + 1)) =
          wordPow [a] r ++ [a] ++ [a, b] ++ [b] ++ wordPow [b] r := by
        rw [show 1 + (r + 1) = r + 1 + 1 by omega, wordPow_succ_right [a], wordPow_succ_right [a],
          wordPow_succ [b], wordPow_succ [b]]; simp [List.append_assoc]
      rw [hrew]
      exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [a] r, [a, b], wordPow [b] r,
        hsp, p1, by simp [G], Or.inl rfl, ([a], [b]), by simp [p1], rfl⟩)
  have hgen_ce : ∀ n : ℕ, 1 ≤ n →
      [c] ++ wordPow [a] (2 * n) ++ [e] ++ wordPow [b] (2 * n) ∈ intLanguage G := by
    intro n hn
    exact intStep_mem_intLanguage (hgen_ab (2 * n) (by omega)) (intStep_iff.mpr
      ⟨[], wordPow [a] (2 * n), wordPow [b] (2 * n), by simp, p2, by simp [G],
        ⟨n, hn, rfl⟩, ([c], [e]), by simp [p2], rfl⟩)
  have hgen_da : ∀ m k : ℕ, 1 ≤ m →
      wordPow [d] m ++ wordPow [a] m ++ [e] ++ wordPow [b] k ++ [f] ∈ intLanguage G := by
    intro m k hm
    have hm_part : wordPow [d] m ++ wordPow [a] m ++ [e, f] ∈ intLanguage G := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
      clear hm
      induction r with
      | zero => exact axiom_mem_intLanguage (by simp [G])
      | succ r ih =>
        have hsp : wordPow [d] (1 + r) ++ wordPow [a] (1 + r) ++ [e, f] =
            wordPow [d] r ++ [d, a] ++ (wordPow [a] r ++ [e, f]) := by
          rw [Nat.add_comm 1 r, wordPow_succ_right [d], wordPow_succ [a]]; simp [List.append_assoc]
        have hrew : wordPow [d] (1 + (r + 1)) ++ wordPow [a] (1 + (r + 1)) ++ [e, f] =
            wordPow [d] r ++ [d] ++ [d, a] ++ [a] ++ (wordPow [a] r ++ [e, f]) := by
          rw [show 1 + (r + 1) = r + 1 + 1 by omega, wordPow_succ_right [d],
            wordPow_succ_right [d], wordPow_succ [a], wordPow_succ [a]]; simp [List.append_assoc]
        rw [hrew]
        exact intStep_mem_intLanguage ih (intStep_iff.mpr ⟨wordPow [d] r, [d, a],
          wordPow [a] r ++ [e, f], hsp, p3, by simp [G], Or.inl rfl, ([d], [a]), by simp [p3], rfl⟩)
    induction k with
    | zero => simpa [wordPow_zero, List.append_assoc] using hm_part
    | succ k ih =>
      have hrew : wordPow [d] m ++ wordPow [a] m ++ [e] ++ wordPow [b] (k + 1) ++ [f] =
          (wordPow [d] m ++ wordPow [a] m ++ [e] ++ wordPow [b] k) ++ [b] ++ [f] ++ [] ++ [] := by
        rw [wordPow_succ_right [b]]; simp [List.append_assoc]
      rw [hrew]
      exact intStep_mem_intLanguage ih (intStep_iff.mpr
        ⟨wordPow [d] m ++ wordPow [a] m ++ [e] ++ wordPow [b] k, [f], [],
          by simp [List.append_assoc], p4, by simp [G], rfl, ([b], []), by simp [p4], rfl⟩)
  exact ⟨intLanguage G, mem_ic_iff.mpr ⟨G, hValid, rfl⟩, hInv, hgen_ab, hgen_ce, hgen_da⟩

/-- There exists a language in `IC COMM \ IC PS` (Figure 3, `main.tex:1165-1168`). -/
theorem ic_comm_not_ps {a b c d e f : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    ∃ L : Language α, L ∈ IC COMM ∧ L ∉ IC PS := by
  classical
  obtain ⟨L, hLcomm, hInv, hgen_ab, hgen_ce, hgen_da⟩ :=
    commNotPS_witness_lang hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
  refine ⟨L, hLcomm, ?_⟩
  -- `L ∉ IC PS`
  intro hPS
  rw [mem_ic_iff] at hPS
  rcases hPS with ⟨G', hValid', hEq'⟩
  rw [validGrammar_iff] at hValid'
  have hPSK : ∀ p : SelectionPair α, ∃ m : ℕ,
      p ∈ G'.rules → 1 ≤ m ∧ ∀ u : List α,
        (∀ n : ℕ, m ≤ n → wordPow u n ∉ p.selection) ∨
        (∀ n : ℕ, m ≤ n → wordPow u n ∈ p.selection) := by
    intro p
    by_cases hp : p ∈ G'.rules
    · obtain ⟨_, hOn⟩ := mem_ps_iff.mp (hValid'.2 p hp).2.1
      obtain ⟨_, m, hm, hps⟩ := isPowerSeparatingOn_iff.mp hOn
      exact ⟨m, fun _ ↦ ⟨hm, hps⟩⟩
    · exact ⟨1, fun h ↦ False.elim (hp h)⟩
  choose mFn hmFn using hPSK
  let K : ℕ := G'.rules.foldr (fun p m ↦ max (mFn p) m) 1
  have hleK : ∀ p ∈ G'.rules, mFn p ≤ K := fun p hp ↦ by
    have haux : ∀ l : List (SelectionPair α), p ∈ l →
        mFn p ≤ l.foldr (fun q m ↦ max (mFn q) m) 1 := by
      intro l hl
      induction l with
      | nil => simp at hl
      | cons q qs ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hl with rfl | hmem
        · exact le_max_left _ _
        · exact le_trans (ih hmem) (le_max_right _ _)
    exact haux G'.rules hp
  let M : ℕ := grammarMaxSize G' + K + 10
  let w : List α := [c] ++ wordPow [a] (2 * M) ++ [e] ++ wordPow [b] (2 * M)
  have hwG' : w ∈ intLanguage G' := hEq'.symm ▸ hgen_ce M (by simp only [M]; omega)
  have hgt : ∀ ax ∈ G'.axioms, ax.length < w.length := fun ax hax ↦ by
    have hle := axiom_length_le_grammarMaxSize hax
    have hwl : w.length = 4 * M + 2 := by
      simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
        List.length_replicate]; omega
    omega
  obtain ⟨x, hxG', hstep, hlt⟩ := exists_strict_intStep_of_gt_axioms hwG' hgt
  rw [intStep_iff] at hstep
  rcases hstep with ⟨x1, x2, x3, hxEq, p, hp, hx2S, ctx, hctx, hwx⟩
  have hctxLen := context_length_le_grammarMaxSize hp hctx
  have hcnt : ∀ z : α, w.count z = x.count z + ctx.1.count z + ctx.2.count z := fun z ↦ by
    have h1 := congrArg (List.count z) hwx
    have h2 := congrArg (List.count z) hxEq
    simp only [List.count_append] at h1 h2; omega
  have hnd_w : d ∉ w := by
    simp [w, wordPow_singleton, List.mem_replicate, hcd.symm, had.symm, hde, hbd.symm]
  have hnd_x : d ∉ x := fun h ↦ hnd_w (by
    rw [hxEq] at h; rw [hwx]; simp only [List.mem_append] at h ⊢; tauto)
  obtain ⟨_, habx, hcex, _⟩ := (hInv x (hEq' ▸ hxG')).1 hnd_x
  have hca_w : w.count a = 2 * M := by
    simp [w, wordPow_singleton, List.count_replicate, hac.symm, hae.symm, hab.symm]
  have hcb_w : w.count b = 2 * M := by
    simp [w, wordPow_singleton, List.count_replicate, hbc.symm, hbe.symm, hab]
  have hcc_w : w.count c = 1 := by
    simp [w, wordPow_singleton, List.count_replicate, hac, hce.symm, hbc]
  have hce_w : w.count e = 1 := by
    simp [w, wordPow_singleton, List.count_replicate, hce, hae, hbe]
  have hpos : 1 ≤ (ctx.1 ++ ctx.2).length := by
    have h1 := congrArg List.length hwx
    have h2 := congrArg List.length hxEq
    simp only [List.length_append] at h1 h2 ⊢; omega
  have hw_get : ∀ i (hi : i < w.length),
      w[i]'hi = if i = 0 then c else if i < 2 * M + 1 then a else
        if i = 2 * M + 1 then e else b := by
    intro i hi
    simp only [w, wordPow_singleton]
    by_cases h1 : i = 0
    · subst h1; simp
    · by_cases h2 : i < 2 * M + 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp [h1, h2]
      · by_cases h3 : i = 2 * M + 1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp only [h3, show 2 * M + 1 ≠ 0 by omega, lt_self_iff_false, ↓reduceIte,
            List.length_append, List.length_singleton, List.length_replicate,
            show 2 * M + 1 - (1 + 2 * M) = 0 by omega, List.getElem_cons_zero]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
          simp [h1, h2, h3]
  have hwx1 : w = x1 ++ (ctx.1 ++ (x2 ++ ctx.2 ++ x3)) := by simpa [List.append_assoc] using hwx
  have hwx2 : w = (x1 ++ ctx.1 ++ x2) ++ (ctx.2 ++ x3) := by simpa [List.append_assoc] using hwx
  have hget1 : ∀ i (hi : i < ctx.1.length),
      w[x1.length + i]'(by rw [hwx]; simp only [List.length_append]; omega) = ctx.1[i]'hi := by
    intro i hi
    have hltw : x1.length + i < w.length := by rw [hwx]; simp only [List.length_append]; omega
    have hg := congrArg (fun l ↦ l[x1.length + i]?) hwx1
    rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
      Option.some.injEq] at hg
    exact hg
  have hget2 : ∀ i (hi : i < ctx.2.length),
      w[(x1 ++ ctx.1 ++ x2).length + i]'(by rw [hwx]; simp only [List.length_append]; omega) =
        ctx.2[i]'hi := by
    intro i hi
    have hltw : (x1 ++ ctx.1 ++ x2).length + i < w.length := by
      rw [hwx]; simp only [List.length_append]; omega
    have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1 ++ x2).length + i]?) hwx2
    rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
      Option.some.injEq] at hg
    exact hg
  -- Split on whether `x.count c = 1` or `x.count c = 0`!
  have hcx01 : x.count c = 0 ∨ x.count c = 1 := by have := hcnt c; omega
  rcases hcx01 with hcx0 | hcx1
  · -- Case 2: `x.count c = 0`, `x.count e = 0`, so `c ∈ ctx.1`, `e ∈ ctx.2`, `x1 = []`,
    -- `x2 = a^t` (`t ≥ K`), and `PS` gives `a^{t+1} ∈ p.selection` → `[c] a^{2M+1} [e] b^{2M+1}`.
    have hce0 : x.count e = 0 := by omega
    have hcIn : c ∈ ctx.1 ++ ctx.2 :=
      List.count_pos_iff.mp (by rw [List.count_append]; have := hcnt c; omega)
    have heIn : e ∈ ctx.1 ++ ctx.2 :=
      List.count_pos_iff.mp (by rw [List.count_append]; have := hcnt e; omega)
    have hloc_c : ∀ i (hi : i < w.length), w[i]'hi = c → i = 0 := fun i hi hwi ↦ by
      rw [hw_get] at hwi; split_ifs at hwi
      · assumption
      · exact False.elim (hac hwi)
      · exact False.elim (hce hwi.symm)
      · exact False.elim (hbc hwi)
    have hloc_e : ∀ i (hi : i < w.length), w[i]'hi = e → i = 2 * M + 1 := fun i hi hwi ↦ by
      rw [hw_get] at hwi; split_ifs at hwi
      · exact False.elim (hce hwi)
      · exact False.elim (hae hwi)
      · assumption
      · exact False.elim (hbe hwi)
    have hc1 : c ∈ ctx.1 := by
      rcases List.mem_append.mp hcIn with h | h
      · exact h
      · exfalso
        obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp h
        have h0 := hloc_c _ _ ((hget2 ic hic).trans hicEq)
        rcases List.mem_append.mp heIn with he1 | he2
        · obtain ⟨ie, hie, hieEq⟩ := List.mem_iff_getElem.mp he1
          have hE := hloc_e _ _ ((hget1 ie hie).trans hieEq)
          simp only [List.length_append] at h0; omega
        · obtain ⟨ie, hie, hieEq⟩ := List.mem_iff_getElem.mp he2
          have hE := hloc_e _ _ ((hget2 ie hie).trans hieEq)
          simp only [M] at h0 hE; omega
    have he2 : e ∈ ctx.2 := by
      rcases List.mem_append.mp heIn with h | h
      · exfalso
        obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp hc1
        obtain ⟨ie, hie, hieEq⟩ := List.mem_iff_getElem.mp h
        have h0 := hloc_c _ _ ((hget1 ic hic).trans hicEq)
        have hE := hloc_e _ _ ((hget1 ie hie).trans hieEq)
        simp only [M] at h0 hE; omega
      · exact h
    obtain ⟨ic, hic, hicEq⟩ := List.mem_iff_getElem.mp hc1
    have hx1_len : x1.length = 0 := by have := hloc_c _ _ ((hget1 ic hic).trans hicEq); omega
    have hx1_nil : x1 = [] := List.eq_nil_of_length_eq_zero hx1_len
    obtain ⟨ie, hie, hieEq⟩ := List.mem_iff_getElem.mp he2
    have hE_eq := hloc_e _ _ ((hget2 ie hie).trans hieEq)
    have h1le : (x1 ++ ctx.1).length < 2 * M + 1 := by
      simp only [M, List.length_append] at hx1_len hctxLen ⊢; omega
    have h2le : (x1 ++ ctx.1 ++ x2).length ≤ 2 * M + 1 := by omega
    have hx2_a : x2 = wordPow [a] x2.length := by
      rw [wordPow_singleton]
      refine List.eq_replicate_iff.mpr ⟨rfl, fun z hz ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
      have hltw : (x1 ++ ctx.1).length + i < w.length := by
        rw [hwx]; simp only [List.length_append]; omega
      have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1).length + i]?)
        (show w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) by simpa [List.append_assoc] using hwx)
      rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
        Option.some.injEq] at hg
      rw [← hg, hw_get]
      have h1pos : 1 ≤ (x1 ++ ctx.1).length := by simp only [List.length_append]; omega
      simp only [show (x1 ++ ctx.1).length + i ≠ 0 by omega,
        show (x1 ++ ctx.1).length + i < 2 * M + 1 by
          simp only [List.length_append] at h2le ⊢; omega, ↓reduceIte]
    have hx2_ge : K ≤ x2.length := by
      simp only [M, List.length_append] at hx1_len hE_eq hctxLen ⊢; omega
    -- By `PS` (`mFn p ≤ K ≤ x2.length`), since `wordPow [a] x2.length ∈ p.selection`,
    -- `wordPow [a] (x2.length + 1) ∈ p.selection`!
    have hy2S : wordPow [a] (x2.length + 1) ∈ p.selection := by
      obtain ⟨_, hps⟩ := hmFn p hp
      have hmp := hleK p hp
      rcases hps [a] with hno | hyes
      · exact False.elim (hno x2.length (le_trans hmp hx2_ge) (hx2_a ▸ hx2S))
      · exact hyes (x2.length + 1) (by omega)
    -- Also `ctx.1 = [c] ++ a^{s1}`, `ctx.2 = a^{s2} ++ [e] ++ b^{s3}`, and `x3 = b^t`.
    have hx3_b : x3 = wordPow [b] x3.length := by
      rw [wordPow_singleton]
      refine List.eq_replicate_iff.mpr ⟨rfl, fun z hz ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
      let off := (x1 ++ ctx.1 ++ x2 ++ ctx.2).length
      have hltw : off + i < w.length := by rw [hwx]; simp only [off, List.length_append]; omega
      have hg := congrArg (fun l ↦ l[off + i]?) hwx
      rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi, Option.some.injEq] at hg
      rw [← hg, hw_get]
      have hgtE : 2 * M + 1 < off + i := by simp only [off, List.length_append] at hE_eq ⊢; omega
      simp only [show off + i ≠ 0 by omega, show ¬ off + i < 2 * M + 1 by omega,
        show off + i ≠ 2 * M + 1 by omega, ↓reduceIte]
    have hx3_len : x3.length = x2.length := by
      rw [hxEq, hx1_nil, List.nil_append, hx2_a, hx3_b] at habx
      simp only [List.count_append, wordPow_singleton, List.count_replicate, beq_self_eq_true,
        beq_iff_eq, hab, hab.symm, ↓reduceIte] at habx
      omega
    -- Embed `wordPow [a] (t + 1)` into `z = wordPow [a] (t + 1) ++ wordPow [b] (t + 1) ∈ L`.
    let t := x2.length
    have hzG' : [] ++ wordPow [a] (t + 1) ++ wordPow [b] (t + 1) ∈ intLanguage G' := by
      rw [hEq']; simpa using hgen_ab (t + 1) (by omega)
    let bad := [] ++ ctx.1 ++ wordPow [a] (t + 1) ++ ctx.2 ++ wordPow [b] (t + 1)
    have hbadG : bad ∈ L := by
      rw [← hEq']
      exact intStep_mem_intLanguage hzG' (intStep_iff.mpr ⟨[], wordPow [a] (t + 1),
        wordPow [b] (t + 1), rfl, p, hp, hy2S, ctx, hctx, rfl⟩)
    -- Show `bad = [c] ++ a^{2M+1} ++ [e] ++ b^{2M+1}`, contradicting `Even (2 * M + 1)`!
    have hc1_eq : ctx.1 = [c] ++ wordPow [a] (ctx.1.length - 1) := by
      apply List.ext_getElem
      · simp [wordPow_singleton]; omega
      · intro i hi _
        have hwi := hget1 i hi
        rw [hw_get] at hwi
        simp only [hx1_len, Nat.zero_add] at hwi
        by_cases hi0 : i = 0
        · subst hi0; simpa using hwi.symm
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [wordPow_singleton, List.getElem_replicate]
          simp only [hi0, show i < 2 * M + 1 by simp only [List.length_append] at h1le; omega,
            ↓reduceIte] at hwi
          exact hwi.symm
    have hc2_eq : ctx.2 = wordPow [a] ie ++ [e] ++ wordPow [b] (ctx.2.length - ie - 1) := by
      apply List.ext_getElem
      · simp [wordPow_singleton]; omega
      · intro i hi _
        have hwi := hget2 i hi
        rw [hw_get] at hwi
        by_cases h1 : i < ie
        · rw [List.getElem_append_left (by simp [wordPow_singleton]; omega),
            List.getElem_append_left (by simp [wordPow_singleton]; omega)]
          simp only [wordPow_singleton, List.getElem_replicate]
          simp only [show (x1 ++ ctx.1 ++ x2).length + i ≠ 0 by
              simp only [List.length_append]; omega,
            show (x1 ++ ctx.1 ++ x2).length + i < 2 * M + 1 by omega, ↓reduceIte] at hwi
          exact hwi.symm
        · by_cases h2 : i = ie
          · subst h2
            rw [List.getElem_append_left (by simp [wordPow_singleton]),
              List.getElem_append_right (by simp [wordPow_singleton])]
            simp only [wordPow_singleton, List.length_replicate, Nat.sub_self,
              List.getElem_cons_zero, hieEq]
          · rw [List.getElem_append_right (by simp [wordPow_singleton]; omega)]
            simp only [wordPow_singleton, List.getElem_replicate]
            simp only [show (x1 ++ ctx.1 ++ x2).length + i ≠ 0 by
                simp only [List.length_append]; omega,
              show ¬ (x1 ++ ctx.1 ++ x2).length + i < 2 * M + 1 by omega,
              show (x1 ++ ctx.1 ++ x2).length + i ≠ 2 * M + 1 by omega, ↓reduceIte] at hwi
            exact hwi.symm
    have hbad_eq : bad = [c] ++ wordPow [a] (2 * M + 1) ++ [e] ++ wordPow [b] (2 * M + 1) := by
      have hlenAll := congrArg List.length hwx
      have hwl : w.length = 4 * M + 2 := by
        simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
          List.length_replicate]; omega
      rw [hwl, hx1_nil, List.nil_append] at hlenAll
      simp only [List.length_append] at hlenAll hE_eq
      have hA : wordPow [a] (ctx.1.length - 1) ++ wordPow [a] (t + 1) ++ wordPow [a] ie =
          wordPow [a] (2 * M + 1) := by
        rw [← wordPow_add, ← wordPow_add]; congr 1; simp only [t]; omega
      have hB : wordPow [b] (ctx.2.length - ie - 1) ++ wordPow [b] (t + 1) =
          wordPow [b] (2 * M + 1) := by
        rw [← wordPow_add]; congr 1; simp only [t]; omega
      simp only [bad, List.nil_append]
      rw [hc1_eq, hc2_eq]
      calc [c] ++ wordPow [a] (ctx.1.length - 1) ++ wordPow [a] (t + 1) ++
            (wordPow [a] ie ++ [e] ++ wordPow [b] (ctx.2.length - ie - 1)) ++ wordPow [b] (t + 1)
          = [c] ++ (wordPow [a] (ctx.1.length - 1) ++ wordPow [a] (t + 1) ++ wordPow [a] ie) ++
              [e] ++ (wordPow [b] (ctx.2.length - ie - 1) ++ wordPow [b] (t + 1)) := by
            simp [List.append_assoc]
        _ = _ := by rw [hA, hB]
    have hnd_bad : d ∉ bad := by
      rw [hbad_eq]
      simp [wordPow_singleton, List.mem_replicate, hcd.symm, had.symm, hde, hbd.symm]
    have heven := (hInv bad hbadG).1 hnd_bad |>.2.2.2 (2 * M + 1) hbad_eq
    rcases heven with ⟨k, hk⟩; omega
  · -- Case 1: `x.count c = 1`, `x.count e = 1`, so `c, e ∉ ctx.1 ++ ctx.2`!
    -- Then `ctx.1 = a^r`, `ctx.2 = b^r` (`r ≥ 1`), and `x2 = a^{p0} ++ [e] ++ b^{q0}`!
    -- Embed `x2` into `z = d^{2M} ++ a^{2M} ++ [e] ++ b^{2M} ++ [f] ∈ L`:
    -- applying `(a^r, b^r)` breaks `count d = count a` in `(I2)`!!
    have hce1 : x.count e = 1 := by omega
    have hc_not : c ∉ ctx.1 ∧ c ∉ ctx.2 :=
      ⟨List.count_eq_zero.mp (by have := hcnt c; omega),
       List.count_eq_zero.mp (by have := hcnt c; omega)⟩
    have he_not : e ∉ ctx.1 ∧ e ∉ ctx.2 :=
      ⟨List.count_eq_zero.mp (by have := hcnt e; omega),
       List.count_eq_zero.mp (by have := hcnt e; omega)⟩
    have hab_eq : ctx.1.count a + ctx.2.count a = ctx.1.count b + ctx.2.count b := by
      have := hcnt a; have := hcnt b; omega
    have hab_in : a ∈ ctx.1 ++ ctx.2 ∧ b ∈ ctx.1 ++ ctx.2 := by
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (ctx.1 ++ ctx.2) (List.ne_nil_of_length_pos hpos)
      have hzw : z ∈ w := by rw [hwx]; rcases List.mem_append.mp hz with h | h <;> simp [h]
      simp only [w, List.mem_append, List.mem_singleton, wordPow_singleton,
        List.mem_replicate] at hzw
      rcases hzw with ((hzc | ⟨_, hza⟩) | hze) | ⟨_, hzb⟩
      · rw [hzc] at hz
        rcases List.mem_append.mp hz with h | h
        · exact False.elim (hc_not.1 h)
        · exact False.elim (hc_not.2 h)
      · rw [hza] at hz
        exact ⟨hz, List.count_pos_iff.mp (by
          have h1 := List.count_pos_iff.mpr hz; rw [List.count_append] at h1 ⊢; omega)⟩
      · rw [hze] at hz
        rcases List.mem_append.mp hz with h | h
        · exact False.elim (he_not.1 h)
        · exact False.elim (he_not.2 h)
      · rw [hzb] at hz
        exact ⟨List.count_pos_iff.mp (by
          have h1 := List.count_pos_iff.mpr hz; rw [List.count_append] at h1 ⊢; omega), hz⟩
    have hloc_a : ∀ i (hi : i < w.length), w[i]'hi = a → 1 ≤ i ∧ i < 2 * M + 1 := fun i hi hwi ↦ by
      rw [hw_get] at hwi; split_ifs at hwi
      · exact False.elim (hac hwi.symm)
      · omega
      · exact False.elim (hae hwi.symm)
      · exact False.elim (hab hwi.symm)
    have hloc_b : ∀ i (hi : i < w.length), w[i]'hi = b → 2 * M + 2 ≤ i := fun i hi hwi ↦ by
      rw [hw_get] at hwi; split_ifs at hwi
      · exact False.elim (hbc hwi.symm)
      · exact False.elim (hab hwi)
      · exact False.elim (hbe hwi.symm)
      · omega
    have hnb1 : ¬ (a ∈ ctx.1 ∧ b ∈ ctx.1) := by
      rintro ⟨h1, h2⟩
      obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp h1
      obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp h2
      have hA := (hloc_a _ _ ((hget1 i1 hi1).trans hi1Eq)).2
      have hB := hloc_b _ _ ((hget1 i2 hi2).trans hi2Eq)
      have hidx : 2 * M + 1 - x1.length < ctx.1.length := by omega
      have hwe := hget1 (2 * M + 1 - x1.length) hidx
      rw [hw_get] at hwe
      rw [show x1.length + (2 * M + 1 - x1.length) = 2 * M + 1 by omega] at hwe
      simp only [show 2 * M + 1 ≠ 0 by omega, lt_self_iff_false, ↓reduceIte] at hwe
      exact he_not.1 (hwe ▸ List.getElem_mem hidx)
    have hnb2 : ¬ (a ∈ ctx.2 ∧ b ∈ ctx.2) := by
      rintro ⟨h1, h2⟩
      obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp h1
      obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp h2
      have hA := (hloc_a _ _ ((hget2 i1 hi1).trans hi1Eq)).2
      have hB := hloc_b _ _ ((hget2 i2 hi2).trans hi2Eq)
      have hidx : 2 * M + 1 - (x1 ++ ctx.1 ++ x2).length < ctx.2.length := by omega
      have hwe := hget2 (2 * M + 1 - (x1 ++ ctx.1 ++ x2).length) hidx
      rw [hw_get] at hwe
      rw [show (x1 ++ ctx.1 ++ x2).length + (2 * M + 1 - (x1 ++ ctx.1 ++ x2).length) =
          2 * M + 1 by omega] at hwe
      simp only [show 2 * M + 1 ≠ 0 by omega, lt_self_iff_false, ↓reduceIte] at hwe
      exact he_not.2 (hwe ▸ List.getElem_mem hidx)
    have ha1 : a ∈ ctx.1 := by
      rcases List.mem_append.mp hab_in.1 with h1 | h1
      · exact h1
      · rcases List.mem_append.mp hab_in.2 with h2 | h2
        · obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp h1
          obtain ⟨ib, hib, hibEq⟩ := List.mem_iff_getElem.mp h2
          have hA := (hloc_a _ _ ((hget2 ia hia).trans hiaEq)).2
          have hB := hloc_b _ _ ((hget1 ib hib).trans hibEq)
          simp only [List.length_append] at hA; omega
        · exact False.elim (hnb2 ⟨h1, h2⟩)
    have hb2 : b ∈ ctx.2 := by
      rcases List.mem_append.mp hab_in.2 with h2 | h2
      · exact False.elim (hnb1 ⟨ha1, h2⟩)
      · exact h2
    have h1ge : 1 ≤ x1.length := by
      by_contra hlt'
      have hx10 : x1.length = 0 := by omega
      obtain ⟨ia, hia, _⟩ := List.mem_iff_getElem.mp ha1
      have hwc := hget1 0 (by omega)
      rw [hw_get] at hwc; simp only [hx10, Nat.zero_add, ↓reduceIte] at hwc
      exact hc_not.1 (hwc ▸ List.getElem_mem (by omega))
    have h1le : (x1 ++ ctx.1).length ≤ 2 * M + 1 := by
      by_contra hgt'
      obtain ⟨ia, hia, hiaEq⟩ := List.mem_iff_getElem.mp ha1
      have hA := (hloc_a _ _ ((hget1 ia hia).trans hiaEq)).2
      have hidx : 2 * M + 1 - x1.length < ctx.1.length := by
        simp only [List.length_append] at hgt'; omega
      have hwe := hget1 (2 * M + 1 - x1.length) hidx
      rw [hw_get] at hwe
      rw [show x1.length + (2 * M + 1 - x1.length) = 2 * M + 1 by omega] at hwe
      simp only [show 2 * M + 1 ≠ 0 by omega, lt_self_iff_false, ↓reduceIte] at hwe
      exact he_not.1 (hwe ▸ List.getElem_mem hidx)
    have h2ge : 2 * M + 2 ≤ (x1 ++ ctx.1 ++ x2).length := by
      by_contra hlt'
      obtain ⟨ib, hib, hibEq⟩ := List.mem_iff_getElem.mp hb2
      have hB := hloc_b _ _ ((hget2 ib hib).trans hibEq)
      have hidx : 2 * M + 1 - (x1 ++ ctx.1 ++ x2).length < ctx.2.length := by omega
      have hwe := hget2 (2 * M + 1 - (x1 ++ ctx.1 ++ x2).length) hidx
      rw [hw_get] at hwe
      rw [show (x1 ++ ctx.1 ++ x2).length + (2 * M + 1 - (x1 ++ ctx.1 ++ x2).length) =
          2 * M + 1 by omega] at hwe
      simp only [show 2 * M + 1 ≠ 0 by omega, lt_self_iff_false, ↓reduceIte] at hwe
      exact he_not.2 (hwe ▸ List.getElem_mem hidx)
    let p0 := 2 * M + 1 - (x1 ++ ctx.1).length
    let q0 := (x1 ++ ctx.1 ++ x2).length - (2 * M + 2)
    have hp0M : p0 ≤ 2 * M := by simp only [p0, List.length_append]; omega
    have hq0M : q0 ≤ 2 * M := by
      have hlenAll := congrArg List.length hwx
      have hwl : w.length = 4 * M + 2 := by
        simp only [w, List.length_append, List.length_singleton, wordPow_singleton,
          List.length_replicate]; omega
      rw [hwl] at hlenAll; simp only [q0, List.length_append] at hlenAll ⊢; omega
    have hx2_eq : x2 = wordPow [a] p0 ++ [e] ++ wordPow [b] q0 := by
      have hlen2 : x2.length = p0 + 1 + q0 := by
        simp only [p0, q0, List.length_append] at h1le h2ge ⊢; omega
      apply List.ext_getElem
      · simp [wordPow_singleton, hlen2]; omega
      · intro i hi _
        have hltw : (x1 ++ ctx.1).length + i < w.length := by
          rw [hwx]; simp only [List.length_append]; omega
        have hg := congrArg (fun l ↦ l[(x1 ++ ctx.1).length + i]?)
          (show w = (x1 ++ ctx.1) ++ (x2 ++ (ctx.2 ++ x3)) by simpa [List.append_assoc] using hwx)
        rw [List.getElem?_eq_getElem hltw, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi,
          Option.some.injEq] at hg
        rw [← hg, hw_get]
        simp only [p0] at hlen2 ⊢
        by_cases h1 : i < 2 * M + 1 - (x1 ++ ctx.1).length
        · have hl1 : i < (wordPow [a] (2 * M + 1 - (x1 ++ ctx.1).length) ++ [e]).length := by
            simp only [List.length_append, wordPow_singleton, List.length_replicate,
              List.length_singleton] at h1 ⊢
            omega
          have hl2 : i < (wordPow [a] (2 * M + 1 - (x1 ++ ctx.1).length)).length := by
            simp only [wordPow_singleton, List.length_replicate]
            exact h1
          rw [List.getElem_append_left hl1, List.getElem_append_left hl2]
          simp only [wordPow_singleton, List.getElem_replicate,
            show (x1 ++ ctx.1).length + i ≠ 0 by simp only [List.length_append]; omega,
            show (x1 ++ ctx.1).length + i < 2 * M + 1 by omega, ↓reduceIte]
        · by_cases h2 : i = 2 * M + 1 - (x1 ++ ctx.1).length
          · subst h2
            rw [List.getElem_append_left (by simp [wordPow_singleton]),
              List.getElem_append_right (by simp [wordPow_singleton]),
              show (x1 ++ ctx.1).length + (2 * M + 1 - (x1 ++ ctx.1).length) = 2 * M + 1 by omega]
            simp only [wordPow_singleton, List.length_replicate, Nat.sub_self,
              List.getElem_cons_zero, show 2 * M + 1 ≠ 0 by omega, lt_self_iff_false, ↓reduceIte]
          · have hr1 : (wordPow [a] (2 * M + 1 - (x1 ++ ctx.1).length) ++ [e]).length ≤ i := by
              simp only [List.length_append, wordPow_singleton, List.length_replicate,
                List.length_singleton] at h1 h2 ⊢
              omega
            rw [List.getElem_append_right hr1]
            simp only [wordPow_singleton, List.getElem_replicate,
              show (x1 ++ ctx.1).length + i ≠ 0 by simp only [List.length_append]; omega,
              show ¬ (x1 ++ ctx.1).length + i < 2 * M + 1 by omega,
              show (x1 ++ ctx.1).length + i ≠ 2 * M + 1 by omega, ↓reduceIte]
    -- Embed `x2 = a^{p0} [e] b^{q0}` into `z = d^{2M} a^{2M} [e] b^{2M} [f] ∈ L`!
    let z1 := wordPow [d] (2 * M) ++ wordPow [a] (2 * M - p0)
    let z3 := wordPow [b] (2 * M - q0) ++ [f]
    have hzG' : z1 ++ x2 ++ z3 ∈ intLanguage G' := by
      rw [hEq', hx2_eq]
      have hA : wordPow [a] (2 * M - p0) ++ wordPow [a] p0 = wordPow [a] (2 * M) := by
        rw [← wordPow_add]; congr 1; omega
      have hB : wordPow [b] q0 ++ wordPow [b] (2 * M - q0) = wordPow [b] (2 * M) := by
        rw [← wordPow_add]; congr 1; omega
      have hmem := hgen_da (2 * M) (2 * M) (by simp only [M]; omega)
      have hrew : wordPow [d] (2 * M) ++ wordPow [a] (2 * M) ++ [e] ++ wordPow [b] (2 * M) ++ [f] =
          z1 ++ (wordPow [a] p0 ++ [e] ++ wordPow [b] q0) ++ z3 := by
        simp only [z1, z3]
        calc wordPow [d] (2 * M) ++ wordPow [a] (2 * M) ++ [e] ++ wordPow [b] (2 * M) ++ [f]
            = wordPow [d] (2 * M) ++ (wordPow [a] (2 * M - p0) ++ wordPow [a] p0) ++ [e] ++
                (wordPow [b] q0 ++ wordPow [b] (2 * M - q0)) ++ [f] := by rw [hA, hB]
          _ = _ := by simp [List.append_assoc]
      exact hrew ▸ hmem
    let bad := z1 ++ ctx.1 ++ x2 ++ ctx.2 ++ z3
    have hbadG : bad ∈ L := by
      rw [← hEq']
      exact intStep_mem_intLanguage hzG' (intStep_iff.mpr ⟨z1, x2, z3, rfl, p, hp, hx2S,
        ctx, hctx, rfl⟩)
    have hd_bad : d ∈ bad := by
      simp only [bad, z1, List.mem_append, wordPow_singleton, List.mem_replicate]
      left; left; left; left; left; exact ⟨by simp only [M]; omega, trivial⟩
    have hda_bad := ((hInv bad hbadG).2 hd_bad).1
    have hd_not1 : d ∉ ctx.1 := fun h ↦ hnd_w (by rw [hwx]; simp [h])
    have hd_not2 : d ∉ ctx.2 := fun h ↦ hnd_w (by rw [hwx]; simp [h])
    have ha1_pos : 1 ≤ ctx.1.count a := List.count_pos_iff.mpr ha1
    have hd10 : ctx.1.count d = 0 := List.count_eq_zero.mpr hd_not1
    have hd20 : ctx.2.count d = 0 := List.count_eq_zero.mpr hd_not2
    simp only [bad, z1, hx2_eq, z3, List.count_append, List.count_singleton, wordPow_singleton,
      List.count_replicate, beq_self_eq_true, beq_iff_eq, had, had.symm, hde.symm, hbd,
      hdf.symm, hae.symm, hab.symm, haf.symm, ↓reduceIte, hd10, hd20] at hda_bad
    omega

end Papers.arxiv_2208_14725
