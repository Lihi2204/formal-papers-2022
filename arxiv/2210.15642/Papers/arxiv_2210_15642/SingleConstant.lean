module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Baumann, Moses Ganardi, Ramanathan
   S. Thinniyam, Georg Zetzsche, "Existential Definability over the Subword Ordering",
   arXiv:2210.15642, https://arxiv.org/abs/2210.15642, DOI:
   https://doi.org/10.46298/lmcs-19(4:35)2023. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15642.MainTheorem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Restricting the signature to a single constant (Section 4)

This module formalizes Section 4 of Baumann–Ganardi–Thinniyam–Zetzsche unconditionally under
standard Lean axioms:

* `magicWord e m`: the single constant `a₁^{m+1} a₂^{m+2} ⋯ a_d^{m+d}` for an alphabet
  enumeration `e : Fin d ≃ A` (`d = |A| ≥ 2`) and bound `m : ℕ`.
* `sigma1_const_le_of_magicWord`: every word `w ∈ A*` of length `≤ m` is `Σ₁`-definable over
  `{magicWord e m}`, using strict subword chains and **Lemma `lem:uniquely-defining-subwords`**
  (`eq_iff_strict_subwords_eq`).
* `sigma1_of_basicConsts_magicWord`: for any `|A| ≥ 2` and `m ≥ 5`, every relation
  `Σ₁`-definable over `basicConsts A` is `Σ₁`-definable over `{magicWord e m}`.
* **Theorem `thm:GPRM-1c`** (`sigma1_re_single_constant`) and the Section 4 Remark
  (`sigma1_re_magicWord_family`, `magicWord_injective`): for `|A| ≥ 3`, every recursively
  enumerable relation `R ⊆ (A*)^k` is `Σ₁`-definable over `{magicWord e m'}` for every `m' ≥ 5`,
  yielding an infinite family of valid single constants.
-/

public section

namespace Papers.arxiv_2210_15642

section MagicWordProperties

variable {A : Type*}

/-- The Section 4 single constant `W_m = a₁^{m+1} a₂^{m+2} ⋯ a_d^{m+d}` associated to an
enumeration `e : Fin d ≃ A` and length bound `m : ℕ`. -/
def magicWord {d : ℕ} (e : Fin d ≃ A) (m : ℕ) : List A :=
  ((List.finRange d).map fun i => List.replicate (m + 1 + i.val) (e i)).flatten

theorem magicWord_eq_flatten {d : ℕ} (e : Fin d ≃ A) (m : ℕ) :
    magicWord e m =
      ((List.finRange d).map fun i => List.replicate (m + 1 + i.val) (e i)).flatten := by rfl

theorem map_magicWord {d : ℕ} (e : Fin d ≃ A) (m : ℕ) (σ : Equiv.Perm A) :
    (magicWord e m).map σ = magicWord (e.trans σ) m := by
  simp only [magicWord, List.map_flatten, List.map_map, Function.comp_def, List.map_replicate,
    Equiv.trans_apply]

private theorem count_flatten_blocks [DecidableEq A] {d : ℕ} (e : Fin d ≃ A) (m : ℕ)
    (l : List (Fin d)) (hnd : l.Nodup) (i : Fin d) :
    ((l.map fun k => List.replicate (m + 1 + k.val) (e k)).flatten).count (e i) =
      if i ∈ l then m + 1 + i.val else 0 := by
  induction l with
  | nil => simp
  | cons k ls ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.flatten_cons, List.count_append, List.count_replicate,
      beq_iff_eq, ih hnd.2, List.mem_cons]
    by_cases hki : k = i
    · subst hki
      simp [hnd.1]
    · have hne : e i ≠ e k := fun h => hki (e.injective h.symm)
      simp [Ne.symm hki, hne.symm]

theorem count_magicWord [DecidableEq A] {d : ℕ} (e : Fin d ≃ A) (m : ℕ) (i : Fin d) :
    (magicWord e m).count (e i) = m + 1 + i.val := by
  simpa [magicWord] using count_flatten_blocks e m (List.finRange d) (List.nodup_finRange d) i

theorem length_magicWord {d : ℕ} (e : Fin d ≃ A) (m : ℕ) :
    (magicWord e m).length = ∑ i : Fin d, (m + 1 + i.val) := by
  have hlen : ∀ l : List (Fin d),
      ((l.map fun k => List.replicate (m + 1 + k.val) (e k)).flatten).length =
        (l.map fun k => m + 1 + k.val).sum := by
    intro l
    induction l with
    | nil => simp
    | cons k ls ih => simp [ih]
  rw [magicWord, hlen, Fin.sum_univ_def]

theorem magicWord_injective {d : ℕ} (hd : 0 < d) (e : Fin d ≃ A) :
    Function.Injective (magicWord e) := by
  classical
  intro m₁ m₂ h
  have hc := congrArg (List.count (e ⟨0, hd⟩)) h
  rw [count_magicWord, count_magicWord] at hc
  omega

private theorem mem_flatten_blocks_iff {d : ℕ} (e : Fin d ≃ A) (m : ℕ)
    (l : List (Fin d)) (x : A) :
    x ∈ ((l.map fun k => List.replicate (m + 1 + k.val) (e k)).flatten) ↔ e.symm x ∈ l := by
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, hx⟩
    rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
    simpa using hk
  · intro hx
    refine ⟨List.replicate (m + 1 + (e.symm x).val) (e (e.symm x)),
      ⟨e.symm x, hx, rfl⟩, List.mem_replicate.mpr ⟨by omega, by simp⟩⟩

private theorem sublist_pair_flatten_blocks_iff {d : ℕ} (e : Fin d ≃ A) (m : ℕ)
    {i j : Fin d} (hij : i ≠ j) (l : List (Fin d)) (hpw : l.Pairwise (· < ·)) :
    ([e i, e j]).Sublist ((l.map fun k => List.replicate (m + 1 + k.val) (e k)).flatten) ↔
      i ∈ l ∧ j ∈ l ∧ i < j := by
  induction l with
  | nil => simp
  | cons k ls ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.map_cons, List.flatten_cons, List.mem_cons]
    have hsplit : ∀ (u v : List A),
        ([e i, e j]).Sublist (u ++ v) ↔
          ([e i, e j]).Sublist u ∨ (e i ∈ u ∧ e j ∈ v) ∨ ([e i, e j]).Sublist v := by
      intro u v
      constructor
      · intro h
        obtain ⟨u', v', heq, hu', hv'⟩ := List.sublist_append_iff.mp h
        cases u' with
        | nil =>
          simp only [List.nil_append] at heq; subst heq; exact Or.inr (Or.inr hv')
        | cons x xs =>
          cases xs with
          | nil =>
            cases v' with
            | nil => simp at heq
            | cons y ys =>
              cases ys with
              | nil =>
                simp only [List.singleton_append, List.cons.injEq] at heq
                rcases heq with ⟨rfl, rfl, _⟩
                exact Or.inr (Or.inl ⟨List.singleton_sublist.mp hu', List.singleton_sublist.mp hv'⟩)
              | cons _ _ => simp at heq
          | cons y ys =>
            cases ys with
            | nil =>
              cases v' with
              | nil =>
                simp only [List.append_nil] at heq; rw [heq]; exact Or.inl hu'
              | cons _ _ => simp at heq
            | cons _ _ => simp at heq
      · rintro (h | ⟨hi, hj⟩ | h)
        · exact h.trans (List.sublist_append_left _ _)
        · exact (List.singleton_sublist.mpr hi).append (List.singleton_sublist.mpr hj)
        · exact h.trans (List.sublist_append_right _ _)
    rw [hsplit, ih hpw.2, mem_flatten_blocks_iff]
    have hno_rep : ¬ ([e i, e j]).Sublist (List.replicate (m + 1 + k.val) (e k)) := by
      intro h
      have hi' : e i ∈ List.replicate (m + 1 + k.val) (e k) := h.subset (by simp)
      have hj' : e j ∈ List.replicate (m + 1 + k.val) (e k) := h.subset (by simp)
      have h1 : e i = e k := (List.mem_replicate.mp hi').2
      have h2 : e j = e k := (List.mem_replicate.mp hj').2
      exact hij (e.injective (h1.trans h2.symm))
    have hmem_rep : e i ∈ List.replicate (m + 1 + k.val) (e k) ↔ i = k := by
      simp only [List.mem_replicate, ne_eq, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
        false_and, not_false_eq_true, true_and]
      exact ⟨fun h => e.injective h, fun h => congrArg e h⟩
    simp only [hno_rep, false_or, hmem_rep, Equiv.symm_apply_apply]
    constructor
    · rintro (⟨rfl, hj⟩ | ⟨hi, hj, hlt⟩)
      · exact ⟨Or.inl rfl, Or.inr hj, hpw.1 j hj⟩
      · exact ⟨Or.inr hi, Or.inr hj, hlt⟩
    · rintro ⟨rfl | hi, rfl | hj, hlt⟩
      · exact absurd rfl hij
      · exact Or.inl ⟨rfl, hj⟩
      · exact absurd (hpw.1 i hi) (not_lt.mpr (le_of_lt hlt))
      · exact Or.inr ⟨hi, hj, hlt⟩

theorem sublist_pair_magicWord_iff {d : ℕ} (e : Fin d ≃ A) (m : ℕ)
    {i j : Fin d} (hij : i ≠ j) :
    ([e i, e j]).Sublist (magicWord e m) ↔ i < j := by
  have h := sublist_pair_flatten_blocks_iff e m hij (List.finRange d) (List.pairwise_lt_finRange d)
  simpa [magicWord] using h

private theorem strict_subword_chain_length {L : ℕ} {u : Fin (L + 1) → List A}
    (hchain : ∀ j : Fin L, (u j.castSucc).Sublist (u j.succ) ∧ u j.castSucc ≠ u j.succ)
    (hlast : (u (Fin.last L)).length ≤ L) :
    ∀ j : Fin (L + 1), (u j).length = j.val := by
  have hstep : ∀ j : Fin L, (u j.castSucc).length + 1 ≤ (u j.succ).length := by
    intro j
    obtain ⟨hsub, hne⟩ := hchain j
    have hle := hsub.length_le
    by_contra hlt
    have heq : (u j.castSucc).length = (u j.succ).length := by omega
    exact hne (hsub.eq_of_length heq)
  have hlo : ∀ (n : ℕ) (hn : n < L + 1), n ≤ (u ⟨n, hn⟩).length := by
    intro n
    induction n with
    | zero => intro _; omega
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hstep ⟨n, by omega⟩
      exact le_trans (Nat.succ_le_succ h1) h2
  have hhi : ∀ (rem : ℕ) (n : ℕ) (hn : n < L + 1), L - n = rem →
      (u ⟨n, hn⟩).length + rem ≤ L := by
    intro rem
    induction rem with
    | zero =>
      intro n hn hrem
      have hlast_eq : (⟨n, hn⟩ : Fin (L + 1)) = Fin.last L := Fin.ext (by simp; omega)
      rw [hlast_eq]; omega
    | succ rem ih =>
      intro n hn hrem
      have h1 := ih (n + 1) (by omega) (by omega)
      have h2 := hstep ⟨n, by omega⟩
      change (u ⟨n, hn⟩).length + 1 ≤ (u ⟨n + 1, by omega⟩).length at h2
      omega
  intro j
  have hj : (⟨j.val, j.isLt⟩ : Fin (L + 1)) = j := Fin.eta j _
  have h1 := hlo j.val j.isLt
  have h2 := hhi (L - j.val) j.val j.isLt rfl
  rw [hj] at h1 h2
  omega

private theorem count_eq_iff_replicate_sublist [DecidableEq A] (a : A) (w : List A) (r : ℕ) :
    w.count a = r ↔ (List.replicate r a).Sublist w ∧ ¬ (List.replicate (r + 1) a).Sublist w := by
  rw [replicate_sublist_iff, replicate_sublist_iff]
  omega

private theorem list_eq_replicate_of_all_other_not_mem
    (a : A) (w : List A) (hother : ∀ b : A, b ≠ a → ¬ ([b]).Sublist w) :
    w = List.replicate w.length a := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = a := by
      by_contra hne
      exact hother x hne (List.singleton_sublist.mpr List.mem_cons_self)
    subst x
    rw [List.length_cons, List.replicate_succ]
    congr 1
    exact ih fun b hb hsub => hother b hb (hsub.trans (List.sublist_cons_self a xs))

private theorem sum_count_eq_length [Fintype A] [DecidableEq A] (w : List A) :
    ∑ a : A, w.count a = w.length := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq, Finset.sum_add_distrib, ih,
      Finset.sum_boole]
    have h1 : (Finset.filter (fun a : A => x = a) Finset.univ).card = 1 := by
      have : Finset.filter (fun a : A => x = a) Finset.univ = {x} := by
        ext a; simp [eq_comm]
      rw [this, Finset.card_singleton]
    rw [h1]; simp

end MagicWordProperties

section SingleConstantDefinability

variable {A : Type*}

/-- Substituting constants `S₀` that are each individually `Σ₁`-definable over `S₁` preserves
`Σ₁`-definability of any `k`-ary relation `R`. -/
theorem sigma1_subst_consts {S₀ S₁ : Set (List A)} {k : ℕ} {R : (Fin k → List A) → Prop}
    (hconsts : ∀ c ∈ S₀, SigmaDefinableWith S₁ 1 (fun v : Fin 1 → List A => v 0 = c))
    (hR : SigmaDefinableWith S₀ 1 R) :
    SigmaDefinableWith S₁ 1 R :=
  hR.subst_constants hconsts

/-- Strict subword chain predicate `v_0 ≺ v_1 ≺ ⋯ ≺ v_L ≼ W` is `Σ₁`-definable over `{W}`. -/
private theorem sigma1_strict_chain_le_const (W : List A) (L : ℕ) :
    SigmaDefinableWith ({W} : Set (List A)) 1 (fun v : Fin (L + 1) → List A =>
      (∀ j : Fin L, (v j.castSucc).Sublist (v j.succ) ∧ v j.castSucc ≠ v j.succ) ∧
      (v (Fin.last L)).Sublist W) := by
  have hchain : SigmaDefinableWith ({W} : Set (List A)) 1
      (fun v : Fin (L + 1) → List A =>
        ∀ j ∈ (Finset.univ : Finset (Fin L)),
          (v j.castSucc).Sublist (v j.succ) ∧ v j.castSucc ≠ v j.succ) := by
    refine SigmaDefinableWith.finset_all Finset.univ fun j _ => ?_
    exact (SigmaDefinableWith.var_sublist j.castSucc j.succ).and
      (SigmaDefinableWith.var_ne j.castSucc j.succ)
  have hlast : SigmaDefinableWith ({W} : Set (List A)) 1
      (fun v : Fin (L + 1) → List A => (v (Fin.last L)).Sublist W) :=
    SigmaDefinableWith.var_sublist_const (Fin.last L) ⟨W, rfl⟩
  refine (hchain.and hlast).of_iff fun v => by simp

/-- Over `{magicWord e m}` (for `d = |A| ≥ 2`), the `d`-tuple of single-letter words
`([e 0], ..., [e (d - 1)])` and all unary powers `(e i)^r` (`0 ≤ r ≤ m + 1 + i.val`) are
`Σ₁`-definable. -/
private theorem sigma1_replicate_of_magicWord {d : ℕ}
    (e : Fin d ≃ A) (m : ℕ) (i : Fin d) (r : ℕ) (hr : r ≤ m + 1 + i.val) :
    SigmaDefinableWith ({magicWord e m} : Set (List A)) 1
      (fun v : Fin 1 → List A => v 0 = List.replicate r (e i)) := by
  classical
  let _ : Fintype A := Fintype.ofEquiv (Fin d) e
  let W := magicWord e m
  let L := W.length
  have hLenOne : SigmaDefinableWith ({W} : Set (List A)) 1
      (fun v : Fin 1 → List A => (v 0).length = 1 ∧ (v 0).Sublist W) := by
    by_cases hL : 1 ≤ L
    · have hChain := (sigma1_strict_chain_le_const W L).comp
          (k := 1 + (L + 1)) (fun t : Fin (L + 1) => Fin.natAdd 1 t)
      have hLastEq := SigmaDefinableWith.var_eq_const (S := {W}) (i := 1)
          (k := 1 + (L + 1)) (Fin.natAdd 1 (Fin.last L)) ⟨W, rfl⟩
      have hPin1 := SigmaDefinableWith.var_eq (S := {W}) (i := 1)
          (k := 1 + (L + 1)) (Fin.castAdd (L + 1) 0) (Fin.natAdd 1 ⟨1, by omega⟩)
      refine ((hChain.and (hLastEq.and hPin1)).exists_append (m := L + 1)).of_iff fun v => ?_
      constructor
      · rintro ⟨c, ⟨hch, _⟩, hclast, hpin⟩
        simp only [Function.comp_apply, Fin.append_left, Fin.append_right] at hch hclast hpin
        have hlen := strict_subword_chain_length hch (by rw [hclast])
        have h1 : (v 0).length = 1 := by rw [hpin]; exact hlen ⟨1, by omega⟩
        have hsub : (v 0).Sublist W := by
          rw [hpin, ← hclast]
          have htrans : ∀ (a b : Fin (L + 1)), a ≤ b → (c a).Sublist (c b) := by
            intro a b hab
            suffices ∀ (k : ℕ) (h : a.val + k < L + 1), (c a).Sublist (c ⟨a.val + k, h⟩) by
              have h' := this (b.val - a.val) (by omega)
              have heq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (L + 1)) = b :=
                Fin.ext (by simp; omega)
              rwa [heq] at h'
            intro k
            induction k with
            | zero => intro h; exact List.Sublist.refl _
            | succ k ihk =>
              intro h
              exact (ihk (by omega)).trans (hch ⟨a.val + k, by omega⟩).1
          exact htrans ⟨1, by omega⟩ (Fin.last L) (by simp [Fin.le_def]; omega)
        exact ⟨h1, hsub⟩
      · rintro ⟨hv1, hvsub⟩
        have hexChain : ∀ (w : List A), (v 0).Sublist w →
            ∃ f : Fin (w.length + 1) → List A,
              (∀ j : Fin w.length, (f j.castSucc).Sublist (f j.succ) ∧ f j.castSucc ≠ f j.succ) ∧
              f (Fin.last w.length) = w ∧
              ∀ (h1 : 1 < w.length + 1), f ⟨1, h1⟩ = v 0 := by
          intro w
          induction w with
          | nil =>
            intro hsub
            have := hsub.length_le; simp [hv1] at this
          | cons a t ih =>
            intro hsub
            by_cases ht : (v 0).Sublist t
            · obtain ⟨f, hfch, hflast, hf1⟩ := ih ht
              refine ⟨Fin.snoc f (a :: t), ?_, Fin.snoc_last _ _, ?_⟩
              · intro j
                refine Fin.lastCases ?_ ?_ j
                · have hsn : Fin.snoc (α := fun _ => List A) f (a :: t)
                      (Fin.last (t.length + 1)) = a :: t := Fin.snoc_last _ _
                  rw [Fin.snoc_castSucc, Fin.succ_last,
                    show Fin.last t.length.succ = Fin.last (t.length + 1) from rfl, hsn, hflast]
                  exact ⟨List.sublist_cons_self a t, fun h => by
                    have := congrArg List.length h; simp at this⟩
                · intro j'
                  rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
                  exact hfch j'
              · intro h1
                have ht1 : 1 < t.length + 1 := by
                  have := ht.length_le; omega
                have hcast : (⟨1, h1⟩ : Fin (t.length + 2)) =
                  (⟨1, ht1⟩ : Fin (t.length + 1)).castSucc :=
                  Fin.ext rfl
                rw [hcast, Fin.snoc_castSucc]
                exact hf1 ht1
            · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hv1
              have hxa : x = a := by
                rw [hx, List.singleton_sublist] at hsub ht
                rcases List.mem_cons.mp hsub with rfl | hmem
                · rfl
                · exact absurd hmem ht
              have hva : v 0 = [a] := by rw [hx, hxa]
              let f : Fin (t.length + 2) → List A := fun j =>
                if j.val = 0 then [] else a :: t.take (j.val - 1)
              refine ⟨f, ?_, ?_, ?_⟩
              · intro j
                by_cases hj0 : j.val = 0
                · simp only [f, Fin.val_castSucc, hj0, ↓reduceIte, Fin.val_succ, Nat.zero_add,
                    Nat.one_ne_zero, Nat.sub_self, List.take_zero]
                  exact ⟨List.nil_sublist _, by simp⟩
                · simp only [f, Fin.val_castSucc, hj0, ↓reduceIte, Fin.val_succ,
                    show j.val + 1 ≠ 0 by omega, Nat.add_sub_cancel]
                  have hlt : j.val - 1 < t.length := by have := j.isLt; simp at this; omega
                  have htake : t.take j.val = t.take (j.val - 1) ++ [t[j.val - 1]] := by
                    have h := List.take_succ_eq_append_getElem hlt
                    rwa [Nat.sub_add_cancel (by omega)] at h
                  constructor
                  · rw [htake]
                    exact List.Sublist.cons_cons a (List.sublist_append_left _ _)
                  · intro h
                    have hlen := congrArg List.length h
                    simp [List.length_take] at hlen; omega
              · simp [f]
              · intro _
                simp [f, hva]
        obtain ⟨c, hch, hclast, hc1⟩ := hexChain W hvsub
        refine ⟨c, ?_, ?_, ?_⟩
        · refine ⟨fun j => ?_, ?_⟩
          · simp only [Function.comp_apply, Fin.append_right]
            exact hch j
          · simp only [Function.comp_apply, Fin.append_right]
            rw [hclast]
        · rw [Fin.append_right]
          exact hclast
        · rw [Fin.append_left, Fin.append_right]
          exact (hc1 (by omega)).symm
    · exfalso
      have hpos : 0 < d := Fin.pos i
      have hW_pos : 1 ≤ W.length := by
        have hcnt : W.count (e ⟨0, hpos⟩) = m + 1 := by
          simpa [W] using count_magicWord e m ⟨0, hpos⟩
        have hle : W.count (e ⟨0, hpos⟩) ≤ W.length := List.count_le_length
        omega
      omega
  have hMonoChain : ∀ k : Fin d,
      SigmaDefinableWith ({W} : Set (List A)) 1
        (fun u : Fin (d + 1) → List A =>
          ∃ c : Fin (m + 1 + k.val + 1) → List A,
            (∀ t : Fin (m + 1 + k.val), (c t.castSucc).Sublist (c t.succ) ∧
              c t.castSucc ≠ c t.succ) ∧
            (c (Fin.last (m + 1 + k.val))).Sublist W ∧
            (∀ j : Fin d, j ≠ k → ¬ (u j.castSucc).Sublist (c (Fin.last (m + 1 + k.val)))) ∧
            (k = i → ∀ hr' : r ≤ m + 1 + k.val, u (Fin.last d) = c ⟨r, by omega⟩)) := by
    intro k
    let M := m + 1 + k.val
    have hCh := (sigma1_strict_chain_le_const W M).comp
      (k := (d + 1) + (M + 1)) (fun t : Fin (M + 1) => Fin.natAdd (d + 1) t)
    have hAvoid : SigmaDefinableWith ({W} : Set (List A)) 1
        (fun u : Fin ((d + 1) + (M + 1)) → List A =>
          ∀ j ∈ (Finset.univ.filter (· ≠ k) : Finset (Fin d)),
            ¬ (u (Fin.castAdd (M + 1) j.castSucc)).Sublist
                (u (Fin.natAdd (d + 1) (Fin.last M)))) := by
      refine SigmaDefinableWith.finset_all _ fun j _ => ?_
      exact SigmaDefinableWith.var_not_sublist (Fin.castAdd (M + 1) j.castSucc)
        (Fin.natAdd (d + 1) (Fin.last M))
    have hPinR : SigmaDefinableWith ({W} : Set (List A)) 1
        (fun u : Fin ((d + 1) + (M + 1)) → List A =>
          k = i → ∀ hr' : r ≤ M,
            u (Fin.castAdd (M + 1) (Fin.last d)) = u (Fin.natAdd (d + 1) ⟨r, by omega⟩)) := by
      by_cases hki : k = i
      · subst hki
        refine (SigmaDefinableWith.var_eq (S := {W}) (i := 1)
          (Fin.castAdd (M + 1) (Fin.last d)) (Fin.natAdd (d + 1) ⟨r, by omega⟩)).of_iff fun u => ?_
        exact ⟨fun h _ _ => h, fun h => h rfl hr⟩
      · exact (SigmaDefinableWith.const_true (S := {W}) (i := 1)).of_iff fun _ => by simp [hki]
    refine ((hCh.and (hAvoid.and hPinR)).exists_append (m := M + 1)).of_iff fun u => ?_
    constructor
    · rintro ⟨c, ⟨hch, hcl⟩, hav, hpr⟩
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · intro t; simpa [Fin.append_right] using hch t
      · simp only [Function.comp_apply, Fin.append_right] at hcl
        exact hcl
      · intro j hjk
        have h := hav j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩)
        rw [Fin.append_left, Fin.append_right] at h
        exact h
      · intro hki hr'
        have h := hpr hki hr'
        rw [Fin.append_left, Fin.append_right] at h
        exact h
    · rintro ⟨c, hch, hcl, hav, hpr⟩
      refine ⟨c, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro t; simpa [Fin.append_right] using hch t
      · simp only [Function.comp_apply, Fin.append_right]
        exact hcl
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Fin.append_left, Fin.append_right]
        exact hav j hj
      · intro hki hr'
        rw [Fin.append_left, Fin.append_right]
        exact hpr hki hr'
  have hLetAll : SigmaDefinableWith ({W} : Set (List A)) 1
      (fun u : Fin (1 + d) → List A =>
        ∀ j ∈ (Finset.univ : Finset (Fin d)), (u (Fin.natAdd 1 j)).length = 1 ∧
          (u (Fin.natAdd 1 j)).Sublist W) :=
    SigmaDefinableWith.finset_all Finset.univ fun j _ =>
      hLenOne.comp (k := 1 + d) ![Fin.natAdd 1 j]
  have hDistAll : SigmaDefinableWith ({W} : Set (List A)) 1
      (fun u : Fin (1 + d) → List A =>
        ∀ p ∈ ((Finset.univ : Finset (Fin d × Fin d)).filter fun p => p.1 ≠ p.2),
          u (Fin.natAdd 1 p.1) ≠ u (Fin.natAdd 1 p.2)) :=
    SigmaDefinableWith.finset_all _ fun p _ =>
      SigmaDefinableWith.var_ne (Fin.natAdd 1 p.1) (Fin.natAdd 1 p.2)
  have hChainAll : SigmaDefinableWith ({W} : Set (List A)) 1
      (fun u : Fin (1 + d) → List A =>
        ∀ k ∈ (Finset.univ : Finset (Fin d)),
          ∃ c : Fin (m + 1 + k.val + 1) → List A,
            (∀ t : Fin (m + 1 + k.val), (c t.castSucc).Sublist (c t.succ) ∧
              c t.castSucc ≠ c t.succ) ∧
            (c (Fin.last (m + 1 + k.val))).Sublist W ∧
            (∀ j : Fin d, j ≠ k → ¬ (u (Fin.natAdd 1 j)).Sublist (c (Fin.last (m + 1 + k.val)))) ∧
            (k = i → ∀ hr' : r ≤ m + 1 + k.val, u (Fin.castAdd d 0) = c ⟨r, by omega⟩)) := by
    refine SigmaDefinableWith.finset_all Finset.univ fun k _ => ?_
    let idx : Fin (d + 1) → Fin (1 + d) := fun t =>
      Fin.lastCases (Fin.castAdd d 0) (fun j => Fin.natAdd 1 j) t
    refine ((hMonoChain k).comp idx).of_iff fun u => ?_
    simp [idx, Fin.lastCases_last, Fin.lastCases_castSucc]
  refine ((hLetAll.and (hDistAll.and hChainAll)).exists_append (m := d)).of_iff fun v => ?_
  constructor
  · rintro ⟨xs, hlets, hdist, hchains⟩
    have hpi : ∀ j : Fin d, ∃ a : A, xs j = [a] := by
      intro j
      have hlen := (hlets j (Finset.mem_univ j)).1
      simp only [Fin.append_right] at hlen
      cases hxj : xs j with
      | nil => simp [hxj] at hlen
      | cons a t =>
        have ht : t = [] := by simpa [hxj] using hlen
        exact ⟨a, by rw [ht]⟩
    choose π hπ using hpi
    have hπ_inj : Function.Injective π := by
      intro j₁ j₂ h
      by_contra hne
      have hd := hdist (j₁, j₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp only [Fin.append_right, hπ, h] at hd
      exact hd rfl
    let σ : Fin d ≃ Fin d := Equiv.ofBijective (fun j => e.symm (π j))
      (Finite.injective_iff_bijective.mp (e.symm.injective.comp hπ_inj))
    have hle_σ : ∀ k : Fin d, k.val ≤ (σ k).val := by
      intro k
      obtain ⟨c, hch, hcl, hav, _⟩ := hchains k (Finset.mem_univ k)
      have hlo : ∀ (n : ℕ) (hn : n < m + 1 + k.val + 1), n ≤ (c ⟨n, hn⟩).length := by
        intro n
        induction n with
        | zero => intro _; omega
        | succ n ihn =>
          intro hn
          have h1 := ihn (by omega)
          have hch_n := hch ⟨n, by omega⟩
          change (c ⟨n, by omega⟩).Sublist (c ⟨n + 1, hn⟩) ∧
            c ⟨n, by omega⟩ ≠ c ⟨n + 1, hn⟩ at hch_n
          have hle := hch_n.1.length_le
          have hne_len : (c ⟨n, by omega⟩).length ≠ (c ⟨n + 1, hn⟩).length :=
            fun heq => hch_n.2 (hch_n.1.eq_of_length heq)
          omega
      have hlen_ge : m + 1 + k.val ≤ (c (Fin.last (m + 1 + k.val))).length :=
        hlo (m + 1 + k.val) (Nat.lt_succ_self _)
      have honly : c (Fin.last (m + 1 + k.val)) =
          List.replicate (c (Fin.last (m + 1 + k.val))).length (π k) := by
        refine list_eq_replicate_of_all_other_not_mem (π k) _ fun b hb => ?_
        have hsurj : Function.Surjective π := fun b =>
          ⟨σ.symm (e.symm b), by
            have h : e (σ (σ.symm (e.symm b))) = e (e.symm b) :=
              congrArg e (σ.apply_symm_apply (e.symm b))
            dsimp only [σ, Equiv.ofBijective_apply] at h
            simpa only [Equiv.apply_symm_apply] using h⟩
        obtain ⟨j, rfl⟩ := hsurj b
        have hjk : j ≠ k := fun h => hb (congrArg π h)
        have := hav j hjk
        simpa [Fin.append_right, hπ j] using this
      have hcnt : (c (Fin.last (m + 1 + k.val))).length ≤ W.count (π k) := by
        rw [← replicate_sublist_iff, ← honly]
        exact hcl
      have hWcnt : W.count (π k) = m + 1 + (σ k).val := by
        have h1 := count_magicWord e m (σ k)
        simpa [σ, W] using h1
      omega
    have hσ_id : ∀ k : Fin d, σ k = k := by
      have hsum : ∑ k : Fin d, (σ k).val = ∑ k : Fin d, k.val :=
        Equiv.sum_comp σ (fun k : Fin d => k.val)
      intro k
      by_contra hne
      have hlt : k.val < (σ k).val :=
        lt_of_le_of_ne (hle_σ k) fun h => hne (Fin.ext h.symm)
      have hstrict : ∑ j : Fin d, j.val < ∑ j : Fin d, (σ j).val := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ (fun j : Fin d => (σ j).val) (Finset.mem_univ k)]
        have hrest : ∑ j ∈ Finset.univ.erase k, j.val ≤
            ∑ j ∈ Finset.univ.erase k, (σ j).val := by
          clear hsum hne hlt
          induction (Finset.univ.erase k) using Finset.induction with
          | empty => simp
          | @insert x s hx ihs =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx]
            have := hle_σ x
            omega
        omega
      omega
    have hπ_eq : ∀ k : Fin d, π k = e k := by
      intro k
      have := congrArg e (hσ_id k)
      simpa [σ] using this
    obtain ⟨c, hch, hcl, hav, hpr⟩ := hchains i (Finset.mem_univ i)
    have hv0_eq : v 0 = c ⟨r, by omega⟩ := by
      simpa [Fin.append_left] using hpr rfl hr
    have honly_last : c (Fin.last (m + 1 + i.val)) =
        List.replicate (c (Fin.last (m + 1 + i.val))).length (e i) := by
      refine list_eq_replicate_of_all_other_not_mem (e i) _ fun b hb => ?_
      have hne : e.symm b ≠ i := fun h => hb (by rw [← h]; simp)
      have := hav (e.symm b) hne
      simpa [Fin.append_right, hπ, hπ_eq] using this
    have hlast_le : (c (Fin.last (m + 1 + i.val))).length ≤ m + 1 + i.val := by
      have h1 : (c (Fin.last (m + 1 + i.val))).length ≤ W.count (e i) := by
        rw [← replicate_sublist_iff, ← honly_last]
        exact hcl
      rwa [count_magicWord] at h1
    have hlen_c := strict_subword_chain_length hch hlast_le ⟨r, by omega⟩
    have hsub_last : (c ⟨r, by omega⟩).Sublist (c (Fin.last (m + 1 + i.val))) := by
      suffices ∀ (k : ℕ) (hk : r + k < m + 1 + i.val + 1),
          (c ⟨r, by omega⟩).Sublist (c ⟨r + k, hk⟩) by
        have h' := this (m + 1 + i.val - r) (by omega)
        have heq : (⟨r + (m + 1 + i.val - r), by omega⟩ : Fin (m + 1 + i.val + 1)) =
            Fin.last (m + 1 + i.val) := Fin.ext (by simp; omega)
        rwa [heq] at h'
      intro k
      induction k with
      | zero => intro _; exact List.Sublist.refl _
      | succ k ihk =>
        intro hk
        exact (ihk (by omega)).trans (hch ⟨r + k, by omega⟩).1
    have honly_r : c ⟨r, by omega⟩ = List.replicate (c ⟨r, by omega⟩).length (e i) := by
      refine list_eq_replicate_of_all_other_not_mem (e i) _ fun b hb hsub => ?_
      have hne : e.symm b ≠ i := fun h => hb (by rw [← h]; simp)
      have := hav (e.symm b) hne
      simp only [Fin.append_right, hπ, hπ_eq, Equiv.apply_symm_apply] at this
      exact this (hsub.trans hsub_last)
    rw [hv0_eq, honly_r, hlen_c]
  · intro hv0
    refine ⟨fun j => [e j], ?_, ?_, ?_⟩
    · intro j _
      simp only [Fin.append_right, List.length_singleton, true_and]
      have hc : 1 ≤ W.count (e j) := by rw [count_magicWord]; omega
      exact (replicate_sublist_iff (e j) 1 W).mpr hc
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Fin.append_right, ne_eq, List.cons.injEq, and_true]
      exact fun h => hp (e.injective h)
    · intro k _
      let c : Fin (m + 1 + k.val + 1) → List A := fun t => List.replicate t.val (e k)
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · intro t
        refine ⟨?_, ?_⟩
        · simp only [c, Fin.val_castSucc, Fin.val_succ, List.replicate_succ]
          exact List.sublist_cons_self _ _
        · intro h
          have := congrArg List.length h
          simp [c] at this
      · simp only [c, Fin.val_last, replicate_sublist_iff]
        rw [count_magicWord]
      · intro j hjk hsub
        simp only [Fin.append_right, c, Fin.val_last, List.singleton_sublist,
          List.mem_replicate] at hsub
        exact hjk (e.injective hsub.2)
      · intro hki _
        subst hki
        simpa [Fin.append_left, c] using hv0

/-- Every word `w : List A` of length `≤ m` is `Σ₁`-definable over the single constant
`magicWord e m` (for any finite alphabet `A` with `|A| ≥ 2`). -/
theorem sigma1_const_le_of_magicWord {d : ℕ} (e : Fin d ≃ A) (m : ℕ)
    (w : List A) (hw : w.length ≤ m) :
    SigmaDefinableWith ({magicWord e m} : Set (List A)) 1
      (fun v : Fin 1 → List A => v 0 = w) := by
  classical
  let _ : Fintype A := Fintype.ofEquiv (Fin d) e
  let W := magicWord e m
  have hSubConst : ∀ (u : List A),
      SigmaDefinableWith ({W} : Set (List A)) 1 (fun v : Fin 1 → List A => v 0 = u) →
      SigmaDefinableWith ({W} : Set (List A)) 1 (fun v : Fin 1 → List A => u.Sublist (v 0)) ∧
      SigmaDefinableWith ({W} : Set (List A)) 1 (fun v : Fin 1 → List A => ¬ u.Sublist (v 0)) := by
    intro u hu
    constructor
    · refine ((hu.comp (k := 2) ![1]).and
          (SigmaDefinableWith.var_sublist 1 0)).exists_last.of_iff fun v => ?_
      have hsnoc0 : ∀ x : List A, Fin.snoc (α := fun _ => List A) v x 0 = v 0 := fun x =>
        Fin.snoc_castSucc (α := fun _ => List A) x v 0
      have hsnoc1 : ∀ x : List A, Fin.snoc (α := fun _ => List A) v x 1 = x := fun x =>
        Fin.snoc_last (α := fun _ => List A) x v
      constructor
      · rintro ⟨x, hx, hsub⟩
        simp only [Function.comp_apply, Matrix.cons_val_zero, Fin.isValue, hsnoc0,
          hsnoc1] at hx hsub
        rwa [← hx]
      · intro hsub
        refine ⟨u, ?_, ?_⟩
        · simp only [Function.comp_apply, Matrix.cons_val_zero, Fin.isValue, hsnoc1]
        · simp only [hsnoc0, hsnoc1]; exact hsub
    · refine ((hu.comp (k := 2) ![1]).and
          (SigmaDefinableWith.var_not_sublist 1 0)).exists_last.of_iff fun v => ?_
      have hsnoc0 : ∀ x : List A, Fin.snoc (α := fun _ => List A) v x 0 = v 0 := fun x =>
        Fin.snoc_castSucc (α := fun _ => List A) x v 0
      have hsnoc1 : ∀ x : List A, Fin.snoc (α := fun _ => List A) v x 1 = x := fun x =>
        Fin.snoc_last (α := fun _ => List A) x v
      constructor
      · rintro ⟨x, hx, hsub⟩
        simp only [Function.comp_apply, Matrix.cons_val_zero, Fin.isValue, hsnoc0,
          hsnoc1] at hx hsub
        rwa [← hx]
      · intro hsub
        refine ⟨u, ?_, ?_⟩
        · simp only [Function.comp_apply, Matrix.cons_val_zero, Fin.isValue, hsnoc1]
        · simp only [hsnoc0, hsnoc1]; exact hsub
  have hFixCounts : ∀ (u : List A), u.length ≤ m →
      SigmaDefinableWith ({W} : Set (List A)) 1
        (fun v : Fin 1 → List A => ∀ a : A, (v 0).count a = u.count a) := by
    intro u hu
    have hOne : ∀ i : Fin d,
        SigmaDefinableWith ({W} : Set (List A)) 1
          (fun v : Fin 1 → List A => (v 0).count (e i) = u.count (e i)) := by
      intro i
      have hcnt_le : u.count (e i) ≤ m := le_trans (List.count_le_length) hu
      have h1 := (hSubConst _ (sigma1_replicate_of_magicWord e m i (u.count (e i)) (by omega))).1
      have h2 :=
        (hSubConst _ (sigma1_replicate_of_magicWord e m i (u.count (e i) + 1) (by omega))).2
      refine (h1.and h2).of_iff fun v => ?_
      exact (count_eq_iff_replicate_sublist (e i) (v 0) (u.count (e i))).symm
    refine (SigmaDefinableWith.finset_all Finset.univ fun i _ => hOne i).of_iff fun v => ?_
    constructor
    · intro h a
      simpa using h (e.symm a) (Finset.mem_univ _)
    · intro h i _
      exact h (e i)
  suffices ∀ (len : ℕ) (u : List A), u.length = len → len ≤ m →
      SigmaDefinableWith ({W} : Set (List A)) 1 (fun v : Fin 1 → List A => v 0 = u) from
    this w.length w rfl hw
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro u hulen hlenm
    match len with
    | 0 =>
      have hu : u = [] := List.eq_nil_of_length_eq_zero hulen
      subst hu
      by_cases hd0 : 0 < d
      · exact (sigma1_replicate_of_magicWord e m ⟨0, hd0⟩ 0 (by omega)).of_iff fun v => by simp
      · have hEmpty : IsEmpty A := by
          have h0 : d = 0 := by omega
          subst h0
          exact e.symm.isEmpty
        refine (SigmaDefinableWith.const_true (S := {W}) (i := 1)).of_iff fun v => ?_
        cases hv : v 0 with
        | nil => simp
        | cons a _ => exact hEmpty.elim a
    | 1 =>
      cases u with
      | nil => simp at hulen
      | cons a t =>
        have ht : t = [] := by simpa using hulen
        subst ht
        exact (sigma1_replicate_of_magicWord e m (e.symm a) 1 (by omega)).of_iff fun v => by simp
    | 2 =>
      cases u with
      | nil => simp at hulen
      | cons a t =>
        cases t with
        | nil => simp at hulen
        | cons b t' =>
          have ht' : t' = [] := by simpa using hulen
          subst ht'
          by_cases hab : a = b
          · subst hab
            exact (sigma1_replicate_of_magicWord e m (e.symm a) 2 (by omega)).of_iff fun v => by
              simp
          · have hCnt := hFixCounts [a, b] (by simpa using hlenm)
            have hi_ne_j : e.symm a ≠ e.symm b := fun h => hab (e.symm.injective h)
            have hOrd : SigmaDefinableWith ({W} : Set (List A)) 1
                (fun v : Fin 1 → List A =>
                  if e.symm a < e.symm b then (v 0).Sublist W else ¬ (v 0).Sublist W) := by
              by_cases hlt : e.symm a < e.symm b
              · simpa [hlt] using SigmaDefinableWith.var_sublist_const (0 : Fin 1) ⟨W, rfl⟩
              · simpa [hlt] using SigmaDefinableWith.not_var_sublist_const (0 : Fin 1) ⟨W, rfl⟩
            refine (hCnt.and hOrd).of_iff fun v => ?_
            constructor
            · rintro ⟨hcnt, hord⟩
              have hvlen : (v 0).length = 2 := by
                rw [← sum_count_eq_length (v 0), show (2 : ℕ) = ([a, b] : List A).length from rfl,
                  ← sum_count_eq_length [a, b]]
                exact Finset.sum_congr rfl fun x _ => hcnt x
              have ha_mem : a ∈ v 0 := List.count_pos_iff.mp (by rw [hcnt a]; simp [hab])
              have hb_mem : b ∈ v 0 :=
                List.count_pos_iff.mp (by rw [hcnt b]; simp [Ne.symm hab])
              cases hv0 : v 0 with
              | nil => simp [hv0] at hvlen
              | cons x xs =>
                cases xs with
                | nil => simp [hv0] at hvlen
                | cons y ys =>
                  cases ys with
                  | cons _ _ => simp [hv0] at hvlen
                  | nil =>
                    rw [hv0] at ha_mem hb_mem hord
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_mem hb_mem
                    rcases ha_mem with rfl | rfl <;> rcases hb_mem with h1 | h2
                    · exact absurd h1 (Ne.symm hab)
                    · subst h2; rfl
                    · subst h1
                      exfalso
                      have hsub_ba : ([b, a]).Sublist W ↔ e.symm b < e.symm a := by
                        simpa using sublist_pair_magicWord_iff e m hi_ne_j.symm
                      by_cases hlt : e.symm a < e.symm b
                      · simp only [hlt, ↓reduceIte, hsub_ba] at hord
                        exact lt_asymm hlt hord
                      · simp only [hlt, ↓reduceIte, hsub_ba] at hord
                        exact hord (lt_of_le_of_ne (not_lt.mp hlt) hi_ne_j.symm)
                    · exact absurd h2 (Ne.symm hab)
            · rintro hv0
              refine ⟨fun x => by rw [hv0], ?_⟩
              rw [hv0]
              have hsub_ab : ([a, b]).Sublist W ↔ e.symm a < e.symm b := by
                simpa using sublist_pair_magicWord_iff e m hi_ne_j
              by_cases hlt : e.symm a < e.symm b
              · simp [hlt, hsub_ab]
              · simp [hlt, hsub_ab]
    | len' + 3 =>
      let wordsOfLen : (l : ℕ) → Finset (List A) := fun l =>
        (Finset.univ : Finset (Fin l → A)).image List.ofFn
      let shortWords : Finset (List A) := (Finset.range (len' + 3)).biUnion wordsOfLen
      have hmem_short : ∀ w' : List A, w' ∈ shortWords ↔ w'.length < len' + 3 := by
        intro w'
        simp only [shortWords, wordsOfLen, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨l, hl, f, rfl⟩; simpa using hl
        · intro hl
          refine ⟨w'.length, hl, fun j => w'[j], ?_⟩
          exact List.ofFn_getElem
      have hCnt := hFixCounts u (by omega)
      have hShort : SigmaDefinableWith ({W} : Set (List A)) 1
          (fun v : Fin 1 → List A => ∀ w' ∈ shortWords, w'.Sublist (v 0) ↔ w'.Sublist u) := by
        refine SigmaDefinableWith.finset_all shortWords fun w' hw' => ?_
        have hw'_lt : w'.length < len' + 3 := (hmem_short w').mp hw'
        have hw'_def := ih w'.length hw'_lt w' rfl (by omega)
        by_cases hsub : w'.Sublist u
        · exact (hSubConst w' hw'_def).1.of_iff fun v => by simp [hsub]
        · exact (hSubConst w' hw'_def).2.of_iff fun v => by simp [hsub]
      refine (hCnt.and hShort).of_iff fun v => ?_
      constructor
      · rintro ⟨hcnt, hsh⟩
        have hvlen : (v 0).length = len' + 3 := by
          rw [← sum_count_eq_length (v 0), ← hulen, ← sum_count_eq_length u]
          exact Finset.sum_congr rfl fun x _ => hcnt x
        refine (eq_iff_strict_subwords_eq (by omega) (by omega)).mpr fun w' => ?_
        constructor
        · rintro ⟨hsub, hne⟩
          have hlt : w'.length < len' + 3 := by
            have hle := hsub.length_le
            by_contra hge
            exact hne (hsub.eq_of_length (by omega))
          refine ⟨(hsh w' ((hmem_short w').mpr hlt)).mp hsub, fun h => ?_⟩
          rw [h, hulen] at hlt; omega
        · rintro ⟨hsub, hne⟩
          have hlt : w'.length < len' + 3 := by
            have hle := hsub.length_le
            by_contra hge
            exact hne (hsub.eq_of_length (by omega))
          refine ⟨(hsh w' ((hmem_short w').mpr hlt)).mpr hsub, fun h => ?_⟩
          rw [h, hvlen] at hlt; omega
      · intro hv0
        rw [hv0]
        exact ⟨fun _ => rfl, fun _ _ => Iff.rfl⟩

/-- For any finite alphabet `A`, any enumeration `e : Fin (Fintype.card A) ≃ A`, and any
`m ≥ 5`, every relation `Σ₁`-definable over `basicConsts A` is `Σ₁`-definable over the single
constant `{magicWord e m}`. -/
theorem sigma1_of_basicConsts_magicWord [Fintype A] (e : Fin (Fintype.card A) ≃ A)
    {m : ℕ} (hm : 5 ≤ m) {k : ℕ} {R : (Fin k → List A) → Prop}
    (hR : SigmaDefinableWith (basicConsts A) 1 R) :
    SigmaDefinableWith ({magicWord e m} : Set (List A)) 1 R :=
  sigma1_subst_consts
    (fun c hc => sigma1_const_le_of_magicWord e m c (le_trans (mem_basicConsts_iff.mp hc) hm)) hR

/-- Section 4 Remark (infinite family of valid single constants): for `|A| ≥ 3`, any enumeration
`e : Fin (Fintype.card A) ≃ A`, and any `m' ≥ 5`, every recursively enumerable relation
`R ⊆ (A*)^k` is `Σ₁`-definable over `{magicWord e m'}`. -/
theorem sigma1_re_magicWord_family [Fintype A] [Primcodable A]
    (hcard : 3 ≤ Fintype.card A) (e : Fin (Fintype.card A) ≃ A)
    {m' : ℕ} (hm' : 5 ≤ m') {k : ℕ} {R : (Fin k → List A) → Prop} (hRE : REPred R) :
    SigmaDefinableWith ({magicWord e m'} : Set (List A)) 1 R :=
  sigma1_of_basicConsts_magicWord e hm' (sigma1_re_of_card_ge_three hcard hRE)

/-- **Theorem `thm:GPRM-1c`** (Section 4):
Let `A` be a finite alphabet with `|A| ≥ 3`. There exists a fixed word `W ∈ A*` such that every
recursively enumerable relation `R ⊆ (A*)^k` is `Σ₁`-definable in `(A*, ≼, W)`. -/
theorem sigma1_re_single_constant [Fintype A] [Primcodable A]
    (hcard : 3 ≤ Fintype.card A) :
    ∃ W : List A, ∀ (k : ℕ) (R : (Fin k → List A) → Prop),
      REPred R → SigmaDefinableWith ({W} : Set (List A)) 1 R :=
  ⟨magicWord (Fintype.equivFin A).symm 5, fun _ _ hRE =>
    sigma1_re_magicWord_family hcard (Fintype.equivFin A).symm le_rfl hRE⟩

end SingleConstantDefinability

end Papers.arxiv_2210_15642
