module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2205_02168.NullstellensatzDesign

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Universal `ℤ`-Valued Nullstellensatz Design for `fPHP_m^n`

This module constructs a characteristic-independent `ℤ`-valued `(d + 1)`-design for the functional
injective pigeonhole principle `fPHP_m^n` whenever `1 ≤ d` and `d(d + 1)/2 ≤ m`, proving that
`fPHP_m^n` requires `R`-Nullstellensatz degree `Ω(√m)` over every nontrivial commutative ring `R`
(in particular every field `F` of arbitrary characteristic).
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL

public section

/-- Triangular number `k(k + 1)/2`, giving the number of holes used by `phpDesignAux` on
matchings of size `k`. -/
@[expose] public def triNum (k : ℕ) : ℕ := k * (k + 1) / 2

public theorem triNum_eq_div (k : ℕ) : triNum k = k * (k + 1) / 2 := rfl

public theorem triNum_zero : triNum 0 = 0 := rfl

public theorem triNum_succ (k : ℕ) : triNum (k + 1) = triNum k + (k + 1) := by
  unfold triNum
  rcases (Nat.even_mul_succ_self k).two_dvd with ⟨m, hm⟩
  have h2 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [h2, hm]
  omega

private theorem list_length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

/-- Fresh-hole inclusion-exclusion `ℤ`-valued design weights `φ_k(u)` on hole lists `u` of
length `k`. Takes values in `{-1, 0, 1}` and vanishes outside injective lists in `[0, triNum k)`. -/
public def phpDesignAux : List ℕ → ℤ
  | [] => 1
  | a :: tl =>
    let u := a :: tl
    let k := u.length
    let Hk := triNum (k - 1)
    if u.Nodup ∧ (∀ i : Fin k, u.get i < Hk ∨ u.get i = Hk + i.val) then
      let S := (List.finRange k).filter (fun i : Fin k => decide (u.get i = Hk + i.val))
      if S.length = 0 then 0
      else
        let rem := ((List.finRange k).filter (fun i : Fin k => decide (u.get i < Hk))).map
          (fun i : Fin k => u.get i)
        (-1 : ℤ) ^ (S.length - 1) * phpDesignAux rem
    else 0
termination_by u => u.length
decreasing_by
  simp only [List.length_map]
  have hfilt :
      ((List.finRange u.length).filter (fun i : Fin u.length => decide (u.get i < Hk))).length +
      ((List.finRange u.length).filter
        (fun i : Fin u.length => !decide (u.get i < Hk))).length = u.length := by
    simpa [List.length_finRange] using
      list_length_filter_add_not (List.finRange u.length)
        (fun i : Fin u.length => decide (u.get i < Hk))
  have hSsub : S.length ≤
      ((List.finRange u.length).filter
        (fun i : Fin u.length => !decide (u.get i < Hk))).length := by
    refine List.Sublist.length_le ?_
    have hsub : ∀ l : List (Fin u.length),
        (l.filter (fun i => decide (u.get i = Hk + i.val))).Sublist
        (l.filter (fun i => !decide (u.get i < Hk))) := by
      intro l
      induction l with
      | nil => simp
      | cons a' tl' ih =>
        simp only [List.filter_cons]
        split_ifs with h1 h2
        · exact List.Sublist.cons_cons a' ih
        · exfalso
          simp only [decide_eq_true_eq] at h1
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h2
          omega
        · exact List.Sublist.cons a' ih
        · exact ih
    exact hsub (List.finRange u.length)
  dsimp only [Hk, k, u] at hfilt hSsub ⊢
  omega

private theorem phpDesignAux_nil : phpDesignAux [] = 1 := by
  rw [phpDesignAux]

private theorem phpDesignAux_eq (u : List ℕ) (hne : u ≠ []) :
    phpDesignAux u =
      let k := u.length
      let Hk := triNum (k - 1)
      if u.Nodup ∧ (∀ i : Fin k, u.get i < Hk ∨ u.get i = Hk + i.val) then
        let S := (List.finRange k).filter (fun i : Fin k => decide (u.get i = Hk + i.val))
        if S.length = 0 then 0
        else
          let rem := ((List.finRange k).filter (fun i : Fin k => decide (u.get i < Hk))).map
            (fun i : Fin k => u.get i)
          (-1 : ℤ) ^ (S.length - 1) * phpDesignAux rem
      else 0 := by
  cases u with
  | nil => exact (hne rfl).elim
  | cons a tl => rw [phpDesignAux]

private theorem map_get_filter_finRange (w : List ℕ) (p : ℕ → Bool) :
    ((List.finRange w.length).filter (fun i => p (w.get i))).map (fun i => w.get i) =
      w.filter p := by
  have h := List.filter_map (f := w.get) (p := p) (l := List.finRange w.length)
  rw [List.map_get_finRange] at h
  exact h.symm

/-- `phpDesignAux u = 0` if `u` has duplicate entries. -/
public theorem phpDesignAux_eq_zero_of_not_nodup {u : List ℕ} (h : ¬ u.Nodup) :
    phpDesignAux u = 0 := by
  cases u with
  | nil => exact (h List.nodup_nil).elim
  | cons a tl =>
    rw [phpDesignAux_eq _ (List.cons_ne_nil a tl)]
    dsimp only
    exact ite_eq_right (fun ⟨hn, _⟩ => h hn)

/-- `phpDesignAux u = 0` if `u` contains any entry `≥ triNum u.length`. -/
public theorem phpDesignAux_eq_zero_of_ge_triNum {u : List ℕ} {x : ℕ}
    (hx : x ∈ u) (hge : triNum u.length ≤ x) :
    phpDesignAux u = 0 := by
  cases u with
  | nil => simp at hx
  | cons a tl =>
    rw [phpDesignAux_eq _ (List.cons_ne_nil a tl)]
    dsimp only
    have hnot : ¬ (∀ i : Fin (a :: tl).length,
        (a :: tl).get i < triNum ((a :: tl).length - 1) ∨
        (a :: tl).get i = triNum ((a :: tl).length - 1) + i.val) := by
      intro hall
      rcases List.mem_iff_get.mp hx with ⟨i, hi⟩
      have hi' := hall i
      rw [hi] at hi'
      have htri : triNum ((a :: tl).length - 1) + (a :: tl).length = triNum (a :: tl).length := by
        simpa using (triNum_succ tl.length).symm
      have hilt := i.isLt
      omega
    exact ite_eq_right (fun ⟨_, ha⟩ => hnot ha)

/-- Inserting element `h` into a list `u` at position `pos`. -/
@[expose] public def listInsertAt (u : List ℕ) (pos : ℕ) (h : ℕ) : List ℕ :=
  u.take pos ++ h :: u.drop pos

public theorem length_listInsertAt (u : List ℕ) {pos : ℕ} (hpos : pos ≤ u.length) (h : ℕ) :
    (listInsertAt u pos h).length = u.length + 1 := by
  simp [listInsertAt, Nat.min_eq_left hpos]
  omega

private theorem get_listInsertAt_lt (u : List ℕ) {pos : ℕ} (hpos : pos ≤ u.length) (h : ℕ)
    {i : ℕ} (hi : i < pos) :
    (listInsertAt u pos h)[i]'(by rw [length_listInsertAt u hpos]; omega) =
      u[i]'(by omega) := by
  unfold listInsertAt
  rw [List.getElem_append_left (by simp; omega), List.getElem_take]

private theorem get_listInsertAt_eq (u : List ℕ) {pos : ℕ} (hpos : pos ≤ u.length) (h : ℕ) :
    (listInsertAt u pos h)[pos]'(by rw [length_listInsertAt u hpos]; omega) = h := by
  unfold listInsertAt
  have hlen : (u.take pos).length = pos := by simp [Nat.min_eq_left hpos]
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

private theorem get_listInsertAt_gt (u : List ℕ) {pos : ℕ} (hpos : pos ≤ u.length) (h : ℕ)
    {i : ℕ} (hi1 : pos < i) (hi2 : i < u.length + 1) :
    (listInsertAt u pos h)[i]'(by rw [length_listInsertAt u hpos]; omega) =
      u[i - 1]'(by omega) := by
  unfold listInsertAt
  have hlen : (u.take pos).length = pos := by simp [Nat.min_eq_left hpos]
  rw [List.getElem_append_right (by omega)]
  have hsub : i - (u.take pos).length = (i - 1 - pos) + 1 := by omega
  simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
  congr 1
  omega

private theorem nodup_listInsertAt_iff {u : List ℕ} {pos : ℕ} (h : ℕ) :
    (listInsertAt u pos h).Nodup ↔ u.Nodup ∧ h ∉ u := by
  unfold listInsertAt
  have hperm : (u.take pos ++ h :: u.drop pos).Perm (h :: u) := by
    have h1 : (u.take pos ++ h :: u.drop pos).Perm (h :: (u.take pos ++ u.drop pos)) :=
      List.perm_middle
    rwa [List.take_append_drop] at h1
  rw [hperm.nodup_iff, List.nodup_cons, and_comm]

/-- Core inclusion-exclusion identity for `phpDesignAux`: summing over all holes `h < M`
(`M ≥ triNum (u.length + 1)`) when inserting a new pigeon at position `pos` recovers
`phpDesignAux u`. -/
public theorem sum_phpDesignAux_insertAt (u : List ℕ) {pos M : ℕ}
    (hpos : pos ≤ u.length) (hM : triNum (u.length + 1) ≤ M) :
    (∑ h ∈ Finset.range M, phpDesignAux (listInsertAt u pos h)) = phpDesignAux u := by
  suffices ∀ (n : ℕ) (u : List ℕ) (pos M : ℕ), u.length = n →
      pos ≤ u.length → triNum (u.length + 1) ≤ M →
      (∑ h ∈ Finset.range M, phpDesignAux (listInsertAt u pos h)) = phpDesignAux u from
    this u.length u pos M rfl hpos hM
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u pos M hulen hpos hM
    have hpos' : pos ≤ n := hulen ▸ hpos
    have hM' : triNum (n + 1) ≤ M := hulen ▸ hM
    by_cases hnod : u.Nodup
    · set Hk := triNum n
      have htri : triNum (n + 1) = Hk + (n + 1) := triNum_succ n
      have hlen_ins : ∀ h, (listInsertAt u pos h).length = n + 1 := fun h => by
        rw [length_listInsertAt u hpos, hulen]
      have hne_ins : ∀ h, listInsertAt u pos h ≠ [] := fun h heq => by
        have := congrArg List.length heq
        rw [hlen_ins h] at this
        simp at this
      let shiftIdx : Fin n → ℕ := fun j => if j.val < pos then j.val else j.val + 1
      let validBase : Prop := ∀ j : Fin n,
        let val := u[j.val]'(by omega)
        val < Hk ∨ val = Hk + shiftIdx j
      by_cases hvb : validBase
      · by_cases hall_lt : ∀ j : Fin n, u[j.val]'(by omega) < Hk
        · have htarget_lt : Hk + pos < M := by omega
          rw [Finset.sum_eq_single (Hk + pos)]
          · let w := listInsertAt u pos (Hk + pos)
            have hw_len : w.length = n + 1 := hlen_ins (Hk + pos)
            have hw_ne : w ≠ [] := hne_ins (Hk + pos)
            have hw_not_mem : Hk + pos ∉ u := by
              intro hmem
              rcases List.getElem_of_mem hmem with ⟨j, hj, hju⟩
              have hlt := hall_lt ⟨j, by omega⟩
              dsimp at hlt
              omega
            have hw_nodup : w.Nodup :=
              (nodup_listInsertAt_iff (Hk + pos)).mpr ⟨hnod, hw_not_mem⟩
            have htri_w : triNum (w.length - 1) = Hk := by simp [hw_len, Hk]
            have hw_cond : ∀ i : Fin w.length,
                w.get i < triNum (w.length - 1) ∨ w.get i = triNum (w.length - 1) + i.val := by
              intro i
              have hilt := i.isLt
              rw [htri_w]
              change w[i.val] < Hk ∨ w[i.val] = Hk + i.val
              rcases lt_trichotomy i.val pos with hlt | heq | hgt
              · left
                rw [get_listInsertAt_lt u hpos (Hk + pos) hlt]
                exact hall_lt ⟨i.val, by omega⟩
              · right
                have hget : w[i.val] = w[pos]'(by omega) := by congr 1
                rw [hget, get_listInsertAt_eq u hpos (Hk + pos), heq]
              · left
                rw [get_listInsertAt_gt u hpos (Hk + pos) hgt (by omega)]
                exact hall_lt ⟨i.val - 1, by omega⟩
            change phpDesignAux w = phpDesignAux u
            rw [phpDesignAux_eq w hw_ne]
            dsimp only
            rw [ite_eq_left ⟨hw_nodup, hw_cond⟩]
            have hS_eq :
                ((List.finRange w.length).filter fun i : Fin w.length =>
                  decide (w.get i = triNum (w.length - 1) + i.val)) =
                [⟨pos, by omega⟩] := by
              have hp_eq : ∀ i : Fin w.length,
                  decide (w.get i = triNum (w.length - 1) + i.val) =
                  decide (i = ⟨pos, by omega⟩) := by
                intro i
                have hilt := i.isLt
                rw [htri_w]
                change decide (w[i.val] = Hk + i.val) = decide (i = ⟨pos, by omega⟩)
                rcases lt_trichotomy i.val pos with hlt | heq | hgt
                · have hlt' := hall_lt ⟨i.val, by omega⟩
                  dsimp at hlt'
                  rw [get_listInsertAt_lt u hpos (Hk + pos) hlt]
                  have hne1 : u[i.val]'(by omega) ≠ Hk + i.val := by omega
                  have hne2 : i ≠ ⟨pos, by omega⟩ := fun h => by
                    have hv := congrArg Fin.val h; dsimp at hv; omega
                  simp [hne1, hne2]
                · have heqi : i = ⟨pos, by omega⟩ := Fin.ext heq
                  have hget : w[i.val] = w[pos]'(by omega) := by congr 1
                  rw [hget, get_listInsertAt_eq u hpos (Hk + pos), heq, heqi]
                  simp
                · have hlt' := hall_lt ⟨i.val - 1, by omega⟩
                  dsimp at hlt'
                  rw [get_listInsertAt_gt u hpos (Hk + pos) hgt (by omega)]
                  have hne1 : u[i.val - 1]'(by omega) ≠ Hk + i.val := by omega
                  have hne2 : i ≠ ⟨pos, by omega⟩ := fun h => by
                    have hv := congrArg Fin.val h; dsimp at hv; omega
                  simp [hne1, hne2]
              simp_rw [hp_eq]
              have hfilt_eq : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α),
                  l.Nodup → x ∈ l → l.filter (fun y => decide (y = x)) = [x] := by
                intro α _ l x hnd hxm
                induction l with
                | nil => simp at hxm
                | cons y ys ihl =>
                  rw [List.nodup_cons] at hnd
                  simp only [List.filter_cons]
                  by_cases hyx : y = x
                  · subst hyx
                    simp only [decide_true, ↓reduceIte]
                    have : ys.filter (fun z => decide (z = y)) = [] := by
                      rw [List.filter_eq_nil_iff]
                      intro z hz
                      simp only [decide_eq_true_eq]
                      intro hzy
                      exact hnd.1 (hzy ▸ hz)
                    rw [this]
                  · simp only [decide_eq_false hyx, Bool.false_eq_true, ↓reduceIte]
                    exact ihl hnd.2 ((List.mem_cons.mp hxm).resolve_left (Ne.symm hyx))
              exact hfilt_eq (List.finRange w.length) (⟨pos, by omega⟩ : Fin w.length)
                (List.nodup_finRange _) (List.mem_finRange _)
            have hrem_eq :
                (((List.finRange w.length).filter fun i : Fin w.length =>
                  decide (w.get i < triNum (w.length - 1))).map
                  fun i : Fin w.length => w.get i) = u := by
              rw [htri_w, map_get_filter_finRange w (fun x => decide (x < Hk))]
              simp only [w, listInsertAt, List.filter_append, List.filter_cons]
              have hnotlt : ¬ (Hk + pos < Hk) := by omega
              simp only [decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte]
              rw [← List.filter_append, List.take_append_drop, List.filter_eq_self]
              intro x hx
              rcases List.getElem_of_mem hx with ⟨r, hr, rfl⟩
              exact decide_eq_true (hall_lt ⟨r, by omega⟩)
            rw [hS_eq, hrem_eq]
            simp
          · intro h _ hne
            let w := listInsertAt u pos h
            have hw_len : w.length = n + 1 := hlen_ins h
            change phpDesignAux w = 0
            rw [phpDesignAux_eq w (hne_ins h)]
            dsimp only
            split_ifs with hcond hS0
            · rfl
            · exfalso
              have htri' : triNum (w.length - 1) = Hk := by simp [hw_len, Hk]
              have hSnil :
                  ((List.finRange w.length).filter fun i : Fin w.length =>
                    decide (w.get i = triNum (w.length - 1) + i.val)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro i _
                have hilt := i.isLt
                rw [htri', decide_eq_true_eq]
                change w[i.val] ≠ Hk + i.val
                rcases lt_trichotomy i.val pos with hlt | heq | hgt
                · rw [get_listInsertAt_lt u hpos h hlt]
                  have hlt' := hall_lt ⟨i.val, by omega⟩
                  dsimp at hlt'
                  omega
                · have hget : w[i.val] = w[pos]'(by omega) := by congr 1
                  rw [hget, get_listInsertAt_eq u hpos h, heq]
                  exact hne
                · rw [get_listInsertAt_gt u hpos h hgt (by omega)]
                  have hlt' := hall_lt ⟨i.val - 1, by omega⟩
                  dsimp at hlt'
                  omega
              rw [hSnil] at hS0
              exact hS0 rfl
            · rfl
          · intro hnot
            exact absurd (Finset.mem_range.mpr htarget_lt) hnot
        · push Not at hall_lt
          rcases hall_lt with ⟨j₀, hj₀⟩
          have hu_zero : phpDesignAux u = 0 := by
            have hmem : u[j₀.val]'(by omega) ∈ u := List.getElem_mem _
            have htr : triNum u.length = Hk := by rw [hulen]
            exact phpDesignAux_eq_zero_of_ge_triNum hmem (by omega)
          rw [hu_zero]
          let rem0 := u.filter (fun x => decide (x < Hk))
          let s0 := (u.filter (fun x => !decide (x < Hk))).length
          have hs0_pos : 0 < s0 := by
            have hmem : u[j₀.val]'(by omega) ∈ u.filter (fun x => !decide (x < Hk)) := by
              rw [List.mem_filter]
              exact ⟨List.getElem_mem _, by simp [show ¬ u[j₀.val]'(by omega) < Hk by omega]⟩
            exact List.length_pos_of_mem hmem
          have hrem0_len : rem0.length + s0 = n := by
            dsimp only [rem0, s0]
            rw [← hulen]
            exact list_length_filter_add_not u (fun x => decide (x < Hk))
          let pos0 := (u.take pos).filter (fun x => decide (x < Hk)) |>.length
          have hpos0_le : pos0 ≤ rem0.length :=
            List.Sublist.length_le (List.Sublist.filter _ (List.take_sublist pos u))
          have hrem_ins : ∀ h < Hk,
              (listInsertAt u pos h).filter (fun x => decide (x < Hk)) =
                listInsertAt rem0 pos0 h := by
            intro h hh
            simp only [listInsertAt, List.filter_append, List.filter_cons,
              decide_eq_true hh, ↓reduceIte]
            have hrem_split : rem0 =
                (u.take pos).filter (fun x => decide (x < Hk)) ++
                (u.drop pos).filter (fun x => decide (x < Hk)) := by
              dsimp only [rem0]
              rw [← List.filter_append, List.take_append_drop]
            have htk : rem0.take pos0 = (u.take pos).filter (fun x => decide (x < Hk)) := by
              rw [hrem_split, List.take_left]
            have hdr : rem0.drop pos0 = (u.drop pos).filter (fun x => decide (x < Hk)) := by
              rw [hrem_split, List.drop_left]
            rw [htk, hdr]
          have hval_lt : ∀ h < Hk,
              phpDesignAux (listInsertAt u pos h) =
                (-1 : ℤ) ^ (s0 - 1) * phpDesignAux (listInsertAt rem0 pos0 h) := by
            intro h hh
            let w := listInsertAt u pos h
            by_cases hhu : h ∈ u
            · have hnotnod_w : ¬ w.Nodup := fun hnd =>
                ((nodup_listInsertAt_iff h).mp hnd).2 hhu
              have hhr : h ∈ rem0 := List.mem_filter.mpr ⟨hhu, decide_eq_true hh⟩
              have hnotnod_r : ¬ (listInsertAt rem0 pos0 h).Nodup := fun hnd =>
                ((nodup_listInsertAt_iff h).mp hnd).2 hhr
              rw [phpDesignAux_eq_zero_of_not_nodup hnotnod_w,
                phpDesignAux_eq_zero_of_not_nodup hnotnod_r, mul_zero]
            · have hw_nodup : w.Nodup :=
                (nodup_listInsertAt_iff h).mpr ⟨hnod, hhu⟩
              have hw_len : w.length = n + 1 := hlen_ins h
              have htri_w : triNum (w.length - 1) = Hk := by simp [hw_len, Hk]
              have hw_cond : ∀ i : Fin w.length,
                  w.get i < triNum (w.length - 1) ∨ w.get i = triNum (w.length - 1) + i.val := by
                intro i
                have hilt := i.isLt
                rw [htri_w]
                change w[i.val] < Hk ∨ w[i.val] = Hk + i.val
                rcases lt_trichotomy i.val pos with hlt | heq | hgt
                · rw [get_listInsertAt_lt u hpos h hlt]
                  simpa [shiftIdx, hlt] using hvb ⟨i.val, by omega⟩
                · have hget : w[i.val] = w[pos]'(by omega) := by congr 1
                  rw [hget, get_listInsertAt_eq u hpos h]
                  exact Or.inl hh
                · rw [get_listInsertAt_gt u hpos h hgt (by omega)]
                  have hnotlt : ¬ (i.val - 1 < pos) := by omega
                  have hshift : shiftIdx ⟨i.val - 1, by omega⟩ = i.val := by
                    simp [shiftIdx, hnotlt]; omega
                  simpa [hshift] using hvb ⟨i.val - 1, by omega⟩
              change phpDesignAux w = _
              rw [phpDesignAux_eq w (hne_ins h)]
              dsimp only
              rw [ite_eq_left ⟨hw_nodup, hw_cond⟩]
              have hrem_eq :
                  (((List.finRange w.length).filter fun i : Fin w.length =>
                    decide (w.get i < triNum (w.length - 1))).map
                    fun i : Fin w.length => w.get i) =
                  listInsertAt rem0 pos0 h := by
                rw [htri_w, map_get_filter_finRange w (fun x => decide (x < Hk)), hrem_ins h hh]
              have hS_len :
                  ((List.finRange w.length).filter fun i : Fin w.length =>
                    decide (w.get i = triNum (w.length - 1) + i.val)).length =
                  s0 := by
                have hp_eq : ∀ i : Fin w.length,
                    decide (w.get i = triNum (w.length - 1) + i.val) =
                    !decide (w.get i < triNum (w.length - 1)) := by
                  intro i
                  rcases hw_cond i with hlt | heq
                  · have hne : w.get i ≠ triNum (w.length - 1) + i.val := by omega
                    rw [decide_eq_false hne, decide_eq_true hlt]; rfl
                  · have hnotlt : ¬ w.get i < triNum (w.length - 1) := by omega
                    rw [decide_eq_true heq, decide_eq_false hnotlt]; rfl
                simp_rw [hp_eq]
                have htot := list_length_filter_add_not
                  (List.finRange w.length)
                  (fun i : Fin w.length => decide (w.get i < triNum (w.length - 1)))
                have hlen_rem :
                    ((List.finRange w.length).filter fun i : Fin w.length =>
                      decide (w.get i < triNum (w.length - 1))).length =
                    rem0.length + 1 := by
                  have hlen1 := congrArg List.length hrem_eq
                  rw [List.length_map, length_listInsertAt rem0 hpos0_le h] at hlen1
                  exact hlen1
                rw [hlen_rem, List.length_finRange] at htot
                omega
              rw [hS_len, hrem_eq]
              simp [show s0 ≠ 0 by omega]
          have hval_pos : phpDesignAux (listInsertAt u pos (Hk + pos)) =
              (-1 : ℤ) ^ s0 * phpDesignAux rem0 := by
            let w := listInsertAt u pos (Hk + pos)
            have hw_not_mem : Hk + pos ∉ u := by
              intro hmem
              rcases List.getElem_of_mem hmem with ⟨j, hj, hju⟩
              have hjv := hvb ⟨j, by omega⟩
              rw [hju] at hjv
              rcases hjv with hlt | heq
              · omega
              · dsimp [shiftIdx] at heq
                split_ifs at heq <;> omega
            have hw_nodup : w.Nodup :=
              (nodup_listInsertAt_iff (Hk + pos)).mpr ⟨hnod, hw_not_mem⟩
            have hw_len : w.length = n + 1 := hlen_ins (Hk + pos)
            have htri_w : triNum (w.length - 1) = Hk := by simp [hw_len, Hk]
            have hw_cond : ∀ i : Fin w.length,
                w.get i < triNum (w.length - 1) ∨ w.get i = triNum (w.length - 1) + i.val := by
              intro i
              have hilt := i.isLt
              rw [htri_w]
              change w[i.val] < Hk ∨ w[i.val] = Hk + i.val
              rcases lt_trichotomy i.val pos with hlt | heq | hgt
              · rw [get_listInsertAt_lt u hpos (Hk + pos) hlt]
                simpa [shiftIdx, hlt] using hvb ⟨i.val, by omega⟩
              · have hget : w[i.val] = w[pos]'(by omega) := by congr 1
                rw [hget, get_listInsertAt_eq u hpos (Hk + pos), heq]
                exact Or.inr rfl
              · rw [get_listInsertAt_gt u hpos (Hk + pos) hgt (by omega)]
                have hnotlt : ¬ (i.val - 1 < pos) := by omega
                have hshift : shiftIdx ⟨i.val - 1, by omega⟩ = i.val := by
                  simp [shiftIdx, hnotlt]; omega
                simpa [hshift] using hvb ⟨i.val - 1, by omega⟩
            change phpDesignAux w = _
            rw [phpDesignAux_eq w (hne_ins (Hk + pos))]
            dsimp only
            rw [ite_eq_left ⟨hw_nodup, hw_cond⟩]
            have hrem_eq :
                (((List.finRange w.length).filter fun i : Fin w.length =>
                  decide (w.get i < triNum (w.length - 1))).map
                  fun i : Fin w.length => w.get i) = rem0 := by
              rw [htri_w, map_get_filter_finRange w (fun x => decide (x < Hk))]
              simp only [w, listInsertAt, List.filter_append, List.filter_cons]
              have hnotlt : ¬ Hk + pos < Hk := by omega
              simp only [decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte]
              rw [← List.filter_append, List.take_append_drop]
            have hS_len :
                ((List.finRange w.length).filter fun i : Fin w.length =>
                  decide (w.get i = triNum (w.length - 1) + i.val)).length =
                s0 + 1 := by
              have hp_eq : ∀ i : Fin w.length,
                  decide (w.get i = triNum (w.length - 1) + i.val) =
                  !decide (w.get i < triNum (w.length - 1)) := by
                intro i
                rcases hw_cond i with hlt | heq
                · have hne : w.get i ≠ triNum (w.length - 1) + i.val := by omega
                  rw [decide_eq_false hne, decide_eq_true hlt]; rfl
                · have hnotlt : ¬ w.get i < triNum (w.length - 1) := by omega
                  rw [decide_eq_true heq, decide_eq_false hnotlt]; rfl
              simp_rw [hp_eq]
              have htot := list_length_filter_add_not
                (List.finRange w.length)
                (fun i : Fin w.length => decide (w.get i < triNum (w.length - 1)))
              have hlen_rem :
                  ((List.finRange w.length).filter fun i : Fin w.length =>
                    decide (w.get i < triNum (w.length - 1))).length =
                  rem0.length := by
                have hlen1 := congrArg List.length hrem_eq
                rw [List.length_map] at hlen1
                exact hlen1
              rw [hlen_rem, List.length_finRange] at htot
              omega
            rw [hS_len, hrem_eq]
            simp
          have hval_other : ∀ h, Hk ≤ h → h ≠ Hk + pos →
              phpDesignAux (listInsertAt u pos h) = 0 := by
            intro h hge hne
            let w := listInsertAt u pos h
            have hw_len : w.length = n + 1 := hlen_ins h
            change phpDesignAux w = 0
            rw [phpDesignAux_eq w (hne_ins h)]
            dsimp only
            have hnot : ¬ (∀ i : Fin w.length,
                w.get i < triNum (w.length - 1) ∨ w.get i = triNum (w.length - 1) + i.val) := by
              intro hall
              have hi := hall ⟨pos, by omega⟩
              have htri' : triNum (w.length - 1) = Hk := by simp [hw_len, Hk]
              rw [htri'] at hi
              change w[pos]'(by omega) < Hk ∨ w[pos]'(by omega) = Hk + pos at hi
              rw [get_listInsertAt_eq u hpos h] at hi
              omega
            exact ite_eq_right (fun ⟨_, ha⟩ => hnot ha)
          have hHk_le : Hk ≤ M := by omega
          have hpos_lt_M : Hk + pos < M := by omega
          have hsplit :
              (∑ h ∈ Finset.range M, phpDesignAux (listInsertAt u pos h)) =
              (∑ h ∈ Finset.range Hk, phpDesignAux (listInsertAt u pos h)) +
              phpDesignAux (listInsertAt u pos (Hk + pos)) := by
            have hsub : Finset.range Hk ⊆ Finset.range M := Finset.range_mono hHk_le
            rw [← Finset.sum_sdiff hsub, add_comm]
            congr 1
            rw [Finset.sum_eq_single (Hk + pos)]
            · intro h hh hne
              rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hh
              exact hval_other h (by omega) hne
            · intro hnot
              exfalso
              apply hnot
              rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range]
              exact ⟨hpos_lt_M, by omega⟩
          rw [hsplit, hval_pos]
          have hsum_lt :
              (∑ h ∈ Finset.range Hk, phpDesignAux (listInsertAt u pos h)) =
                (-1 : ℤ) ^ (s0 - 1) *
                (∑ h ∈ Finset.range Hk, phpDesignAux (listInsertAt rem0 pos0 h)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h hh => hval_lt h (Finset.mem_range.mp hh)
          rw [hsum_lt]
          have hrem_lt_n : rem0.length < n := by omega
          have htri_rem : triNum (rem0.length + 1) ≤ Hk := by
            dsimp only [Hk, triNum]
            have hle : rem0.length + 1 ≤ n := by omega
            exact Nat.div_le_div_right (Nat.mul_le_mul hle (Nat.add_le_add_right hle 1))
          have hih := ih rem0.length hrem_lt_n rem0 pos0 Hk rfl hpos0_le htri_rem
          rw [hih]
          have hsign : (-1 : ℤ) ^ s0 = -((-1 : ℤ) ^ (s0 - 1)) := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : s0 ≠ 0) with ⟨k, hk⟩
            rw [hk]
            simp [pow_succ]
          rw [hsign]
          ring
      · dsimp only [validBase] at hvb
        push Not at hvb
        rcases hvb with ⟨j₀, hj₀_ge, hj₀_ne⟩
        have hu_zero : phpDesignAux u = 0 := by
          have hmem : u[j₀.val]'(by omega) ∈ u := List.getElem_mem _
          have htr : triNum u.length = Hk := by rw [hulen]
          exact phpDesignAux_eq_zero_of_ge_triNum hmem (by omega)
        rw [hu_zero]
        refine Finset.sum_eq_zero fun h _ => ?_
        let w := listInsertAt u pos h
        have hw_len : w.length = n + 1 := hlen_ins h
        change phpDesignAux w = 0
        rw [phpDesignAux_eq w (hne_ins h)]
        dsimp only
        have hnot : ¬ (∀ i : Fin w.length,
            w.get i < triNum (w.length - 1) ∨ w.get i = triNum (w.length - 1) + i.val) := by
          intro hall
          let idx : Fin w.length := ⟨shiftIdx j₀, by
            dsimp only [shiftIdx]; split_ifs <;> omega⟩
          have hi := hall idx
          have htri' : triNum (w.length - 1) = Hk := by simp [hw_len, Hk]
          rw [htri'] at hi
          change w[idx.val] < Hk ∨ w[idx.val] = Hk + idx.val at hi
          have hval : w[idx.val] = u[j₀.val]'(by omega) := by
            dsimp only [idx, shiftIdx]
            split_ifs with hlt
            · exact get_listInsertAt_lt u hpos h hlt
            · have hgt := get_listInsertAt_gt u hpos h (i := j₀.val + 1) (by omega) (by omega)
              simpa [Nat.add_sub_cancel] using hgt
          rw [hval] at hi
          dsimp only [idx] at hi
          omega
        exact ite_eq_right (fun ⟨_, ha⟩ => hnot ha)
    · rw [phpDesignAux_eq_zero_of_not_nodup hnod]
      refine Finset.sum_eq_zero fun h _ => ?_
      apply phpDesignAux_eq_zero_of_not_nodup
      intro hnd
      exact hnod ((nodup_listInsertAt_iff h).mp hnd).1

/-- Polynomial axioms for the functional injective pigeonhole principle `fPHP_m^n` over `R`:
boolean axioms, pigeon axioms `1 - ∑_h x_{u,h}`, functionality `x_{u,h₁} x_{u,h₂}`, and
injectivity `x_{u₁,h} x_{u₂,h}`. -/
@[expose] public noncomputable def fphpPolys (R : Type*) [CommRing R] (n m : ℕ) :
    List (MvPolynomial (Fin n × Fin m) R) :=
  let bools := Algebraic.boolAxioms (Fin n × Fin m) R
  let pigeons := (List.finRange n).map fun u =>
    (1 : MvPolynomial (Fin n × Fin m) R) - ∑ h : Fin m, MvPolynomial.X (u, h)
  let funcs := ((List.finRange n).flatMap fun u =>
    (List.finRange m).flatMap fun h₁ =>
      ((List.finRange m).filter (· ≠ h₁)).map fun h₂ =>
        MvPolynomial.X (u, h₁) * MvPolynomial.X (u, h₂))
  let injs := ((List.finRange m).flatMap fun h =>
    (List.finRange n).flatMap fun u₁ =>
      ((List.finRange n).filter (· ≠ u₁)).map fun u₂ =>
        MvPolynomial.X (u₁, h) * MvPolynomial.X (u₂, h))
  bools ++ pigeons ++ funcs ++ injs

public theorem fphpPolys_eq_append (R : Type*) [CommRing R] (n m : ℕ) :
    fphpPolys R n m =
      let bools := Algebraic.boolAxioms (Fin n × Fin m) R
      let pigeons := (List.finRange n).map fun u =>
        (1 : MvPolynomial (Fin n × Fin m) R) - ∑ h : Fin m, MvPolynomial.X (u, h)
      let funcs := ((List.finRange n).flatMap fun u =>
        (List.finRange m).flatMap fun h₁ =>
          ((List.finRange m).filter (· ≠ h₁)).map fun h₂ =>
            MvPolynomial.X (u, h₁) * MvPolynomial.X (u, h₂))
      let injs := ((List.finRange m).flatMap fun h =>
        (List.finRange n).flatMap fun u₁ =>
          ((List.finRange n).filter (· ≠ u₁)).map fun u₂ =>
            MvPolynomial.X (u₁, h) * MvPolynomial.X (u₂, h))
      bools ++ pigeons ++ funcs ++ injs := rfl

/-- Extract the sorted hole list of a partial matching support `S : Finset (Fin n × Fin m)`,
returning `none` if `S` violates functionality or injectivity. -/
public noncomputable def matchingHoleList {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    Option (List ℕ) := by
  classical
  exact if (∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a.2 = b.2) ∧
      (∀ a ∈ S, ∀ b ∈ S, a.2 = b.2 → a.1 = b.1) then
    some ((List.finRange n).filterMap fun u =>
      if h : ∃ y : Fin m, (u, y) ∈ S then some (Classical.choose h).val else none)
  else none

/-- Universal `R`-valued `(d + 1)`-design for `fPHP_m^n` whenever `1 ≤ d` and `triNum d ≤ m`. -/
public noncomputable def fphpDesign (R : Type*) [CommRing R] (n m d : ℕ)
    (hd : 1 ≤ d) (hm : triNum d ≤ m) :
    NSDesign (fphpPolys R n m) (d + 1) := by
  classical
  let weight : Finset (Fin n × Fin m) → ℤ := fun S =>
    match matchingHoleList S with
    | none => 0
    | some L => phpDesignAux L
  let lin : MvPolynomial (Fin n × Fin m) R →ₗ[R] R :=
    mvPolyLinearMap fun mon => (weight mon.support : R)
  have hlin_mon : ∀ (mon : (Fin n × Fin m) →₀ ℕ) (c : R),
      lin (MvPolynomial.monomial mon c) = c * (weight mon.support : R) :=
    mvPolyLinearMap_monomial fun mon => (weight mon.support : R)
  have hweight_empty : weight ∅ = 1 := by
    have hml : matchingHoleList (∅ : Finset (Fin n × Fin m)) = some [] := by
      unfold matchingHoleList
      simp
    simp [weight, hml, phpDesignAux_nil]
  have hweight_conflict_func : ∀ {S : Finset (Fin n × Fin m)} {u : Fin n} {h₁ h₂ : Fin m},
      h₁ ≠ h₂ → (u, h₁) ∈ S → (u, h₂) ∈ S → weight S = 0 := by
    intro S u h₁ h₂ hne h1 h2
    have hml : matchingHoleList S = none := by
      unfold matchingHoleList
      rw [ite_eq_right_iff.mpr (fun ⟨hf, _⟩ => (hne (hf (u, h₁) h1 (u, h₂) h2 rfl)).elim)]
    simp [weight, hml]
  have hweight_conflict_inj : ∀ {S : Finset (Fin n × Fin m)} {u₁ u₂ : Fin n} {h : Fin m},
      u₁ ≠ u₂ → (u₁, h) ∈ S → (u₂, h) ∈ S → weight S = 0 := by
    intro S u₁ u₂ h hne h1 h2
    have hml : matchingHoleList S = none := by
      unfold matchingHoleList
      rw [ite_eq_right_iff.mpr (fun ⟨_, hi⟩ => (hne (hi (u₁, h) h1 (u₂, h) h2 rfl)).elim)]
    simp [weight, hml]
  refine ⟨lin, ?_, ?_⟩
  · have h1 : (1 : MvPolynomial (Fin n × Fin m) R) = MvPolynomial.monomial 0 1 := rfl
    rw [h1, hlin_mon]
    simp [hweight_empty]
  · intro f hf q hdeg
    rw [MvPolynomial.as_sum q, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun mon hmon => ?_
    have hmsum : mon.sum (fun _ k => k) ≤ q.totalDegree := MvPolynomial.le_totalDegree hmon
    have hsc : MvPolynomial.monomial mon (q.coeff mon) * f =
        q.coeff mon • (MvPolynomial.monomial mon 1 * f) := by
      rw [← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsc, map_smul]
    suffices h0 : lin (MvPolynomial.monomial mon 1 * f) = 0 by simp [h0]
    simp only [fphpPolys, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter] at hf
    rcases hf with ((hf | hf) | hf) | hf
    · rw [Algebraic.mem_boolAxioms] at hf
      rcases hf with ⟨v, rfl⟩
      simp only [Algebraic.boolAxiom, sq, mul_sub, map_sub]
      have hm1 : (MvPolynomial.monomial mon (1 : R) * (MvPolynomial.X v * MvPolynomial.X v) :
            MvPolynomial (Fin n × Fin m) R) =
          MvPolynomial.monomial (mon + Finsupp.single v 1 + Finsupp.single v 1) 1 := by
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_assoc]
      have hm2 : (MvPolynomial.monomial mon (1 : R) * MvPolynomial.X v :
            MvPolynomial (Fin n × Fin m) R) =
          MvPolynomial.monomial (mon + Finsupp.single v 1) 1 := by
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hm1, hm2, hlin_mon, hlin_mon]
      have hsup : (mon + Finsupp.single v 1 + Finsupp.single v 1).support =
          (mon + Finsupp.single v 1).support := by
        ext w
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply]
        by_cases hw : w = v
        · subst hw; simp [Finsupp.single_eq_same]
        · simp [hw]
      rw [hsup, sub_self]
    · rcases hf with ⟨u, _, rfl⟩
      by_cases hnt : Nontrivial R
      swap
      · rw [not_nontrivial_iff_subsingleton] at hnt
        exact Subsingleton.elim _ _
      rw [mul_sub, mul_one, Finset.mul_sum, map_sub, map_sum, hlin_mon, one_mul]
      have hterm : ∀ h : Fin m,
          lin (MvPolynomial.monomial mon 1 * MvPolynomial.X (u, h)) =
            (weight (insert (u, h) mon.support) : R) := by
        intro h
        have hm1 : (MvPolynomial.monomial mon (1 : R) * MvPolynomial.X (u, h) :
              MvPolynomial (Fin n × Fin m) R) =
            MvPolynomial.monomial (mon + Finsupp.single (u, h) 1) 1 := by
          simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        rw [hm1, hlin_mon, one_mul]
        congr 2
        ext w
        simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
        by_cases hw : w = (u, h)
        · subst hw; simp [Finsupp.single_eq_same]
        · simp [hw]
      simp_rw [hterm]
      rw [← Int.cast_sum, ← Int.cast_sub]
      suffices hz : weight mon.support - ∑ h : Fin m, weight (insert (u, h) mon.support) = 0 by
        rw [hz, Int.cast_zero]
      apply sub_eq_zero.mpr
      symm
      set S := mon.support
      by_cases hvalid :
          (∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a.2 = b.2) ∧
          (∀ a ∈ S, ∀ b ∈ S, a.2 = b.2 → a.1 = b.1)
      · by_cases hu_mem : ∃ h₀ : Fin m, (u, h₀) ∈ S
        · rcases hu_mem with ⟨h₀, hh₀⟩
          rw [Finset.sum_eq_single h₀]
          · rw [Finset.insert_eq_of_mem hh₀]
          · intro h _ hne
            exact hweight_conflict_func hne (Finset.mem_insert_self _ _)
              (Finset.mem_insert_of_mem hh₀)
          · intro hnot; exact absurd (Finset.mem_univ h₀) hnot
        · have hS_card : S.card < d := by
            have hm_pos : 0 < m := by
              have htri1 : 1 ≤ triNum d := by
                cases d with
                | zero => omega
                | succ d' => rw [triNum_succ]; omega
              omega
            have h1 : 1 ≤ ((1 : MvPolynomial (Fin n × Fin m) R) -
                ∑ h : Fin m, MvPolynomial.X (u, h)).totalDegree := by
              let h0 : Fin m := ⟨0, hm_pos⟩
              have hc :
                  ((1 : MvPolynomial (Fin n × Fin m) R) -
                    ∑ h : Fin m, MvPolynomial.X (u, h)).coeff (Finsupp.single (u, h0) 1) = -1 := by
                rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one]
                have hne0 : (0 : (Fin n × Fin m) →₀ ℕ) ≠ Finsupp.single (u, h0) 1 := by
                  intro h0e
                  have := DFunLike.congr_fun h0e (u, h0)
                  simp [Finsupp.single_eq_same] at this
                rw [ite_eq_right_iff.mpr (fun h => (hne0 h).elim)]
                rw [MvPolynomial.coeff_sum]
                rw [Finset.sum_eq_single h0]
                · simp [MvPolynomial.coeff_X]
                · intro h _ hne
                  rw [MvPolynomial.coeff_X]
                  have hnes : Finsupp.single (u, h) 1 ≠ Finsupp.single (u, h0) 1 := by
                    intro heq
                    have hval := DFunLike.congr_fun heq (u, h)
                    have hne' : (u, h0) ≠ (u, h) := fun e => hne (Prod.mk.inj e).2.symm
                    simp [hne'] at hval
                  exact ite_eq_right_iff.mpr (fun h' => (hnes h').elim)
                · intro hnot; exact absurd (Finset.mem_univ h0) hnot
              have hmem1 : Finsupp.single (u, h0) 1 ∈
                  ((1 : MvPolynomial (Fin n × Fin m) R) -
                    ∑ h : Fin m, MvPolynomial.X (u, h)).support := by
                rw [MvPolynomial.mem_support_iff, hc]
                exact neg_ne_zero.mpr one_ne_zero
              simpa using MvPolynomial.le_totalDegree hmem1
            have hS_le : S.card ≤ mon.sum (fun _ k => k) := by
              calc S.card = ∑ _ ∈ S, 1 := by simp
                _ ≤ ∑ v ∈ S, mon v := Finset.sum_le_sum fun v hv =>
                  Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
            omega
          let fL : Fin n → Option ℕ := fun v =>
            if h : ∃ y : Fin m, (v, y) ∈ S then some (Classical.choose h).val else none
          let L : List ℕ := (List.finRange n).filterMap fL
          have hmlS : matchingHoleList S = some L := by
            unfold matchingHoleList
            rw [ite_eq_left_iff.mpr (fun h => (h hvalid).elim)]
          have hL_len : L.length = S.card := by
            have hcard_u : L.length = (S.image Prod.fst).card := by
              have hfilt : L.length =
                  ((List.finRange n).filter fun v => decide (∃ y, (v, y) ∈ S)).length := by
                dsimp only [L, fL]
                clear hmlS hS_card
                induction List.finRange n with
                | nil => rfl
                | cons a tl ih =>
                  simp only [List.filterMap_cons, List.filter_cons]
                  by_cases h : ∃ y, (a, y) ∈ S <;> simp [h, ih]
              rw [hfilt]
              have htoFin :
                  ((List.finRange n).filter fun v => decide (∃ y, (v, y) ∈ S)).toFinset =
                  S.image Prod.fst := by
                ext v
                simp [Finset.mem_image]
              rw [← htoFin, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
            have hinj : Set.InjOn Prod.fst (S : Set (Fin n × Fin m)) := by
              intro a ha b hb heq
              exact Prod.ext heq (hvalid.1 a ha b hb heq)
            rw [hcard_u, Finset.card_image_of_injOn hinj]
          let pos : ℕ := ((List.finRange n).take u.val |>.filterMap fL).length
          have hpos_le : pos ≤ L.length := by
            dsimp only [pos, L]
            have hsub : ((List.finRange n).take u.val).Sublist (List.finRange n) :=
              List.take_sublist _ _
            exact (hsub.filterMap fL).length_le
          have hweight_ins : ∀ h : Fin m,
              weight (insert (u, h) S) = phpDesignAux (listInsertAt L pos h.val) := by
            intro h
            by_cases hh_used : ∃ v : Fin n, (v, h) ∈ S
            · rcases hh_used with ⟨v, hvS⟩
              have hvu : v ≠ u := fun heq => hu_mem ⟨h, heq ▸ hvS⟩
              rw [hweight_conflict_inj hvu (Finset.mem_insert_of_mem hvS)
                (Finset.mem_insert_self _ _)]
              symm
              apply phpDesignAux_eq_zero_of_not_nodup
              intro hnd
              have hnotmem := ((nodup_listInsertAt_iff h.val).mp hnd).2
              apply hnotmem
              dsimp only [L]
              rw [List.mem_filterMap]
              refine ⟨v, List.mem_finRange v, ?_⟩
              dsimp only [fL]
              have hex : ∃ y : Fin m, (v, y) ∈ S := ⟨h, hvS⟩
              simp only [hex, ↓reduceDIte, Option.some.injEq]
              exact congrArg Fin.val (hvalid.1 _ (Classical.choose_spec hex) _ hvS rfl)
            · have hvalid' :
                  (∀ a ∈ insert (u, h) S, ∀ b ∈ insert (u, h) S, a.1 = b.1 → a.2 = b.2) ∧
                  (∀ a ∈ insert (u, h) S, ∀ b ∈ insert (u, h) S, a.2 = b.2 → a.1 = b.1) := by
                refine ⟨?_, ?_⟩
                · intro a ha b hb heq
                  rcases Finset.mem_insert.mp ha with rfl | ha <;>
                  rcases Finset.mem_insert.mp hb with rfl | hb
                  · rfl
                  · dsimp at heq
                    exact (hu_mem ⟨b.2, by rw [heq]; exact hb⟩).elim
                  · dsimp at heq
                    exact (hu_mem ⟨a.2, by rw [← heq]; exact ha⟩).elim
                  · exact hvalid.1 a ha b hb heq
                · intro a ha b hb heq
                  rcases Finset.mem_insert.mp ha with rfl | ha <;>
                  rcases Finset.mem_insert.mp hb with rfl | hb
                  · rfl
                  · dsimp at heq
                    exact (hh_used ⟨b.1, by rw [heq]; exact hb⟩).elim
                  · dsimp at heq
                    exact (hh_used ⟨a.1, by rw [← heq]; exact ha⟩).elim
                  · exact hvalid.2 a ha b hb heq
              have hml' : matchingHoleList (insert (u, h) S) =
                  some (listInsertAt L pos h.val) := by
                unfold matchingHoleList
                rw [ite_eq_left_iff.mpr (fun h' => (h' hvalid').elim)]
                congr 1
                let fL' : Fin n → Option ℕ := fun v =>
                  if h' : ∃ y : Fin m, (v, y) ∈ insert (u, h) S then
                    some (Classical.choose h').val
                  else none
                have hfL'_eq : ∀ v : Fin n, v ≠ u → fL' v = fL v := by
                  intro v hvu
                  dsimp only [fL', fL]
                  have hiff : (∃ y : Fin m, (v, y) ∈ insert (u, h) S) ↔
                      (∃ y : Fin m, (v, y) ∈ S) := by
                    constructor
                    · rintro ⟨y, hy⟩
                      rcases Finset.mem_insert.mp hy with heq | hyS
                      · exact (hvu (Prod.mk.inj heq).1).elim
                      · exact ⟨y, hyS⟩
                    · rintro ⟨y, hyS⟩; exact ⟨y, Finset.mem_insert_of_mem hyS⟩
                  by_cases hex : ∃ y : Fin m, (v, y) ∈ S
                  · have hex' := hiff.mpr hex
                    simp only [hex', hex, ↓reduceDIte, Option.some.injEq]
                    have hmem1 := Classical.choose_spec hex'
                    have hmem2 := Classical.choose_spec hex
                    exact congrArg Fin.val
                      (hvalid'.1 _ hmem1 _ (Finset.mem_insert_of_mem hmem2) rfl)
                  · have hex' : ¬ ∃ y : Fin m, (v, y) ∈ insert (u, h) S := mt hiff.mp hex
                    simp only [hex', hex, ↓reduceDIte]
                have hfL'_u : fL' u = some h.val := by
                  dsimp only [fL']
                  have hex' : ∃ y : Fin m, (u, y) ∈ insert (u, h) S :=
                    ⟨h, Finset.mem_insert_self _ _⟩
                  simp only [hex', ↓reduceDIte, Option.some.injEq]
                  exact congrArg Fin.val (hvalid'.1 _ (Classical.choose_spec hex') _
                    (Finset.mem_insert_self _ _) rfl)
                have hfL_u : fL u = none := by
                  dsimp only [fL]
                  simp only [hu_mem, ↓reduceDIte]
                have hfr_split : List.finRange n =
                    (List.finRange n).take u.val ++ u :: (List.finRange n).drop (u.val + 1) := by
                  have h1 := List.take_append_drop u.val (List.finRange n)
                  have h2 : (List.finRange n).drop u.val =
                      u :: (List.finRange n).drop (u.val + 1) := by
                    rw [List.drop_eq_getElem_cons (by simp)]
                    simp
                  rw [← h2, h1]
                have hL_split : L =
                    ((List.finRange n).take u.val).filterMap fL ++
                    ((List.finRange n).drop (u.val + 1)).filterMap fL := by
                  dsimp only [L]
                  conv_lhs => rw [hfr_split]
                  simp [List.filterMap_append, hfL_u]
                have htake_eq : ((List.finRange n).take u.val).filterMap fL' =
                    ((List.finRange n).take u.val).filterMap fL := by
                  refine List.filterMap_congr fun v hv => ?_
                  apply hfL'_eq
                  rcases List.getElem_of_mem hv with ⟨j, hj, rfl⟩
                  rw [List.getElem_take]
                  intro heq
                  have hv1 : j < u.val := by simp [List.length_take] at hj; omega
                  have hv2 := congrArg Fin.val heq
                  simp at hv2
                  omega
                have hdrop_eq : ((List.finRange n).drop (u.val + 1)).filterMap fL' =
                    ((List.finRange n).drop (u.val + 1)).filterMap fL := by
                  refine List.filterMap_congr fun v hv => ?_
                  apply hfL'_eq
                  rcases List.getElem_of_mem hv with ⟨j, hj, rfl⟩
                  rw [List.getElem_drop]
                  intro heq
                  have hv2 := congrArg Fin.val heq
                  simp at hv2
                  omega
                change (List.finRange n).filterMap fL' = listInsertAt L pos h.val
                conv_lhs => rw [hfr_split]
                rw [List.filterMap_append, List.filterMap_cons, hfL'_u, htake_eq, hdrop_eq]
                unfold listInsertAt
                rw [hL_split, List.take_left, List.drop_left]
              simp [weight, hml']
          simp_rw [hweight_ins]
          have hsum_fin :
              (∑ h : Fin m, phpDesignAux (listInsertAt L pos h.val)) =
              ∑ h ∈ Finset.range m, phpDesignAux (listInsertAt L pos h) := by
            rw [Fin.sum_univ_eq_sum_range (fun h => phpDesignAux (listInsertAt L pos h)) m]
          rw [hsum_fin]
          have htri_le : triNum (L.length + 1) ≤ m := by
            have hle : L.length + 1 ≤ d := by omega
            refine le_trans ?_ hm
            dsimp only [triNum]
            exact Nat.div_le_div_right (Nat.mul_le_mul hle (Nat.add_le_add_right hle 1))
          rw [sum_phpDesignAux_insertAt L hpos_le htri_le]
          simp [weight, hmlS]
      · have hS0 : weight S = 0 := by
          dsimp only [weight]
          have hml0 : matchingHoleList S = none := by
            unfold matchingHoleList
            exact ite_eq_right_iff.mpr (fun h => (hvalid h).elim)
          rw [hml0]
        rw [hS0]
        refine Finset.sum_eq_zero fun h _ => ?_
        have hnot' : ¬ ((∀ a ∈ insert (u, h) S, ∀ b ∈ insert (u, h) S, a.1 = b.1 → a.2 = b.2) ∧
            (∀ a ∈ insert (u, h) S, ∀ b ∈ insert (u, h) S, a.2 = b.2 → a.1 = b.1)) := by
          rintro ⟨hf, hi⟩
          exact hvalid ⟨fun a ha b hb => hf a (Finset.mem_insert_of_mem ha) b
              (Finset.mem_insert_of_mem hb),
            fun a ha b hb => hi a (Finset.mem_insert_of_mem ha) b
              (Finset.mem_insert_of_mem hb)⟩
        dsimp only [weight]
        have hml0 : matchingHoleList (insert (u, h) S) = none := by
          unfold matchingHoleList
          exact ite_eq_right_iff.mpr (fun h' => (hnot' h').elim)
        rw [hml0]
    · rcases hf with ⟨u, _, h₁, _, h₂, hh₂, rfl⟩
      have hne : h₂ ≠ h₁ := of_decide_eq_true hh₂.2
      have hm1 : (MvPolynomial.monomial mon (1 : R) *
            (MvPolynomial.X (u, h₁) * MvPolynomial.X (u, h₂)) :
            MvPolynomial (Fin n × Fin m) R) =
          MvPolynomial.monomial (mon + Finsupp.single (u, h₁) 1 + Finsupp.single (u, h₂) 1) 1 := by
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_assoc]
      rw [hm1, hlin_mon, one_mul]
      have h1 : (u, h₁) ∈
          (mon + Finsupp.single (u, h₁) 1 + Finsupp.single (u, h₂) 1).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      have h2 : (u, h₂) ∈
          (mon + Finsupp.single (u, h₁) 1 + Finsupp.single (u, h₂) 1).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      rw [hweight_conflict_func hne.symm h1 h2, Int.cast_zero]
    · rcases hf with ⟨h, _, u₁, _, u₂, hu₂, rfl⟩
      have hne : u₂ ≠ u₁ := of_decide_eq_true hu₂.2
      have hm1 : (MvPolynomial.monomial mon (1 : R) *
            (MvPolynomial.X (u₁, h) * MvPolynomial.X (u₂, h)) :
            MvPolynomial (Fin n × Fin m) R) =
          MvPolynomial.monomial (mon + Finsupp.single (u₁, h) 1 + Finsupp.single (u₂, h) 1) 1 := by
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_assoc]
      rw [hm1, hlin_mon, one_mul]
      have h1 : (u₁, h) ∈
          (mon + Finsupp.single (u₁, h) 1 + Finsupp.single (u₂, h) 1).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      have h2 : (u₂, h) ∈
          (mon + Finsupp.single (u₁, h) 1 + Finsupp.single (u₂, h) 1).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      rw [hweight_conflict_inj hne.symm h1 h2, Int.cast_zero]

/-- Characteristic-independent `F-NS` degree lower bound for `fPHP_m^n`: over every nontrivial
commutative ring `R`, `fPHP_m^n` has no degree-`d` NS refutation whenever `1 ≤ d` and
`d(d + 1)/2 ≤ m`. -/
public theorem fphp_not_ns_refutable (R : Type*) [CommRing R] [Nontrivial R]
    (n m d : ℕ) (hd : 1 ≤ d) (hm : triNum d ≤ m) :
    ¬ NS.RefutableInDegree (fphpPolys R n m) d :=
  not_refutableInDegree_of_nsDesign (fphpDesign R n m d hd hm) (Nat.lt_succ_self d)

end

end Papers.arxiv_2205_02168
