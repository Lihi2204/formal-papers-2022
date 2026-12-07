module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.HornSROIQHard
import Papers.arxiv_2203_09361.HornSROIQCorShift
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Corollary 1: No Polynomial-Size Datalog¬-Rewriting for Horn-SROIQ IQs

This module proves **Corollary 1** (`cor:horn-sroiq-no-polynomial-rewriting`):
Horn-$\mathcal{SROIQ}$ TBoxes and unary instance queries (IQs) do not admit polynomial-size
Datalog¬-rewritings.
The proof compresses any stratification to `≤ R.length + 1` strata, packages the polynomial-size
rewriting as a 0-step PDDL domain advice string, and applies `constStepPDDL_mem_EXP 0` together
with `TwoEXP ⊈ EXP/poly`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing Turing.MultiTapeTM Cslib.Complexity

private theorem mem_foldr_union_iff {α β : Type*} [DecidableEq β] (f : α → Finset β)
    (l : List α) (x : β) :
    x ∈ l.foldr (fun a acc => f a ∪ acc) (∅ : Finset β) ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

private theorem mem_foldr_insert_iff {α β : Type*} [DecidableEq β] (f : α → β)
    (l : List α) (x : β) :
    x ∈ l.foldr (fun a acc => insert (f a) acc) (∅ : Finset β) ↔ ∃ a ∈ l, f a = x := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_insert, ih, List.mem_cons, exists_eq_or_imp]
    exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

/-- Order-preserving compression of any `Stratification R` so that `numStrata ≤ R.length + 1`,
`stratum p = 0` for all `p ∉ R.headPreds`, and the least Herbrand model is preserved identically. -/
private theorem compress_stratification {R : DatalogProgram} (S : Stratification R) :
    ∃ S' : Stratification R, S'.numStrata ≤ R.length + 1 ∧
      (∀ p, p ∉ R.headPreds → S'.stratum p = 0) ∧
      ∀ (O : Finset ℕ) (s : State), R.model S' O s = R.model S O s := by
  let used : List ℕ := ((R.map fun r => S.stratum r.head.pred).dedup).mergeSort (· ≤ ·)
  have hperm : used.Perm (R.map fun r => S.stratum r.head.pred).dedup := List.mergeSort_perm _ _
  have hnodup : used.Nodup := hperm.nodup_iff.mpr (List.nodup_dedup _)
  have hsorted : used.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega) _).imp (by intro a b h; simpa using h)
  have hstrict : used.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hsorted ⊢
    intro i j hi hj hij
    have hle := hsorted i j hi hj hij
    have hne : used[i] ≠ used[j] := fun heq => by
      have hfin : (⟨i, hi⟩ : Fin used.length) = ⟨j, hj⟩ :=
        List.nodup_iff_injective_getElem.mp hnodup heq
      exact Nat.ne_of_lt hij (congrArg Fin.val hfin)
    omega
  have hused_len : used.length ≤ R.length := by
    have h1 : used.length = (R.map fun r => S.stratum r.head.pred).dedup.length := hperm.length_eq
    have h2 := List.Sublist.length_le (List.dedup_sublist (R.map fun r => S.stratum r.head.pred))
    simp only [List.length_map] at h2; omega
  have hmem_used : ∀ r ∈ R, S.stratum r.head.pred ∈ used := fun r hr =>
    hperm.mem_iff.mpr (List.mem_dedup.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩))
  let rank (k : ℕ) : ℕ := used.countP (fun x => decide (x < k))
  have hrank_get : ∀ (i : ℕ) (hi : i < used.length), rank used[i] = i := by
    intro i hi
    have hlt_iff : ∀ (j : ℕ) (hj : j < used.length), used[j] < used[i] ↔ j < i := by
      intro j hj
      rw [List.pairwise_iff_getElem] at hstrict
      constructor
      · intro hlt
        by_contra hge
        have hle : i ≤ j := Nat.le_of_not_lt hge
        rcases eq_or_lt_of_le hle with rfl | hgt
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (hstrict i j hi hj hgt)
      · exact fun hlt => hstrict j i hj hi hlt
    have hcnt : ∀ (l : List ℕ) (p : ℕ → Bool),
        l.countP p = ((List.range l.length).filter fun j =>
          if h : j < l.length then p l[j] else false).length := by
      intro l p
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.countP_cons, List.length_cons, List.range_succ_eq_map, List.filter_cons,
          List.filter_map, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
        have hcomp : ((fun j => if h : j < tl.length + 1 then p (a :: tl)[j] else false) ∘
              Nat.succ) =
            (fun x => if h : x < tl.length then p tl[x] else false) := by
          funext x
          dsimp only [Function.comp_apply]
          by_cases hx : x < tl.length
          · have hx1 : x + 1 < tl.length + 1 := by omega
            simp [hx, hx1]
          · have hx1 : ¬ (x + 1 < tl.length + 1) := by omega
            simp [hx, hx1]
        rw [ih, hcomp]
        cases p a
        · simp only [Bool.false_eq_true, ↓reduceIte, List.length_map, Nat.add_zero]
        · simp only [↓reduceIte, List.length_cons, List.length_map]
    dsimp only [rank]
    rw [hcnt used (fun x => decide (x < used[i]))]
    have hfilt : (List.range used.length).filter
        (fun j => if h : j < used.length then decide (used[j] < used[i]) else false) =
        List.range i := by
      have h1 : ∀ l : List ℕ, (∀ x ∈ l, x < used.length) →
          l.filter (fun j => if h : j < used.length then decide (used[j] < used[i]) else false) =
          l.filter (fun j => decide (j < i)) := by
        intro l hl
        apply List.filter_congr; intro j hj
        have hjlt := hl j hj
        simp only [hjlt, ↓reduceDIte, decide_eq_decide]
        exact hlt_iff j hjlt
      rw [h1 _ (fun x hx => List.mem_range.mp hx)]
      have hsub : List.range used.length =
          List.range i ++ (List.range (used.length - i)).map (· + i) := by
        apply List.ext_getElem (by simp; omega)
        intro k hk1 hk2
        by_cases hki : k < i
        · simp [List.getElem_append_left, hki]
        · have hge : (List.range i).length ≤ k := by rw [List.length_range]; omega
          rw [List.getElem_append_right hge]
          simp only [List.getElem_map, List.getElem_range, List.length_range]; omega
      rw [hsub, List.filter_append]
      have hf1 : (List.range i).filter (fun j => decide (j < i)) = List.range i :=
        List.filter_eq_self.mpr fun x hx => by simp [List.mem_range.mp hx]
      have hf2 : ((List.range (used.length - i)).map (· + i)).filter
          (fun j => decide (j < i)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by
          rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; simp
      rw [hf1, hf2, List.append_nil]
    rw [hfilt, List.length_range]
  have hrank_lt : ∀ k ∈ used, rank k < used.length := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
    rw [hrank_get i hi]; exact hi
  have hrank_mono : ∀ {a b}, a ≤ b → rank a ≤ rank b := fun {a b} hab =>
    List.countP_mono_left fun x _ hx => by simp at hx ⊢; omega
  have hrank_strict : ∀ {a b}, a ∈ used → a < b → rank a < rank b := by
    intro a b ha hab
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    by_cases hb : b ∈ used
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      rw [hrank_get i hi, hrank_get j hj]
      rw [List.pairwise_iff_getElem] at hstrict
      by_contra hge
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt
      · exact lt_irrefl _ hab
      · exact lt_asymm hab (hstrict j i hj hi hlt)
    · have hcnt : ∀ l : List ℕ, used[i] ∈ l →
          l.countP (fun x => decide (x < used[i])) < l.countP (fun x => decide (x < b)) := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons hd tl ih =>
          simp only [List.countP_cons]
          rcases List.mem_cons.mp hl with rfl | htl
          · have hle : tl.countP (fun x => decide (x < used[i])) ≤
                tl.countP (fun x => decide (x < b)) :=
              List.countP_mono_left fun x _ hx => by simp at hx ⊢; omega
            simp [hab]; omega
          · have hlt_tl := ih htl
            by_cases h1' : hd < used[i]
            · have h2' : hd < b := lt_trans h1' hab
              simp [h1', h2']; omega
            · by_cases h2' : hd < b <;> simp [h1', h2'] <;> omega
      exact hcnt used (List.getElem_mem hi)
  let S' : Stratification R :=
    { numStrata := used.length + 1
      stratum := fun p => if p ∈ R.headPreds then rank (S.stratum p) + 1 else 0
      head_lt := fun r hr => by
        have hm : r.head.pred ∈ R.headPreds := by
          rw [DatalogProgram.headPreds_def, mem_foldr_insert_iff]; exact ⟨r, hr, rfl⟩
        simp only [hm, ↓reduceIte]
        exact Nat.succ_lt_succ (hrank_lt _ (hmem_used r hr))
      pos_le := fun r hr l hl hpos => by
        have hm : r.head.pred ∈ R.headPreds := by
          rw [DatalogProgram.headPreds_def, mem_foldr_insert_iff]; exact ⟨r, hr, rfl⟩
        simp only [hm, ↓reduceIte]
        split_ifs with hml
        · exact Nat.succ_le_succ (hrank_mono (S.pos_le r hr l hl hpos))
        · exact Nat.zero_le _
      neg_lt := fun r hr l hl hneg => by
        have hm : r.head.pred ∈ R.headPreds := by
          rw [DatalogProgram.headPreds_def, mem_foldr_insert_iff]; exact ⟨r, hr, rfl⟩
        simp only [hm, ↓reduceIte]
        split_ifs with hml
        · rw [DatalogProgram.headPreds_def, mem_foldr_insert_iff] at hml
          obtain ⟨r', hr', heq⟩ := hml
          have hmem' : S.stratum l.atom.pred ∈ used := heq ▸ hmem_used r' hr'
          exact Nat.succ_lt_succ (hrank_strict hmem' (S.neg_lt r hr l hl hneg))
        · exact Nat.succ_pos _ }
  refine ⟨S', by dsimp [S']; omega, fun p hp => by simp [S', hp], fun O s => ?_⟩
  set base : Set GroundAtom := { a | a ∈ s }
  have hskip : ∀ {k : ℕ}, (∀ r ∈ R, S.stratum r.head.pred ≠ k) →
      R.evalStrata S.stratum O base (k + 1) = R.evalStrata S.stratum O base k := by
    intro k hk
    apply Set.Subset.antisymm
    · apply OrderHom.lfp_le
      intro a ha
      rcases ha with h | ⟨r, hr, hsk, _, _, _, _⟩
      · exact h
      · exact absurd hsk (hk r hr)
    · exact evalStrata_mono_step R S.stratum O base k
  have hskip_range : ∀ {a b : ℕ}, a ≤ b →
      (∀ r ∈ R, S.stratum r.head.pred < a ∨ b ≤ S.stratum r.head.pred) →
      R.evalStrata S.stratum O base b = R.evalStrata S.stratum O base a := by
    intro a b hab hgap
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [hskip fun r hr heq => by rcases hgap r hr with h | h <;> omega, ih fun r hr => by
          rcases hgap r hr with h | h
          · exact Or.inl h
          · exact Or.inr (by omega)]
  have hS'1 : R.evalStrata S'.stratum O base 1 = base := by
    apply Set.Subset.antisymm
    · apply OrderHom.lfp_le
      intro a ha
      rcases ha with h | ⟨r, hr, hsk, _, _, _, _⟩
      · exact h
      · have hm : r.head.pred ∈ R.headPreds := by
          rw [DatalogProgram.headPreds_def, mem_foldr_insert_iff]; exact ⟨r, hr, rfl⟩
        simp [S', hm] at hsk
    · exact evalStrata_mono_step R S'.stratum O base 0
  let thresh (m : ℕ) : ℕ := if h : m < used.length then used[m] else S.numStrata
  have hthresh_eq : ∀ m ≤ used.length,
      R.evalStrata S'.stratum O base (m + 1) = R.evalStrata S.stratum O base (thresh m) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [hS'1]
      have h0 : ∀ r ∈ R, S.stratum r.head.pred < 0 ∨ thresh 0 ≤ S.stratum r.head.pred := by
        intro r hr; right
        dsimp only [thresh]
        split_ifs with hlt
        · obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp (hmem_used r hr)
          rw [← heq]
          by_cases hj0 : j = 0
          · subst hj0; exact le_rfl
          · rw [List.pairwise_iff_getElem] at hstrict
            exact le_of_lt (hstrict 0 j hlt hj (by omega))
        · exfalso
          obtain ⟨j, hj, _⟩ := List.mem_iff_getElem.mp (hmem_used r hr); omega
      exact (hskip_range (Nat.zero_le _) h0).symm
    | succ m ih =>
      intro hm
      have hmlt : m < used.length := by omega
      have hih := ih (by omega)
      have hth_m : thresh m = used[m] := by simp [thresh, hmlt]
      rw [hth_m] at hih
      have hsame_step : R.evalStrata S'.stratum O base (m + 2) =
          R.evalStrata S.stratum O base (used[m] + 1) := by
        have hstepEq : stratumStep R S'.stratum (m + 1) O
              (R.evalStrata S'.stratum O base (m + 1)) =
            stratumStep R S.stratum used[m] O (R.evalStrata S.stratum O base used[m]) := by
          ext X a
          rw [hih]
          simp only [stratumStep_def]
          refine or_congr Iff.rfl (exists_congr fun r => ?_)
          by_cases hr : r ∈ R
          · have hmp : r.head.pred ∈ R.headPreds := by
              rw [DatalogProgram.headPreds_def, mem_foldr_insert_iff]; exact ⟨r, hr, rfl⟩
            obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp (hmem_used r hr)
            refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
            simp only [S', hmp, ↓reduceIte, ← hjEq, hrank_get j hj, Nat.add_right_cancel_iff]
            constructor
            · rintro rfl; rfl
            · intro h
              have hfin : (⟨j, hj⟩ : Fin used.length) = ⟨m, hmlt⟩ :=
                List.nodup_iff_injective_getElem.mp hnodup h
              exact congrArg Fin.val hfin
          · simp [hr]
        change OrderHom.lfp (stratumStep R S'.stratum (m + 1) O _) =
          OrderHom.lfp (stratumStep R S.stratum used[m] O _)
        rw [hstepEq]
      rw [hsame_step]
      have hle_next : used[m] + 1 ≤ thresh (m + 1) := by
        dsimp only [thresh]
        split_ifs with hlt1
        · rw [List.pairwise_iff_getElem] at hstrict
          exact hstrict m (m + 1) hmlt hlt1 (Nat.lt_succ_self m)
        · have hmM := List.getElem_mem hmlt
          rw [hperm.mem_iff, List.mem_dedup, List.mem_map] at hmM
          obtain ⟨r, hr, hreq⟩ := hmM
          rw [← hreq]; exact S.head_lt r hr
      have hgap : ∀ r ∈ R, S.stratum r.head.pred < used[m] + 1 ∨
          thresh (m + 1) ≤ S.stratum r.head.pred := by
        intro r hr
        obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp (hmem_used r hr)
        rw [← hjEq]
        rw [List.pairwise_iff_getElem] at hstrict
        by_cases hjm : j ≤ m
        · left
          rcases eq_or_lt_of_le hjm with rfl | hlt
          · omega
          · have := hstrict j m hj hmlt hlt; omega
        · right
          dsimp only [thresh]
          split_ifs with hlt1
          · rcases eq_or_lt_of_le (show m + 1 ≤ j by omega) with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (hstrict (m + 1) j hlt1 hj hlt)
          · omega
      exact (hskip_range hle_next hgap).symm
  have hfin := hthresh_eq used.length le_rfl
  simp only [thresh, lt_irrefl, ↓reduceDIte] at hfin
  exact hfin

private theorem length_le_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a tl ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    omega

private theorem enc_mem_le_encList {α : Type} (e : α ↪ List Bool) {l : List α} {x : α}
    (hx : x ∈ l) : (e x).length ≤ (encList e l).length := by
  induction l with
  | nil => simp at hx
  | cons a tl ih =>
    have h1 : (encList e (a :: tl)).length = 2 * (e a).length + 1 + (encList e tl).length := by
      simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp hx with rfl | htl
    · omega
    · have := ih htl; omega

private theorem encList_length_le {α : Type} (e : α ↪ List Bool) (l : List α) (M : ℕ)
    (hM : ∀ x ∈ l, (e x).length ≤ M) :
    (encList e l).length ≤ l.length * (2 * M + 2) + 1 := by
  induction l with
  | nil => simp [encList_nil]
  | cons a tl ih =>
    have h1 : (encList e (a :: tl)).length = 2 * (e a).length + 1 + (encList e tl).length := by
      simp only [encList_cons, List.length_append, length_frame]
    have ha := hM a List.mem_cons_self
    have htl := ih fun x hx => hM x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons]
    nlinarith

private theorem encNat_le_encTerm (c : ℕ) : (encNat c).length ≤ (encTerm (.const c)).length := by
  simp [encTerm_def, encNat, mkEnc_def]

private theorem encTerm_le_encAtom {a : Atom} {t : Term} (ht : t ∈ a.args) :
    (encTerm t).length ≤ (encAtom a).length := by
  have h1 : (encAtom a).length = 2 * (encPredSym a.pred).length + 1 +
      (encList encTerm a.args).length := length_encPair _
  have h2 := enc_mem_le_encList encTerm ht
  omega

private theorem encPredSym_le_encAtom (a : Atom) :
    (encPredSym a.pred).length ≤ (encAtom a).length := by
  have h1 : (encAtom a).length = 2 * (encPredSym a.pred).length + 1 +
      (encList encTerm a.args).length := length_encPair _
  omega

private theorem encAtom_le_encDatalogRule_head (r : DatalogRule) :
    (encAtom r.head).length ≤ (encDatalogRule r).length := by
  have h1 : (encDatalogRule r).length = 2 * (encAtom r.head).length + 1 +
      (encList encLiteral r.body).length := length_encPair _
  omega

private theorem encAtom_le_encDatalogRule_body {r : DatalogRule} {l : Literal} (hl : l ∈ r.body) :
    (encAtom l.atom).length ≤ (encDatalogRule r).length := by
  have h1 : (encDatalogRule r).length = 2 * (encAtom r.head).length + 1 +
      (encList encLiteral r.body).length := length_encPair _
  have h2 := enc_mem_le_encList encLiteral hl
  have h3 : (encLiteral l).length = 2 * (encBool l.pos).length + 1 + (encAtom l.atom).length :=
    length_encPair _
  omega

private theorem encNat_const_le_encProg {R : DatalogProgram} {c : ℕ} (hc : c ∈ R.consts) :
    (encNat c).length ≤ (encDatalogProgram R).length := by
  rw [DatalogProgram.consts_def, mem_foldr_union_iff] at hc
  obtain ⟨r, hr, hcr⟩ := hc
  have hrule := enc_mem_le_encList encDatalogRule hr
  rcases Finset.mem_union.mp hcr with hhd | hbd
  · have hct := (Atom.mem_consts_iff _ _).mp hhd
    exact (encNat_le_encTerm c).trans ((encTerm_le_encAtom hct).trans
      ((encAtom_le_encDatalogRule_head r).trans hrule))
  · rw [mem_foldr_union_iff] at hbd
    obtain ⟨l, hl, hcl⟩ := hbd
    have hct := (Atom.mem_consts_iff _ _).mp hcl
    exact (encNat_le_encTerm c).trans ((encTerm_le_encAtom hct).trans
      ((encAtom_le_encDatalogRule_body hl).trans hrule))

private theorem card_consts_le_encProg (R : DatalogProgram) :
    R.consts.card ≤ (encDatalogProgram R).length := by
  have hat : ∀ a : Atom, a.consts.card ≤ (encAtom a).length := by
    intro a
    have h1 : a.consts.card ≤ a.args.length := by
      have hsub : a.consts ⊆ a.args.toFinset.biUnion Term.consts := by
        intro c hc
        have ht := (Atom.mem_consts_iff _ _).mp hc
        exact Finset.mem_biUnion.mpr ⟨.const c, List.mem_toFinset.mpr ht, by simp [Term.consts_eq2]⟩
      calc a.consts.card ≤ (a.args.toFinset.biUnion Term.consts).card := Finset.card_le_card hsub
        _ ≤ ∑ t ∈ a.args.toFinset, t.consts.card := Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ a.args.toFinset, 1 := Finset.sum_le_sum fun t _ => by
            cases t <;> simp [Term.consts_eq1, Term.consts_eq2]
        _ = a.args.toFinset.card := by simp
        _ ≤ a.args.length := List.toFinset_card_le _
    have h2 := length_le_encList encTerm a.args
    have h3 : (encAtom a).length = 2 * (encPredSym a.pred).length + 1 +
        (encList encTerm a.args).length := length_encPair _
    omega
  have hrule : ∀ r : DatalogRule, r.consts.card ≤ (encDatalogRule r).length := by
    intro r
    have hbody : (r.body.foldr (fun (l : Literal) (acc : Finset ℕ) => l.atom.consts ∪ acc) ∅).card ≤
        (encList encLiteral r.body).length := by
      induction r.body with
      | nil => simp [encList_nil]
      | cons l tl ih =>
        have h1 : (encList encLiteral (l :: tl)).length =
            2 * (encLiteral l).length + 1 + (encList encLiteral tl).length := by
          simp only [encList_cons, List.length_append, length_frame]
        have h2 : (encLiteral l).length =
            2 * (encBool l.pos).length + 1 + (encAtom l.atom).length := length_encPair _
        have h3 := hat l.atom
        have hu := Finset.card_union_le l.atom.consts
          (tl.foldr (fun (l : Literal) (acc : Finset ℕ) => l.atom.consts ∪ acc) ∅)
        simp only [List.foldr_cons]; omega
    have h1 : (encDatalogRule r).length = 2 * (encAtom r.head).length + 1 +
        (encList encLiteral r.body).length := length_encPair _
    have hu := Finset.card_union_le r.head.consts
      (r.body.foldr (fun (l : Literal) (acc : Finset ℕ) => l.atom.consts ∪ acc) ∅)
    have hh := hat r.head
    dsimp only [DatalogRule.consts_def]; omega
  induction R with
  | nil => simp [DatalogProgram.consts_def]
  | cons r tl ih =>
    have h1 : (encDatalogProgram (r :: tl)).length =
        2 * (encDatalogRule r).length + 1 + (encDatalogProgram tl).length := by
      simp only [encDatalogProgram_def, encList_cons, List.length_append, length_frame]
    have hr := hrule r
    have hu := Finset.card_union_le r.consts (DatalogProgram.consts tl)
    change (r.consts ∪ DatalogProgram.consts tl).card ≤ (encDatalogProgram (r :: tl)).length
    omega

private theorem adv_poly_bound (c d cD dD n B0 P : ℕ)
    (hB0 : B0 = cD * (n + 1) ^ dD) (hP : P ≤ c * (B0 + 1) ^ d) :
    4 * B0 + 54 * (P * P) + 166 * P + 200 ≤
      (500 * (c + 2) ^ 4 * (cD + 2) ^ (4 * d + 4)) * (n + 1) ^ (4 * dD * (d + 1) + 4) := by
  have hQ1 : B0 + 1 ≤ (cD + 2) * (n + 1) ^ dD := by
    have : 1 ≤ (n + 1) ^ dD := Nat.one_le_pow dD (n + 1) (Nat.succ_pos n)
    rw [hB0]; nlinarith
  have hP2 : P ≤ (c + 2) * (cD + 2) ^ d * (n + 1) ^ (dD * d) := by
    calc P ≤ c * (B0 + 1) ^ d := hP
      _ ≤ (c + 2) * ((cD + 2) * (n + 1) ^ dD) ^ d :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hQ1 d)
      _ = (c + 2) * (cD + 2) ^ d * (n + 1) ^ (dD * d) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]; ring
  set A := (c + 2) * (cD + 2) ^ d
  set E := (n + 1) ^ (dD * d)
  set C := (c + 2) ^ 4 * (cD + 2) ^ (4 * d + 4)
  set M := (n + 1) ^ (4 * dD * (d + 1) + 4)
  have hA1 : 1 ≤ A := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
  have hE1 : 1 ≤ E := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hC1 : 1 ≤ C := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hpow1 : (n + 1) ^ dD ≤ M := Nat.pow_le_pow_right (Nat.succ_pos n) (by nlinarith)
  have hpow2 : E * E ≤ M := by
    dsimp only [E]; rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (Nat.succ_pos n) (by nlinarith)
  have hcoef1 : cD + 2 ≤ C := by
    have h1 : 1 ≤ (c + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h2 : (cD + 2) ^ 1 ≤ (cD + 2) ^ (4 * d + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [pow_one] at h2; dsimp only [C]; nlinarith
  have hcoef2 : A * A ≤ C := by
    dsimp only [A, C]
    have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (cD + 2) ^ (2 * d) ≤ (cD + 2) ^ (4 * d + 4) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have : ((c + 2) * (cD + 2) ^ d) * ((c + 2) * (cD + 2) ^ d) =
        (c + 2) ^ 2 * (cD + 2) ^ (2 * d) := by rw [pow_two, two_mul, Nat.pow_add]; ring
    rw [this]; exact Nat.mul_le_mul h1 h2
  have hB0_CM : B0 ≤ C * M := by
    calc B0 = cD * (n + 1) ^ dD := hB0
      _ ≤ (cD + 2) * (n + 1) ^ dD := Nat.mul_le_mul_right _ (by omega)
      _ ≤ C * M := Nat.mul_le_mul hcoef1 hpow1
  have hPP_CM : P * P ≤ C * M := by
    calc P * P ≤ (A * E) * (A * E) := Nat.mul_le_mul hP2 hP2
      _ = (A * A) * (E * E) := by ring
      _ ≤ C * M := Nat.mul_le_mul hcoef2 hpow2
  have hP_CM : P ≤ C * M := by
    have hP_le_PP : P ≤ A * A * (E * E) :=
      hP2.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_right A hA1) (Nat.le_mul_of_pos_right E hE1))
    exact hP_le_PP.trans (Nat.mul_le_mul hcoef2 hpow2)
  have h1_CM : 1 ≤ C * M := Nat.mul_pos hC1 hM1
  have hRHS : (500 * (c + 2) ^ 4 * (cD + 2) ^ (4 * d + 4)) * M = 500 * (C * M) := by
    dsimp only [C]; ring
  rw [hRHS]; omega

private theorem encNat_bits_len_le_succ {m k : ℕ} (h : m ≤ 2 ^ k) : (encNat m).length ≤ k + 1 := by
  have hpow : m < 2 ^ (k + 1) := by
    rw [pow_succ']
    have := Nat.one_le_pow k 2 (by norm_num)
    omega
  change m.bits.length ≤ k + 1
  exact bits_length_le_of_lt_two_pow hpow

private theorem concept_role_pred_ar_le2 (cs rs : List ℕ) :
    ∀ p ∈ cs.map conceptPred ++ rs.map rolePred, p.arity ≤ 2 := by
  intro p hp
  simp only [List.mem_append, List.mem_map] at hp
  rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact by simp [conceptPred_def]
  · exact by simp [rolePred_def]

private theorem hornSROIQ_compile_advice
    (c d cD dD n B0 : ℕ) (baseP : List PredSym)
    (R : DatalogProgram) (S' : Stratification R) (ansPred : PredSym)
    (hS'num : S'.numStrata ≤ R.length + 1)
    (hS'zero : ∀ p, p ∉ R.headPreds → S'.stratum p = 0)
    (hbaseP_ar : ∀ p ∈ baseP, p.arity ≤ 2)
    (hbp_le : (encList encPredSym baseP).length ≤ B0)
    (hrwLen : (encDatalogProgram R).length ≤ c * (B0 + 1) ^ d)
    (hB0 : B0 = cD * (n + 1) ^ dD) :
    ∃ (dom : PDDLDomain) (extra : List ℕ) (goal : FOFormula),
      (encPair encPDDLDomain (encPair (encList encNat) encFOFormula)
        (dom, (extra, goal))).length ≤
        (500 * ((33 * c + 138) + 2) ^ 4 * (cD + 2) ^ (4 * (d + 2) + 4)) *
          (n + 1) ^ (4 * dD * ((d + 2) + 1) + 4) ∧
      ∀ (init : State),
        (∀ a ∈ init, a.pred ∈ baseP ∧ a.args.length = a.pred.arity) →
        init.adom = {0} →
        let task : PDDLTask := ⟨dom, 0 :: extra, init, goal⟩
        task.WellFormed ∧
        (task.IsPlan [] ↔ (ansPred ∈ R.headPreds ∨ ansPred ∈ baseP) ∧
          ⟨ansPred, [0]⟩ ∈ R.model S' ({0} ∪ R.consts) init) := by
  set P : ℕ := (encDatalogProgram R).length
  let M : ℕ := baseP.foldr (fun p acc => max p.id acc) 0 + 1
  let shiftP : PredSym → PredSym := fun p => ⟨p.id + M, p.arity⟩
  let copyRules : DatalogProgram := baseP.map fun p =>
    ⟨⟨shiftP p, (List.range p.arity).map Term.var⟩,
     [⟨true, ⟨p, (List.range p.arity).map Term.var⟩⟩]⟩
  let prog' : DatalogProgram := copyRules ++ R.mapPred shiftP
  let strat' : PredSym → ℕ :=
    fun q => if q.id < M then 0 else S'.stratum ⟨q.id - M, q.arity⟩
  have hM_lt : ∀ p ∈ baseP, p.id < M := by
    intro p hp
    have hfold : ∀ ps : List PredSym, p ∈ ps →
        p.id ≤ ps.foldr (fun q acc => max q.id acc) 0 := by
      intro ps hps
      induction ps with
      | nil => cases hps
      | cons hd tl ih =>
        rcases List.mem_cons.mp hps with rfl | htl
        · exact le_max_left _ _
        · exact (ih htl).trans (le_max_right _ _)
    have := hfold baseP hp
    dsimp only [M]; omega
  have hM_pow : M ≤ 2 ^ B0 := by
    have hfold_lt : baseP.foldr (fun p acc => max p.id acc) 0 < 2 ^ B0 := by
      have hmem_lt : ∀ p ∈ baseP, p.id < 2 ^ B0 := by
        intro p hp
        have h1 : (encPredSym p).length ≤ B0 :=
          (enc_mem_le_encList encPredSym hp).trans hbp_le
        have h2 : (encPredSym p).length =
            2 * (encNat p.id).length + 1 + (encNat p.arity).length := length_encPair _
        have h3 : (encNat p.id).length ≤ B0 := by omega
        exact (nat_lt_two_pow_bits_length p.id).trans_le
          (Nat.pow_le_pow_right (by norm_num) h3)
      clear hM_lt
      generalize baseP = ps at hmem_lt
      induction ps with
      | nil => exact Nat.one_le_pow _ _ (by norm_num)
      | cons hd tl ih =>
        simp only [List.foldr_cons]
        exact max_lt (hmem_lt hd List.mem_cons_self)
          (ih fun q hq => hmem_lt q (List.mem_cons_of_mem _ hq))
    dsimp only [M]; omega
  have hM_bits : (encNat M).length ≤ B0 + 1 := encNat_bits_len_le_succ hM_pow
  have hshift_len : ∀ p : PredSym,
      (encPredSym (shiftP p)).length ≤ (encPredSym p).length + (2 * B0 + 4) := by
    intro p
    have h1 : (encPredSym (shiftP p)).length =
        2 * (encNat (p.id + M)).length + 1 + (encNat p.arity).length := length_encPair _
    have h2 : (encPredSym p).length =
        2 * (encNat p.id).length + 1 + (encNat p.arity).length := length_encPair _
    have h3 := encNat_add_le p.id M
    have h4 : max (encNat p.id).length (encNat M).length ≤
        (encNat p.id).length + (B0 + 1) := max_le (by omega) (by omega)
    omega
  have hcopy_len : (encDatalogProgram copyRules).length ≤ 32 * (B0 * B0) + 138 * B0 + 1 := by
    have hvar_le : ∀ a ≤ 2, (encList encTerm ((List.range a).map Term.var)).length ≤ 10 := by
      intro a ha
      interval_cases a <;> decide
    have hrule_le : ∀ r ∈ copyRules, (encDatalogRule r).length ≤ 16 * B0 + 68 := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
      have hp_le : (encPredSym p).length ≤ B0 := (enc_mem_le_encList encPredSym hp).trans hbp_le
      have hsp_le : (encPredSym (shiftP p)).length ≤ 3 * B0 + 4 :=
        (hshift_len p).trans (by omega)
      have hvt : (encList encTerm ((List.range p.arity).map Term.var)).length ≤ 10 :=
        hvar_le p.arity (hbaseP_ar p hp)
      have ha1 : (encAtom ⟨shiftP p, (List.range p.arity).map Term.var⟩).length =
          2 * (encPredSym (shiftP p)).length + 1 +
            (encList encTerm ((List.range p.arity).map Term.var)).length := length_encPair _
      have ha2 : (encAtom ⟨p, (List.range p.arity).map Term.var⟩).length =
          2 * (encPredSym p).length + 1 +
            (encList encTerm ((List.range p.arity).map Term.var)).length := length_encPair _
      have hlit : (encLiteral ⟨true, ⟨p, (List.range p.arity).map Term.var⟩⟩).length =
          2 * (encBool true).length + 1 +
            (encAtom ⟨p, (List.range p.arity).map Term.var⟩).length := length_encPair _
      have hb1 : (encBool true).length = 1 := by decide
      have hbody :
          (encList encLiteral [⟨true, ⟨p, (List.range p.arity).map Term.var⟩⟩]).length =
            2 * (encLiteral ⟨true, ⟨p, (List.range p.arity).map Term.var⟩⟩).length + 1 + 0 := by
        simp only [encList_cons, encList_nil, List.length_append, length_frame, List.length_nil]
      have hr_eq : (encDatalogRule
          ⟨⟨shiftP p, (List.range p.arity).map Term.var⟩,
            [⟨true, ⟨p, (List.range p.arity).map Term.var⟩⟩]⟩).length =
          2 * (encAtom ⟨shiftP p, (List.range p.arity).map Term.var⟩).length + 1 +
            (encList encLiteral [⟨true, ⟨p, (List.range p.arity).map Term.var⟩⟩]).length :=
        length_encPair _
      omega
    have hlen_copy : copyRules.length ≤ B0 := by
      simpa [copyRules] using (length_le_encList encPredSym baseP).trans hbp_le
    have hle := (encList_length_le encDatalogRule copyRules (16 * B0 + 68) hrule_le).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen_copy) 1)
    have heq : B0 * (2 * (16 * B0 + 68) + 2) + 1 = 32 * (B0 * B0) + 138 * B0 + 1 := by ring
    change (encList encDatalogRule copyRules).length ≤ _
    omega
  have hmap_len : (encDatalogProgram (R.mapPred shiftP)).length ≤
      (16 * B0 + 33) * P := by
    have h := encProg_mapPred_le shiftP R (2 * B0 + 4) hshift_len
    have heq : 8 * (2 * B0 + 4) + 1 = 16 * B0 + 33 := by ring
    rw [heq] at h
    exact h
  set P' : ℕ := (encDatalogProgram prog').length
  have hP'_eq : P' = (encDatalogProgram copyRules).length +
      (encDatalogProgram (R.mapPred shiftP)).length := by
    change (encList encDatalogRule (copyRules ++ R.mapPred shiftP)).length = _
    rw [encList_append, List.length_append]; rfl
  have hP'_le : P' ≤ (33 * c + 138) * (B0 + 1) ^ (d + 2) := by
    have hpow1 : (B0 + 1) ^ 2 ≤ (B0 + 1) ^ (d + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : (B0 + 1) ^ (d + 1) ≤ (B0 + 1) ^ (d + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : 32 * (B0 * B0) + 138 * B0 + 1 ≤ 138 * (B0 + 1) ^ 2 := by nlinarith
    have h2 : (16 * B0 + 33) * P ≤ (33 * c) * (B0 + 1) ^ (d + 1) := by
      have hB : 16 * B0 + 33 ≤ 33 * (B0 + 1) := by omega
      calc (16 * B0 + 33) * P
          ≤ (33 * (B0 + 1)) * (c * (B0 + 1) ^ d) := Nat.mul_le_mul hB hrwLen
        _ = (33 * c) * ((B0 + 1) ^ d * (B0 + 1)) := by ring
        _ = (33 * c) * (B0 + 1) ^ (d + 1) := by rw [← pow_succ]
    calc P' ≤ (32 * (B0 * B0) + 138 * B0 + 1) + (16 * B0 + 33) * P := by omega
      _ ≤ 138 * (B0 + 1) ^ (d + 2) + (33 * c) * (B0 + 1) ^ (d + 2) := by nlinarith
      _ = (33 * c + 138) * (B0 + 1) ^ (d + 2) := by ring
  have hprog'_consts : prog'.consts = R.consts := by
    have hvar_consts : ∀ m : ℕ,
        (((List.range m).map Term.var).foldr (fun t acc => t.consts ∪ acc) ∅ : Finset ℕ) =
          ∅ := by
      intro m
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_foldr_union_iff] at hx
      obtain ⟨t, ht, hxt⟩ := hx
      rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
      simp [Term.consts_eq1] at hxt
    have hcopy_consts : copyRules.consts = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [DatalogProgram.consts_def, mem_foldr_union_iff] at hx
      obtain ⟨r, hr, hxr⟩ := hx
      rcases List.mem_map.mp hr with ⟨p, _, rfl⟩
      simp only [DatalogRule.consts_def, Atom.consts_def, hvar_consts, List.foldr_cons,
        List.foldr_nil, Finset.union_empty] at hxr
      exact absurd hxr (Finset.notMem_empty x)
    have hmap_consts : ∀ R₀ : DatalogProgram,
        DatalogProgram.consts (DatalogProgram.mapPred shiftP R₀) =
          DatalogProgram.consts R₀ := by
      intro R₀
      induction R₀ with
      | nil => rfl
      | cons r tl ih =>
        change (r.mapPred shiftP).consts ∪
          DatalogProgram.consts (DatalogProgram.mapPred shiftP tl) =
          r.consts ∪ DatalogProgram.consts tl
        have hr_c : (r.mapPred shiftP).consts = r.consts := by
          have hb_c : ∀ bs : List Literal,
              (bs.map (Literal.mapPred shiftP)).foldr
                (fun l acc => l.atom.consts ∪ acc) ∅ =
                bs.foldr (fun l acc => l.atom.consts ∪ acc) ∅ := by
            intro bs; induction bs with
            | nil => rfl
            | cons l bs' ihbs => simp only [List.map_cons, List.foldr_cons, ihbs]; rfl
          simp only [DatalogRule.consts_def, DatalogRule.mapPred_def, hb_c]; rfl
        rw [hr_c, ih]
    have happ_consts : ∀ R₁ R₂ : DatalogProgram,
        DatalogProgram.consts (R₁ ++ R₂) = DatalogProgram.consts R₁ ∪ DatalogProgram.consts R₂ := by
      intro R₁ R₂
      induction R₁ with
      | nil => simp [DatalogProgram.consts_def]
      | cons r tl ih =>
        change r.consts ∪ DatalogProgram.consts (tl ++ R₂) =
          (r.consts ∪ DatalogProgram.consts tl) ∪ DatalogProgram.consts R₂
        rw [ih, Finset.union_assoc]
    dsimp only [prog']
    rw [happ_consts, hcopy_consts, Finset.empty_union, hmap_consts]
  have hnat_le : ∀ m : ℕ, (encNat m).length ≤ 2 * m + 4 := by
    intro m
    have hbits : ∀ k : ℕ, k.bits.length ≤ k := by
      intro k
      induction k using Nat.binaryRec with
      | zero => simp
      | bit b k ih =>
        by_cases hbn : k = 0 ∧ b = false
        · rcases hbn with ⟨rfl, rfl⟩; simp
        · have hne : k = 0 → b = true := by
            intro h1; cases b
            · exact absurd ⟨h1, rfl⟩ hbn
            · rfl
          rw [Nat.bits_append_bit k b hne]
          simp only [List.length_cons, Nat.bit_val]
          cases b
          · simp at hbn ⊢; omega
          · simp; omega
    have h1 : (encNat m).length = m.bits.length := rfl
    have := hbits m; omega
  by_cases hans : ansPred ∈ R.headPreds ∨ ansPred ∈ baseP
  · let derP' : List PredSym := prog'.headPreds.toList
    let numS' : ℕ := max 1 S'.numStrata
    let sTab' : List (PredSym × ℕ) := derP'.map fun p => (p, strat' p)
    let dom : PDDLDomain := ⟨baseP, derP', [], prog', numS', sTab'⟩
    let extra : List ℕ := R.consts.toList
    let goal : FOFormula := .atom ⟨shiftP ansPred, [.const 0]⟩
    have hder_card : derP'.length ≤ P' := by
      have h1 : prog'.headPreds.card ≤ prog'.length := by
        have : ∀ l : DatalogProgram, l.headPreds.card ≤ l.length := by
          intro l; induction l with
          | nil => simp [DatalogProgram.headPreds_def]
          | cons r tl ih =>
            simp only [DatalogProgram.headPreds_def, List.foldr_cons, List.length_cons]
            exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)
        exact this prog'
      have h2 : prog'.length ≤ P' := length_le_encList encDatalogRule prog'
      dsimp only [derP']; rw [Finset.length_toList]; omega
    have hder_elem : ∀ p ∈ derP', (encPredSym p).length ≤ P' := by
      intro p hp
      have hm : p ∈ prog'.headPreds := Finset.mem_toList.mp hp
      rw [DatalogProgram.headPreds_def, mem_foldr_insert_iff] at hm
      obtain ⟨r, hr, rfl⟩ := hm
      exact (encPredSym_le_encAtom r.head).trans
        ((encAtom_le_encDatalogRule_head r).trans (enc_mem_le_encList encDatalogRule hr))
    have hans_mem_derP' : shiftP ansPred ∈ derP' := by
      rw [Finset.mem_toList, DatalogProgram.headPreds_def, mem_foldr_insert_iff]
      rcases hans with hhd | hbase
      · rw [DatalogProgram.headPreds_def, mem_foldr_insert_iff] at hhd
        obtain ⟨r, hr, hreq⟩ := hhd
        refine ⟨r.mapPred shiftP, List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩), ?_⟩
        simp [DatalogRule.mapPred_def, Atom.mapPred_def, hreq]
      · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨ansPred, hbase, rfl⟩), rfl⟩
    have hans_len : (encPredSym (shiftP ansPred)).length ≤ P' :=
      hder_elem (shiftP ansPred) hans_mem_derP'
    have hder_enc : (encList encPredSym derP').length ≤ 2 * (P' * P') + 2 * P' + 1 := by
      have h := (encList_length_le encPredSym derP' P' hder_elem).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hder_card) 1)
      have heq : P' * (2 * P' + 2) + 1 = 2 * (P' * P') + 2 * P' + 1 := by ring
      omega
    have hnum_le : numS' ≤ P' + 1 := by
      have h1 : S'.numStrata ≤ R.length + 1 := hS'num
      have h2 : R.length ≤ prog'.length := by
        simp only [prog', List.length_append, DatalogProgram.mapPred_def, List.length_map]
        omega
      have h3 : prog'.length ≤ P' := length_le_encList encDatalogRule prog'
      dsimp only [numS']; omega
    have hstrat'_lt : ∀ p, strat' p < numS' := by
      intro p
      dsimp only [strat']
      split_ifs with hlt
      · dsimp only [numS']; omega
      · let q : PredSym := ⟨p.id - M, p.arity⟩
        by_cases hq : q ∈ R.headPreds
        · rw [DatalogProgram.headPreds_def, mem_foldr_insert_iff] at hq
          obtain ⟨r, hr, hreq⟩ := hq
          have hrlt := S'.head_lt r hr
          rw [hreq] at hrlt
          dsimp only [q] at hrlt
          dsimp only [numS']; omega
        · rw [hS'zero q hq]; dsimp only [numS']; omega
    have htab_elem : ∀ x ∈ sTab', (encPair encPredSym encNat x).length ≤ 6 * P' + 15 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      have h1 : (encPair encPredSym encNat (p, strat' p)).length =
          2 * (encPredSym p).length + 1 + (encNat (strat' p)).length := length_encPair _
      have h2 := hder_elem p hp
      have hst_lt : strat' p < numS' := hstrat'_lt p
      have h3 := hnat_le (strat' p)
      omega
    have htab_enc : (encList (encPair encPredSym encNat) sTab').length ≤
        12 * (P' * P') + 32 * P' + 1 := by
      have hle := encList_length_le (encPair encPredSym encNat) sTab' (6 * P' + 15) htab_elem
      have hlen : sTab'.length ≤ P' := by simp [sTab', hder_card]
      have hle2 := hle.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)
      have heq : P' * (2 * (6 * P' + 15) + 2) + 1 = 12 * (P' * P') + 32 * P' + 1 := by ring
      omega
    have hextra_enc : (encList encNat extra).length ≤ 2 * (P' * P') + 2 * P' + 1 := by
      have hcard : extra.length ≤ P' := by
        dsimp only [extra]; rw [Finset.length_toList, ← hprog'_consts]
        exact card_consts_le_encProg prog'
      have helem : ∀ x ∈ extra, (encNat x).length ≤ P' := by
        intro x hx
        have hxp : x ∈ prog'.consts := by
          rw [hprog'_consts]; exact Finset.mem_toList.mp hx
        exact encNat_const_le_encProg hxp
      have h := (encList_length_le encNat extra P' helem).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard) 1)
      have heq : P' * (2 * P' + 2) + 1 = 2 * (P' * P') + 2 * P' + 1 := by ring
      omega
    have hgoal_enc : (encFOFormula goal).length ≤ 2 * P' + 30 := by
      have h1 : (encFOFormula goal).length =
          4 + (encAtom ⟨shiftP ansPred, [.const 0]⟩).length := by
        simp [encFOFormula_def, mkEnc_def, serializeFO_eq3, goal]; omega
      have h2 : (encAtom ⟨shiftP ansPred, [.const 0]⟩).length =
          2 * (encPredSym (shiftP ansPred)).length + 1 +
            (encList encTerm [.const 0]).length :=
        length_encPair _
      have h3 : (encList encTerm [.const 0]).length ≤ 20 := by decide
      omega
    have hdom_enc : (encPDDLDomain dom).length ≤ 2 * B0 + 25 * (P' * P') + 80 * P' + 80 := by
      have h1 : (encPDDLDomain dom).length =
          2 * (encList encPredSym baseP).length + 1 +
          (2 * (encList encPredSym derP').length + 1 +
          (2 * (encList encPDDLAction []).length + 1 +
          (2 * P' + 1 + (2 * (encNat numS').length + 1 +
            (encList (encPair encPredSym encNat) sTab').length)))) := by
        change (encPair (encList encPredSym) (encPair (encList encPredSym)
          (encPair (encList encPDDLAction) (encPair encDatalogProgram
            (encPair encNat (encList (encPair encPredSym encNat))))))
          (baseP, (derP', ([], (prog', (numS', sTab')))))).length = _
        simp only [length_encPair]; rfl
      have hact0 : (encList encPDDLAction []).length = 0 := by simp [encList_nil]
      have hnumE := hnat_le numS'
      omega
    refine ⟨dom, extra, goal, ?_, fun init hinit_base hinit_adom => ?_⟩
    · have hpair : (encPair encPDDLDomain (encPair (encList encNat) encFOFormula)
          (dom, (extra, goal))).length =
          2 * (encPDDLDomain dom).length + 1 +
          (2 * (encList encNat extra).length + 1 + (encFOFormula goal).length) := by
        simp only [length_encPair]
      have hlin : (encPair encPDDLDomain (encPair (encList encNat) encFOFormula)
          (dom, (extra, goal))).length ≤
          4 * B0 + 54 * (P' * P') + 166 * P' + 200 := by omega
      exact hlin.trans (adv_poly_bound (33 * c + 138) (d + 2) cD dD n B0 P' hB0 hP'_le)
    · intro task
      have hstr_eq : ∀ p ∈ prog'.headPreds, dom.stratum p = strat' p := by
        intro p hp
        dsimp only [PDDLDomain.stratum_def]; dsimp only [dom, sTab']
        have hgo : ∀ l : List PredSym, p ∈ l → l.Nodup →
            (match (l.map fun q => (q, strat' q)).find? (fun x => x.1 == p) with
            | some (_, k) => k | none => 0) = strat' p := by
          intro l
          induction l with
          | nil => intro h; simp at h
          | cons a tl ih =>
            intro hmem hnd
            simp only [List.map_cons, List.find?_cons]
            by_cases hpa : a == p
            · have ha : a = p := eq_of_beq hpa
              subst ha; simp
            · simp only [hpa]
              have hptl : p ∈ tl := by
                rcases List.mem_cons.mp hmem with rfl | h
                · exact absurd (beq_self_eq_true p) hpa
                · exact h
              exact ih hptl (List.nodup_cons.mp hnd).2
        exact hgo derP' (Finset.mem_toList.mpr hp) (Finset.nodup_toList _)
      have hstr_all : dom.stratum = strat' := by
        funext p
        by_cases hp : p ∈ prog'.headPreds
        · exact hstr_eq p hp
        · dsimp only [PDDLDomain.stratum_def]; dsimp only [dom, sTab']
          have hnone : (derP'.map fun q => (q, strat' q)).find?
              (fun x => x.1 == p) = none := by
            rw [List.find?_eq_none]
            intro x hx
            rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
            simp only [beq_iff_eq]
            exact fun heq => hp (heq ▸ Finset.mem_toList.mp hq)
          rw [hnone]
          dsimp only [strat']
          split_ifs with hlt
          · rfl
          · have hqn : (⟨p.id - M, p.arity⟩ : PredSym) ∉ R.headPreds := by
              intro hq
              rw [DatalogProgram.headPreds_def, mem_foldr_insert_iff] at hq
              obtain ⟨r, hr, hreq⟩ := hq
              apply hp
              rw [DatalogProgram.headPreds_def, mem_foldr_insert_iff]
              refine ⟨r.mapPred shiftP, List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩),
                ?_⟩
              have hsp : shiftP ⟨p.id - M, p.arity⟩ = p := by
                have hMle : M ≤ p.id := Nat.le_of_not_lt hlt
                cases p with
                | mk pid par =>
                  dsimp only at hMle
                  exact congrArg₂ PredSym.mk (Nat.sub_add_cancel hMle) rfl
              simp [DatalogRule.mapPred_def, Atom.mapPred_def, hreq, hsp]
            exact (hS'zero _ hqn).symm
      have hobjs_eq : task.objs.toFinset = {0} ∪ R.consts := by
        ext x
        simp only [task, extra, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset,
          Finset.mem_toList, Finset.mem_union, Finset.mem_singleton]
      have hstrat_shift : ∀ p, strat' (shiftP p) = S'.stratum p := fun p => by
        cases p; simp [strat', shiftP]
      have hwf : task.WellFormed := by
        refine ⟨⟨?_, (by intro _ h; cases h), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
          fun a ha => (hinit_base a ha).1⟩
        · intro p hp hpd
          have hm : p ∈ prog'.headPreds := Finset.mem_toList.mp hpd
          rw [DatalogProgram.headPreds_def, mem_foldr_insert_iff] at hm
          obtain ⟨r, hr, hreq⟩ := hm
          have hlt := hM_lt p hp
          simp only [prog', copyRules, List.mem_append, List.mem_map,
            DatalogProgram.mapPred_def] at hr
          rcases hr with ⟨q, _, rfl⟩ | ⟨r0, _, rfl⟩
          · have hreq' := congrArg PredSym.id hreq; simp only [shiftP] at hreq'; omega
          · have hreq' := congrArg PredSym.id hreq
            simp only [DatalogRule.mapPred_def, Atom.mapPred_def, shiftP] at hreq'; omega
        · intro r hr
          refine Finset.mem_toList.mpr ?_
          rw [DatalogProgram.headPreds_def, mem_foldr_insert_iff]; exact ⟨r, hr, rfl⟩
        · intro r hr; rw [hstr_all]; exact hstrat'_lt r.head.pred
        · intro r hr l hl hp
          rw [hstr_all]
          change r ∈ prog' at hr
          dsimp only [prog', copyRules] at hr
          simp only [List.mem_append, List.mem_map, DatalogProgram.mapPred_def] at hr
          rcases hr with ⟨q, hq, rfl⟩ | ⟨r0, hr0, rfl⟩
          · rw [List.mem_singleton] at hl; subst hl
            dsimp only; rw [hstrat_shift]
            have hqlt := hM_lt q hq
            simp [strat', hqlt]
          · rcases List.mem_map.mp hl with ⟨l0, hl0, rfl⟩
            simp only [DatalogRule.mapPred_def, Literal.mapPred_def, Atom.mapPred_def] at hp ⊢
            rw [hstrat_shift, hstrat_shift]
            exact S'.pos_le r0 hr0 l0 hl0 hp
        · intro r hr l hl hn
          rw [hstr_all]
          change r ∈ prog' at hr
          dsimp only [prog', copyRules] at hr
          simp only [List.mem_append, List.mem_map, DatalogProgram.mapPred_def] at hr
          rcases hr with ⟨q, _, rfl⟩ | ⟨r0, hr0, rfl⟩
          · rw [List.mem_singleton] at hl; subst hl; simp at hn
          · rcases List.mem_map.mp hl with ⟨l0, hl0, rfl⟩
            simp only [DatalogRule.mapPred_def, Literal.mapPred_def, Atom.mapPred_def] at hn ⊢
            rw [hstrat_shift, hstrat_shift]
            exact S'.neg_lt r0 hr0 l0 hl0 hn
        · rw [hobjs_eq, hprog'_consts]; exact Finset.subset_union_right
        · rw [hobjs_eq, hinit_adom]; exact Finset.subset_union_left
        · rw [hobjs_eq]; intro x hx
          simp only [task, goal, FOFormula.consts_eq3, Atom.consts_def,
            List.foldr_cons, List.foldr_nil,
            Term.consts_eq2, Finset.union_empty, Finset.mem_singleton] at hx
          subst hx; exact Finset.mem_union_left _ (Finset.mem_singleton_self 0)
      refine ⟨hwf, ?_⟩
      have hplan_iff : task.IsPlan [] ↔
          ⟨shiftP ansPred, [0]⟩ ∈
            prog'.evalStrata strat' ({0} ∪ R.consts) { a | a ∈ init } numS' := by
        dsimp only [PDDLTask.IsPlan_def, PDDLTask.Executes_eq1, PDDLTask.Executes_eq2,
          PDDLTask.derivedModel_def, DatalogProgram.model_def]
        simp only [exists_eq_left, task, dom, goal, hobjs_eq, hstr_all, FOFormula.evalCW_eq3,
          Atom.ground_def, List.map_cons, List.map_nil, Term.eval_eq2]
      rw [hplan_iff]
      have hstr_ans_lt : S'.stratum ansPred < numS' := by
        by_cases hhd : ansPred ∈ R.headPreds
        · rw [DatalogProgram.headPreds_def, mem_foldr_insert_iff] at hhd
          obtain ⟨r, hr, hreq⟩ := hhd
          have h1 := S'.head_lt r hr; rw [hreq] at h1
          dsimp only [numS']; omega
        · rw [hS'zero ansPred hhd]; dsimp only [numS']; omega
      have hcopy := copyShiftedProg_model_iff R S' baseP M hM_lt
        ({0} ∪ R.consts) init hinit_base (hinit_adom ▸ Finset.subset_union_left) numS'
      rw [hcopy.2.1 ansPred [0] hstr_ans_lt]
      have heval_eq : R.evalStrata S'.stratum ({0} ∪ R.consts) { a | a ∈ init } numS' =
          R.model S' ({0} ∪ R.consts) init := by
        dsimp only [numS', DatalogProgram.model_def]
        rcases Nat.eq_zero_or_pos S'.numStrata with h0 | hpos
        · have hR_empty : ∀ r ∈ R, False := fun r hr => by
            have := S'.head_lt r hr; omega
          rw [h0, Nat.max_eq_left (by decide)]
          apply Set.Subset.antisymm
          · apply OrderHom.lfp_le
            intro a ha
            rcases ha with hp | ⟨r, hr, _⟩
            · exact hp
            · exact False.elim (hR_empty r hr)
          · exact evalStrata_mono_step R S'.stratum ({0} ∪ R.consts) _ 0
        · rw [Nat.max_eq_right hpos]
      rw [heval_eq]
      exact ⟨fun h => ⟨hans, h⟩, fun h => h.2⟩
  · let dom : PDDLDomain := ⟨baseP, [], [], [], 0, []⟩
    refine ⟨dom, [], .bot, ?_, fun init hinit_base hinit_adom => ?_⟩
    · have h1 : (encPair encPDDLDomain (encPair (encList encNat) encFOFormula)
          (dom, ([], .bot))).length =
          2 * (encPDDLDomain dom).length + 1 +
          (2 * (encList encNat []).length + 1 + (encFOFormula .bot).length) := by
        simp only [length_encPair]
      have h2 : (encPDDLDomain dom).length =
          2 * (encList encPredSym baseP).length + 1 +
          (2 * 0 + 1 + (2 * 0 + 1 + (2 * 0 + 1 + (2 * (encNat 0).length + 1 + 0)))) := by
        change (encPair (encList encPredSym) (encPair (encList encPredSym)
          (encPair (encList encPDDLAction) (encPair encDatalogProgram
            (encPair encNat (encList (encPair encPredSym encNat))))))
          (baseP, ([], ([], ([], (0, [])))))).length = _
        simp only [length_encPair, encDatalogProgram_def, encList_nil, List.length_nil]
      have hnilN : (encList encNat []).length = 0 := by simp [encList_nil]
      have h0 : (encNat 0).length ≤ 4 := by decide
      have hbot : (encFOFormula .bot).length = 4 := rfl
      have hlin : (encPair encPDDLDomain (encPair (encList encNat) encFOFormula)
          (dom, ([], .bot))).length ≤
          4 * B0 + 54 * (P' * P') + 166 * P' + 200 := by omega
      exact hlin.trans (adv_poly_bound (33 * c + 138) (d + 2) cD dD n B0 P' hB0 hP'_le)
    · intro task
      have hwf : task.WellFormed := by
        refine ⟨⟨(by intro _ _ h; cases h), (by intro _ h; cases h),
          (by intro _ h; cases h), (by intro _ h; cases h),
          (by intro _ h; cases h), (by intro _ h; cases h)⟩,
          by simp [task, dom, DatalogProgram.consts_def],
          by simp [task, hinit_adom], by simp [task, FOFormula.consts_eq2],
          fun a ha => (hinit_base a ha).1⟩
      refine ⟨hwf, ⟨fun ⟨s', _, hg⟩ => False.elim hg, fun h => False.elim (hans h.1)⟩⟩

/-- **Corollary 1** (`no-compilation.tex:72`, `cor:horn-sroiq-no-polynomial-rewriting`):
Horn-$\mathcal{SROIQ}$ TBoxes and unary instance queries (IQs) do not admit polynomial-size
Datalog¬-rewritings (proved unconditionally via `TwoEXP ⊈ EXP/poly`). -/
theorem hornSROIQ_iq_no_poly_datalogNeg_rewriting :
    ¬ ∃ c d : ℕ, ∀ (T : HornSROIQTBox), T.WellFormed →
      ∀ (A : ℕ), A ∈ T.base.concepts →
        let sig : Finset PredSym :=
          (T.base.concepts.map conceptPred ++ T.base.roles.map rolePred).toFinset
        ∃ rw : DatalogNegRewriting sig T.toTBox (iqQuery A 0) [0],
          (encDatalogProgram rw.prog).length ≤
            c * ((encList encFOFormula T.toTBox).length + 1) ^ d := by
  rintro ⟨c, d, hrew⟩
  obtain ⟨L, hL_TwoEXP, hL_not⟩ := TwoEXP_not_subset_EXPPoly
  have hL_aexp : L ∈ AEXPSPACE encBits := TwoEXP_eq_AEXPSPACE (enc := encBits) ▸ hL_TwoEXP
  obtain ⟨k, kT, QState, hfin, atm, c₁, c₂, hdec⟩ := mem_AEXPSPACE_iff.mp hL_aexp
  have : Fintype QState := Fintype.ofFinite QState
  let numStates := Fintype.card QState
  let eS : QState ≃ Fin numStates := Fintype.equivFin QState
  let tbl := compileATM atm eS
  let Bfn (n : ℕ) : ℕ := n ^ k + c₁ + c₂ + 4
  let Tfn (n : ℕ) : HornSROIQTBox := mkATMSROIQTBox tbl n (Bfn n)
  have hDomComp : ComputableInPolyTime (fun n => mkATMSROIQDomain tbl n (Bfn n))
      encUnary encEKABDomain :=
    ((poly_mkATMSROIQDomain tbl).comp
      (ComputableInPolyTime.id'.prod (poly_depth_fn k c₁ c₂))).of_enc_eq fun _ => rfl
  obtain ⟨cD, dD, hDLen⟩ := hDomComp.polyBounded_length.exists_le
  have hDomPair : ∀ n, (encPair (encList encPredSym)
      (encPair (encList encEKABAction) (encList encFOFormula))
      (atmDomainPreds tbl n (Bfn n), ([atmAcceptAction], (Tfn n).toTBox))).length ≤
      cD * (n + 1) ^ dD := by
    intro n
    have h1 := hDLen n
    simp only [encUnary_apply, List.length_replicate] at h1
    exact h1
  have hTBox_poly : ∀ n, (encList encFOFormula (Tfn n).toTBox).length ≤ cD * (n + 1) ^ dD := by
    intro n; have h1 := hDomPair n; simp only [length_encPair] at h1; omega
  have hPreds_poly : ∀ n,
      (encList encPredSym (atmDomainPreds tbl n (Bfn n))).length ≤ cD * (n + 1) ^ dD := by
    intro n; have h1 := hDomPair n; simp only [length_encPair] at h1; omega
  have hAdvSpec : ∀ n : ℕ, ∃ (dom : PDDLDomain) (extra : List ℕ) (goal : FOFormula),
      (encPair encPDDLDomain (encPair (encList encNat) encFOFormula)
        (dom, (extra, goal))).length ≤
        (500 * ((33 * c + 138) + 2) ^ 4 * (cD + 2) ^ (4 * (d + 2) + 4)) *
          (n + 1) ^ (4 * dD * ((d + 2) + 1) + 4) ∧
      ∀ w : List Bool, w.length = n →
        let task : PDDLTask := ⟨dom, 0 :: extra, mkATMSROIQInit w, goal⟩
        task.WellFormed ∧ (w ∈ L ↔ task.IsPlan []) := by
    intro n
    have hB2 : 2 ≤ Bfn n := by dsimp [Bfn]; omega
    have hTwf := mkATMSROIQTBox_wellFormed (compileATM_valid atm eS) hB2 (n := n)
    have hcAccMem : cAcc ∈ (Tfn n).base.concepts := by simp [Tfn, mkATMSROIQTBox_def,
      atmConcepts_def]
    obtain ⟨rw, hrwLen⟩ := hrew (Tfn n) hTwf cAcc hcAccMem
    obtain ⟨S', hS'num, hS'zero, hS'eq⟩ := compress_stratification rw.strat
    let baseP : List PredSym :=
      (Tfn n).base.concepts.map conceptPred ++ (Tfn n).base.roles.map rolePred
    have hbaseP_sub : (encList encPredSym baseP).length ≤
        (encList encPredSym (atmDomainPreds tbl n (Bfn n))).length := by
      have h1 : (encList encPredSym (atmDomainPreds tbl n (Bfn n))).length =
          2 * (encPredSym atmGoalPred).length + 1 + (encList encPredSym baseP).length := by
        simp only [atmDomainPreds_def, baseP, Tfn, mkATMSROIQTBox_def, List.cons_append,
          encList_cons, List.length_append, length_frame]
      omega
    have hinit_base : ∀ w : List Bool, w.length = n →
        ∀ a ∈ mkATMSROIQInit w, a.pred ∈ baseP ∧ a.args.length = a.pred.arity := by
      intro w hwn a ha
      simp only [mkATMSROIQInit_def, List.mem_cons, List.mem_map, List.mem_range] at ha
      rcases ha with rfl | ⟨m, hm, rfl⟩
      · exact ⟨by simp [baseP, Tfn, mkATMSROIQTBox_def, atmConcepts_def], rfl⟩
      · refine ⟨?_, rfl⟩
        simp only [baseP, Tfn, mkATMSROIQTBox_def, List.mem_append, List.mem_map]
        refine Or.inl ⟨cInSym m (inputSymAt w m), ?_, rfl⟩
        simp only [atmConcepts_def, List.mem_append, List.mem_flatMap, List.mem_range]
        refine Or.inl (Or.inl (Or.inr ⟨m, by omega, ?_⟩))
        have hs3 : inputSymAt w m < 3 := by dsimp only [inputSymAt_def]; split_ifs <;> omega
        have : inputSymAt w m = 0 ∨ inputSymAt w m = 1 ∨ inputSymAt w m = 2 := by omega
        rcases this with h | h | h <;> simp [h]
    have hinit_adom : ∀ w : List Bool, (mkATMSROIQInit w).adom = {0} := by
      intro w
      have h0adom : 0 ∈ (mkATMSROIQInit w).adom :=
        mem_adom_of_mem_state List.mem_cons_self List.mem_cons_self
      refine Finset.Subset.antisymm (fun x hx => ?_) (Finset.singleton_subset_iff.mpr h0adom)
      rw [State.adom_def, mem_foldr_union_iff] at hx
      obtain ⟨a, ha, hxa⟩ := hx
      simp only [mkATMSROIQInit_def, List.mem_cons, List.mem_map, List.mem_range] at ha
      rcases ha with rfl | ⟨m, _, rfl⟩ <;> simpa using hxa
    have hP_le : (encDatalogProgram rw.prog).length ≤ c * (cD * (n + 1) ^ dD + 1) ^ d :=
      hrwLen.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by have := hTBox_poly n; omega) d))
    obtain ⟨dom, extra, goal, hlen, hspec⟩ := hornSROIQ_compile_advice c d cD dD n
      (cD * (n + 1) ^ dD) baseP rw.prog S' rw.ansPred hS'num hS'zero
      (concept_role_pred_ar_le2 (Tfn n).base.concepts (Tfn n).base.roles)
      (hbaseP_sub.trans (hPreds_poly n)) hP_le rfl
    refine ⟨dom, extra, goal, hlen, fun w hwn => ?_⟩
    obtain ⟨hwf, hplan⟩ := hspec (mkATMSROIQInit w) (hinit_base w hwn) (hinit_adom w)
    refine ⟨hwf, ?_⟩
    rw [hplan]
    by_cases hans : rw.ansPred ∈ rw.prog.headPreds ∨ rw.ansPred ∈ baseP
    · simp only [hans, true_and, hS'eq]
      have h0adom : 0 ∈ (mkATMSROIQInit w).adom := by
        rw [hinit_adom w]; exact Finset.mem_singleton_self 0
      have hcorr := rw.correct (mkATMSROIQInit w) (fun _ => 0)
        (fun a ha => ⟨List.mem_toFinset.mpr (hinit_base w hwn a ha).1,
          (hinit_base w hwn a ha).2⟩)
        (fun v hv => by simp at hv; exact h0adom)
      simp only [List.map_cons, List.map_nil] at hcorr
      change _ ↔ ⟨rw.ansPred, [0]⟩ ∈ rw.prog.model rw.strat ({0} ∪ rw.prog.consts) _
      rw [← hinit_adom w]
      change _ ↔ ⟨rw.ansPred, [0]⟩ ∈ rw.prog.herbrandModel rw.strat (mkATMSROIQInit w)
      rw [← hcorr, (hdec.1 w).2]
      have hSB : c₁ * 2 ^ (encBits w).length ^ k + c₂ + 2 ≤ 2 ^ (Bfn w.length - 1) := by
        simpa only [encBits_apply] using space_le_two_pow_depth k c₁ c₂ w.length
      have hB2w : 2 ≤ Bfn w.length := by rw [hwn]; exact hB2
      constructor
      · intro hacc
        have := atm_accepts_complete atm eS w hB2w (hdec.1 w).1 hSB hacc
        simpa [Tfn, hwn] using this
      · intro hent
        apply atm_entails_cAcc_sound atm eS w hB2w (hdec.1 w).1 hSB
        simpa [Tfn, hwn] using hent
    · refine ⟨fun hwL => ?_, fun h => False.elim (hans h.1)⟩
      exfalso
      have hacc : atm.Accepts w := (hdec.1 w).2.mp hwL
      have hB2w : 2 ≤ Bfn w.length := by rw [hwn]; exact hB2
      have hSB : c₁ * 2 ^ (encBits w).length ^ k + c₂ + 2 ≤ 2 ^ (Bfn w.length - 1) := by
        simpa only [encBits_apply] using space_le_two_pow_depth k c₁ c₂ w.length
      have hent := atm_accepts_complete atm eS w hB2w (hdec.1 w).1 hSB hacc
      rw [hwn] at hent
      have h0adom : 0 ∈ (mkATMSROIQInit w).adom := by
        rw [hinit_adom w]; exact Finset.mem_singleton_self 0
      have hmod := (rw.correct (mkATMSROIQInit w) (fun _ => 0)
        (fun a ha => ⟨List.mem_toFinset.mpr (hinit_base w hwn a ha).1,
          (hinit_base w hwn a ha).2⟩)
        (fun v hv => by simp at hv; exact h0adom)).mp hent
      have hle : rw.prog.herbrandModel rw.strat (mkATMSROIQInit w) ⊆
          { a | a ∈ mkATMSROIQInit w ∨ a.pred ∈ rw.prog.headPreds } := by
        have hgen : ∀ k, rw.prog.evalStrata rw.strat.stratum
            ((mkATMSROIQInit w).adom ∪ rw.prog.consts) { a | a ∈ mkATMSROIQInit w } k ⊆
            { a | a ∈ mkATMSROIQInit w ∨ a.pred ∈ rw.prog.headPreds } := by
          intro k; induction k with
          | zero => intro a ha; exact Or.inl ha
          | succ k ih =>
            apply OrderHom.lfp_le
            intro a ha
            rcases ha with hp | ⟨r, hr, _, _, _, _, rfl⟩
            · exact ih hp
            · right; rw [DatalogProgram.headPreds_def, mem_foldr_insert_iff]; exact ⟨r, hr, rfl⟩
        exact hgen rw.strat.numStrata
      rcases hle hmod with hin | hhd
      · exact hans (Or.inr (hinit_base w hwn _ hin).1)
      · exact hans (Or.inl hhd)
  choose domFn extraFn goalFn hAdvLen hAdvSpec using hAdvSpec
  let advice (n : ℕ) : List Bool :=
    encPair encPDDLDomain (encPair (encList encNat) encFOFormula)
      (domFn n, (extraFn n, goalFn n))
  let asm (p : List Bool × List Bool) : List Bool :=
    let domBits := unframe p.1
    let rest := dropFrame p.1
    let extraBits := unframe rest
    let goalBits := dropFrame rest
    let objsBits := encList encNat [0] ++ extraBits
    let initBits := encState (mkATMSROIQInit p.2)
    frame domBits ++ (frame objsBits ++ (frame initBits ++ goalBits))
  have hasm_eq : ∀ w : List Bool,
      asm (advice w.length, w) =
        encPDDLTask ⟨domFn w.length, 0 :: extraFn w.length, mkATMSROIQInit w,
          goalFn w.length⟩ := by
    intro w
    have h1 : unframe (advice w.length) = encPDDLDomain (domFn w.length) := by simp [advice]
    have h2 : dropFrame (advice w.length) =
        encPair (encList encNat) encFOFormula (extraFn w.length, goalFn w.length) := by
      simp [advice]
    have h3 : unframe (dropFrame (advice w.length)) = encList encNat (extraFn w.length) := by
      rw [h2]; simp
    have h4 : dropFrame (dropFrame (advice w.length)) = encFOFormula (goalFn w.length) := by
      rw [h2]; simp
    dsimp only [asm]
    rw [h1, h3, h4, ← encList_append]
    rfl
  have hasm_poly : ComputableInPolyTime asm (encPair encBits encBits) encBits := by
    unfold asm
    have hp1 : ComputableInPolyTime (fun p : List Bool × List Bool => p.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst encBits encBits
    have hp2 : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd encBits encBits
    have hdom := ComputableInPolyTime.unframe.comp hp1
    have hrest := ComputableInPolyTime.dropFrame.comp hp1
    have hextra := ComputableInPolyTime.unframe.comp hrest
    have hgoal := ComputableInPolyTime.dropFrame.comp hrest
    have hobjs := ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.const (encList encNat [0])) hextra
    have hinit : ComputableInPolyTime
        (fun p : List Bool × List Bool => encState (mkATMSROIQInit p.2))
        (encPair encBits encBits) encBits :=
      (poly_mkATMSROIQInit.comp hp2).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hdom)
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hobjs)
        (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.frame.comp hinit) hgoal))
  obtain ⟨B, hB_EXP, hB_iff⟩ := EXP_transfer_to_encBits (constStepPDDL_mem_EXP 0)
  let A : Set (List Bool × List Bool) := asm ⁻¹' B
  have hA_EXP : A ∈ EXP (encPair encBits encBits) :=
    PolyTimeReducible.mem_EXP ⟨asm, hasm_poly, fun _ => Iff.rfl⟩ hB_EXP
  apply hL_not
  refine ⟨advice, 500 * ((33 * c + 138) + 2) ^ 4 * (cD + 2) ^ (4 * (d + 2) + 4),
    4 * dD * ((d + 2) + 1) + 4, hAdvLen, A, hA_EXP, fun w => ?_⟩
  change w ∈ L ↔ asm (advice w.length, w) ∈ B
  rw [hasm_eq w, hB_iff]
  obtain ⟨hwf, hiff⟩ := hAdvSpec w.length w rfl
  rw [hiff]
  dsimp only [polyStepPDDLPlan_def]
  simp only [Set.mem_ofPred_eq, hwf, true_and]
  exact ⟨fun h0 => ⟨[], h0, le_rfl⟩, fun ⟨π, hπ, hlen⟩ => by
    cases π with
    | nil => exact hπ
    | cons _ _ => simp at hlen⟩

end Papers.arxiv_2203_09361
