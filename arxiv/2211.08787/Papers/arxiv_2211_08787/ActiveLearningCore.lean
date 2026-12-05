module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Max Philip Stachon, "On
   Minimization and Learning of Deterministic $ω$-Automata in the Presence of Don't Care Words",
   arXiv:2211.08787, https://arxiv.org/abs/2211.08787, DOI: https://doi.org/10.46298/fi.10322.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08787.Congruence
public import Papers.arxiv_2211_08787.Defs
public import Papers.arxiv_2211_08787.WeakMinimization
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Active Learning of WDBAs: Observation Tables and Conflict Lemmas (`main.tex:661-747`)

Formalizes the foundations of Section 5 of Löding & Stachon (`arXiv:2211.08787`):

* `UPWord`, `MQAnswer`, `MATTeacher`: ultimately periodic word representations and the minimally
  adequate teacher with don't-care membership and $D$-equivalence queries (`main.tex:666`).
* `ObsTable`, `ObsTable.IsClosed`, `ObsTable.tableDA`: reduced observation tables $(S, E, f)$ and
  their induced transition systems $\mathcal{T}_{S, f}$ (`main.tex:668-674`).
* **Lemma `lem:isomorphic` (`main.tex:676-681`)**: `tableDA_iso_dCongruenceDA`.
* **Lemma `lem:consistent` (`main.tex:685-690`)**: `table_consistent`.
* Marking, hypothesis WDBA $\mathcal{H} = (\mathcal{T}_{S, f}, F)$, and **Lemma `lem:conflict`**
  (`main.tex:715-720`): `exists_conflict_of_markingFails` (with explicit $|z|, |w| \le |S|$ and
  $|x|, |y| \le |S| \cdot \mathrm{maxPeriod}(E)$ bounds).
* Distinguishing experiments and **Lemma `lem:distinguish`** (`main.tex:733-747`):
  `exists_distinguishing_experiment`.
-/

public section

namespace Papers.arxiv_2211_08787

open Cslib Cslib.Automata Cslib.Automata.ωAcceptor Filter Set
open scoped Cslib.ωSequence

universe u

/-! ### Ultimately Periodic Words and the Minimally Adequate Teacher (`main.tex:666`) -/

section UPWordAndTeacher

/-- Concrete representation of an ultimately periodic $\omega$-word $u v^\omega$ with
$u \in \Sigma^*$ and $v \in \Sigma^+$. -/
@[ext]
structure UPWord (Alph : Type u) where
  /-- Finite prefix $u$. -/
  u : List Alph
  /-- Nonempty periodic stem $v$. -/
  v : List Alph
  /-- Nonemptiness of the periodic stem. -/
  hv : v ≠ []
deriving DecidableEq

/-- Semantic $\omega$-word $u v^\omega$ represented by a `UPWord`. -/
@[expose]
def UPWord.toWord {Alph : Type u} (e : UPWord Alph) : ωSequence Alph :=
  upWord e.u e.v e.hv

/-- Total representation length $|u| + |v|$. -/
@[expose]
def UPWord.len {Alph : Type u} (e : UPWord Alph) : ℕ :=
  e.u.length + e.v.length

/-- Length of the periodic stem $|v|$. -/
@[expose]
def UPWord.periodLen {Alph : Type u} (e : UPWord Alph) : ℕ :=
  e.v.length

/-- The period length of a `UPWord` is at most its total length. -/
theorem UPWord.periodLen_le_len {Alph : Type u} (e : UPWord Alph) :
    e.periodLen ≤ e.len := by
  dsimp only [UPWord.periodLen, UPWord.len]; omega

/-- When `e.u = []`, `e.len = e.periodLen`. -/
theorem UPWord.len_eq_periodLen_of_u_nil {Alph : Type u} {e : UPWord Alph} (hu : e.u = []) :
    e.len = e.periodLen := by
  dsimp only [UPWord.len, UPWord.periodLen]
  rw [hu, List.length_nil, Nat.zero_add]

/-- Prepending a finite word `w` to a `UPWord`. -/
@[expose]
def UPWord.prepend {Alph : Type u} (w : List Alph) (e : UPWord Alph) : UPWord Alph where
  u := w ++ e.u
  v := e.v
  hv := e.hv

/-- Length of `e.prepend w` is `w.length + e.len`. -/
@[simp]
theorem UPWord.len_prepend {Alph : Type u} (w : List Alph) (e : UPWord Alph) :
    (e.prepend w).len = w.length + e.len := by
  dsimp only [UPWord.len, UPWord.prepend]
  rw [List.length_append, Nat.add_assoc]

/-- Semantic effect of `UPWord.prepend`. -/
theorem UPWord.toWord_prepend {Alph : Type u} (w : List Alph) (e : UPWord Alph) :
    (e.prepend w).toWord = w ++ω e.toWord :=
  (append_upWord w e.u e.v e.hv).symm

/-- Dropping the first symbol of a `UPWord` (consuming `u`, or rotating `v` once `u` is empty). -/
@[expose]
def UPWord.dropOne {Alph : Type u} (e : UPWord Alph) : UPWord Alph :=
  match e.u with
  | _ :: u' => ⟨u', e.v, e.hv⟩
  | [] =>
    match hv' : e.v with
    | [] => (e.hv hv').elim
    | a :: v' => ⟨[], v' ++ [a], by simp⟩

/-- Dropping one symbol from a `UPWord` shifts its $\omega$-word by one position. -/
theorem UPWord.toWord_dropOne {Alph : Type u} (e : UPWord Alph) :
    e.dropOne.toWord = e.toWord.drop 1 := by
  rcases e with ⟨u, v, hv⟩
  cases u with
  | cons a u' => exact (upWord_cons_drop_one a u' v hv).symm
  | nil =>
    cases v with
    | nil => exact (hv rfl).elim
    | cons a v' => exact (upWord_nil_cons_drop_one a v').symm

/-- Iterated `UPWord.dropOne` shifts `toWord` by `k` positions. -/
theorem UPWord.toWord_dropOne_iter {Alph : Type u} (e : UPWord Alph) (k : ℕ) :
    (UPWord.dropOne^[k] e).toWord = e.toWord.drop k := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, UPWord.toWord_dropOne]
    apply ωSequence.ext; intro i
    simp [ωSequence.get_drop, Nat.add_comm]

/-- `UPWord.dropOne` preserves `periodLen`. -/
@[simp]
theorem UPWord.periodLen_dropOne {Alph : Type u} (e : UPWord Alph) :
    e.dropOne.periodLen = e.periodLen := by
  rcases e with ⟨u, v, hv⟩
  cases u with
  | cons a u' => rfl
  | nil =>
    cases v with
    | nil => exact (hv rfl).elim
    | cons a v' => simp [UPWord.dropOne, UPWord.periodLen]

/-- `UPWord.dropOne` does not increase `len`. -/
theorem UPWord.len_dropOne_le {Alph : Type u} (e : UPWord Alph) :
    e.dropOne.len ≤ e.len := by
  rcases e with ⟨u, v, hv⟩
  cases u with
  | cons a u' => simp [UPWord.dropOne, UPWord.len]
  | nil =>
    cases v with
    | nil => exact (hv rfl).elim
    | cons a v' => simp [UPWord.dropOne, UPWord.len]

/-- After `e.u.length` steps of `dropOne`, the prefix is empty. -/
theorem UPWord.u_dropOne_u_length {Alph : Type u} (e : UPWord Alph) :
    (UPWord.dropOne^[e.u.length] e).u = [] ∧ (UPWord.dropOne^[e.u.length] e).v = e.v := by
  rcases e with ⟨u, v, hv⟩
  induction u with
  | nil => exact ⟨rfl, rfl⟩
  | cons a u' ih =>
    simp only [List.length_cons, Function.iterate_succ_apply]
    exact ih

/-- Rotating a nonempty list `v` by `v.length` steps of `dropOne` restores `v`. -/
theorem UPWord.dropOne_rotate_period {Alph : Type u} (v : List Alph) (hv : v ≠ []) :
    ∀ k ≤ v.length,
      (UPWord.dropOne^[k] ⟨[], v, hv⟩).u = [] ∧
      (UPWord.dropOne^[k] ⟨[], v, hv⟩).v = v.drop k ++ v.take k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hu, hv_eq⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    have hlt : k < v.length := by omega
    have hdrop : v.drop k = v[k]'hlt :: v.drop (k + 1) := List.drop_eq_getElem_cons hlt
    have htake : v.take (k + 1) = v.take k ++ [v[k]'hlt] := List.take_succ_eq_append_getElem hlt
    have heq : (UPWord.dropOne^[k] ⟨[], v, hv⟩) =
        ⟨[], v[k]'hlt :: (v.drop (k + 1) ++ v.take k), by simp⟩ :=
      UPWord.ext hu (by rw [hv_eq, hdrop, List.cons_append])
    rw [heq]
    simp only [UPWord.dropOne, htake, List.append_assoc, and_self]

/-- The finite list of all distinct suffix representations of `e` (of length `e.len`). -/
@[expose]
def UPWord.suffixes {Alph : Type u} (e : UPWord Alph) : List (UPWord Alph) :=
  (List.range e.len).map fun k => UPWord.dropOne^[k] e

/-- Length of `e.suffixes` is `e.len`. -/
@[simp]
theorem UPWord.length_suffixes {Alph : Type u} (e : UPWord Alph) :
    e.suffixes.length = e.len := by
  simp [UPWord.suffixes]

/-- Membership characterization for `e.suffixes`. -/
theorem UPWord.mem_suffixes_iff {Alph : Type u} {e e' : UPWord Alph} :
    e' ∈ e.suffixes ↔ ∃ k < e.len, UPWord.dropOne^[k] e = e' := by
  simp [UPWord.suffixes]

/-- `e` itself belongs to `e.suffixes`. -/
theorem UPWord.self_mem_suffixes {Alph : Type u} (e : UPWord Alph) :
    e ∈ e.suffixes := by
  rw [UPWord.suffixes, List.mem_map]
  have hpos : 0 < e.len := by
    have := List.length_pos_of_ne_nil e.hv
    dsimp only [UPWord.len]; omega
  exact ⟨0, List.mem_range.2 hpos, rfl⟩

/-- `e.suffixes` is closed under `UPWord.dropOne`. -/
theorem UPWord.dropOne_mem_suffixes {Alph : Type u} {e e' : UPWord Alph}
    (he' : e' ∈ e.suffixes) : e'.dropOne ∈ e.suffixes := by
  rw [UPWord.suffixes, List.mem_map] at he' ⊢
  obtain ⟨k, hk, rfl⟩ := he'
  rw [List.mem_range] at hk
  by_cases hlt : k + 1 < e.len
  · exact ⟨k + 1, List.mem_range.2 hlt, Function.iterate_succ_apply' UPWord.dropOne k e⟩
  · have hkeq : k + 1 = e.len := by omega
    refine ⟨e.u.length, List.mem_range.2 (by
      have := List.length_pos_of_ne_nil e.hv; dsimp only [UPWord.len]; omega), ?_⟩
    rw [← Function.iterate_succ_apply' UPWord.dropOne k e, Nat.succ_eq_add_one, hkeq]
    dsimp only [UPWord.len]
    rw [Nat.add_comm, Function.iterate_add_apply]
    obtain ⟨hu, hv⟩ := UPWord.u_dropOne_u_length e
    have hbase : UPWord.dropOne^[e.u.length] e = ⟨[], e.v, e.hv⟩ := UPWord.ext hu hv
    rw [hbase]
    obtain ⟨hu2, hv2⟩ := UPWord.dropOne_rotate_period e.v e.hv e.v.length le_rfl
    simp only [List.drop_length, List.take_length, List.nil_append] at hv2
    exact UPWord.ext hu2.symm hv2.symm

/-- Every suffix in `e.suffixes` has the same `periodLen` and at most the same `len`. -/
theorem UPWord.suffixes_bounds {Alph : Type u} {e e' : UPWord Alph}
    (he' : e' ∈ e.suffixes) : e'.periodLen = e.periodLen ∧ e'.len ≤ e.len := by
  have haux : ∀ k, (UPWord.dropOne^[k] e).periodLen = e.periodLen ∧
      (UPWord.dropOne^[k] e).len ≤ e.len := by
    intro k
    induction k with
    | zero => exact ⟨rfl, le_rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(UPWord.periodLen_dropOne _).trans ih.1, (UPWord.len_dropOne_le _).trans ih.2⟩
  rw [UPWord.suffixes, List.mem_map] at he'
  obtain ⟨k, _, rfl⟩ := he'
  exact haux k

/-- Membership query answer in the presence of don't-care words (`main.tex:666`). -/
inductive MQAnswer where
  | yes
  | no
  | dontCare
deriving DecidableEq

/-- Minimally Adequate Teacher (`main.tex:666`) for an unknown $\omega$-language `U` and unknown
don't-care set `D`, answering membership queries $\mathrm{MQ}(u, v)$ and $D$-equivalence queries
$\mathrm{EQ}(\mathcal{H})$ for finite hypothesis WDBAs $\mathcal{H}$. -/
structure MATTeacher (Alph : Type u) (U D : ωLanguage Alph) where
  /-- Membership query oracle $\mathrm{MQ}(u, v)$. -/
  member : UPWord Alph → MQAnswer
  /-- `member e = .yes` iff $e \in U \setminus D$. -/
  member_yes : ∀ e, member e = .yes ↔ e.toWord ∈ U ∧ e.toWord ∉ D
  /-- `member e = .no` iff $e \notin U \cup D$. -/
  member_no : ∀ e, member e = .no ↔ e.toWord ∉ U ∧ e.toWord ∉ D
  /-- `member e = .dontCare` iff $e \in D$. -/
  member_dontCare : ∀ e, member e = .dontCare ↔ e.toWord ∈ D
  /-- Equivalence query oracle $\mathrm{EQ}(\mathcal{H})$ for finite WDBAs. -/
  equiv : ∀ (m : ℕ) (H : DA.Buchi (Fin m) Alph), IsWeak H → Option (UPWord Alph)
  /-- Returning `none` certifies $L(\mathcal{H}) \equiv_D U$. -/
  equiv_none : ∀ m H hW, equiv m H hW = none → DEquiv D (language H) U
  /-- Returning `some e` yields an ultimately periodic counterexample outside $D$. -/
  equiv_some : ∀ m H hW e, equiv m H hW = some e →
    e.toWord ∉ D ∧ (e.toWord ∈ language H ↔ e.toWord ∉ U)

/-- Whenever `e.toWord ∉ D`, the teacher's membership query returns `.yes` iff `e.toWord ∈ U`. -/
theorem MATTeacher.member_eq_yes_iff {Alph : Type u} {U D : ωLanguage Alph}
    (T : MATTeacher Alph U D) {e : UPWord Alph} (hnotD : e.toWord ∉ D) :
    T.member e = .yes ↔ e.toWord ∈ U := by
  rw [T.member_yes]; exact ⟨fun h => h.1, fun h => ⟨h, hnotD⟩⟩

/-- Whenever `e.toWord ∉ D`, the teacher never answers `.dontCare`. -/
theorem MATTeacher.member_ne_dontCare {Alph : Type u} {U D : ωLanguage Alph}
    (T : MATTeacher Alph U D) {e : UPWord Alph} (hnotD : e.toWord ∉ D) :
    T.member e ≠ .dontCare := by
  intro h; exact hnotD ((T.member_dontCare e).1 h)

end UPWordAndTeacher

/-! ### Observation Tables, Lemma `lem:isomorphic`, and Lemma `lem:consistent` -/

section ObservationTable

variable {Alph : Type u} {U D : ωLanguage Alph}

/-- Reduced observation table $(S, E, f)$ (`main.tex:668-674`), storing the prefix-closed row
representatives `S` (starting with `[]`) and the suffix-closed column experiments `E` (disjoint
from `D`), with entries $f(s, e) = \mathrm{MQ}(s \cdot e)$ determined by `U`. -/
structure ObsTable (Alph : Type u) (U D : ωLanguage Alph) where
  /-- Prefix-closed list of state representatives (distinct rows). -/
  S : List (List Alph)
  /-- Suffix-closed list of ultimately periodic experiments outside `D`. -/
  E : List (UPWord Alph)
  /-- `S` has no duplicate words. -/
  S_nodup : S.Nodup
  /-- The empty word is the first element of `S`. -/
  S_head_nil : S.head? = some []
  /-- `S` is prefix-closed. -/
  S_prefix_closed : ∀ s ∈ S, ∀ p, p <+: s → p ∈ S
  /-- `E` has no duplicate representations. -/
  E_nodup : E.Nodup
  /-- Every experiment in `E` lies outside `D`. -/
  E_disjoint_D : ∀ e ∈ E, e.toWord ∉ D
  /-- `E` is closed under `UPWord.dropOne` (hence suffix-closed). -/
  E_suffix_closed : ∀ e ∈ E, e.dropOne ∈ E
  /-- Reducedness: distinct words in `S` have distinct rows over `E`. -/
  reduced : ∀ s₁ ∈ S, ∀ s₂ ∈ S,
    (∀ e ∈ E, s₁ ++ω e.toWord ∈ U ↔ s₂ ++ω e.toWord ∈ U) → s₁ = s₂

/-- Row equivalence of finite words `u, v` with respect to `T.E` (`f_u = f_v`). -/
def ObsTable.RowEq (T : ObsTable Alph U D) (u v : List Alph) : Prop :=
  ∀ e ∈ T.E, u ++ω e.toWord ∈ U ↔ v ++ω e.toWord ∈ U

/-- Characterization of `ObsTable.RowEq`. -/
theorem ObsTable.rowEq_iff {T : ObsTable Alph U D} {u v : List Alph} :
    T.RowEq u v ↔ ∀ e ∈ T.E, u ++ω e.toWord ∈ U ↔ v ++ω e.toWord ∈ U :=
  Iff.rfl

/-- `ObsTable.RowEq` is reflexive. -/
theorem ObsTable.RowEq.refl (T : ObsTable Alph U D) (u : List Alph) : T.RowEq u u :=
  fun _ _ => Iff.rfl

/-- `ObsTable.RowEq` is symmetric. -/
theorem ObsTable.RowEq.symm {T : ObsTable Alph U D} {u v : List Alph}
    (h : T.RowEq u v) : T.RowEq v u :=
  fun e he => (h e he).symm

/-- `ObsTable.RowEq` is transitive. -/
theorem ObsTable.RowEq.trans {T : ObsTable Alph U D} {u v w : List Alph}
    (h₁ : T.RowEq u v) (h₂ : T.RowEq v w) : T.RowEq u w :=
  fun e he => (h₁ e he).trans (h₂ e he)

/-- `[] ∈ T.S` for every observation table. -/
theorem ObsTable.nil_mem_S (T : ObsTable Alph U D) : [] ∈ T.S := by
  cases hS : T.S with
  | nil => have := T.S_head_nil; rw [hS] at this; cases this
  | cons a l =>
    have := T.S_head_nil; rw [hS] at this
    simp only [List.head?_cons, Option.some.injEq] at this
    subst this; exact List.mem_cons_self

/-- `0 < T.S.length` for every observation table. -/
theorem ObsTable.length_S_pos (T : ObsTable Alph U D) : 0 < T.S.length :=
  List.length_pos_of_mem T.nil_mem_S

/-- Entry `0` of `T.S` is `[]`. -/
theorem ObsTable.S_zero_eq_nil (T : ObsTable Alph U D) :
    T.S[0]'T.length_S_pos = [] := by
  have hhead := T.S_head_nil
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem T.length_S_pos] at hhead
  exact Option.some.inj hhead

/-- An observation table is closed iff every one-letter extension `s ++ [a]` of `s ∈ T.S` matches
some row `t ∈ T.S` (`main.tex:673`). -/
def ObsTable.IsClosed (T : ObsTable Alph U D) : Prop :=
  ∀ s ∈ T.S, ∀ a : Alph, ∃ t ∈ T.S, T.RowEq (s ++ [a]) t

/-- Characterization of `ObsTable.IsClosed`. -/
theorem ObsTable.isClosed_iff {T : ObsTable Alph U D} :
    T.IsClosed ↔ ∀ s ∈ T.S, ∀ a : Alph, ∃ t ∈ T.S, T.RowEq (s ++ [a]) t :=
  Iff.rfl

/-- For a closed observation table, every `(i, a)` determines a unique index `j : Fin T.S.length`
with `RowEq (T.S[i] ++ [a]) T.S[j]`. -/
theorem ObsTable.existsUnique_tr (T : ObsTable Alph U D) (hC : T.IsClosed)
    (i : Fin T.S.length) (a : Alph) :
    ∃! j : Fin T.S.length, T.RowEq (T.S[i.1]'i.2 ++ [a]) (T.S[j.1]'j.2) := by
  obtain ⟨t, htS, hrow⟩ := hC (T.S[i.1]'i.2) (List.getElem_mem i.2) a
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem htS
  refine ⟨⟨j, hj⟩, hrow, fun j' hj' => ?_⟩
  have heq : T.S[j'.1]'j'.2 = T.S[j]'hj :=
    T.reduced _ (List.getElem_mem j'.2) _ (List.getElem_mem hj) (hj'.symm.trans hrow)
  exact Fin.ext ((List.Nodup.getElem_inj_iff T.S_nodup).1 heq)

/-- Transition system $\mathcal{T}_{S, f}$ induced by a closed observation table
(`main.tex:674`). -/
noncomputable def ObsTable.tableDA (T : ObsTable Alph U D) (hC : T.IsClosed) :
    DA (Fin T.S.length) Alph where
  start := ⟨0, T.length_S_pos⟩
  tr i a := (T.existsUnique_tr hC i a).choose

/-- Start state of `T.tableDA hC` is index `0`. -/
theorem ObsTable.tableDA_start (T : ObsTable Alph U D) (hC : T.IsClosed) :
    (T.tableDA hC).start = ⟨0, T.length_S_pos⟩ := by
  rfl

/-- Specification of transitions in `T.tableDA hC`. -/
theorem ObsTable.tableDA_tr_spec (T : ObsTable Alph U D) (hC : T.IsClosed)
    (i : Fin T.S.length) (a : Alph) :
    T.RowEq (T.S[i.1]'i.2 ++ [a]) (T.S[((T.tableDA hC).tr i a).1]'((T.tableDA hC).tr i a).2) :=
  (T.existsUnique_tr hC i a).choose_spec.1

/-- Uniqueness of transitions in `T.tableDA hC`. -/
theorem ObsTable.tableDA_tr_eq_of_rowEq (T : ObsTable Alph U D) (hC : T.IsClosed)
    {i j : Fin T.S.length} {a : Alph}
    (hrow : T.RowEq (T.S[i.1]'i.2 ++ [a]) (T.S[j.1]'j.2)) :
    (T.tableDA hC).tr i a = j :=
  ((T.existsUnique_tr hC i a).choose_spec.2 j hrow).symm

/-- Reading any word `s ∈ T.S` from `start` in `T.tableDA hC` reaches `s`'s own state (by
prefix-closure and reducedness of `T.S`). -/
theorem ObsTable.tableDA_mtr_mem_S (T : ObsTable Alph U D) (hC : T.IsClosed)
    (i : Fin T.S.length) :
    (T.tableDA hC).mtr (T.tableDA hC).start (T.S[i.1]'i.2) = i := by
  have haux : ∀ w : List Alph, (hw : w ∈ T.S) →
      T.S[((T.tableDA hC).mtr (T.tableDA hC).start w).1]'
        ((T.tableDA hC).mtr (T.tableDA hC).start w).2 = w := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro _; exact T.S_zero_eq_nil
    | append_singleton w a ih =>
      intro hwa
      have hw : w ∈ T.S := T.S_prefix_closed (w ++ [a]) hwa w (List.prefix_append w [a])
      have hih := ih hw
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hwa
      have hm : (T.tableDA hC).mtr (T.tableDA hC).start (w ++ [a]) =
          (T.tableDA hC).tr ((T.tableDA hC).mtr (T.tableDA hC).start w) a := by
        rw [FLTS.mtr_append_eq]; rfl
      rw [hm]
      have htr : (T.tableDA hC).tr ((T.tableDA hC).mtr (T.tableDA hC).start w) a = ⟨j, hj⟩ := by
        apply T.tableDA_tr_eq_of_rowEq hC
        rw [hih, hj_eq]
        exact ObsTable.RowEq.refl T (w ++ [a])
      rw [htr]; exact hj_eq
  have heq := haux (T.S[i.1]'i.2) (List.getElem_mem i.2)
  exact Fin.ext ((List.Nodup.getElem_inj_iff T.S_nodup).1 heq)

/-- Every state of `T.tableDA hC` is reachable from `start`. -/
theorem ObsTable.tableDA_allReachable (T : ObsTable Alph U D) (hC : T.IsClosed) :
    AllReachable (T.tableDA hC) := by
  rw [allReachable_iff]
  intro i
  exact reachableFrom_iff.2 ⟨T.S[i.1]'i.2, T.tableDA_mtr_mem_S hC i⟩

/-- Distinct elements of `T.S` lie in distinct `~_{U, D}` congruence classes. -/
theorem ObsTable.not_dEquivRel_of_ne (T : ObsTable Alph U D)
    {i j : Fin T.S.length} (hne : i ≠ j) :
    ¬ dEquivRel U D (T.S[i.1]'i.2) (T.S[j.1]'j.2) := by
  intro hrel
  apply hne
  have heq : T.S[i.1]'i.2 = T.S[j.1]'j.2 :=
    T.reduced _ (List.getElem_mem i.2) _ (List.getElem_mem j.2)
      fun e he => hrel e.toWord (T.E_disjoint_D e he)
  exact Fin.ext ((List.Nodup.getElem_inj_iff T.S_nodup).1 heq)

/-- Every reduced observation table has at most $\mathrm{ind}(\sim_{U, D})$ rows in `S`. -/
theorem ObsTable.length_S_le_dCongruenceIndex (T : ObsTable Alph U D)
    (hD : HasTrivialRightCongruence D)
    (hfin : Finite (Quotient (dCongruence U D hD).eq)) :
    T.S.length ≤ dCongruenceIndex U D hD := by
  let _ := Fintype.ofFinite (Quotient (dCongruence U D hD).eq)
  have hinj : Function.Injective
      (fun i : Fin T.S.length => (⟦T.S[i.1]'i.2⟧ : Quotient (dCongruence U D hD).eq)) := by
    intro i j hij
    by_contra hne
    exact T.not_dEquivRel_of_ne hne (Quotient.exact hij)
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at hle
  rw [dCongruenceIndex_eq, Nat.card_eq_fintype_card]
  exact hle

/-- **Lemma `lem:isomorphic` (`main.tex:676-681`)**:
If $|S| = \mathrm{ind}(\sim_{U, D})$ for a closed reduced observation table, then
$\mathcal{T}_{S, f}$ is isomorphic to $\mathcal{T}_{U, D}$. -/
theorem tableDA_iso_dCongruenceDA (T : ObsTable Alph U D) (hC : T.IsClosed)
    (hD : HasTrivialRightCongruence D)
    (hfin : Finite (Quotient (dCongruence U D hD).eq))
    (hcard : T.S.length = dCongruenceIndex U D hD) :
    Nonempty (DAIso (T.tableDA hC) (dCongruenceDA U D hD)) := by
  let _ := Fintype.ofFinite (Quotient (dCongruence U D hD).eq)
  let f : Fin T.S.length → Quotient (dCongruence U D hD).eq := fun i => ⟦T.S[i.1]'i.2⟧
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact T.not_dEquivRel_of_ne hne (Quotient.exact hij)
  have hcard' : Fintype.card (Fin T.S.length) =
      Fintype.card (Quotient (dCongruence U D hD).eq) := by
    rw [Fintype.card_fin, hcard, dCongruenceIndex_eq, Nat.card_eq_fintype_card]
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard'⟩
  let eqv := Equiv.ofBijective f hbij
  refine ⟨⟨eqv, ?_, ?_⟩⟩
  · change ⟦T.S[0]'T.length_S_pos⟧ = ⟦[]⟧
    rw [T.S_zero_eq_nil]
  · intro i a
    change (⟦T.S[((T.tableDA hC).tr i a).1]'((T.tableDA hC).tr i a).2⟧ :
        Quotient (dCongruence U D hD).eq) = ⟦T.S[i.1]'i.2 ++ [a]⟧
    obtain ⟨j, hj⟩ := hbij.2 ⟦T.S[i.1]'i.2 ++ [a]⟧
    have hrel : dEquivRel U D (T.S[j.1]'j.2) (T.S[i.1]'i.2 ++ [a]) := Quotient.exact hj
    have hrow : T.RowEq (T.S[i.1]'i.2 ++ [a]) (T.S[j.1]'j.2) :=
      fun e he => (hrel e.toWord (T.E_disjoint_D e he)).symm
    have htr : (T.tableDA hC).tr i a = j := T.tableDA_tr_eq_of_rowEq hC hrow
    rw [htr]; exact hj

/-- **Lemma `lem:consistent` (`main.tex:685-690`)**:
For a closed observation table, `s ∈ T.S`, `e ∈ T.E`, and any prefix `w` of `s ++ω e.toWord`
with remaining suffix `α'` (`s ++ω e.toWord = w ++ω α'`), letting `r = T.S[δ_f*(ε, w)]`, we have
`s ++ω e.toWord ∈ U ↔ r ++ω α' ∈ U`. -/
theorem table_consistent (T : ObsTable Alph U D) (hC : T.IsClosed)
    {s : List Alph} (hs : s ∈ T.S) {e : UPWord Alph} (he : e ∈ T.E)
    {w : List Alph} {α' : ωSequence Alph} (hsplit : s ++ω e.toWord = w ++ω α') :
    let q := (T.tableDA hC).mtr (T.tableDA hC).start w
    s ++ω e.toWord ∈ U ↔ T.S[q.1]'q.2 ++ω α' ∈ U := by
  intro q
  induction w using List.reverseRecOn generalizing α' with
  | nil =>
    have hq : (T.tableDA hC).mtr (T.tableDA hC).start [] = ⟨0, T.length_S_pos⟩ := rfl
    change s ++ω e.toWord ∈ U ↔ T.S[0]'T.length_S_pos ++ω α' ∈ U
    rw [T.S_zero_eq_nil]
    have hα : α' = s ++ω e.toWord := by
      have : ([] : List Alph) ++ω α' = α' := rfl
      rw [← this, ← hsplit]
    rw [hα]; rfl
  | append_singleton w a ih =>
    have hα_split : s ++ω e.toWord = w ++ω ([a] ++ω α') := by
      rw [hsplit, ωSequence.append_append_ωSequence]
    by_cases hle : (w ++ [a]).length ≤ s.length
    · have hpref : (w ++ [a]) <+: s := by
        refine ⟨s.drop (w ++ [a]).length, ?_⟩
        apply List.ext_getElem (by
          simp only [List.length_append, List.length_drop, List.length_singleton] at hle ⊢; omega)
        intro i hi _
        by_cases h1 : i < (w ++ [a]).length
        · rw [List.getElem_append_left h1]
          have hget : (s ++ω e.toWord) i = ((w ++ [a]) ++ω α') i :=
            congrArg (fun x : ωSequence Alph => x i) hsplit
          rw [ωSequence.get_append_left i s _ (by omega),
            ωSequence.get_append_left i (w ++ [a]) _ h1] at hget
          exact hget.symm
        · rw [List.getElem_append_right (Nat.le_of_not_lt h1), List.getElem_drop]
          congr 1; omega
      have hmem : w ++ [a] ∈ T.S := T.S_prefix_closed s hs (w ++ [a]) hpref
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem
      have hm : (T.tableDA hC).mtr (T.tableDA hC).start (w ++ [a]) = ⟨j, hj⟩ := by
        rw [← hj_eq]; exact T.tableDA_mtr_mem_S hC ⟨j, hj⟩
      have hq_val : T.S[q.1]'q.2 = w ++ [a] := by
        have := congrArg (fun x : Fin T.S.length => T.S[x.1]'x.2) hm
        exact this.trans hj_eq
      rw [hq_val, hsplit]
    · have hgt : s.length ≤ w.length := by simp at hle; omega
      have hk_drop : α' = (UPWord.dropOne^[w.length + 1 - s.length] e).toWord := by
        rw [UPWord.toWord_dropOne_iter]
        apply ωSequence.ext; intro i
        rw [ωSequence.get_drop]
        have h1 : (s ++ω e.toWord) ((w ++ [a]).length + i) =
            ((w ++ [a]) ++ω α') ((w ++ [a]).length + i) :=
          congrArg (fun x : ωSequence Alph => x ((w ++ [a]).length + i)) hsplit
        rw [ωSequence.get_append_right] at h1
        have h2 : (w ++ [a]).length + i = s.length + (w.length + 1 - s.length + i) := by
          simp; omega
        rw [h2, ωSequence.get_append_right] at h1
        exact h1.symm
      have he_mem : UPWord.dropOne^[w.length + 1 - s.length] e ∈ T.E := by
        have hiter : ∀ k, UPWord.dropOne^[k] e ∈ T.E := fun k => by
          induction k with
          | zero => exact he
          | succ k ihk => rw [Function.iterate_succ_apply']; exact T.E_suffix_closed _ ihk
        exact hiter _
      have hih := ih hα_split
      set r := (T.tableDA hC).mtr (T.tableDA hC).start w
      have hstep : (T.tableDA hC).mtr (T.tableDA hC).start (w ++ [a]) = (T.tableDA hC).tr r a := by
        rw [FLTS.mtr_append_eq]; rfl
      have hrow := T.tableDA_tr_spec hC r a _ he_mem
      rw [← hk_drop] at hrow
      have hassoc : T.S[r.1]'r.2 ++ω ([a] ++ω α') = (T.S[r.1]'r.2 ++ [a]) ++ω α' :=
        (ωSequence.append_append_ωSequence _ [a] α').symm
      have hq_val : T.S[q.1]'q.2 =
          T.S[((T.tableDA hC).tr r a).1]'((T.tableDA hC).tr r a).2 :=
        congrArg (fun x : Fin T.S.length => T.S[x.1]'x.2) hstep
      rw [hq_val, ← hrow, ← hassoc]
      exact hih

end ObservationTable

/-! ### Marking, Hypothesis WDBA, Lemma `lem:conflict`, and Lemma `lem:distinguish` -/

section ConflictAndDistinguish

variable {Alph : Type u} {U D : ωLanguage Alph}

/-- State `q` of `T.tableDA hC` is marked "yes" if it lies in the infinity set of some
`s ++ω e.toWord ∈ U` (`main.tex:693`). -/
def ObsTable.MarkedYes (T : ObsTable Alph U D) (hC : T.IsClosed) (q : Fin T.S.length) : Prop :=
  ∃ s ∈ T.S, ∃ e ∈ T.E, s ++ω e.toWord ∈ U ∧ q ∈ ((T.tableDA hC).run (s ++ω e.toWord)).infOcc

/-- Characterization of `ObsTable.MarkedYes`. -/
theorem ObsTable.markedYes_iff {T : ObsTable Alph U D} {hC : T.IsClosed} {q : Fin T.S.length} :
    T.MarkedYes hC q ↔
      ∃ s ∈ T.S, ∃ e ∈ T.E, s ++ω e.toWord ∈ U ∧ q ∈ ((T.tableDA hC).run (s ++ω e.toWord)).infOcc :=
  Iff.rfl

/-- State `q` of `T.tableDA hC` is marked "no" if it lies in the infinity set of some
`s ++ω e.toWord ∉ U` (`main.tex:693`). -/
def ObsTable.MarkedNo (T : ObsTable Alph U D) (hC : T.IsClosed) (q : Fin T.S.length) : Prop :=
  ∃ s ∈ T.S, ∃ e ∈ T.E, s ++ω e.toWord ∉ U ∧ q ∈ ((T.tableDA hC).run (s ++ω e.toWord)).infOcc

/-- Characterization of `ObsTable.MarkedNo`. -/
theorem ObsTable.markedNo_iff {T : ObsTable Alph U D} {hC : T.IsClosed} {q : Fin T.S.length} :
    T.MarkedNo hC q ↔
      ∃ s ∈ T.S, ∃ e ∈ T.E, s ++ω e.toWord ∉ U ∧ q ∈ ((T.tableDA hC).run (s ++ω e.toWord)).infOcc :=
  Iff.rfl

/-- Marking fails iff some MSCC of `T.tableDA hC` contains both a "yes"-marked state and a
"no"-marked state (`main.tex:693`). -/
def ObsTable.MarkingFails (T : ObsTable Alph U D) (hC : T.IsClosed) : Prop :=
  ∃ p q : Fin T.S.length,
    StronglyConnected (T.tableDA hC) p q ∧ T.MarkedYes hC p ∧ T.MarkedNo hC q

/-- Characterization of `ObsTable.MarkingFails`. -/
theorem ObsTable.markingFails_iff {T : ObsTable Alph U D} {hC : T.IsClosed} :
    T.MarkingFails hC ↔
      ∃ p q : Fin T.S.length,
        StronglyConnected (T.tableDA hC) p q ∧ T.MarkedYes hC p ∧ T.MarkedNo hC q :=
  Iff.rfl

/-- Hypothesis WDBA $\mathcal{H} = (\mathcal{T}_{S, f}, F)$ with
$F = S \setminus \{q \mid \exists r \in \mathrm{MSCC}(q),\; r \text{ marked "no"}\}$
(`main.tex:693-695`). -/
noncomputable def ObsTable.hypothesisWDBA (T : ObsTable Alph U D) (hC : T.IsClosed) :
    DA.Buchi (Fin T.S.length) Alph where
  toDA := T.tableDA hC
  accept := { q | ∀ r : Fin T.S.length, StronglyConnected (T.tableDA hC) q r → ¬ T.MarkedNo hC r }

/-- Underlying transition system of `T.hypothesisWDBA hC`. -/
theorem ObsTable.hypothesisWDBA_toDA (T : ObsTable Alph U D) (hC : T.IsClosed) :
    (T.hypothesisWDBA hC).toDA = T.tableDA hC := by
  rfl

/-- Accepting states of `T.hypothesisWDBA hC`. -/
theorem ObsTable.mem_hypothesisWDBA_accept_iff (T : ObsTable Alph U D) (hC : T.IsClosed)
    (q : Fin T.S.length) :
    q ∈ (T.hypothesisWDBA hC).accept ↔
      ∀ r : Fin T.S.length, StronglyConnected (T.tableDA hC) q r → ¬ T.MarkedNo hC r :=
  Iff.rfl

/-- `T.hypothesisWDBA hC` is always a weak DBA. -/
theorem ObsTable.isWeak_hypothesisWDBA (T : ObsTable Alph U D) (hC : T.IsClosed) :
    IsWeak (T.hypothesisWDBA hC) := by
  rw [isWeak_iff]
  intro p q hpq
  dsimp only [ObsTable.hypothesisWDBA]
  constructor
  · intro hp r hqr
    exact hp r (stronglyConnected_trans hpq hqr)
  · intro hq r hpr
    exact hq r (stronglyConnected_trans (stronglyConnected_symm hpq) hpr)

/-- When marking succeeds, `T.hypothesisWDBA hC` agrees with `U` on every `s ++ω e.toWord`
(`s ∈ T.S, e ∈ T.E`). -/
theorem ObsTable.hypothesisWDBA_agrees_on_table (T : ObsTable Alph U D) (hC : T.IsClosed)
    (hno : ¬ T.MarkingFails hC) {s : List Alph} (hs : s ∈ T.S) {e : UPWord Alph} (he : e ∈ T.E) :
    s ++ω e.toWord ∈ language (T.hypothesisWDBA hC) ↔ s ++ω e.toWord ∈ U := by
  rw [buchi_mem_language_iff_infOcc]
  obtain ⟨q₀, hq₀⟩ := infOcc_nonempty_of_finite ((T.tableDA hC).run (s ++ω e.toWord))
  constructor
  · rintro ⟨q, hqinf, hqacc⟩
    by_contra hnotU
    exact hqacc q (stronglyConnected_refl _ q) ⟨s, hs, e, he, hnotU, hqinf⟩
  · intro hU
    refine ⟨q₀, hq₀, fun r hqr hno_r => hno ⟨q₀, r, hqr, ⟨s, hs, e, he, hU, hq₀⟩, hno_r⟩⟩

private theorem stronglyConnected_of_mem_infOcc {State Symbol : Type*} [Finite State]
    (T : DA State Symbol) {γ : ωSequence Symbol} {p q : State}
    (hp : p ∈ (T.run γ).infOcc) (hq : q ∈ (T.run γ).infOcc) :
    StronglyConnected T p q := by
  have h := (isNontrivialSCC_iff.1 (infOcc_isNontrivialSCC T γ)).2
  obtain ⟨w₁, _, hw₁, _⟩ := nonemptyPathIn_iff.1 (h p hp q hq)
  obtain ⟨w₂, _, hw₂, _⟩ := nonemptyPathIn_iff.1 (h q hq p hp)
  exact stronglyConnected_iff.2 ⟨reachableFrom_iff.2 ⟨w₁, hw₁⟩, reachableFrom_iff.2 ⟨w₂, hw₂⟩⟩

/-- When $|S| = \mathrm{ind}(\sim_{U, D})$ and `U` is WDBA-recognizable, marking can never fail
(`main.tex:779`). -/
theorem ObsTable.not_markingFails_of_card_eq (T : ObsTable Alph U D) (hC : T.IsClosed)
    (hD : HasTrivialRightCongruence D)
    {m₀ : ℕ} {A₀ : DA.Buchi (Fin m₀) Alph} (hW₀ : IsWeak A₀) (hU₀ : language A₀ = U)
    (hcard : T.S.length = dCongruenceIndex U D hD) :
    ¬ T.MarkingFails hC := by
  subst hU₀
  have hfin : Finite (Quotient (dCongruence (language A₀) D hD).eq) :=
    (finite_dCongruence_and_index_le_card hD (dbaToMuller A₀)
      (by rw [language_dbaToMuller]; exact DEquiv.refl _ _)).1
  obtain ⟨iso⟩ := tableDA_iso_dCongruenceDA T hC hD hfin hcard
  obtain ⟨F, hWF, hdeqF⟩ := exists_weak_buchi_on_dCongruenceDA A₀ hW₀ D hD
  let H₀ : DA.Buchi (Fin T.S.length) Alph :=
    { toDA := T.tableDA hC, accept := iso.toEquiv ⁻¹' F }
  have hWH₀ : IsWeak H₀ := by
    rw [isWeak_iff] at hWF ⊢
    intro p q hpq
    rw [stronglyConnected_iff, reachableFrom_iff, reachableFrom_iff] at hpq
    obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ := hpq
    have hsc : StronglyConnected (dCongruenceDA (language A₀) D hD)
        (iso.toEquiv p) (iso.toEquiv q) := by
      rw [stronglyConnected_iff, reachableFrom_iff, reachableFrom_iff]
      exact ⟨⟨w₁, by rw [← iso.map_mtr, hw₁]⟩, ⟨w₂, by rw [← iso.map_mtr, hw₂]⟩⟩
    exact hWF (iso.toEquiv p) (iso.toEquiv q) hsc
  have hlangH₀ : language H₀ = language (DA.Buchi.mk (dCongruenceDA (language A₀) D hD) F) := by
    apply SetLike.ext; intro γ
    rw [buchi_mem_language_iff_infOcc, buchi_mem_language_iff_infOcc]
    have hinf : ((dCongruenceDA (language A₀) D hD).run γ).infOcc =
        iso.toEquiv '' ((T.tableDA hC).run γ).infOcc :=
      iso.toHom.infOcc_run_eq γ
    change (((T.tableDA hC).run γ).infOcc ∩ iso.toEquiv ⁻¹' F).Nonempty ↔ _
    rw [hinf]
    constructor
    · rintro ⟨q, hq, hqF⟩; exact ⟨iso.toEquiv q, ⟨q, hq, rfl⟩, hqF⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, hqF⟩; exact ⟨q, hq, hqF⟩
  have hdeqH₀ : DEquiv D (language H₀) (language A₀) := by rwa [hlangH₀]
  have hinvD := (hasTrivialRightCongruence_iff_prefix_invariant D).1 hD
  rintro ⟨p, q, hpq, ⟨s₁, _, e₁, he₁, hU₁, hp_inf⟩, ⟨s₂, _, e₂, he₂, hU₂, hq_inf⟩⟩
  have hnotD₁ : s₁ ++ω e₁.toWord ∉ D := fun h =>
    T.E_disjoint_D e₁ he₁ ((hinvD s₁ e₁.toWord).1 h)
  have hnotD₂ : s₂ ++ω e₂.toWord ∉ D := fun h =>
    T.E_disjoint_D e₂ he₂ ((hinvD s₂ e₂.toWord).1 h)
  have hacc₁ : s₁ ++ω e₁.toWord ∈ language H₀ := (dEquiv_iff.1 hdeqH₀ _ hnotD₁).2 hU₁
  have hrej₂ : s₂ ++ω e₂.toWord ∉ language H₀ := fun h => hU₂ ((dEquiv_iff.1 hdeqH₀ _ hnotD₂).1 h)
  obtain ⟨r₁, hr₁_inf, hr₁_acc⟩ := (buchi_mem_language_iff_infOcc H₀ _).1 hacc₁
  have hsc₁ : StronglyConnected (T.tableDA hC) r₁ p :=
    stronglyConnected_of_mem_infOcc (T.tableDA hC) hr₁_inf hp_inf
  have hq_acc : q ∈ H₀.accept :=
    ((isWeak_iff H₀).1 hWH₀ r₁ q (stronglyConnected_trans hsc₁ hpq)).1 hr₁_acc
  exact hrej₂ ((buchi_mem_language_iff_infOcc H₀ _).2 ⟨q, hq_inf, hq_acc⟩)

/-- Maximum period length among elements of `E` (returns `1` if `E` is empty). -/
@[expose]
def maxPeriod {Alph : Type u} (E : List (UPWord Alph)) : ℕ :=
  E.foldl (fun acc e => max acc e.periodLen) 1

/-- Every element of `E` has `periodLen ≤ maxPeriod E`. -/
theorem periodLen_le_maxPeriod {Alph : Type u} {E : List (UPWord Alph)} {e : UPWord Alph}
    (he : e ∈ E) : e.periodLen ≤ maxPeriod E := by
  have haux : ∀ (l : List (UPWord Alph)) (acc : ℕ),
      acc ≤ l.foldl (fun a x => max a x.periodLen) acc ∧
      ∀ x ∈ l, x.periodLen ≤ l.foldl (fun a y => max a y.periodLen) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
    | cons y ys ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc y.periodLen)
      refine ⟨(le_max_left acc y.periodLen).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hmem
      · exact (le_max_right acc x.periodLen).trans h1
      · exact h2 x hmem
  exact (haux E 1).2 e he

/-- `1 ≤ maxPeriod E`. -/
theorem one_le_maxPeriod {Alph : Type u} (E : List (UPWord Alph)) : 1 ≤ maxPeriod E := by
  have haux : ∀ (l : List (UPWord Alph)) (acc : ℕ),
      acc ≤ l.foldl (fun a x => max a x.periodLen) acc := by
    intro l
    induction l with
    | nil => intro acc; exact le_rfl
    | cons y ys ih => intro acc; exact (le_max_left acc y.periodLen).trans (ih _)
  exact haux E 1

/-- `maxPeriod E ≤ B` iff `∀ e ∈ E, e.periodLen ≤ B`, provided `1 ≤ B`. -/
theorem maxPeriod_le_iff {Alph : Type u} {E : List (UPWord Alph)} {B : ℕ} (hB : 1 ≤ B) :
    maxPeriod E ≤ B ↔ ∀ e ∈ E, e.periodLen ≤ B := by
  have haux : ∀ (l : List (UPWord Alph)) (acc : ℕ),
      l.foldl (fun a x => max a x.periodLen) acc ≤ B ↔ acc ≤ B ∧ ∀ x ∈ l, x.periodLen ≤ B := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons y ys ih =>
      intro acc
      simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
      tauto
  rw [maxPeriod, haux E 1]
  exact ⟨fun h => h.2, fun h => ⟨hB, h⟩⟩

/-- In any finite `DA`, reachability is witnessed by a word of length `< Fintype.card State`. -/
theorem reachableFrom_short_word {State Symbol : Type*} [Fintype State]
    (T : DA State Symbol) {p q : State} (h : ReachableFrom T p q) :
    ∃ w : List Symbol, T.mtr p w = q ∧ w.length ≤ Fintype.card State := by
  classical
  have hex : ∃ n : ℕ, ∃ w : List Symbol, w.length = n ∧ T.mtr p w = q := by
    obtain ⟨w, hw⟩ := reachableFrom_iff.1 h
    exact ⟨w.length, w, rfl, hw⟩
  let n := Nat.find hex
  obtain ⟨w, hlen, hw⟩ := Nat.find_spec hex
  refine ⟨w, hw, ?_⟩
  by_contra hgt
  push Not at hgt
  let g : Fin (Fintype.card State + 1) → State := fun k => T.mtr p (w.take k.1)
  have hnotinj : ¬ Function.Injective g := fun hinj => by
    have := Fintype.card_le_of_injective g hinj
    rw [Fintype.card_fin] at this
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij_eq.symm hij_ne.symm (by omega)
  let w' := w.take i.1 ++ w.drop j.1
  have hlen' : w'.length < n := by
    simp only [w', List.length_append, List.length_take, List.length_drop]
    omega
  have hw' : T.mtr p w' = q := by
    rw [FLTS.mtr_append_eq]
    have hg : T.mtr p (w.take i.1) = T.mtr p (w.take j.1) := hij_eq
    rw [hg, ← FLTS.mtr_append_eq, List.take_append_drop, hw]
  exact Nat.find_min hex hlen' ⟨w', rfl, hw'⟩

/-- Conflict configuration produced by Lemma `lem:conflict` (`main.tex:715-720`). -/
structure ConflictWitness (T : ObsTable Alph U D) (hC : T.IsClosed) where
  /-- State index $s \in S$ marked "yes". -/
  sIdx : Fin T.S.length
  /-- State index $t \in S$ marked "no". -/
  tIdx : Fin T.S.length
  /-- Connecting word $z$ from $s$ to $t$ ($|z| \le |S|$). -/
  z : List Alph
  /-- Connecting word $w$ from $t$ to $s$ ($|w| \le |S|$). -/
  w : List Alph
  /-- Nonempty loop word $x$ at $s$ with $x^\omega \in E$. -/
  x : List Alph
  /-- Nonemptiness of $x$. -/
  hx : x ≠ []
  /-- Nonempty loop word $y$ at $t$ with $y^\omega \in E$. -/
  y : List Alph
  /-- Nonemptiness of $y$. -/
  hy : y ≠ []
  /-- $\delta_f^*(s, z) = t$. -/
  hz : (T.tableDA hC).mtr sIdx z = tIdx
  /-- $\delta_f^*(t, w) = s$. -/
  hw : (T.tableDA hC).mtr tIdx w = sIdx
  /-- $\delta_f^*(s, x) = s$. -/
  hloop_x : (T.tableDA hC).mtr sIdx x = sIdx
  /-- $\delta_f^*(t, y) = t$. -/
  hloop_y : (T.tableDA hC).mtr tIdx y = tIdx
  /-- Experiment representation $e_x \in E$ for $x^\omega$. -/
  ex : UPWord Alph
  /-- Experiment representation $e_y \in E$ for $y^\omega$. -/
  ey : UPWord Alph
  /-- $e_x \in E$. -/
  ex_mem : ex ∈ T.E
  /-- $e_y \in E$. -/
  ey_mem : ey ∈ T.E
  /-- $e_x$ has empty finite prefix. -/
  ex_u : ex.u = []
  /-- $e_y$ has empty finite prefix. -/
  ey_u : ey.u = []
  /-- $e_x$ represents $x^\omega$. -/
  ex_toWord : ex.toWord = omegaRepeat x hx
  /-- $e_y$ represents $y^\omega$. -/
  ey_toWord : ey.toWord = omegaRepeat y hy
  /-- $s x^\omega \in U$ (i.e. $f(s, x^\omega) = \text{"yes"}$). -/
  hsx_in : T.S[sIdx.1]'sIdx.2 ++ω omegaRepeat x hx ∈ U
  /-- $t y^\omega \notin U$ (i.e. $f(t, y^\omega) = \text{"no"}$). -/
  hty_out : T.S[tIdx.1]'tIdx.2 ++ω omegaRepeat y hy ∉ U
  /-- Short connecting word $|z| \le |S|$. -/
  hz_len : z.length ≤ T.S.length
  /-- Short connecting word $|w| \le |S|$. -/
  hw_len : w.length ≤ T.S.length
  /-- Bounded loop length $|x| \le |S| \cdot \mathrm{maxPeriod}(E)$. -/
  hx_len : x.length ≤ T.S.length * maxPeriod T.E
  /-- Bounded loop length $|y| \le |S| \cdot \mathrm{maxPeriod}(E)$. -/
  hy_len : y.length ≤ T.S.length * maxPeriod T.E

private theorem repeatWord_getElem {Alph : Type u} (v : List Alph) (hv : v ≠ [])
    (m i : ℕ) (hi : i < (repeatWord v m).length) :
    (repeatWord v m)[i]'hi = v[i % v.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hv)) := by
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    simp only [repeatWord_succ] at hi ⊢
    by_cases h1 : i < v.length
    · rw [List.getElem_append_left h1]; simp [Nat.mod_eq_of_lt h1]
    · rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
      have hi' : i - v.length < (repeatWord v m).length := by
        simp only [List.length_append] at hi; omega
      rw [ih (i - v.length) hi']
      have hmod : (i - v.length) % v.length = i % v.length := by
        have h1' : i = (i - v.length) + v.length := (Nat.sub_add_cancel (Nat.le_of_not_lt h1)).symm
        conv_rhs => rw [h1', Nat.add_mod_right]
      simp [hmod]

private theorem omegaRepeat_repeatWord {Alph : Type u} (v : List Alph) (hv : v ≠ [])
    (d : ℕ) (hrep : repeatWord v d ≠ []) :
    omegaRepeat (repeatWord v d) hrep = omegaRepeat v hv := by
  apply ωSequence.ext; intro i
  rw [omegaRepeat_apply, omegaRepeat_apply, repeatWord_getElem v hv d]
  have hmod : i % (repeatWord v d).length % v.length = i % v.length := by
    rw [length_repeatWord]
    exact Nat.mod_mod_of_dvd i (dvd_mul_left v.length d)
  simp only [hmod]

private theorem extract_short_loop_at_infOcc (T : ObsTable Alph U D) (hC : T.IsClosed)
    {s : List Alph} (hs : s ∈ T.S) {e : UPWord Alph} (he : e ∈ T.E)
    {q : Fin T.S.length} (hq : q ∈ ((T.tableDA hC).run (s ++ω e.toWord)).infOcc) :
    ∃ (x : List Alph) (hx : x ≠ []) (ex : UPWord Alph),
      (T.tableDA hC).mtr q x = q ∧
      ex ∈ T.E ∧ ex.u = [] ∧ ex.toWord = omegaRepeat x hx ∧
      (T.S[q.1]'q.2 ++ω omegaRepeat x hx ∈ U ↔ s ++ω e.toWord ∈ U) ∧
      x.length ≤ T.S.length * maxPeriod T.E := by
  classical
  have hvpos : 0 < e.v.length := List.length_pos_of_ne_nil e.hv
  let base := s.length + e.u.length
  let tag : ωSequence (Option (Fin e.v.length)) := fun k =>
    if (T.tableDA hC).run (s ++ω e.toWord) (base + k) = q then
      some (⟨k % e.v.length, Nat.mod_lt _ hvpos⟩ : Fin e.v.length)
    else none
  have hfreq_some : ∃ᶠ k in atTop, tag k ∈ { o : Option (Fin e.v.length) | o.isSome } := by
    rw [mem_infOcc_iff] at hq
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨p, hp, hpq⟩ := hq (base + N)
    refine ⟨p - base, by omega, ?_⟩
    change (if (T.tableDA hC).run (s ++ω e.toWord) (base + (p - base)) = q then
      some (⟨(p - base) % e.v.length, Nat.mod_lt _ hvpos⟩ : Fin e.v.length) else none).isSome = true
    simp only [show base + (p - base) = p by omega, hpq, ↓reduceIte, Option.isSome_some]
  rw [ωSequence.frequently_in_finite_type] at hfreq_some
  obtain ⟨o, ho_some, hfreq_o⟩ := hfreq_some
  cases o with
  | none => simp at ho_some
  | some off =>
    rw [Filter.frequently_atTop] at hfreq_o
    obtain ⟨k₁, _, hk₁⟩ := hfreq_o 0
    obtain ⟨k₂, hk₂gt, hk₂⟩ := hfreq_o (k₁ + 1)
    have htag_spec : ∀ {k}, tag k = some off →
        (T.tableDA hC).run (s ++ω e.toWord) (base + k) = q ∧ k % e.v.length = off.1 := by
      intro k hk
      change (if (T.tableDA hC).run (s ++ω e.toWord) (base + k) = q then
        some (⟨k % e.v.length, Nat.mod_lt _ hvpos⟩ : Fin e.v.length) else none) = some off at hk
      split_ifs at hk with h
      exact ⟨h, congrArg Fin.val (Option.some.inj hk)⟩
    obtain ⟨hq₁, hoff₁⟩ := htag_spec hk₁
    obtain ⟨hq₂, hoff₂⟩ := htag_spec hk₂
    have hiter_mem : ∀ k, UPWord.dropOne^[k] e ∈ T.E := fun k => by
      induction k with
      | zero => exact he
      | succ k ih => rw [Function.iterate_succ_apply']; exact T.E_suffix_closed _ ih
    let e' := UPWord.dropOne^[e.u.length + off.1] e
    have he'_mem : e' ∈ T.E := hiter_mem (e.u.length + off.1)
    have he'_uv : e'.u = [] ∧ e'.v = e.v.drop off.1 ++ e.v.take off.1 := by
      dsimp only [e']
      rw [Nat.add_comm, Function.iterate_add_apply]
      obtain ⟨hu, hv⟩ := UPWord.u_dropOne_u_length e
      have hbase : UPWord.dropOne^[e.u.length] e = ⟨[], e.v, e.hv⟩ := UPWord.ext hu hv
      rw [hbase]
      exact UPWord.dropOne_rotate_period e.v e.hv off.1 (Nat.le_of_lt off.2)
    let vrot := e'.v
    have hvrot_ne : vrot ≠ [] := e'.hv
    have hvrot_len : vrot.length = e.v.length := by
      dsimp only [vrot]
      rw [he'_uv.2, List.length_append, List.length_drop, List.length_take]; omega
    have he'_toWord : e'.toWord = omegaRepeat vrot hvrot_ne := by
      dsimp only [UPWord.toWord, vrot]
      rw [he'_uv.1, upWord_nil_eq]
    have hsplit_p₁ : s ++ω e.toWord =
        (s ++ω e.toWord).take (base + k₁) ++ω omegaRepeat vrot hvrot_ne := by
      apply ωSequence.ext; intro i
      by_cases hi : i < base + k₁
      · conv_rhs =>
          rw [ωSequence.get_append_left i _ _ (by rw [ωSequence.length_take]; exact hi),
            ωSequence.take_get]
      · have hge : base + k₁ ≤ i := Nat.le_of_not_lt hi
        have hsub : i = ((s ++ω e.toWord).take (base + k₁)).length + (i - (base + k₁)) := by
          simp; omega
        conv_rhs => rw [hsub, ωSequence.get_append_right]
        have h1 : (s ++ω e.toWord) i = e.toWord (i - s.length) := by
          have : i = s.length + (i - s.length) := by omega
          conv_lhs => rw [this, ωSequence.get_append_right]
        have h2 : e'.toWord (i - (base + k₁)) =
            e.toWord (e.u.length + off.1 + (i - (base + k₁))) := by
          dsimp only [e']
          rw [UPWord.toWord_dropOne_iter, ωSequence.get_drop]
        rw [← he'_toWord, h2, h1]
        dsimp only [UPWord.toWord]
        have hA : i - s.length = e.u.length + (i - base) := by omega
        have hB : e.u.length + off.1 + (i - (base + k₁)) =
            e.u.length + (off.1 + (i - (base + k₁))) := by omega
        rw [hA, upWord_get_add, hB, upWord_get_add,
          omegaRepeat_apply, omegaRepeat_apply]
        have hmod : (i - base) % e.v.length = (off.1 + (i - (base + k₁))) % e.v.length := by
          have hdecomp : i - base = k₁ + (i - (base + k₁)) := by omega
          rw [hdecomp, Nat.add_mod, hoff₁]
          conv_rhs => rw [Nat.add_mod, Nat.mod_eq_of_lt off.2]
        simp only [hmod]
    have hcons := table_consistent T hC hs he hsplit_p₁
    have hm_p₁ :
        (T.tableDA hC).mtr (T.tableDA hC).start ((s ++ω e.toWord).take (base + k₁)) = q := by
      rw [← ωSequence.extract_eq_take, DA.mtr_extract_eq_run]; exact hq₁
    dsimp only at hcons
    have hq_val : T.S[((T.tableDA hC).mtr (T.tableDA hC).start
        ((s ++ω e.toWord).take (base + k₁))).1]'_ = T.S[q.1]'q.2 :=
      congrArg (fun x : Fin T.S.length => T.S[x.1]'x.2) hm_p₁
    rw [hq_val] at hcons
    let f : Fin T.S.length → Fin T.S.length := fun r => (T.tableDA hC).mtr r vrot
    have hf_iter : ∀ d, (T.tableDA hC).mtr q (repeatWord vrot d) = f^[d] q := fun d =>
      da_mtr_repeatWord (T.tableDA hC) q vrot d
    have hdvd : e.v.length ∣ (k₂ - k₁) := by
      have h1 : k₁ = e.v.length * (k₁ / e.v.length) + off.1 := by
        rw [← hoff₁]; exact (Nat.div_add_mod k₁ e.v.length).symm
      have h2 : k₂ = e.v.length * (k₂ / e.v.length) + off.1 := by
        rw [← hoff₂]; exact (Nat.div_add_mod k₂ e.v.length).symm
      refine ⟨k₂ / e.v.length - k₁ / e.v.length, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    obtain ⟨d₀, hd₀_eq⟩ := hdvd
    have hd₀_pos : 0 < d₀ := by
      rcases Nat.eq_zero_or_pos d₀ with rfl | h
      · simp at hd₀_eq; omega
      · exact h
    have hfd₀ : f^[d₀] q = q := by
      rw [← hf_iter d₀, ← hm_p₁, ← FLTS.mtr_append_eq]
      have hseg : (s ++ω e.toWord).take (base + k₁) ++ repeatWord vrot d₀ =
          (s ++ω e.toWord).take (base + k₂) := by
        apply List.ext_getElem
        · simp only [List.length_append, ωSequence.length_take, length_repeatWord, hvrot_len]
          rw [Nat.mul_comm] at hd₀_eq; omega
        · intro i hi _
          rw [ωSequence.take_get]
          by_cases h1 : i < base + k₁
          · rw [List.getElem_append_left (by simp [h1]), ωSequence.take_get]
          · rw [List.getElem_append_right (by simp; omega)]
            rw [repeatWord_getElem vrot hvrot_ne d₀]
            have hsplit_i := congrArg (fun x : ωSequence Alph => x i) hsplit_p₁
            have hsub : i = ((s ++ω e.toWord).take (base + k₁)).length + (i - (base + k₁)) := by
              simp; omega
            rw [hsplit_i]
            conv_rhs => rw [hsub, ωSequence.get_append_right, omegaRepeat_apply]
            simp
      rw [hseg, ← ωSequence.extract_eq_take, DA.mtr_extract_eq_run]
      exact hq₂.trans hm_p₁.symm
    have hex_d : ∃ d : ℕ, 0 < d ∧ f^[d] q = q := ⟨d₀, hd₀_pos, hfd₀⟩
    let d := Nat.find hex_d
    obtain ⟨hd_pos, hfd⟩ := Nat.find_spec hex_d
    have hd_le : d ≤ T.S.length := by
      by_contra hgt
      push Not at hgt
      have hnotinj : ¬ Function.Injective (fun j : Fin (T.S.length + 1) => f^[j.1] q) :=
        fun hinj => by
          have := Fintype.card_le_of_injective _ hinj
          rw [Fintype.card_fin, Fintype.card_fin] at this; omega
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      obtain ⟨i, j, hij, hne⟩ := hnotinj
      wlog hlt : i.1 < j.1 generalizing i j
      · exact this j i hij.symm hne.symm (by omega)
      have hshort : f^[d - j.1 + i.1] q = q := by
        rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply,
          show d - j.1 + j.1 = d by omega, hfd]
      exact Nat.find_min hex_d (show d - j.1 + i.1 < d by omega) ⟨by omega, hshort⟩
    let x := repeatWord vrot d
    have hx : x ≠ [] := by
      intro hnil
      have hlen : (repeatWord vrot d).length = 0 := congrArg List.length hnil
      rw [length_repeatWord, hvrot_len] at hlen
      exact Nat.ne_of_gt (Nat.mul_pos hd_pos hvpos) hlen
    have homega : omegaRepeat x hx = omegaRepeat vrot hvrot_ne :=
      omegaRepeat_repeatWord vrot hvrot_ne d hx
    refine ⟨x, hx, e', (hf_iter d).trans hfd, he'_mem, he'_uv.1, he'_toWord.trans homega.symm,
      ?_, ?_⟩
    · rw [homega]; exact hcons.symm
    · rw [length_repeatWord, hvrot_len]
      exact Nat.mul_le_mul hd_le (periodLen_le_maxPeriod he)

/-- **Lemma `lem:conflict` (`main.tex:715-720`)**:
If marking fails on a closed observation table, there exists a `ConflictWitness` with states
`s, t ∈ S`, connecting words `z, w` of length `≤ |S|`, and loops `x, y` of length
`≤ |S| · maxPeriod E` with `x^ω, y^ω ∈ E`, `s x^ω ∈ U`, and `t y^ω ∉ U`. -/
theorem exists_conflict_of_markingFails (T : ObsTable Alph U D) (hC : T.IsClosed)
    (hfail : T.MarkingFails hC) : Nonempty (ConflictWitness T hC) := by
  obtain ⟨sIdx, tIdx, hsc,
    ⟨s₁, hs₁, e₁, he₁, hU₁, hs_inf⟩, ⟨s₂, hs₂, e₂, he₂, hU₂, ht_inf⟩⟩ := hfail
  obtain ⟨hreach_st, hreach_ts⟩ := stronglyConnected_iff.1 hsc
  obtain ⟨z, hz, hz_len⟩ := reachableFrom_short_word (T.tableDA hC) hreach_st
  obtain ⟨w, hw, hw_len⟩ := reachableFrom_short_word (T.tableDA hC) hreach_ts
  rw [Fintype.card_fin] at hz_len hw_len
  obtain ⟨x, hx, ex, hloop_x, ex_mem, ex_u, ex_toWord, hx_U, hx_len⟩ :=
    extract_short_loop_at_infOcc T hC hs₁ he₁ hs_inf
  obtain ⟨y, hy, ey, hloop_y, ey_mem, ey_u, ey_toWord, hy_U, hy_len⟩ :=
    extract_short_loop_at_infOcc T hC hs₂ he₂ ht_inf
  exact ⟨{
    sIdx := sIdx
    tIdx := tIdx
    z := z
    w := w
    x := x
    hx := hx
    y := y
    hy := hy
    hz := hz
    hw := hw
    hloop_x := hloop_x
    hloop_y := hloop_y
    ex := ex
    ey := ey
    ex_mem := ex_mem
    ey_mem := ey_mem
    ex_u := ex_u
    ey_u := ey_u
    ex_toWord := ex_toWord
    ey_toWord := ey_toWord
    hsx_in := hx_U.2 hU₁
    hty_out := fun h => hU₂ (hy_U.1 h)
    hz_len := hz_len
    hw_len := hw_len
    hx_len := hx_len
    hy_len := hy_len
  }⟩

/-- A distinguishing experiment `(rIdx, v, e)` (`main.tex:722`): `r ∈ S`, `v ∈ Σ*`, `e` outside `D`
such that for `r' = δ_f*(r, v)`, `r' ++ω e.toWord ∉ U ↔ r ++ω v ++ω e.toWord ∈ U`. -/
def IsDistinguishingExperiment (T : ObsTable Alph U D) (hC : T.IsClosed)
    (rIdx : Fin T.S.length) (v : List Alph) (e : UPWord Alph) : Prop :=
  e.toWord ∉ D ∧
    let r' := (T.tableDA hC).mtr rIdx v
    (T.S[r'.1]'r'.2 ++ω e.toWord ∉ U ↔ (T.S[rIdx.1]'rIdx.2 ++ v) ++ω e.toWord ∈ U)

/-- Characterization of `IsDistinguishingExperiment`. -/
theorem isDistinguishingExperiment_iff {T : ObsTable Alph U D} {hC : T.IsClosed}
    {rIdx : Fin T.S.length} {v : List Alph} {e : UPWord Alph} :
    IsDistinguishingExperiment T hC rIdx v e ↔
      e.toWord ∉ D ∧
        let r' := (T.tableDA hC).mtr rIdx v
        (T.S[r'.1]'r'.2 ++ω e.toWord ∉ U ↔ (T.S[rIdx.1]'rIdx.2 ++ v) ++ω e.toWord ∈ U) :=
  Iff.rfl

/-- Adding a distinguishing experiment's suffixes to `E` forces any subsequent closed extension
table to have strictly more rows in `S` (`main.tex:722`). -/
theorem distinguishing_increases_states {T T' : ObsTable Alph U D}
    {hC : T.IsClosed} {hC' : T'.IsClosed}
    (hSsub : ∀ s ∈ T.S, s ∈ T'.S)
    (hEsub : ∀ e ∈ T.E, e ∈ T'.E)
    {rIdx : Fin T.S.length} {v : List Alph} {e : UPWord Alph}
    (hdist : IsDistinguishingExperiment T hC rIdx v e)
    (he_in : e.prepend v ∈ T'.E) :
    T.S.length < T'.S.length := by
  classical
  have hle : T.S.length ≤ T'.S.length := by
    have hinj : Function.Injective (fun i : Fin T.S.length =>
        (⟨T'.S.idxOf (T.S[i.1]'i.2), List.idxOf_lt_length_of_mem
          (hSsub _ (List.getElem_mem i.2))⟩ : Fin T'.S.length)) := by
      intro i j hij
      have hidx : T'.S.idxOf (T.S[i.1]'i.2) = T'.S.idxOf (T.S[j.1]'j.2) := congrArg Fin.val hij
      have heq : T.S[i.1]'i.2 = T.S[j.1]'j.2 := by
        have hi := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hSsub _ (List.getElem_mem i.2)))
        have hj := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hSsub _ (List.getElem_mem j.2)))
        rw [← hi, ← hj]; congr 1
      exact Fin.ext ((List.Nodup.getElem_inj_iff T.S_nodup).1 heq)
    have hcard := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_fin] using hcard
  by_contra hnotlt
  have heq_len : T.S.length = T'.S.length := by omega
  have hSmem_iff : ∀ w, w ∈ T'.S ↔ w ∈ T.S := by
    intro w
    refine ⟨fun hw => ?_, hSsub w⟩
    have hsub : T.S.toFinset ⊆ T'.S.toFinset := fun x hx =>
      List.mem_toFinset.2 (hSsub x (List.mem_toFinset.1 hx))
    have hcard_eq : T.S.toFinset.card = T'.S.toFinset.card := by
      rw [List.toFinset_card_of_nodup T.S_nodup, List.toFinset_card_of_nodup T'.S_nodup, heq_len]
    have hfeq := Finset.eq_of_subset_of_card_le hsub (Nat.le_of_eq hcard_eq.symm)
    exact List.mem_toFinset.1 (hfeq ▸ List.mem_toFinset.2 hw)
  have htr_same : ∀ (i : Fin T.S.length) (i' : Fin T'.S.length) (a : Alph),
      T.S[i.1]'i.2 = T'.S[i'.1]'i'.2 →
      T.S[((T.tableDA hC).tr i a).1]'((T.tableDA hC).tr i a).2 =
        T'.S[((T'.tableDA hC').tr i' a).1]'((T'.tableDA hC').tr i' a).2 := by
    intro i i' a hii'
    set j' := (T'.tableDA hC').tr i' a
    have hj'T : T'.S[j'.1]'j'.2 ∈ T.S := (hSmem_iff _).1 (List.getElem_mem j'.2)
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hj'T
    have hrow : T.RowEq (T.S[i.1]'i.2 ++ [a]) (T.S[(⟨j, hj⟩ : Fin T.S.length).1]'hj) := by
      intro col hcol
      rw [hii', hjeq]
      exact T'.tableDA_tr_spec hC' i' a col (hEsub col hcol)
    have htr := T.tableDA_tr_eq_of_rowEq hC (j := ⟨j, hj⟩) hrow
    rw [htr, hjeq]
  have hmtr_same : ∀ (w : List Alph) (i : Fin T.S.length) (i' : Fin T'.S.length),
      T.S[i.1]'i.2 = T'.S[i'.1]'i'.2 →
      T.S[((T.tableDA hC).mtr i w).1]'((T.tableDA hC).mtr i w).2 =
        T'.S[((T'.tableDA hC').mtr i' w).1]'((T'.tableDA hC').mtr i' w).2 := by
    intro w
    induction w with
    | nil => intro i i' h; exact h
    | cons a w ih =>
      intro i i' h
      exact ih ((T.tableDA hC).tr i a) ((T'.tableDA hC').tr i' a) (htr_same i i' a h)
  have hr_mem' : T.S[rIdx.1]'rIdx.2 ∈ T'.S := hSsub _ (List.getElem_mem rIdx.2)
  obtain ⟨rIdx', hrIdx', hr_eq⟩ := List.getElem_of_mem hr_mem'
  have hsplit : T.S[rIdx.1]'rIdx.2 ++ω (e.prepend v).toWord =
      (T.S[rIdx.1]'rIdx.2 ++ v) ++ω e.toWord := by
    rw [UPWord.toWord_prepend, ωSequence.append_append_ωSequence]
  have hcons := table_consistent T' hC' hr_mem' he_in hsplit
  dsimp only at hcons
  have hmtr' : (T'.tableDA hC').mtr (T'.tableDA hC').start (T.S[rIdx.1]'rIdx.2 ++ v) =
      (T'.tableDA hC').mtr ⟨rIdx', hrIdx'⟩ v := by
    rw [FLTS.mtr_append_eq, ← hr_eq, T'.tableDA_mtr_mem_S hC' ⟨rIdx', hrIdx'⟩]
  have hword_eq : T.S[((T.tableDA hC).mtr rIdx v).1]'((T.tableDA hC).mtr rIdx v).2 =
      T'.S[((T'.tableDA hC').mtr ⟨rIdx', hrIdx'⟩ v).1]'
        ((T'.tableDA hC').mtr ⟨rIdx', hrIdx'⟩ v).2 :=
    hmtr_same v rIdx ⟨rIdx', hrIdx'⟩ hr_eq.symm
  have hq_val : T'.S[((T'.tableDA hC').mtr (T'.tableDA hC').start (T.S[rIdx.1]'rIdx.2 ++ v)).1]'_ =
      T.S[((T.tableDA hC).mtr rIdx v).1]'((T.tableDA hC).mtr rIdx v).2 :=
    (congrArg (fun x : Fin T'.S.length => T'.S[x.1]'x.2) hmtr').trans hword_eq.symm
  rw [hq_val, hsplit] at hcons
  have hcontr := (isDistinguishingExperiment_iff.1 hdist).2
  tauto

private theorem exists_mscc_stable_in_chain {State Symbol : Type*} [Fintype State]
    (T : DA State Symbol) (c : Fin (Fintype.card State + 1) → State)
    (hstep : ∀ i : Fin (Fintype.card State), ReachableFrom T (c i.castSucc) (c i.succ)) :
    ∃ i : Fin (Fintype.card State), StronglyConnected T (c i.castSucc) (c i.succ) := by
  classical
  have hnotinj : ¬ Function.Injective c := fun hinj => by
    have := Fintype.card_le_of_injective c hinj
    rw [Fintype.card_fin] at this; omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨a, b, hab, hne⟩ := hnotinj
  wlog hlt : a.1 < b.1 generalizing a b
  · exact this b a hab.symm hne.symm (by omega)
  have hreach_le : ∀ {p q : Fin (Fintype.card State + 1)}, p.1 ≤ q.1 →
      ReachableFrom T (c p) (c q) := by
    intro p q hpq
    obtain ⟨d, hd⟩ : ∃ d, q.1 = p.1 + d := ⟨q.1 - p.1, by omega⟩
    induction d generalizing q with
    | zero =>
      have hpeq : p = q := Fin.ext (by omega)
      rw [hpeq]; exact reachableFrom_refl T _
    | succ d ih =>
      have hlt' : p.1 + d < Fintype.card State := by omega
      have h1 : ReachableFrom T (c p) (c ⟨p.1 + d, by omega⟩) :=
        ih (q := ⟨p.1 + d, by omega⟩) (by simp) (by simp)
      have h2 : ReachableFrom T (c ⟨p.1 + d, by omega⟩) (c q) := by
        have hqeq : q = (⟨p.1 + d, hlt'⟩ : Fin (Fintype.card State)).succ := Fin.ext (by
          simp [Fin.succ]; omega)
        have hstep' := hstep ⟨p.1 + d, hlt'⟩
        simpa [← hqeq] using hstep'
      exact reachableFrom_trans h1 h2
  refine ⟨⟨a.1, by omega⟩, stronglyConnected_iff.2 ⟨hstep ⟨a.1, by omega⟩, ?_⟩⟩
  have hba : ReachableFrom T (c (⟨a.1, by omega⟩ : Fin (Fintype.card State)).succ) (c b) :=
    hreach_le (by simp [Fin.succ]; omega)
  rw [← hab] at hba
  exact hba

private theorem mtr_repeatWord_mem_infOcc {State Symbol : Type*} [Fintype State]
    (T : DA State Symbol) (u v : List Symbol) (hv : v ≠ []) :
    T.mtr T.start (u ++ repeatWord v (Fintype.card State)) ∈
      (T.run (upWord u v hv)).infOcc := by
  classical
  let q₀ := T.mtr T.start u
  let g : Fin (Fintype.card State + 1) → State := fun k => T.mtr q₀ (repeatWord v k.1)
  have hnotinj : ¬ Function.Injective g := fun hinj => by
    have := Fintype.card_le_of_injective g hinj
    rw [Fintype.card_fin] at this; omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij, hne⟩ := hnotinj
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hne.symm (by omega)
  let per := j.1 - i.1
  have hper_pos : 0 < per := by omega
  have hloop : ∀ k, T.mtr q₀ (repeatWord v (i.1 + k * per)) = T.mtr q₀ (repeatWord v i.1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, repeatWord_add, FLTS.mtr_append_eq, ih,
        ← FLTS.mtr_append_eq, ← repeatWord_add, show i.1 + per = j.1 by omega]
      exact hij.symm
  have hshift : ∀ k, T.mtr q₀ (repeatWord v (Fintype.card State + k * per)) =
      T.mtr q₀ (repeatWord v (Fintype.card State)) := by
    intro k
    have hd : Fintype.card State = i.1 + (Fintype.card State - i.1) := by omega
    conv_lhs =>
      rw [show Fintype.card State + k * per = (i.1 + k * per) + (Fintype.card State - i.1) by omega,
        repeatWord_add, FLTS.mtr_append_eq, hloop k, ← FLTS.mtr_append_eq, ← repeatWord_add, ← hd]
  have hrun_rep : ∀ m, T.run (upWord u v hv) (u.length + m * v.length) =
      T.mtr q₀ (repeatWord v m) := by
    intro m
    rw [da_run_upWord_add]
    congr 1
    rw [ωSequence.extract_eq_take]
    apply List.ext_getElem (by simp)
    intro idx hidx _
    rw [ωSequence.take_get, omegaRepeat_apply]
    exact (repeatWord_getElem v hv m idx (by simpa using hidx)).symm
  rw [mem_infOcc_iff]
  intro N
  have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
  refine ⟨u.length + (Fintype.card State + N * per) * v.length, ?_, ?_⟩
  · have h1 : N ≤ N * per * v.length := by
      have : 1 ≤ per * v.length := Nat.mul_pos hper_pos hvpos
      nlinarith
    have h2 : (Fintype.card State + N * per) * v.length =
        Fintype.card State * v.length + N * per * v.length := by ring
    omega
  · rw [hrun_rep, hshift N, ← FLTS.mtr_append_eq]

/-- **Lemma `lem:distinguish` (`main.tex:733-747`)**:
For $n = \mathrm{ind}(\sim_{U, D})$ and any `ConflictWitness`, there exists $i \le n$ such that
one of the four candidate experiments from `main.tex:734` (specifically, even among the first two
$s (x^n z y^n w)^i e_x$ with $1 \le i \le n$ or $s (x^n z y^n w)^i x^n z e_y$ with
$0 \le i \le n$) is a distinguishing experiment. -/
theorem exists_distinguishing_experiment (T : ObsTable Alph U D) (hC : T.IsClosed)
    (hD : HasTrivialRightCongruence D)
    {m₀ : ℕ} {A₀ : DA.Buchi (Fin m₀) Alph} (hW₀ : IsWeak A₀) (hU₀ : language A₀ = U)
    (cw : ConflictWitness T hC) :
    let n := dCongruenceIndex U D hD
    let z' := repeatWord cw.x n ++ cw.z
    let w' := repeatWord cw.y n ++ cw.w
    ∃ i ≤ n,
      (1 ≤ i ∧ IsDistinguishingExperiment T hC cw.sIdx (repeatWord (z' ++ w') i) cw.ex) ∨
      IsDistinguishingExperiment T hC cw.sIdx (repeatWord (z' ++ w') i ++ z') cw.ey ∨
      (1 ≤ i ∧ IsDistinguishingExperiment T hC cw.tIdx (repeatWord (w' ++ z') i) cw.ey) ∨
      IsDistinguishingExperiment T hC cw.tIdx (repeatWord (w' ++ z') i ++ w') cw.ex := by
  classical
  subst hU₀
  intro n z' w'
  have hfin : Finite (Quotient (dCongruence (language A₀) D hD).eq) :=
    (finite_dCongruence_and_index_le_card hD (dbaToMuller A₀)
      (by rw [language_dbaToMuller]; exact DEquiv.refl _ _)).1
  let _ := Fintype.ofFinite (Quotient (dCongruence (language A₀) D hD).eq)
  have hn_eq : Fintype.card (Quotient (dCongruence (language A₀) D hD).eq) = n := by
    dsimp only [n]; rw [dCongruenceIndex_eq, Nat.card_eq_fintype_card]
  obtain ⟨F, hWF, hdeqF⟩ := exists_weak_buchi_on_dCongruenceDA A₀ hW₀ D hD
  let Amin : DA.Buchi (Quotient (dCongruence (language A₀) D hD).eq) Alph :=
    DA.Buchi.mk (dCongruenceDA (language A₀) D hD) F
  have hinvD := (hasTrivialRightCongruence_iff_prefix_invariant D).1 hD
  have hx_notD : cw.ex.toWord ∉ D := T.E_disjoint_D cw.ex cw.ex_mem
  have hy_notD : cw.ey.toWord ∉ D := T.E_disjoint_D cw.ey cw.ey_mem
  have hmtr_z' : (T.tableDA hC).mtr cw.sIdx z' = cw.tIdx := by
    rw [FLTS.mtr_append_eq, da_mtr_repeatWord_of_fixed cw.hloop_x, cw.hz]
  have hmtr_w' : (T.tableDA hC).mtr cw.tIdx w' = cw.sIdx := by
    rw [FLTS.mtr_append_eq, da_mtr_repeatWord_of_fixed cw.hloop_y, cw.hw]
  have hmtr_zw : (T.tableDA hC).mtr cw.sIdx (z' ++ w') = cw.sIdx := by
    rw [FLTS.mtr_append_eq, hmtr_z', hmtr_w']
  have hmtr_zw_rep : ∀ i, (T.tableDA hC).mtr cw.sIdx (repeatWord (z' ++ w') i) = cw.sIdx :=
    da_mtr_repeatWord_of_fixed hmtr_zw
  have hmtr_zw_z' : ∀ i, (T.tableDA hC).mtr cw.sIdx (repeatWord (z' ++ w') i ++ z') = cw.tIdx :=
    fun i => by rw [FLTS.mtr_append_eq, hmtr_zw_rep i, hmtr_z']
  let s := T.S[cw.sIdx.1]'cw.sIdx.2
  let p_s : ℕ → Quotient (dCongruence (language A₀) D hD).eq := fun i =>
    Amin.toDA.mtr Amin.toDA.start (s ++ repeatWord (z' ++ w') i ++ repeatWord cw.x n)
  let q_s : ℕ → Quotient (dCongruence (language A₀) D hD).eq := fun i =>
    Amin.toDA.mtr Amin.toDA.start (s ++ repeatWord (z' ++ w') i ++ z' ++ repeatWord cw.y n)
  let c : Fin (Fintype.card (Quotient (dCongruence (language A₀) D hD).eq) + 1) →
      Quotient (dCongruence (language A₀) D hD).eq := fun k =>
    if k.1 % 2 = 0 then p_s (k.1 / 2) else q_s (k.1 / 2)
  have hchain : ∀ i : Fin (Fintype.card (Quotient (dCongruence (language A₀) D hD).eq)),
      ReachableFrom Amin.toDA (c i.castSucc) (c i.succ) := by
    intro i
    rw [reachableFrom_iff]
    by_cases hev : i.1 % 2 = 0
    · have hodd : (i.1 + 1) % 2 ≠ 0 := by omega
      have hdiv : (i.1 + 1) / 2 = i.1 / 2 := by omega
      refine ⟨cw.z ++ repeatWord cw.y n, ?_⟩
      simp only [c, Fin.val_castSucc, Fin.val_succ, hev, ↓reduceIte, hodd, hdiv, p_s, q_s, z']
      rw [← FLTS.mtr_append_eq]
      congr 1; simp [List.append_assoc]
    · have hev' : (i.1 + 1) % 2 = 0 := by omega
      have hdiv : (i.1 + 1) / 2 = i.1 / 2 + 1 := by omega
      refine ⟨cw.w ++ repeatWord cw.x n, ?_⟩
      simp only [c, Fin.val_castSucc, Fin.val_succ, hev, ↓reduceIte, hev', hdiv, p_s, q_s, w']
      rw [← FLTS.mtr_append_eq]
      congr 1
      rw [repeatWord_succ_right]
      simp [List.append_assoc]
  obtain ⟨r, hr_sc⟩ := exists_mscc_stable_in_chain Amin.toDA c hchain
  have hp_acc : ∀ i, p_s i ∈ Amin.accept ↔
      (s ++ repeatWord (z' ++ w') i) ++ω cw.ex.toWord ∈ language A₀ := by
    intro i
    have hnotD : (s ++ repeatWord (z' ++ w') i) ++ω cw.ex.toWord ∉ D := fun h =>
      hx_notD ((hinvD _ _).1 h)
    rw [← (dEquiv_iff.1 hdeqF _ hnotD), buchi_mem_language_iff_infOcc]
    have hmem_inf : p_s i ∈
        (Amin.toDA.run ((s ++ repeatWord (z' ++ w') i) ++ω cw.ex.toWord)).infOcc := by
      have h := mtr_repeatWord_mem_infOcc Amin.toDA (s ++ repeatWord (z' ++ w') i) cw.x cw.hx
      rw [cw.ex_toWord, ← upWord_nil_eq, append_upWord, List.append_nil]
      simpa only [hn_eq, p_s, List.append_assoc] using h
    constructor
    · intro hacc; exact ⟨p_s i, hmem_inf, hacc⟩
    · rintro ⟨q, hq_inf, hq_acc⟩
      have hsc := stronglyConnected_of_mem_infOcc Amin.toDA hq_inf hmem_inf
      exact ((isWeak_iff Amin).1 hWF q (p_s i) hsc).1 hq_acc
  have hq_acc : ∀ i, q_s i ∈ Amin.accept ↔
      (s ++ repeatWord (z' ++ w') i ++ z') ++ω cw.ey.toWord ∈ language A₀ := by
    intro i
    have hnotD : (s ++ repeatWord (z' ++ w') i ++ z') ++ω cw.ey.toWord ∉ D := fun h =>
      hy_notD ((hinvD _ _).1 h)
    rw [← (dEquiv_iff.1 hdeqF _ hnotD), buchi_mem_language_iff_infOcc]
    have hmem_inf : q_s i ∈
        (Amin.toDA.run ((s ++ repeatWord (z' ++ w') i ++ z') ++ω cw.ey.toWord)).infOcc := by
      have h := mtr_repeatWord_mem_infOcc Amin.toDA (s ++ repeatWord (z' ++ w') i ++ z') cw.y cw.hy
      rw [cw.ey_toWord, ← upWord_nil_eq, append_upWord, List.append_nil]
      simpa only [hn_eq, q_s, List.append_assoc] using h
    constructor
    · intro hacc; exact ⟨q_s i, hmem_inf, hacc⟩
    · rintro ⟨q, hq_inf, hq_acc⟩
      have hsc := stronglyConnected_of_mem_infOcc Amin.toDA hq_inf hmem_inf
      exact ((isWeak_iff Amin).1 hWF q (q_s i) hsc).1 hq_acc
  have hiff_acc : c r.castSucc ∈ Amin.accept ↔ c r.succ ∈ Amin.accept :=
    (isWeak_iff Amin).1 hWF _ _ hr_sc
  have hr_lt : r.1 < n := hn_eq ▸ r.2
  by_cases hev : r.1 % 2 = 0
  · have hodd : (r.1 + 1) % 2 ≠ 0 := by omega
    have hdiv : (r.1 + 1) / 2 = r.1 / 2 := by omega
    simp only [c, Fin.val_castSucc, Fin.val_succ, hev, ↓reduceIte, hodd, hdiv] at hiff_acc
    rw [hp_acc, hq_acc] at hiff_acc
    let i := r.1 / 2
    have hi_le : i ≤ n := by omega
    by_cases h1 : (s ++ repeatWord (z' ++ w') i) ++ω cw.ex.toWord ∈ language A₀
    · have h2 : (s ++ repeatWord (z' ++ w') i ++ z') ++ω cw.ey.toWord ∈ language A₀ := hiff_acc.1 h1
      refine ⟨i, hi_le, Or.inr (Or.inl ?_)⟩
      rw [isDistinguishingExperiment_iff]
      refine ⟨hy_notD, ?_⟩
      rw [hmtr_zw_z' i, cw.ey_toWord]
      have h2' : (s ++ (repeatWord (z' ++ w') i ++ z')) ++ω omegaRepeat cw.y cw.hy ∈
          language A₀ := by
        simpa [List.append_assoc, cw.ey_toWord] using h2
      exact iff_of_true cw.hty_out h2'
    · have hi_pos : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        rw [hi0] at h1
        apply h1
        simpa [cw.ex_toWord] using cw.hsx_in
      refine ⟨i, hi_le, Or.inl ⟨hi_pos, ?_⟩⟩
      rw [isDistinguishingExperiment_iff]
      refine ⟨hx_notD, ?_⟩
      rw [hmtr_zw_rep i, cw.ex_toWord]
      have h1' : (s ++ repeatWord (z' ++ w') i) ++ω omegaRepeat cw.x cw.hx ∉ language A₀ := by
        simpa [cw.ex_toWord] using h1
      exact iff_of_false (not_not.2 cw.hsx_in) h1'
  · have hev' : (r.1 + 1) % 2 = 0 := by omega
    have hdiv : (r.1 + 1) / 2 = r.1 / 2 + 1 := by omega
    simp only [c, Fin.val_castSucc, Fin.val_succ, hev, ↓reduceIte, hev', hdiv] at hiff_acc
    rw [hq_acc, hp_acc] at hiff_acc
    let i := r.1 / 2
    by_cases h1 : (s ++ repeatWord (z' ++ w') i ++ z') ++ω cw.ey.toWord ∈ language A₀
    · refine ⟨i, by omega, Or.inr (Or.inl ?_)⟩
      rw [isDistinguishingExperiment_iff]
      refine ⟨hy_notD, ?_⟩
      rw [hmtr_zw_z' i, cw.ey_toWord]
      have h1' : (s ++ (repeatWord (z' ++ w') i ++ z')) ++ω omegaRepeat cw.y cw.hy ∈
          language A₀ := by
        simpa [List.append_assoc, cw.ey_toWord] using h1
      exact iff_of_true cw.hty_out h1'
    · have h2 : (s ++ repeatWord (z' ++ w') (i + 1)) ++ω cw.ex.toWord ∉ language A₀ :=
        fun h => h1 (hiff_acc.2 h)
      refine ⟨i + 1, by omega, Or.inl ⟨by omega, ?_⟩⟩
      rw [isDistinguishingExperiment_iff]
      refine ⟨hx_notD, ?_⟩
      rw [hmtr_zw_rep (i + 1), cw.ex_toWord]
      have h2' : (s ++ repeatWord (z' ++ w') (i + 1)) ++ω omegaRepeat cw.x cw.hx ∉ language A₀ := by
        simpa [cw.ex_toWord] using h2
      exact iff_of_false (not_not.2 cw.hsx_in) h2'

end ConflictAndDistinguish

end Papers.arxiv_2211_08787

