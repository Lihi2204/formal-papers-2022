module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Maggesi and Cosimo Perini Brogi, "Mechanising Gödel-Löb provability logic in HOL Light",
arXiv:2205.03659v2, https://arxiv.org/abs/2205.03659, DOI: 10.1007/s10817-023-09677-z
(Journal of Automated Reasoning 67.3 (2023): 29). Original paper copyright (c) 2022–2023 Marco
Maggesi and Cosimo Perini Brogi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03659.G3KGL

/-!
# Certified Terminating Proof Search and Decidability of $\mathbb{GL}$

Certified terminating root-first proof-search decision procedure for $\mathsf{G3KGL}$ and
$\mathbb{GL}$ from Sections 5 and 6.2 of Maggesi and Perini Brogi (*Mechanising Gödel-Löb
provability logic in HOL Light*, `arXiv:2205.03659v2`), under standard Lean axioms:
- Subformula-priority box ordering (`GLForm.structLt`, `GLForm.boxPrecedes`, `GLForm.sortBoxes`,
  `GLForm.boxPrecedes_of_strict_subformula`) mirroring `SORT_BOX_TAC`.
- Terminating local proof search (`searchLocalAux`, `searchLocalNeg`) on the lexicographic measure
  `(unseenBoxes, propMeasure, remCount)`, returning either a `G3KGLDeriv` or a finite `IsITF`
  `FiniteTree` countermodel.
- Certified decision procedure `GLForm.g3kglDecide` (`GL_TAC` / `GL_RULE`), adequacy
  $\mathsf{G3KGL} \vdash (\Rightarrow 0 : p) \iff \mathbb{GL} \vdash p$
  (`GLForm.g3kgl_iff_glProves`), and algorithmic decidability
  (`GLForm.instDecidablePredGLProves`).

## Main declarations

- `Papers.arxiv_2205_03659.GLForm.structLt`, `boxPrecedes`, `boxPrecedes_def`,
  `boxPrecedes_of_strict_subformula`, `insertBox`, `sortBoxes`, `sortBoxes_def`,
  `mem_sortBoxes_iff`: subformula-aware ordering and sorting of boxed modal obligations.
- `Papers.arxiv_2205_03659.GLForm.G3KGLDecision`, `g3kglDecide`: certified terminating
  $\mathsf{G3KGL}$ prover and finite tree countermodel constructor.
- `Papers.arxiv_2205_03659.GLForm.g3kgl_iff_glProves`: adequacy of $\mathsf{G3KGL}$ w.r.t.
  $\mathbb{GL}$.
- `Papers.arxiv_2205_03659.GLForm.instDecidablePredGLProves`: `DecidablePred GLProves`.
- `Papers.arxiv_2205_03659.GLForm.exists_g3kglDecision_proved_and_refuted`: concrete sanity
  check on `g3kglDecide` and `instDecidablePredGLProves`.

## Source correspondence

- `GL2.tex`, Section 5 (Decidability via proof theory):
  `GLForm.instDecidablePredGLProves`.
- `GL2.tex`, Section 6.2 (Proof search and decision algorithm):
  `GLForm.structLt`, `GLForm.boxPrecedes`, `GLForm.sortBoxes` (`SORT_BOX_TAC`),
  `GLForm.G3KGLDecision`, `GLForm.g3kglDecide` (`GL_TAC` / `GL_RULE`),
  `GLForm.g3kgl_iff_glProves`.
-/

public section

namespace Papers.arxiv_2205_03659.GLForm

/-! ### Subformula-Priority Box Ordering (`SORT_BOX_TAC`) -/

private def ctorRank : GLForm → ℕ
  | .false => 0 | .true => 1 | .atom _ => 2 | .not _ => 3 | .and _ _ => 4
  | .or _ _ => 5 | .imp _ _ => 6 | .iff _ _ => 7 | .box _ => 8

/-- Total structural ordering on `GLForm`, comparing constructor rank first and then subformulas
or atom names lexicographically, mirroring OCaml `Pervasives.(<)` in `SORT_BOX_TAC`. -/
def structLt : GLForm → GLForm → Bool
  | .atom s₁, .atom s₂ => decide (s₁ < s₂)
  | .not p₁, .not p₂ => p₁.structLt p₂
  | .and p₁ q₁, .and p₂ q₂ => p₁.structLt p₂ || (decide (p₁ = p₂) && q₁.structLt q₂)
  | .or p₁ q₁, .or p₂ q₂ => p₁.structLt p₂ || (decide (p₁ = p₂) && q₁.structLt q₂)
  | .imp p₁ q₁, .imp p₂ q₂ => p₁.structLt p₂ || (decide (p₁ = p₂) && q₁.structLt q₂)
  | .iff p₁ q₁, .iff p₂ q₂ => p₁.structLt p₂ || (decide (p₁ = p₂) && q₁.structLt q₂)
  | .box p₁, .box p₂ => p₁.structLt p₂
  | p, q => decide (ctorRank p < ctorRank q)

/-- Priority comparison for `SORT_BOX_TAC`: `p` precedes `q` when `p` is a subformula of `q`
and `q` is not a subformula of `p`, returns `Bool.false` in the symmetric case, and otherwise
falls back to `GLForm.structLt`. -/
def boxPrecedes (p q : GLForm) : Bool :=
  if q.subformulaList.contains p && !(p.subformulaList.contains q) then Bool.true
  else if p.subformulaList.contains q && !(q.subformulaList.contains p) then Bool.false
  else p.structLt q

lemma boxPrecedes_def (p q : GLForm) :
    p.boxPrecedes q =
      if q.subformulaList.contains p && !(p.subformulaList.contains q) then Bool.true
      else if p.subformulaList.contains q && !(q.subformulaList.contains p) then Bool.false
      else p.structLt q := by rfl

/-- Every strict subformula `p` of `q` precedes `q` under `GLForm.boxPrecedes`. -/
theorem boxPrecedes_of_strict_subformula {p q : GLForm} (hsub : IsSubformula p q) (hne : p ≠ q) :
    p.boxPrecedes q = Bool.true := by
  have hpq : p ∈ q.subformulaList := mem_subformulaList_iff.mpr hsub
  have hlt : p.size < q.size := by
    rw [isSubformula_def] at hsub
    rcases Relation.ReflTransGen.cases_head hsub with rfl | ⟨r, hstep, hrest⟩
    · exact absurd rfl hne
    · rw [← isSubformula_def] at hrest
      exact lt_of_lt_of_le (size_lt_of_immediateSubformula hstep) (size_le_of_isSubformula hrest)
  have hnqp : q ∉ p.subformulaList := fun hqp ↦ by
    have := size_le_of_isSubformula (mem_subformulaList_iff.mp hqp); omega
  simp [boxPrecedes_def, List.contains_eq_mem, hpq, hnqp]

/-- Insert a modal formula into a list ordered by `GLForm.boxPrecedes`. -/
def insertBox (x : GLForm) : List GLForm → List GLForm
  | [] => [x]
  | y :: ys => if x.boxPrecedes y then x :: y :: ys else y :: insertBox x ys

@[simp]
theorem mem_insertBox_iff {B x : GLForm} {l : List GLForm} :
    B ∈ insertBox x l ↔ B = x ∨ B ∈ l := by
  induction l with
  | nil => simp [insertBox]
  | cons y ys ih => simp only [insertBox]; split_ifs <;> simp [ih, or_left_comm]

private lemma length_insertBox (x : GLForm) (l : List GLForm) :
    (insertBox x l).length = l.length + 1 := by
  induction l with | nil => rfl | cons _ _ ih => simp only [insertBox]; split_ifs <;> simp [ih]

/-- Insertion sort on `List GLForm` using `GLForm.boxPrecedes` (`SORT_BOX_TAC`). -/
def sortBoxes : List GLForm → List GLForm
  | [] => []
  | x :: xs => insertBox x (sortBoxes xs)

lemma sortBoxes_def (l : List GLForm) :
    sortBoxes l = match l with | [] => [] | x :: xs => insertBox x (sortBoxes xs) := by
  cases l <;> rfl

/-- Membership in `sortBoxes l` coincides with membership in `l`. -/
@[simp]
theorem mem_sortBoxes_iff {B : GLForm} {l : List GLForm} : B ∈ sortBoxes l ↔ B ∈ l := by
  induction l with | nil => simp [sortBoxes] | cons x xs ih => simp [sortBoxes, ih]

/-- Sorting boxed obligations preserves list length. -/
@[simp]
theorem length_sortBoxes (l : List GLForm) : (sortBoxes l).length = l.length := by
  induction l with | nil => rfl | cons x xs ih => simp [sortBoxes, length_insertBox, ih]

/-! ### Local Proof-Search State, Subformula Invariants, and Factored Helpers -/

private structure LocalState : Type where
  pos : List GLForm
  neg : List GLForm
  atomsPos : List String
  atomsNeg : List String
  boxesPos : List GLForm
  boxesNeg : List GLForm

private def LocalState.anteAt (x : ℕ) (st : LocalState) : List LabelledItem :=
  st.pos.map (fun A ↦ .lform ⟨x, A⟩) ++ st.atomsPos.map (fun s ↦ .lform ⟨x, .atom s⟩) ++
    st.boxesPos.map (fun A ↦ .lform ⟨x, .box A⟩)

private def LocalState.consAt (x : ℕ) (st : LocalState) : List LabelledForm :=
  st.neg.map (fun A ↦ ⟨x, A⟩) ++ st.atomsNeg.map (fun s ↦ ⟨x, .atom s⟩) ++
    st.boxesNeg.map (fun A ↦ ⟨x, .box A⟩)

private structure LocalState.RefutedBy (st : LocalState) (t : FiniteTree) : Prop where
  pos : ∀ A ∈ st.pos, t.HoldsAtRoot A
  atomsPos : ∀ s ∈ st.atomsPos, t.HoldsAtRoot (.atom s)
  boxesPos : ∀ A ∈ st.boxesPos, t.HoldsAtRoot (.box A)
  neg : ∀ A ∈ st.neg, ¬ t.HoldsAtRoot A
  atomsNeg : ∀ s ∈ st.atomsNeg, ¬ t.HoldsAtRoot (.atom s)
  boxesNeg : ∀ A ∈ st.boxesNeg, ¬ t.HoldsAtRoot (.box A)

private inductive LocalOutcome (st : LocalState) : Type
  | closed (h : G3KGLDeriv (st.anteAt 0) (st.consAt 0)) : LocalOutcome st
  | openModel (t : FiniteTree) (ht : st.RefutedBy t) : LocalOutcome st

private def LocalOutcome.map {st st' : LocalState} (o : LocalOutcome st')
    (hc : G3KGLDeriv (st'.anteAt 0) (st'.consAt 0) → G3KGLDeriv (st.anteAt 0) (st.consAt 0))
    (ho : ∀ {t}, st'.RefutedBy t → st.RefutedBy t) : LocalOutcome st :=
  match o with | .closed h => .closed (hc h) | .openModel t ht => .openModel t (ho ht)

private def LocalOutcome.branch {st st₁ st₂ : LocalState} (o₁ : LocalOutcome st₁)
    (o₂ : Unit → LocalOutcome st₂)
    (hc : G3KGLDeriv (st₁.anteAt 0) (st₁.consAt 0) →
      G3KGLDeriv (st₂.anteAt 0) (st₂.consAt 0) → G3KGLDeriv (st.anteAt 0) (st.consAt 0))
    (ho₁ : ∀ {t}, st₁.RefutedBy t → st.RefutedBy t)
    (ho₂ : ∀ {t}, st₂.RefutedBy t → st.RefutedBy t) : LocalOutcome st :=
  match o₁ with | .openModel t ht => .openModel t (ho₁ ht) | .closed h1 => (o₂ ()).map (hc h1) ho₂

private def countUnseenBoxes (allBoxes boxesPos : List GLForm) : ℕ :=
  (allBoxes.filter (fun B ↦ !(boxesPos.contains B))).length

private lemma countUnseenBoxes_cons_aux (A : GLForm) (boxesPos : List GLForm)
    (hAnot : A ∉ boxesPos) :
    ∀ l : List GLForm, countUnseenBoxes l (A :: boxesPos) ≤ countUnseenBoxes l boxesPos ∧
      (A ∈ l → countUnseenBoxes l (A :: boxesPos) < countUnseenBoxes l boxesPos)
  | [] => ⟨le_rfl, fun h ↦ by cases h⟩
  | x :: xs => by
    obtain ⟨hle, hlt⟩ := countUnseenBoxes_cons_aux A boxesPos hAnot xs
    simp only [countUnseenBoxes]
    by_cases hx : x ∈ boxesPos
    · rw [List.filter_cons_of_neg (by simp [List.contains_eq_mem, hx]),
        List.filter_cons_of_neg (by simp [List.contains_eq_mem, hx])]
      exact ⟨hle, fun h ↦ hlt ((List.mem_cons.mp h).resolve_left fun e ↦ hAnot (e ▸ hx))⟩
    · by_cases hxa : x = A
      · rw [List.filter_cons_of_neg (by simp [List.contains_eq_mem, hxa]),
          List.filter_cons_of_pos (by simp [List.contains_eq_mem, hx]), List.length_cons]
        exact ⟨Nat.le_succ_of_le hle, fun _ ↦ Nat.lt_succ_of_le hle⟩
      · rw [List.filter_cons_of_pos (by simp [List.contains_eq_mem, hx, hxa]),
          List.filter_cons_of_pos (by simp [List.contains_eq_mem, hx]),
          List.length_cons, List.length_cons]
        exact ⟨Nat.succ_le_succ hle, fun h ↦
          Nat.succ_lt_succ (hlt ((List.mem_cons.mp h).resolve_left (Ne.symm hxa)))⟩

private lemma countUnseenBoxes_lt_of_mem {allBoxes boxesPos : List GLForm} {A : GLForm}
    (hAall : A ∈ allBoxes) (hAnot : A ∉ boxesPos) :
    countUnseenBoxes allBoxes (A :: boxesPos) < countUnseenBoxes allBoxes boxesPos :=
  (countUnseenBoxes_cons_aux A boxesPos hAnot allBoxes).2 hAall

private def boxBodies (p : GLForm) : List GLForm :=
  p.subformulaList.filterMap fun q ↦ match q with | .box A => some A | _ => none

private lemma mem_boxBodies_iff {p A : GLForm} : A ∈ boxBodies p ↔ IsSubformula (.box A) p := by
  simp only [boxBodies, List.mem_filterMap, mem_subformulaList_iff]
  refine ⟨?_, fun h ↦ ⟨.box A, h, rfl⟩⟩
  rintro ⟨q, hq, hm⟩
  cases q with | box B => simp only [Option.some.injEq] at hm; rwa [← hm] | _ => cases hm

private structure LocalState.AllSubOf (p : GLForm) (st : LocalState) : Prop where
  pos : ∀ A ∈ st.pos, IsSubformula A p
  neg : ∀ A ∈ st.neg, IsSubformula A p
  boxesPos : ∀ A ∈ st.boxesPos, IsSubformula (.box A) p
  boxesNeg : ∀ A ∈ st.boxesNeg, IsSubformula (.box A) p

private def findConflict (atomsPos atomsNeg : List String) : Option String :=
  atomsPos.find? (fun s ↦ atomsNeg.contains s)

private def findBoxConflict (boxesPos boxesNeg : List GLForm) : Option GLForm :=
  boxesPos.find? (fun B ↦ boxesNeg.contains B)

private lemma mem_find?_contains {α : Type*} [BEq α] [LawfulBEq α] {xs ys : List α} {x : α}
    (h : xs.find? (fun y ↦ ys.contains y) = some x) : x ∈ xs ∧ x ∈ ys :=
  ⟨List.mem_of_find?_eq_some h, by simpa [List.contains_eq_mem] using List.find?_some h⟩

private lemma not_mem_find?_contains_none {α : Type*} [BEq α] [LawfulBEq α] {xs ys : List α}
    (h : xs.find? (fun y ↦ ys.contains y) = none) {x : α} (hx : x ∈ xs) : x ∉ ys := fun hn ↦ by
  have hf := List.find?_eq_none.mp h x hx; simp [hn] at hf

private def propMeasureLists (pos neg : List GLForm) : ℕ :=
  (pos.map GLForm.size).sum + (neg.map GLForm.size).sum

section SearchHelpers

variable {p P Q A C C₁ C₂ D D₁ D₂ : GLForm} {pos neg pos₁ pos₂ neg₁ neg₂ : List GLForm}
variable {ap ap₁ ap₂ an an₁ an₂ : List String} {bp bp₁ bp₂ bn bn₁ bn₂ : List GLForm}

private lemma forall_cons {α : Type*} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x
  | _, .head _ => ha
  | _, .tail _ hx => hl _ hx
private lemma forall_cons2 {α : Type*} {P : α → Prop} {a b : α} {l : List α}
    (ha : P a) (hb : P b) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: b :: l, P x
  | _, .head _ => ha
  | _, .tail _ (.head _) => hb
  | _, .tail _ (.tail _ hx) => hl _ hx
private lemma forall_tail {α : Type*} {P : α → Prop} {a : α} {l : List α}
    (h : ∀ x ∈ a :: l, P x) : ∀ x ∈ l, P x := fun _ hx ↦ h _ (.tail _ hx)
private lemma forall_nil {α : Type*} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ h ↦ by cases h

private lemma anteAt_mem_pos {st : LocalState} {B : GLForm} (h : B ∈ st.pos) :
    .lform ⟨0, B⟩ ∈ st.anteAt 0 := by simp [LocalState.anteAt, h]
private lemma anteAt_mem_atom {st : LocalState} {s : String} (h : s ∈ st.atomsPos) :
    .lform ⟨0, .atom s⟩ ∈ st.anteAt 0 := by simp [LocalState.anteAt, h]
private lemma anteAt_mem_box {st : LocalState} {B : GLForm} (h : B ∈ st.boxesPos) :
    .lform ⟨0, .box B⟩ ∈ st.anteAt 0 := by simp [LocalState.anteAt, h]
private lemma consAt_mem_neg {st : LocalState} {B : GLForm} (h : B ∈ st.neg) :
    ⟨0, B⟩ ∈ st.consAt 0 := by simp [LocalState.consAt, h]
private lemma consAt_mem_atom {st : LocalState} {s : String} (h : s ∈ st.atomsNeg) :
    ⟨0, .atom s⟩ ∈ st.consAt 0 := by simp [LocalState.consAt, h]
private lemma consAt_mem_box {st : LocalState} {B : GLForm} (h : B ∈ st.boxesNeg) :
    ⟨0, .box B⟩ ∈ st.consAt 0 := by simp [LocalState.consAt, h]

private lemma anteAt_weaken_gen {st₁ : LocalState} {target : List LabelledItem}
    (hp : ∀ B ∈ st₁.pos, .lform ⟨0, B⟩ ∈ target)
    (ha : ∀ s ∈ st₁.atomsPos, .lform ⟨0, .atom s⟩ ∈ target)
    (hb : ∀ B ∈ st₁.boxesPos, .lform ⟨0, .box B⟩ ∈ target) :
    ∀ it ∈ st₁.anteAt 0, it ∈ target := fun _ hit ↦ by
  simp only [LocalState.anteAt, List.mem_append, List.mem_map] at hit
  rcases hit with (⟨B, hB, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨B, hB, rfl⟩; exacts [hp B hB, ha s hs, hb B hB]
private lemma consAt_weaken_gen {st₁ : LocalState} {target : List LabelledForm}
    (hn : ∀ B ∈ st₁.neg, ⟨0, B⟩ ∈ target)
    (ha : ∀ s ∈ st₁.atomsNeg, ⟨0, .atom s⟩ ∈ target)
    (hb : ∀ B ∈ st₁.boxesNeg, ⟨0, .box B⟩ ∈ target) :
    ∀ lf ∈ st₁.consAt 0, lf ∈ target := fun _ hlf ↦ by
  simp only [LocalState.consAt, List.mem_append, List.mem_map] at hlf
  rcases hlf with (⟨B, hB, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨B, hB, rfl⟩; exacts [hn B hB, ha s hs, hb B hB]

private lemma anteAt_weaken_pos : ∀ it ∈ (LocalState.mk pos neg₁ ap an₁ bp bn₁).anteAt 0,
    it ∈ (LocalState.mk (P :: pos) neg₂ ap an₂ bp bn₂).anteAt 0 :=
  anteAt_weaken_gen (fun _ h ↦ anteAt_mem_pos (.tail _ h)) (fun _ h ↦ anteAt_mem_atom h)
    fun _ h ↦ anteAt_mem_box h
private lemma anteAt_weaken_pos1 : ∀ it ∈ (LocalState.mk (C :: pos) neg ap an bp bn).anteAt 0,
    it ∈ .lform ⟨0, C⟩ :: (LocalState.mk (P :: pos) neg ap an bp bn).anteAt 0 :=
  anteAt_weaken_gen (forall_cons (.head _) (fun _ h ↦ .tail _ (anteAt_mem_pos (.tail _ h))))
    (fun _ h ↦ .tail _ (anteAt_mem_atom h)) fun _ h ↦ .tail _ (anteAt_mem_box h)
private lemma anteAt_weaken_pos2 :
    ∀ it ∈ (LocalState.mk (C₁ :: C₂ :: pos) neg ap an bp bn).anteAt 0,
      it ∈ .lform ⟨0, C₁⟩ :: .lform ⟨0, C₂⟩ ::
        (LocalState.mk (P :: pos) neg ap an bp bn).anteAt 0 :=
  anteAt_weaken_gen
    (forall_cons2 (.head _) (.tail _ (.head _))
      fun _ h ↦ .tail _ (.tail _ (anteAt_mem_pos (.tail _ h))))
    (fun _ h ↦ .tail _ (.tail _ (anteAt_mem_atom h)))
    fun _ h ↦ .tail _ (.tail _ (anteAt_mem_box h))
private lemma anteAt_weaken_singleton :
    ∀ it ∈ (LocalState.mk [C] neg₁ ap an₁ bp bn₁).anteAt 0,
      it ∈ .lform ⟨0, C⟩ :: (LocalState.mk [] neg₂ ap an₂ bp bn₂).anteAt 0 :=
  anteAt_weaken_gen (forall_cons (.head _) forall_nil)
    (fun _ h ↦ .tail _ (anteAt_mem_atom h)) fun _ h ↦ .tail _ (anteAt_mem_box h)
private lemma anteAt_weaken_atom {s : String} :
    ∀ it ∈ (LocalState.mk pos neg (s :: ap) an bp bn).anteAt 0,
      it ∈ (LocalState.mk (.atom s :: pos) neg ap an bp bn).anteAt 0 :=
  anteAt_weaken_gen (fun _ h ↦ anteAt_mem_pos (.tail _ h))
    (forall_cons (anteAt_mem_pos (.head _)) fun _ h ↦ anteAt_mem_atom h)
    fun _ h ↦ anteAt_mem_box h
private lemma anteAt_weaken_box : ∀ it ∈ (LocalState.mk pos neg ap an (A :: bp) bn).anteAt 0,
    it ∈ (LocalState.mk (.box A :: pos) neg ap an bp bn).anteAt 0 :=
  anteAt_weaken_gen (fun _ h ↦ anteAt_mem_pos (.tail _ h)) (fun _ h ↦ anteAt_mem_atom h)
    (forall_cons (anteAt_mem_pos (.head _)) fun _ h ↦ anteAt_mem_box h)

private lemma consAt_weaken_neg : ∀ lf ∈ (LocalState.mk pos₁ neg ap an bp bn).consAt 0,
    lf ∈ (LocalState.mk pos₂ (Q :: neg) ap an bp bn).consAt 0 :=
  consAt_weaken_gen (fun _ h ↦ consAt_mem_neg (.tail _ h)) (fun _ h ↦ consAt_mem_atom h)
    fun _ h ↦ consAt_mem_box h
private lemma consAt_weaken_neg1 (hneg : ∀ X ∈ neg₁, X ∈ neg₂) :
    ∀ lf ∈ (LocalState.mk pos₁ (D :: neg₁) ap₁ an bp₁ bn).consAt 0,
      lf ∈ ⟨0, D⟩ :: (LocalState.mk pos₂ neg₂ ap₂ an bp₂ bn).consAt 0 :=
  consAt_weaken_gen (forall_cons (.head _) (fun _ h ↦ .tail _ (consAt_mem_neg (hneg _ h))))
    (fun _ h ↦ .tail _ (consAt_mem_atom h)) fun _ h ↦ .tail _ (consAt_mem_box h)
private lemma consAt_weaken_neg2 (hneg : ∀ X ∈ neg₁, X ∈ neg₂) :
    ∀ lf ∈ (LocalState.mk pos₁ (D₁ :: D₂ :: neg₁) ap₁ an bp₁ bn).consAt 0,
      lf ∈ ⟨0, D₁⟩ :: ⟨0, D₂⟩ :: (LocalState.mk pos₂ neg₂ ap₂ an bp₂ bn).consAt 0 :=
  consAt_weaken_gen
    (forall_cons2 (.head _) (.tail _ (.head _))
      fun _ h ↦ .tail _ (.tail _ (consAt_mem_neg (hneg _ h))))
    (fun _ h ↦ .tail _ (.tail _ (consAt_mem_atom h)))
    fun _ h ↦ .tail _ (.tail _ (consAt_mem_box h))
private lemma consAt_weaken_atom {s : String} :
    ∀ lf ∈ (LocalState.mk [] neg ap (s :: an) bp bn).consAt 0,
      lf ∈ (LocalState.mk [] (.atom s :: neg) ap an bp bn).consAt 0 :=
  consAt_weaken_gen (fun _ h ↦ consAt_mem_neg (.tail _ h))
    (forall_cons (consAt_mem_neg (.head _)) fun _ h ↦ consAt_mem_atom h)
    fun _ h ↦ consAt_mem_box h
private lemma consAt_weaken_box : ∀ lf ∈ (LocalState.mk [] neg ap an bp (A :: bn)).consAt 0,
    lf ∈ (LocalState.mk [] (.box A :: neg) ap an bp bn).consAt 0 :=
  consAt_weaken_gen (fun _ h ↦ consAt_mem_neg (.tail _ h)) (fun _ h ↦ consAt_mem_atom h)
    (forall_cons (consAt_mem_neg (.head _)) fun _ h ↦ consAt_mem_box h)

private lemma anteAt_weaken_child :
    ∀ it ∈ (LocalState.mk bp [A] [] [] (A :: bp) []).anteAt 0,
      it ∈ bp.map (fun B ↦ .lform ⟨0, B⟩) ++ (A :: bp).map (fun B ↦ .lform ⟨0, .box B⟩) :=
  anteAt_weaken_gen (fun B hB ↦ List.mem_append_left _ (List.mem_map.mpr ⟨B, hB, rfl⟩))
    forall_nil (fun B hB ↦ List.mem_append_right _ (List.mem_map.mpr ⟨B, hB, rfl⟩))
private lemma consAt_weaken_child :
    ∀ lf ∈ (LocalState.mk bp [A] [] [] (A :: bp) []).consAt 0, lf ∈ [⟨0, A⟩] :=
  fun _ h ↦ by simpa [LocalState.consAt] using h

private lemma allSub_tail_pos (h : LocalState.AllSubOf p ⟨P :: pos, neg, ap₁, an, bp, bn⟩) :
    LocalState.AllSubOf p ⟨pos, neg, ap₂, an, bp, bn⟩ :=
  { h with pos := forall_tail h.pos }
private lemma allSub_repl_pos1 (h : LocalState.AllSubOf p ⟨P :: pos, neg, ap, an, bp, bn⟩)
    (hC : IsSubformula P p → IsSubformula C p) :
    LocalState.AllSubOf p ⟨C :: pos, neg, ap, an, bp, bn⟩ :=
  { h with pos := forall_cons (hC (h.pos P (.head _))) (forall_tail h.pos) }
private lemma allSub_repl_pos2 (h : LocalState.AllSubOf p ⟨P :: pos, neg, ap, an, bp, bn⟩)
    (h1 : IsSubformula P p → IsSubformula C₁ p) (h2 : IsSubformula P p → IsSubformula C₂ p) :
    LocalState.AllSubOf p ⟨C₁ :: C₂ :: pos, neg, ap, an, bp, bn⟩ :=
  { h with
    pos := forall_cons2 (h1 (h.pos P (.head _))) (h2 (h.pos P (.head _))) (forall_tail h.pos) }
private lemma allSub_pos_to_neg (h : LocalState.AllSubOf p ⟨P :: pos, neg, ap, an, bp, bn⟩)
    (hD : IsSubformula P p → IsSubformula D p) :
    LocalState.AllSubOf p ⟨pos, D :: neg, ap, an, bp, bn⟩ :=
  { h with pos := forall_tail h.pos, neg := forall_cons (hD (h.pos P (.head _))) h.neg }
private lemma allSub_tail_neg (h : LocalState.AllSubOf p ⟨[], Q :: neg, ap, an₁, bp, bn⟩) :
    LocalState.AllSubOf p ⟨[], neg, ap, an₂, bp, bn⟩ :=
  { h with pos := forall_nil, neg := forall_tail h.neg }
private lemma allSub_repl_neg1 (h : LocalState.AllSubOf p ⟨[], Q :: neg, ap, an, bp, bn⟩)
    (hD : IsSubformula Q p → IsSubformula D p) :
    LocalState.AllSubOf p ⟨[], D :: neg, ap, an, bp, bn⟩ :=
  { h with pos := forall_nil, neg := forall_cons (hD (h.neg Q (.head _))) (forall_tail h.neg) }
private lemma allSub_pos1_neg1 (h : LocalState.AllSubOf p ⟨[], Q :: neg, ap, an, bp, bn⟩)
    (hC : IsSubformula Q p → IsSubformula C p) (hD : IsSubformula Q p → IsSubformula D p) :
    LocalState.AllSubOf p ⟨[C], D :: neg, ap, an, bp, bn⟩ :=
  { h with pos := forall_cons (hC (h.neg Q (.head _))) forall_nil
           neg := forall_cons (hD (h.neg Q (.head _))) (forall_tail h.neg) }

private lemma refuted_cons_pos {t : FiniteTree}
    (ht : LocalState.RefutedBy ⟨pos, neg, ap, an, bp, bn⟩ t) (hP : t.HoldsAtRoot P) :
    LocalState.RefutedBy ⟨P :: pos, neg, ap, an, bp, bn⟩ t :=
  { ht with pos := forall_cons hP ht.pos }
private lemma refuted_repl_pos1 {t : FiniteTree}
    (ht : LocalState.RefutedBy ⟨C :: pos, neg, ap, an, bp, bn⟩ t)
    (hP : t.HoldsAtRoot C → t.HoldsAtRoot P) :
    LocalState.RefutedBy ⟨P :: pos, neg, ap, an, bp, bn⟩ t :=
  { ht with pos := forall_cons (hP (ht.pos C (.head _))) (forall_tail ht.pos) }
private lemma refuted_repl_pos2 {t : FiniteTree}
    (ht : LocalState.RefutedBy ⟨C₁ :: C₂ :: pos, neg, ap, an, bp, bn⟩ t)
    (hP : t.HoldsAtRoot C₁ → t.HoldsAtRoot C₂ → t.HoldsAtRoot P) :
    LocalState.RefutedBy ⟨P :: pos, neg, ap, an, bp, bn⟩ t :=
  { ht with
    pos := forall_cons (hP (ht.pos C₁ (.head _)) (ht.pos C₂ (.tail _ (.head _))))
      (forall_tail (forall_tail ht.pos)) }
private lemma refuted_pos_from_neg {t : FiniteTree}
    (ht : LocalState.RefutedBy ⟨pos, D :: neg, ap, an, bp, bn⟩ t)
    (hP : ¬ t.HoldsAtRoot D → t.HoldsAtRoot P) :
    LocalState.RefutedBy ⟨P :: pos, neg, ap, an, bp, bn⟩ t :=
  { ht with pos := forall_cons (hP (ht.neg D (.head _))) ht.pos, neg := forall_tail ht.neg }
private lemma refuted_cons_neg {t : FiniteTree}
    (ht : LocalState.RefutedBy ⟨[], neg, ap, an, bp, bn⟩ t) (hQ : ¬ t.HoldsAtRoot Q) :
    LocalState.RefutedBy ⟨[], Q :: neg, ap, an, bp, bn⟩ t :=
  { ht with pos := forall_nil, neg := forall_cons hQ ht.neg }
private lemma refuted_repl_neg1 {t : FiniteTree}
    (ht : LocalState.RefutedBy ⟨[], D :: neg, ap, an, bp, bn⟩ t)
    (hQ : ¬ t.HoldsAtRoot D → ¬ t.HoldsAtRoot Q) :
    LocalState.RefutedBy ⟨[], Q :: neg, ap, an, bp, bn⟩ t :=
  { ht with neg := forall_cons (hQ (ht.neg D (.head _))) (forall_tail ht.neg) }
private lemma refuted_pos1_neg1 {t : FiniteTree}
    (ht : LocalState.RefutedBy ⟨[C], D :: neg, ap, an, bp, bn⟩ t)
    (hQ : t.HoldsAtRoot C → ¬ t.HoldsAtRoot D → ¬ t.HoldsAtRoot Q) :
    LocalState.RefutedBy ⟨[], Q :: neg, ap, an, bp, bn⟩ t :=
  { ht with
    pos := forall_nil
    neg := forall_cons (hQ (ht.pos C (.head _)) (ht.neg D (.head _))) (forall_tail ht.neg) }

end SearchHelpers

/-! ### Recursive Certified Proof-Search Engine -/

mutual
private def searchLocalAux (p : GLForm) (allBoxes : List GLForm)
    (hall : ∀ A, IsSubformula (.box A) p → A ∈ allBoxes) :
    (pos neg : List GLForm) → (atomsPos atomsNeg : List String) →
    (boxesPos boxesNeg : List GLForm) →
    LocalState.AllSubOf p ⟨pos, neg, atomsPos, atomsNeg, boxesPos, boxesNeg⟩ →
    LocalOutcome ⟨pos, neg, atomsPos, atomsNeg, boxesPos, boxesNeg⟩
  | .false :: _, _, _, _, _, _, _ => .closed (.falseL (x := 0) (anteAt_mem_pos (.head _)))
  | .true :: pos', neg, ap, an, bp, bn, hsub =>
    (searchLocalAux p allBoxes hall pos' neg ap an bp bn (allSub_tail_pos hsub)).map
      (·.weaken anteAt_weaken_pos fun _ h ↦ h) fun {t} ht ↦ refuted_cons_pos ht t.holdsAtRoot_true
  | .atom s :: pos', neg, ap, an, bp, bn, hsub =>
    (searchLocalAux p allBoxes hall pos' neg (s :: ap) an bp bn (allSub_tail_pos hsub)).map
      (·.weaken anteAt_weaken_atom fun _ h ↦ h) fun ht ↦
        { ht with pos := forall_cons (ht.atomsPos s (.head _)) ht.pos
                  atomsPos := forall_tail ht.atomsPos }
  | .not A :: pos', neg, ap, an, bp, bn, hsub =>
    (searchLocalAux p allBoxes hall pos' (A :: neg) ap an bp bn
      (allSub_pos_to_neg hsub IsSubformula.of_not)).map
      (fun h ↦ .notL (x := 0) (A := A) (anteAt_mem_pos (.head _))
        (h.weaken anteAt_weaken_pos (consAt_weaken_neg1 fun _ h ↦ h)))
      fun {t} ht ↦ refuted_pos_from_neg ht (t.holdsAtRoot_not A).mpr
  | .and A B :: pos', neg, ap, an, bp, bn, hsub =>
    (searchLocalAux p allBoxes hall (A :: B :: pos') neg ap an bp bn
      (allSub_repl_pos2 hsub IsSubformula.of_and_left IsSubformula.of_and_right)).map
      (fun h ↦ .andL (x := 0) (A := A) (B := B) (anteAt_mem_pos (.head _))
        (h.weaken anteAt_weaken_pos2 fun _ h ↦ h))
      fun {t} ht ↦ refuted_repl_pos2 ht fun hA hB ↦ (t.holdsAtRoot_and A B).mpr ⟨hA, hB⟩
  | .or A B :: pos', neg, ap, an, bp, bn, hsub =>
    (searchLocalAux p allBoxes hall (A :: pos') neg ap an bp bn
      (allSub_repl_pos1 hsub IsSubformula.of_or_left)).branch
      (fun _ ↦ searchLocalAux p allBoxes hall (B :: pos') neg ap an bp bn
        (allSub_repl_pos1 hsub IsSubformula.of_or_right))
      (fun h1 h2 ↦ .orL (x := 0) (A := A) (B := B) (anteAt_mem_pos (.head _))
        (h1.weaken anteAt_weaken_pos1 fun _ h ↦ h) (h2.weaken anteAt_weaken_pos1 fun _ h ↦ h))
      (fun {t} ht ↦ refuted_repl_pos1 ht fun hA ↦ (t.holdsAtRoot_or A B).mpr (Or.inl hA))
      fun {t} ht ↦ refuted_repl_pos1 ht fun hB ↦ (t.holdsAtRoot_or A B).mpr (Or.inr hB)
  | .imp A B :: pos', neg, ap, an, bp, bn, hsub =>
    (searchLocalAux p allBoxes hall pos' (A :: neg) ap an bp bn
      (allSub_pos_to_neg hsub IsSubformula.of_imp_left)).branch
      (fun _ ↦ searchLocalAux p allBoxes hall (B :: pos') neg ap an bp bn
        (allSub_repl_pos1 hsub IsSubformula.of_imp_right))
      (fun h1 h2 ↦ .impL (x := 0) (A := A) (B := B) (anteAt_mem_pos (.head _))
        (h1.weaken anteAt_weaken_pos (consAt_weaken_neg1 fun _ h ↦ h))
        (h2.weaken anteAt_weaken_pos1 fun _ h ↦ h))
      (fun {t} ht ↦ refuted_pos_from_neg ht fun hnA ↦
        (t.holdsAtRoot_imp A B).mpr fun hA ↦ absurd hA hnA)
      fun {t} ht ↦ refuted_repl_pos1 ht fun hB ↦ (t.holdsAtRoot_imp A B).mpr fun _ ↦ hB
  | .iff A B :: pos', neg, ap, an, bp, bn, hsub =>
    have hsub1 := allSub_repl_pos2 hsub IsSubformula.of_iff_left IsSubformula.of_iff_right
    have hsub2 : LocalState.AllSubOf p ⟨pos', A :: B :: neg, ap, an, bp, bn⟩ :=
      { hsub with pos := forall_tail hsub.pos
                  neg := forall_cons2 (hsub.pos _ (.head _)).of_iff_left
                    (hsub.pos _ (.head _)).of_iff_right hsub.neg }
    (searchLocalAux p allBoxes hall (A :: B :: pos') neg ap an bp bn hsub1).branch
      (fun _ ↦ searchLocalAux p allBoxes hall pos' (A :: B :: neg) ap an bp bn hsub2)
      (fun h1 h2 ↦ .iffL (x := 0) (A := A) (B := B) (anteAt_mem_pos (.head _))
        (h1.weaken anteAt_weaken_pos2 fun _ h ↦ h)
        (h2.weaken anteAt_weaken_pos (consAt_weaken_neg2 fun _ h ↦ h)))
      (fun {t} ht ↦ refuted_repl_pos2 ht fun hA hB ↦
        (t.holdsAtRoot_iff A B).mpr ⟨fun _ ↦ hB, fun _ ↦ hA⟩)
      fun {t} ht ↦
        { ht with
          pos := forall_cons ((t.holdsAtRoot_iff A B).mpr
              ⟨fun hA ↦ absurd hA (ht.neg A (.head _)),
               fun hB ↦ absurd hB (ht.neg B (.tail _ (.head _)))⟩) ht.pos
          neg := forall_tail (forall_tail ht.neg) }
  | .box A :: pos', neg, ap, an, bp, bn, hsub =>
    if hmem : A ∈ bp then
      (searchLocalAux p allBoxes hall pos' neg ap an bp bn (allSub_tail_pos hsub)).map
        (·.weaken anteAt_weaken_pos fun _ h ↦ h) fun ht ↦ refuted_cons_pos ht (ht.boxesPos A hmem)
    else
      have _hdec : countUnseenBoxes allBoxes (A :: bp) < countUnseenBoxes allBoxes bp :=
        countUnseenBoxes_lt_of_mem (hall A (hsub.pos (.box A) (.head _))) hmem
      have hsub' : LocalState.AllSubOf p ⟨pos', neg, ap, an, A :: bp, bn⟩ :=
        { hsub with pos := forall_tail hsub.pos
                    boxesPos := forall_cons (hsub.pos (.box A) (.head _)) hsub.boxesPos }
      (searchLocalAux p allBoxes hall pos' neg ap an (A :: bp) bn hsub').map
        (·.weaken anteAt_weaken_box fun _ h ↦ h) fun ht ↦
          { ht with pos := forall_cons (ht.boxesPos A (.head _)) ht.pos
                    boxesPos := forall_tail ht.boxesPos }
  | [], .false :: neg', ap, an, bp, bn, hsub =>
    (searchLocalAux p allBoxes hall [] neg' ap an bp bn (allSub_tail_neg hsub)).map
      (·.weaken (fun _ h ↦ h) consAt_weaken_neg) fun {t} ht ↦
        refuted_cons_neg ht t.holdsAtRoot_false
  | [], .true :: _, _, _, _, _, _ => .closed (.trueR (x := 0) (consAt_mem_neg (.head _)))
  | [], .atom s :: neg', ap, an, bp, bn, hsub =>
    (searchLocalAux p allBoxes hall [] neg' ap (s :: an) bp bn (allSub_tail_neg hsub)).map
      (·.weaken (fun _ h ↦ h) consAt_weaken_atom) fun ht ↦
        { ht with pos := forall_nil, neg := forall_cons (ht.atomsNeg s (.head _)) ht.neg
                  atomsNeg := forall_tail ht.atomsNeg }
  | [], .not A :: neg', ap, an, bp, bn, hsub =>
    have hsub' : LocalState.AllSubOf p ⟨[A], neg', ap, an, bp, bn⟩ :=
      { hsub with pos := forall_cons (hsub.neg (.not A) (.head _)).of_not forall_nil
                  neg := forall_tail hsub.neg }
    (searchLocalAux p allBoxes hall [A] neg' ap an bp bn hsub').map
      (fun h ↦ .notR (x := 0) (A := A) (consAt_mem_neg (.head _))
        (h.weaken anteAt_weaken_singleton consAt_weaken_neg))
      fun {t} ht ↦
        { ht with pos := forall_nil
                  neg := forall_cons
                    (fun hn ↦ ((t.holdsAtRoot_not A).mp hn) (ht.pos A (.head _))) ht.neg }
  | [], .and A B :: neg', ap, an, bp, bn, hsub =>
    (searchLocalAux p allBoxes hall [] (A :: neg') ap an bp bn
      (allSub_repl_neg1 hsub IsSubformula.of_and_left)).branch
      (fun _ ↦ searchLocalAux p allBoxes hall [] (B :: neg') ap an bp bn
        (allSub_repl_neg1 hsub IsSubformula.of_and_right))
      (fun h1 h2 ↦ .andR (x := 0) (A := A) (B := B) (consAt_mem_neg (.head _))
        (h1.weaken (fun _ h ↦ h) (consAt_weaken_neg1 fun _ ↦ .tail _))
        (h2.weaken (fun _ h ↦ h) (consAt_weaken_neg1 fun _ ↦ .tail _)))
      (fun {t} ht ↦ refuted_repl_neg1 ht fun hnA hAB ↦ hnA ((t.holdsAtRoot_and A B).mp hAB).1)
      fun {t} ht ↦ refuted_repl_neg1 ht fun hnB hAB ↦ hnB ((t.holdsAtRoot_and A B).mp hAB).2
  | [], .or A B :: neg', ap, an, bp, bn, hsub =>
    have hsub' : LocalState.AllSubOf p ⟨[], A :: B :: neg', ap, an, bp, bn⟩ :=
      { hsub with pos := forall_nil
                  neg := forall_cons2 (hsub.neg (.or A B) (.head _)).of_or_left
                    (hsub.neg (.or A B) (.head _)).of_or_right (forall_tail hsub.neg) }
    (searchLocalAux p allBoxes hall [] (A :: B :: neg') ap an bp bn hsub').map
      (fun h ↦ .orR (x := 0) (A := A) (B := B) (consAt_mem_neg (.head _))
        (h.weaken (fun _ h ↦ h) (consAt_weaken_neg2 fun _ ↦ .tail _)))
      fun {t} ht ↦
        { ht with pos := forall_nil
                  neg := forall_cons (fun hAB ↦ ((t.holdsAtRoot_or A B).mp hAB).elim
                      (ht.neg A (.head _)) (ht.neg B (.tail _ (.head _))))
                    (forall_tail (forall_tail ht.neg)) }
  | [], .imp A B :: neg', ap, an, bp, bn, hsub =>
    (searchLocalAux p allBoxes hall [A] (B :: neg') ap an bp bn
      (allSub_pos1_neg1 hsub IsSubformula.of_imp_left IsSubformula.of_imp_right)).map
      (fun h ↦ .impR (x := 0) (A := A) (B := B) (consAt_mem_neg (.head _))
        (h.weaken anteAt_weaken_singleton (consAt_weaken_neg1 fun _ ↦ .tail _)))
      fun {t} ht ↦ refuted_pos1_neg1 ht fun hA hnB hAB ↦ hnB ((t.holdsAtRoot_imp A B).mp hAB hA)
  | [], .iff A B :: neg', ap, an, bp, bn, hsub =>
    (searchLocalAux p allBoxes hall [A] (B :: neg') ap an bp bn
      (allSub_pos1_neg1 hsub IsSubformula.of_iff_left IsSubformula.of_iff_right)).branch
      (fun _ ↦ searchLocalAux p allBoxes hall [B] (A :: neg') ap an bp bn
        (allSub_pos1_neg1 hsub IsSubformula.of_iff_right IsSubformula.of_iff_left))
      (fun h1 h2 ↦ .iffR (x := 0) (A := A) (B := B) (consAt_mem_neg (.head _))
        (h1.weaken anteAt_weaken_singleton (consAt_weaken_neg1 fun _ ↦ .tail _))
        (h2.weaken anteAt_weaken_singleton (consAt_weaken_neg1 fun _ ↦ .tail _)))
      (fun {t} ht ↦ refuted_pos1_neg1 ht fun hA hnB hAB ↦
        hnB (((t.holdsAtRoot_iff A B).mp hAB).mp hA))
      fun {t} ht ↦ refuted_pos1_neg1 ht fun hB hnA hAB ↦
        hnA (((t.holdsAtRoot_iff A B).mp hAB).mpr hB)
  | [], .box A :: neg', ap, an, bp, bn, hsub =>
    have hsub' : LocalState.AllSubOf p ⟨[], neg', ap, an, bp, A :: bn⟩ :=
      { hsub with pos := forall_nil, neg := forall_tail hsub.neg
                  boxesNeg := forall_cons (hsub.neg (.box A) (.head _)) hsub.boxesNeg }
    (searchLocalAux p allBoxes hall [] neg' ap an bp (A :: bn) hsub').map
      (·.weaken (fun _ h ↦ h) consAt_weaken_box) fun ht ↦
        { ht with pos := forall_nil, neg := forall_cons (ht.boxesNeg A (.head _)) ht.neg
                  boxesNeg := forall_tail ht.boxesNeg }
  | [], [], ap, an, bp, bn, hsub =>
    match hfa : findConflict ap an with
    | some _ =>
      have ⟨hsP, hsN⟩ := mem_find?_contains hfa
      .closed (.initAtom (anteAt_mem_atom hsP) (consAt_mem_atom hsN))
    | none =>
      match hfb : findBoxConflict bp bn with
      | some _ =>
        have ⟨hBP, hBN⟩ := mem_find?_contains hfb
        .closed (G3KGLDeriv.init (anteAt_mem_box hBP) (consAt_mem_box hBN))
      | none =>
        searchLocalNeg p allBoxes hall ap an bp bn hsub
          (fun _ hs ↦ not_mem_find?_contains_none hfa hs)
          (fun A hA hP ↦ not_mem_find?_contains_none hfb hP hA)
          (sortBoxes bn) (fun _ h ↦ mem_sortBoxes_iff.mp h) []
          (fun _ h ↦ False.elim (List.not_mem_nil h))
          (fun A hA hAnot ↦ False.elim (hAnot (mem_sortBoxes_iff.mpr hA)))
termination_by pos neg _ _ boxesPos boxesNeg _ =>
  (countUnseenBoxes allBoxes boxesPos, propMeasureLists pos neg, boxesNeg.length + 1)
decreasing_by
  all_goals
    simp only [propMeasureLists, size_false, size_true, size_atom, size_not, size_and, size_or,
      size_imp, size_iff, size_box, length_sortBoxes, List.map_cons, List.sum_cons,
      List.map_nil, List.sum_nil] at *
  all_goals
    first
    | exact Prod.Lex.left _ _ _hdec
    | exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
    | exact Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_succ_self _))

private def searchLocalNeg (p : GLForm) (allBoxes : List GLForm)
    (hall : ∀ A, IsSubformula (.box A) p → A ∈ allBoxes)
    (atomsPos atomsNeg : List String) (boxesPos boxesNeg : List GLForm)
    (hsub : LocalState.AllSubOf p ⟨[], [], atomsPos, atomsNeg, boxesPos, boxesNeg⟩)
    (hno_atom : ∀ s ∈ atomsPos, s ∉ atomsNeg) (hno_box : ∀ A ∈ boxesNeg, A ∉ boxesPos) :
    (rem : List GLForm) → (∀ A ∈ rem, A ∈ boxesNeg) → (acc : List FiniteTree) →
    (∀ c ∈ acc, ∀ B ∈ boxesPos, c.HoldsAtRoot B ∧ c.HoldsAtRoot (.box B)) →
    (∀ A ∈ boxesNeg, A ∉ rem → ∃ c ∈ acc, c.HoldsAtRoot (.box A) ∧ ¬ c.HoldsAtRoot A) →
    LocalOutcome ⟨[], [], atomsPos, atomsNeg, boxesPos, boxesNeg⟩
  | [], _, acc, hacc, hacc_witness =>
    .openModel (.node (fun s ↦ atomsPos.contains s) acc)
      { pos := forall_nil
        atomsPos := fun s hs ↦ by simpa using hs
        boxesPos := fun B hB ↦ (FiniteTree.holdsAtRoot_box_iff _ _ _).mpr
          fun c hc ↦ hacc c hc B hB
        neg := forall_nil
        atomsNeg := fun s hs ↦ by simpa using fun hsp ↦ hno_atom s hsp hs
        boxesNeg := fun A hA hallc ↦ by
          rw [FiniteTree.holdsAtRoot_box_iff] at hallc
          obtain ⟨c, hc, _, hcn⟩ := hacc_witness A hA (fun h ↦ List.not_mem_nil h)
          exact hcn (hallc c hc).1 }
  | A :: rest, hrem, acc, hacc, hacc_witness =>
    have hA_neg : A ∈ boxesNeg := hrem A (.head _)
    have hA_not_pos : A ∉ boxesPos := hno_box A hA_neg
    have hA_sub : IsSubformula (.box A) p := hsub.boxesNeg A hA_neg
    have _hdec : countUnseenBoxes allBoxes (A :: boxesPos) <
        countUnseenBoxes allBoxes boxesPos :=
      countUnseenBoxes_lt_of_mem (hall A hA_sub) hA_not_pos
    have hchild_sub : LocalState.AllSubOf p ⟨boxesPos, [A], [], [], A :: boxesPos, []⟩ :=
      { pos := fun B hB ↦ (hsub.boxesPos B hB).of_box
        neg := forall_cons hA_sub.of_box forall_nil
        boxesPos := forall_cons hA_sub hsub.boxesPos
        boxesNeg := forall_nil }
    match searchLocalAux p allBoxes hall boxesPos [A] [] [] (A :: boxesPos) [] hchild_sub with
    | .closed hchild =>
      .closed (liftChildDeriv (fun _ hB ↦ anteAt_mem_box hB) (consAt_mem_box hA_neg)
        (hchild.weaken anteAt_weaken_child consAt_weaken_child))
    | .openModel c hc =>
      searchLocalNeg p allBoxes hall atomsPos atomsNeg boxesPos boxesNeg hsub hno_atom hno_box
        rest (fun B hB ↦ hrem B (.tail _ hB)) (c :: acc)
        (forall_cons (fun B hB ↦ ⟨hc.pos B hB, hc.boxesPos B (.tail _ hB)⟩) hacc)
        (fun B hB hBnot ↦ by
          by_cases hBA : B = A
          · subst hBA; exact ⟨c, .head _, hc.boxesPos B (.head _), hc.neg B (.head _)⟩
          · have hBnot_rem : B ∉ A :: rest := fun hm ↦ (List.mem_cons.mp hm).elim hBA hBnot
            obtain ⟨t, htacc, h1, h2⟩ := hacc_witness B hB hBnot_rem
            exact ⟨t, .tail _ htacc, h1, h2⟩)
termination_by rem _ _ _ _ => (countUnseenBoxes allBoxes boxesPos, 0, rem.length)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ _hdec
    | exact Prod.Lex.right _ (Prod.Lex.right _ (by simp))
end

/-! ### Certified Decision Procedure, Adequacy, and Decidability -/

/-- Result of the certified $\mathsf{G3KGL}$ decision procedure (`GL_TAC` / `GL_RULE`): for any
modal formula `p`, either a closed derivation `G3KGLDeriv [] [⟨0, p⟩]` or a finite `IsITF`
tree countermodel falsifying `p`. -/
inductive G3KGLDecision (p : GLForm) : Type
  /-- Proof search closed all branches, producing a $\mathsf{G3KGL}$ derivation of `⇒ 0 : p`. -/
  | proved (deriv : G3KGLDeriv [] [⟨0, p⟩]) : G3KGLDecision p
  /-- Proof search stopped on an open branch, producing a finite `IsITF` tree countermodel
  falsifying `p`. -/
  | refuted (countermodel : G3KGLCountermodel p) : G3KGLDecision p

/-- **Certified Decision Procedure for $\mathbb{GL}$** (`g3kglDecide`): runs terminating
root-first $\mathsf{G3KGL}$ proof search on `p` and returns either a certified derivation
`G3KGLDeriv [] [⟨0, p⟩]` or a finite `IsITF` countermodel falsifying `p`. -/
def g3kglDecide (p : GLForm) : G3KGLDecision p :=
  have hsub : LocalState.AllSubOf p ⟨[], [p], [], [], [], []⟩ :=
    { pos := forall_nil, neg := forall_cons (isSubformula_refl p) forall_nil
      boxesPos := forall_nil, boxesNeg := forall_nil }
  match searchLocalAux p (boxBodies p) (fun _ hA ↦ mem_boxBodies_iff.mpr hA)
      [] [p] [] [] [] [] hsub with
  | .closed h =>
    .proved (h.weaken (fun _ hit ↦ by simp [LocalState.anteAt] at hit)
      (fun _ hlf ↦ by simpa [LocalState.consAt] using hlf))
  | .openModel t ht => .refuted ⟨t, ht.neg p (.head _)⟩

/-- **Adequacy of $\mathsf{G3KGL}$** (`g3kgl_iff_glProves`): for every modal formula `p`,
$\mathsf{G3KGL} \vdash (\Rightarrow 0 : p)$ if and only if $\mathbb{GL} \vdash p$. -/
theorem g3kgl_iff_glProves (p : GLForm) : G3KGLDeriv [] [⟨0, p⟩] ↔ GLProves p := by
  refine ⟨glProves_of_g3kglDeriv, fun hprov ↦ ?_⟩
  cases h : g3kglDecide p with
  | proved d => exact d
  | refuted M => exact False.elim (M.not_glProves hprov)

/-- **Decidability of $\mathbb{GL}$** (`instDecidablePredGLProves`): derivability in $\mathbb{GL}$
is algorithmically decidable via `g3kglDecide`. -/
instance instDecidablePredGLProves : DecidablePred GLProves := fun p ↦
  match g3kglDecide p with
  | .proved d => isTrue (glProves_of_g3kglDeriv d)
  | .refuted M => isFalse M.not_glProves

/-- Concrete sanity check on `g3kglDecide` and `instDecidablePredGLProves`: `.imp .false .false`
is certified as provable (`decide` evaluates to `Bool.true`) while `.atom "p"` is certified as
refuted (`decide` evaluates to `Bool.false`). -/
theorem exists_g3kglDecision_proved_and_refuted :
    (∃ d, g3kglDecide (.imp .false .false) = .proved d) ∧
    (∃ M, g3kglDecide (.atom "p") = .refuted M) ∧
    decide (GLProves (.imp .false .false)) = Bool.true ∧
    decide (GLProves (.atom "p")) = Bool.false := by
  have hprov : GLProves (.imp .false .false) :=
    glProves_of_g3kglDeriv (.impR (x := 0) (A := .false) (B := .false)
      (.head _) (.falseL (.head _)))
  have href : ¬ GLProves (.atom "p") :=
    (G3KGLCountermodel.mk (.node (fun _ ↦ Bool.false) []) (by simp)).not_glProves
  refine ⟨?_, ?_, decide_eq_true hprov, decide_eq_false href⟩
  · cases hd : g3kglDecide (.imp .false .false) with
    | proved d => exact ⟨d, rfl⟩
    | refuted M => exact False.elim (M.not_glProves hprov)
  · cases hm : g3kglDecide (.atom "p") with
    | proved d => exact False.elim (href (glProves_of_g3kglDeriv d))
    | refuted M => exact ⟨M, rfl⟩

end Papers.arxiv_2205_03659.GLForm
