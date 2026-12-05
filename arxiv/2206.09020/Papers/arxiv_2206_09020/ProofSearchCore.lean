module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Lyon, Jonas Karge, "Uniform and Modular
   Sequent Systems for Description Logics", arXiv:2206.09020 (v1),
   https://arxiv.org/abs/2206.09020v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09020.Syntax
public import Papers.arxiv_2206_09020.Calculus

import Mathlib.Data.Fintype.EquivFin

/-!
# Proof-Search Tree Nodes, Fresh Selection, and Step Combinators for `G3ALC*`

Core deterministic proof-search infrastructure for the repaired sequent calculus `G3ALC*`:
deterministic fresh individual selection (`chooseFresh`, `chooseFreshTuple`, `chooseFreshPair`),
`SearchNode` with root seeding (`rootSearchNode`) and axiom closure checking (`IsClosedNode`),
branch-folding combinators (`foldBranch`) with deletion-count invariants, finite tuple and
replacement enumerations (`allTuples`, `ltPairs`, `roleTargets`, `optReplList`,
`atomicReplacements`), deletion phase tags (`delPhase*`), and unified `StepPres` / `ValidStep`
builders (`validStep_const`, `validStep_builder`, `validStep_full`, `validStep_del*`).

## Source correspondence

- `appendix.tex` (lines 73–90): deterministic proof-search
  representation, fresh individual choice, and step-preservation invariants.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

/-! ### Deterministic Fresh Individual Selection -/

section FreshIndividuals

variable {Ind : Type u₃} [DecidableEq Ind] [Infinite Ind]

omit [DecidableEq Ind] in
private lemma exists_natEmbedding_notMem (used : Finset Ind) :
    ∃ n : ℕ, Infinite.natEmbedding Ind n ∉ used := by
  by_contra h; push Not at h
  exact not_injective_infinite_finite _ (fun n m hab => (Infinite.natEmbedding Ind).injective
    (congrArg Subtype.val (hab : (⟨Infinite.natEmbedding Ind n, h n⟩ : used) = ⟨_, h m⟩)))

/-- Deterministically select a fresh individual outside `used`. -/
noncomputable def chooseFresh (used : Finset Ind) : Ind :=
  Infinite.natEmbedding Ind (Nat.find (exists_natEmbedding_notMem used))

lemma chooseFresh_notMem (used : Finset Ind) : chooseFresh used ∉ used :=
  Nat.find_spec (exists_natEmbedding_notMem used)

private noncomputable def freshState (used : Finset Ind) : ℕ → Ind × Finset Ind
  | 0 => let a := chooseFresh used; (a, insert a used)
  | k + 1 => let st := freshState used k; let a := chooseFresh st.2; (a, insert a st.2)

private lemma freshState_sub (used : Finset Ind) : ∀ k, used ⊆ (freshState used k).2
  | 0 => Finset.subset_insert _ _
  | k + 1 => (freshState_sub used k).trans (Finset.subset_insert _ _)

private lemma freshState_mono (used : Finset Ind) {i j : ℕ} (hij : i ≤ j) :
    (freshState used i).2 ⊆ (freshState used j).2 := by
  induction hij with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (Finset.subset_insert _ _)

private lemma freshState_fst_mem (used : Finset Ind) :
    ∀ k, (freshState used k).1 ∈ (freshState used k).2
  | 0 | _ + 1 => Finset.mem_insert_self _ _

private lemma freshState_notMem (used : Finset Ind) : ∀ k, (freshState used k).1 ∉ used
  | 0 => chooseFresh_notMem used
  | k + 1 => fun h => chooseFresh_notMem (freshState used k).2 (freshState_sub used k h)

private lemma freshState_lt_ne (used : Finset Ind) {i j : ℕ} (hij : i < j) :
    (freshState used i).1 ≠ (freshState used j).1 := by
  cases j with
  | zero => omega
  | succ k =>
    intro heq
    have hmem := freshState_mono used (Nat.lt_succ_iff.mp hij) (freshState_fst_mem used i)
    rw [heq] at hmem; exact chooseFresh_notMem (freshState used k).2 hmem

private lemma freshState_injective (used : Finset Ind) :
    Function.Injective (fun k => (freshState used k).1) := fun _ _ hij =>
  (lt_trichotomy _ _).elim (fun h => (freshState_lt_ne used h hij).elim)
    (fun h => h.elim id (fun h => (freshState_lt_ne used h hij.symm).elim))

/-- Deterministically select an injective `m`-tuple of fresh individuals outside `used`. -/
noncomputable def chooseFreshTuple (used : Finset Ind) (m : ℕ) : Fin m → Ind :=
  fun i => (freshState used i.1).1

lemma chooseFreshTuple_injective (used : Finset Ind) (m : ℕ) :
    Function.Injective (chooseFreshTuple used m) :=
  fun _ _ hij => Fin.ext (freshState_injective used hij)

lemma chooseFreshTuple_notMem (used : Finset Ind) (m : ℕ) (i : Fin m) :
    chooseFreshTuple used m i ∉ used := freshState_notMem used i.1

/-- Deterministically select a pair of distinct fresh individuals outside `used`. -/
noncomputable def chooseFreshPair (used : Finset Ind) : Ind × Ind :=
  ((freshState used 0).1, (freshState used 1).1)

lemma chooseFreshPair_ne (used : Finset Ind) :
    (chooseFreshPair used).1 ≠ (chooseFreshPair used).2 := freshState_lt_ne used (by omega)

lemma chooseFreshPair_fst_notMem (used : Finset Ind) : (chooseFreshPair used).1 ∉ used :=
  freshState_notMem used 0

lemma chooseFreshPair_snd_notMem (used : Finset Ind) : (chooseFreshPair used).2 ∉ used :=
  freshState_notMem used 1

end FreshIndividuals

/-! ### Search Nodes, Root Seeding, and Closed-Axiom Checks -/

/-- Node in the deterministic proof-search tree carrying a list-backed sequent and the monotonic
finite set of individuals encountered on the path from the root. -/
@[ext]
structure SearchNode (CName : Type u₁) (RName : Type u₂) (Ind : Type u₃)
    (RelSym : Type u₄) : Type (max u₁ u₂ u₃ u₄) where
  /-- Current list-backed sequent. -/
  seq : ListSequent CName RName Ind RelSym
  /-- Monotonic finite set of individuals encountered so far. -/
  seen : Finset Ind
  deriving DecidableEq

section RootAndClosed

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}

lemma toSequent_eq (ls : ListSequent CName RName Ind RelSym) :
    ls.toSequent = ⟨↑ls.antEF, ↑ls.antIF, ↑ls.conIF, ↑ls.conEF⟩ := by ext <;> simp

lemma allowedIn_iff {cfg : CalcSpec RelSym} (ls : ListSequent CName RName Ind RelSym) :
    ls.toSequent.AllowedIn cfg ↔
      (∀ F ∈ ls.antEF, F.AllowedIn cfg) ∧ (∀ X ∈ ls.antIF, X.AllowedIn cfg) ∧
      (∀ X ∈ ls.conIF, X.AllowedIn cfg) ∧ (∀ F ∈ ls.conEF, F.AllowedIn cfg) :=
  ⟨fun h => ⟨fun F hF => h.antEF_ok F (by simpa using hF),
      fun X hX => h.antIF_ok X (by simpa using hX),
      fun X hX => h.conIF_ok X (by simpa using hX),
      fun F hF => h.conEF_ok F (by simpa using hF)⟩,
   fun ⟨h1, h2, h3, h4⟩ => ⟨fun F hF => h1 F (by simpa using hF),
      fun X hX => h2 X (by simpa using hX),
      fun X hX => h3 X (by simpa using hX), fun F hF => h4 F (by simpa using hF)⟩⟩

section
variable [DecidableEq Ind] [Infinite Ind]

/-- Root search node for `s₀`, seeding a fresh top formula `a₀ : ⊤` in `antIF` so the branch
individual domain is nonempty even when `s₀` contains no individuals. -/
noncomputable def rootSearchNode (s₀ : ListSequent CName RName Ind RelSym) :
    SearchNode CName RName Ind RelSym :=
  let a₀ := chooseFresh (indsSequent s₀.toSequent)
  { seq := ⟨s₀.antEF, ⟨a₀, .top⟩ :: s₀.antIF, s₀.conIF, s₀.conEF⟩
    seen := insert a₀ (indsSequent s₀.toSequent) }

@[simp] lemma rootSearchNode_antEF (s₀ : ListSequent CName RName Ind RelSym) :
    (rootSearchNode s₀).seq.antEF = s₀.antEF := by unfold rootSearchNode; rfl
@[simp] lemma rootSearchNode_antIF (s₀ : ListSequent CName RName Ind RelSym) :
    (rootSearchNode s₀).seq.antIF =
      ⟨chooseFresh (indsSequent s₀.toSequent), .top⟩ :: s₀.antIF := by unfold rootSearchNode; rfl
@[simp] lemma rootSearchNode_conIF (s₀ : ListSequent CName RName Ind RelSym) :
    (rootSearchNode s₀).seq.conIF = s₀.conIF := by unfold rootSearchNode; rfl
@[simp] lemma rootSearchNode_conEF (s₀ : ListSequent CName RName Ind RelSym) :
    (rootSearchNode s₀).seq.conEF = s₀.conEF := by unfold rootSearchNode; rfl
@[simp] lemma rootSearchNode_seen (s₀ : ListSequent CName RName Ind RelSym) :
    (rootSearchNode s₀).seen = insert (chooseFresh (indsSequent s₀.toSequent))
      (indsSequent s₀.toSequent) := by unfold rootSearchNode; rfl

lemma rootSearchNode_mem_antIF_of_mem {s₀ : ListSequent CName RName Ind RelSym}
    {X : IntFormula CName RName Ind} (hX : X ∈ s₀.antIF) :
    X ∈ (rootSearchNode s₀).seq.antIF := by unfold rootSearchNode; exact List.mem_cons_of_mem _ hX
lemma rootSearchNode_inds_sub_seen (s₀ : ListSequent CName RName Ind RelSym) :
    indsSequent s₀.toSequent ⊆ (rootSearchNode s₀).seen := by
  unfold rootSearchNode; exact Finset.subset_insert _ _
lemma rootSearchNode_seen_nonempty (s₀ : ListSequent CName RName Ind RelSym) :
    (rootSearchNode s₀).seen.Nonempty := by
  unfold rootSearchNode; exact ⟨_, Finset.mem_insert_self _ _⟩

lemma rootSearchNode_inds_sub (s₀ : ListSequent CName RName Ind RelSym) :
    indsSequent (rootSearchNode s₀).seq.toSequent ⊆ (rootSearchNode s₀).seen := by
  intro x hx; unfold rootSearchNode at hx; rw [toSequent_eq, mem_indsSequent_iff] at hx
  rw [rootSearchNode_seen]
  rcases hx with ⟨F, hF, hxF⟩ | ⟨X, hX, hxX⟩ | ⟨X, hX, hxX⟩ | ⟨F, hF, hxF⟩
  · exact Finset.mem_insert_of_mem (mem_indsSequent_iff.mpr (.inl ⟨F, by simpa using hF, hxF⟩))
  · rcases List.mem_cons.mp (by simpa using hX) with rfl | hX
    · simp only [indsIF_def, indsConcept_top, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hxX; subst hxX; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (mem_indsSequent_iff.mpr (.inr (.inl ⟨X, by simpa using hX, hxX⟩)))
  · exact Finset.mem_insert_of_mem
      (mem_indsSequent_iff.mpr (.inr (.inr (.inl ⟨X, by simpa using hX, hxX⟩))))
  · exact Finset.mem_insert_of_mem
      (mem_indsSequent_iff.mpr (.inr (.inr (.inr ⟨F, by simpa using hF, hxF⟩))))

lemma rootSearchNode_derivable {cfg : CalcSpec RelSym} {s₀ : ListSequent CName RName Ind RelSym}
    (hd : Derivable cfg (rootSearchNode s₀).seq.toSequent) : Derivable cfg s₀.toSequent := by
  unfold rootSearchNode at hd; rw [derivable_def] at hd ⊢
  rcases hd with ⟨d⟩; rw [toSequent_eq] at d ⊢; exact ⟨Deriv.topl d⟩

lemma rootSearchNode_allowedIn {cfg : CalcSpec RelSym} {s₀ : ListSequent CName RName Ind RelSym}
    (h : s₀.toSequent.AllowedIn cfg) : (rootSearchNode s₀).seq.toSequent.AllowedIn cfg := by
  rw [allowedIn_iff] at h ⊢
  refine ⟨by rw [rootSearchNode_antEF]; exact h.1, fun X hX => ?_,
    by rw [rootSearchNode_conIF]; exact h.2.2.1, by rw [rootSearchNode_conEF]; exact h.2.2.2⟩
  unfold rootSearchNode at hX
  rcases List.mem_cons.mp hX with rfl | hX
  · simp
  · exact h.2.1 X hX

end

/-- Check whether any of the eight initial axiom rules (`idc`, `idrRole`, `idrEq`, `botl`,
`topr`, `nomrii`, `eqr`, `univr`) closes the node `n`. -/
def IsClosedNode [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind] [DecidableEq RelSym]
    (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) : Bool :=
  let s := n.seq
  (s.antIF.any fun x => match x with
    | ⟨a, .atom C⟩ => ⟨a, .atom C⟩ ∈ s.conIF | ⟨_, .bot⟩ => true | _ => false) ||
  (s.conIF.any fun x => match x with
    | ⟨_, .top⟩ => true | ⟨b, .nominal b'⟩ => cfg.hasNom && b == b' | _ => false) ||
  (s.antEF.any fun f => match f with
    | .role r a b => .role r a b ∈ s.conEF
    | .eq a b => cfg.hasEq && (.eq a b ∈ s.conEF) | _ => false) ||
  (s.conEF.any fun f => match f with
    | .eq a b => cfg.hasEq && (a == b) | .role .univ _ _ => cfg.hasUniv | _ => false)

lemma IsClosedNode_def [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] (cfg : CalcSpec RelSym) (n : SearchNode CName RName Ind RelSym) :
    IsClosedNode cfg n =
      ((n.seq.antIF.any fun x => match x with
        | ⟨a, .atom C⟩ => ⟨a, .atom C⟩ ∈ n.seq.conIF | ⟨_, .bot⟩ => true | _ => false) ||
      (n.seq.conIF.any fun x => match x with
        | ⟨_, .top⟩ => true | ⟨b, .nominal b'⟩ => cfg.hasNom && b == b' | _ => false) ||
      (n.seq.antEF.any fun f => match f with
        | .role r a b => .role r a b ∈ n.seq.conEF
        | .eq a b => cfg.hasEq && (.eq a b ∈ n.seq.conEF) | _ => false) ||
      (n.seq.conEF.any fun f => match f with
        | .eq a b => cfg.hasEq && (a == b) | .role .univ _ _ => cfg.hasUniv | _ => false)) := by
  unfold IsClosedNode; rfl

lemma IsClosedNode_derivable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] {cfg : CalcSpec RelSym} {n : SearchNode CName RName Ind RelSym}
    (hc : IsClosedNode cfg n = true) : Derivable cfg n.seq.toSequent := by
  unfold IsClosedNode at hc; simp only [Bool.or_eq_true, List.any_eq_true] at hc; rw [toSequent_eq]
  rcases hc with (((⟨x, hx, h⟩ | ⟨x, hx, h⟩) | ⟨f, hf, h⟩) | ⟨f, hf, h⟩)
  · rcases x with ⟨a, P⟩; cases P with
    | atom C => simp only [decide_eq_true_eq] at h
                exact (Deriv.idc (by simpa using hx) (by simpa using h)).toDerivable
    | bot => exact (Deriv.botl (by simpa using hx)).toDerivable
    | _ => simp at h
  · rcases x with ⟨b, P⟩; cases P with
    | top => exact (Deriv.topr (by simpa using hx)).toDerivable
    | nominal b' => simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨hn, rfl⟩
                    exact (Deriv.nomrii hn (by simpa using hx)).toDerivable
    | _ => simp at h
  · cases f with
    | role r a b => simp only [decide_eq_true_eq] at h
                    exact (Deriv.idrRole (by simpa using hf) (by simpa using h)).toDerivable
    | eq a b => simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                exact (Deriv.idrEq h.1 (by simpa using hf) (by simpa using h.2)).toDerivable
    | _ => simp at h
  · cases f with
    | eq a b => simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨he, rfl⟩
                exact (Deriv.eqr he (by simpa using hf)).toDerivable
    | role r a b => cases r with
      | univ => exact (Deriv.univr h (by simpa using hf)).toDerivable | _ => simp at h
    | _ => simp at h

end RootAndClosed

/-! ### Branch Folding, Tuple Enumeration, and Unified Step Invariants -/

section Combinators

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}

/-- Expand a frontier `acc` sequentially over `items` using branching step `f`. -/
def foldBranch {α β : Type*} : List α → (α → β → List β) → List β → List β
  | [], _, acc => acc
  | x :: xs, f, acc => foldBranch xs f (acc.flatMap (f x))

@[simp] lemma foldBranch_nil {α β : Type*} (f : α → β → List β) (acc : List β) :
    foldBranch [] f acc = acc := by conv_lhs => unfold foldBranch; rfl

@[simp] lemma foldBranch_cons {α β : Type*} (x : α) (xs : List α) (f : α → β → List β)
    (acc : List β) : foldBranch (x :: xs) f acc = foldBranch xs f (acc.flatMap (f x)) := by
  conv_lhs => unfold foldBranch; rfl

private lemma foldBranch_preserves_suffix {α β : Type*} {f : α → β → List β}
    (Q : List α → β → Prop) (hQ : ∀ x xs b, Q (x :: xs) b → ∀ c ∈ f x b, Q xs c) :
    ∀ items acc, (∀ b ∈ acc, Q items b) → ∀ c ∈ foldBranch items f acc, Q [] c
  | [], _, hacc, c, hc => hacc c hc
  | x :: xs, acc, hacc, c, hc =>
    foldBranch_preserves_suffix Q hQ xs (acc.flatMap (f x))
      (fun _ hb' => let ⟨b, hb, hcb⟩ := List.mem_flatMap.mp hb'; hQ x xs b (hacc b hb) _ hcb)
      c hc

private lemma foldBranch_ensures_suffix {α β : Type*} {f : α → β → List β}
    (Inv P : List α → β → Prop)
    (hInv : ∀ x xs b, Inv (x :: xs) b → ∀ c ∈ f x b, Inv xs c)
    (hPres : ∀ x xs b, Inv (x :: xs) b → P (x :: xs) b → ∀ c ∈ f x b, P xs c)
    {x₀ : α} (hFire : ∀ xs b, Inv (x₀ :: xs) b → ∀ c ∈ f x₀ b, P xs c) :
    ∀ items acc, x₀ ∈ items → (∀ b ∈ acc, Inv items b) →
      ∀ c ∈ foldBranch items f acc, P [] c
  | [], _, hx₀, _, _, _ => (List.not_mem_nil hx₀).elim
  | y :: ys, acc, hx₀, hacc, c, hc => by
    simp only [foldBranch_cons] at hc
    rcases List.mem_cons.mp hx₀ with rfl | hmem
    · exact (foldBranch_preserves_suffix (fun rem b => Inv rem b ∧ P rem b)
        (fun x xs b ⟨hi, hp⟩ d hd => ⟨hInv x xs b hi d hd, hPres x xs b hi hp d hd⟩)
        ys (acc.flatMap (f x₀)) (fun _ hb' => let ⟨b, hb, hbb'⟩ := List.mem_flatMap.mp hb'
          ⟨hInv x₀ ys b (hacc b hb) _ hbb', hFire ys b (hacc b hb) _ hbb'⟩) c hc).2
    · exact foldBranch_ensures_suffix Inv P hInv hPres hFire ys (acc.flatMap (f y)) hmem
        (fun _ hb' => let ⟨b, hb, hbb'⟩ := List.mem_flatMap.mp hb'
          hInv y ys b (hacc b hb) _ hbb') c hc

lemma foldBranch_preserves {α β : Type*} {f : α → β → List β}
    (Q : β → Prop) : ∀ items acc, (∀ x ∈ items, ∀ b, Q b → ∀ c ∈ f x b, Q c) →
      (∀ b ∈ acc, Q b) → ∀ c ∈ foldBranch items f acc, Q c
  | [], _, _, hacc, c, hc => hacc c hc
  | x :: xs, acc, hQ, hacc, c, hc =>
    foldBranch_preserves Q xs (acc.flatMap (f x)) (fun y hy => hQ y (.tail _ hy))
      (fun _ hb' => let ⟨b, hb, hcb⟩ := List.mem_flatMap.mp hb'
        hQ x (.head _) b (hacc b hb) _ hcb) c hc

lemma foldBranch_ensures {α β : Type*} {f : α → β → List β}
    (Inv P : β → Prop)
    (hInv : ∀ x b, Inv b → ∀ c ∈ f x b, Inv c)
    (hPres : ∀ x b, Inv b → P b → ∀ c ∈ f x b, P c)
    {x₀ : α} (hFire : ∀ b, Inv b → ∀ c ∈ f x₀ b, P c) :
    ∀ items acc, x₀ ∈ items → (∀ b ∈ acc, Inv b) → ∀ c ∈ foldBranch items f acc, P c :=
  foldBranch_ensures_suffix (fun _ b => Inv b) (fun _ b => P b)
    (fun x _ b hb c hc => hInv x b hb c hc) (fun x _ b hi hp c hc => hPres x b hi hp c hc)
    (fun _ b hb c hc => hFire b hb c hc)

/-- Enumerate all `m`-tuples of elements drawn from `cands`. -/
def allTuples (cands : List Ind) : (m : ℕ) → List (Fin m → Ind)
  | 0 => [Fin.elim0]
  | m + 1 => cands.flatMap fun x => (allTuples cands m).map fun f => Fin.cases x f

@[simp] lemma mem_allTuples_iff (cands : List Ind) :
    ∀ {m : ℕ} (f : Fin m → Ind), f ∈ allTuples cands m ↔ ∀ i : Fin m, f i ∈ cands
  | 0, _ => by
    simp only [allTuples, List.mem_singleton]
    exact ⟨fun _ i => Fin.elim0 i, fun _ => funext fun i => Fin.elim0 i⟩
  | m + 1, f => by
    simp only [allTuples, List.mem_flatMap, List.mem_map]
    refine ⟨fun ⟨x, hx, g, hg, h⟩ i => h ▸ Fin.cases hx
      (fun j => (mem_allTuples_iff cands g).mp hg j) i, fun hf => ⟨f 0, hf 0, fun j => f j.succ,
      (mem_allTuples_iff cands _).mpr fun j => hf j.succ,
      funext fun i => Fin.cases rfl (fun _ => rfl) i⟩⟩

/-- Enumerate all strictly ordered index pairs `i < j` in `Fin m`. -/
def ltPairs (m : ℕ) : List {p : Fin m × Fin m // p.1 < p.2} :=
  (List.finRange m).flatMap fun i =>
    (List.finRange m).filterMap fun j => if h : i < j then some ⟨(i, j), h⟩ else none

lemma mem_ltPairs {m : ℕ} {i j : Fin m} (hij : i < j) : ⟨(i, j), hij⟩ ∈ ltPairs m :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_filterMap.mpr ⟨j, List.mem_finRange j, by simp [hij]⟩⟩

/-- List all `b` such that `.role r a b ∈ R`. -/
def roleTargets [DecidableEq RName] [DecidableEq Ind]
    (R : List (ExtFormula CName RName Ind RelSym)) (r : Role RName) (a : Ind) : List Ind :=
  R.filterMap fun | .role r' a' b => if r' = r ∧ a' = a then some b else none | _ => none

@[simp] lemma mem_roleTargets_iff [DecidableEq RName] [DecidableEq Ind]
    {R : List (ExtFormula CName RName Ind RelSym)} {r : Role RName} {a b : Ind} :
    b ∈ roleTargets R r a ↔ .role r a b ∈ R := by
  simp only [roleTargets, List.mem_filterMap]
  refine ⟨fun ⟨f, hf, h⟩ => ?_, fun hb => ⟨.role r a b, hb, by simp⟩⟩
  cases f with
  | role r' a' b' => simp only at h; split_ifs at h with heq; cases h; rcases heq with ⟨rfl, rfl⟩
                     exact hf
  | _ => simp at h

/-- Candidate single-coordinate replacements of `a` by `b` at `x`. -/
def optReplList [DecidableEq Ind] (a b x : Ind) : List Ind :=
  if x = a then [x, b] else [x]

@[simp] lemma mem_optReplList_iff [DecidableEq Ind] {a b x x' : Ind} :
    x' ∈ optReplList a b x ↔ OptRepl a b x x' := by
  rw [optReplList, optRepl_def]; split_ifs with h <;> simp [h]

/-- Enumerate all atomic equality-replacement results `F'` satisfying `ReplaceAtomicEF a b F F'`. -/
def atomicReplacements [DecidableEq Ind] (a b : Ind) :
    ExtFormula CName RName Ind RelSym → List (ExtFormula CName RName Ind RelSym)
  | .role r x y =>
    (optReplList a b x).flatMap fun x' => (optReplList a b y).map fun y' => .role r x' y'
  | .eq x y =>
    (optReplList a b x).flatMap fun x' => (optReplList a b y).map fun y' => .eq x' y'
  | _ => []

@[simp] lemma mem_atomicReplacements_iff [DecidableEq Ind] {a b : Ind}
    {F F' : ExtFormula CName RName Ind RelSym} :
    F' ∈ atomicReplacements a b F ↔ ReplaceAtomicEF a b F F' := by
  constructor
  · intro h; cases F with
    | role r x y => simp only [atomicReplacements, List.mem_flatMap, List.mem_map,
        mem_optReplList_iff] at h; rcases h with ⟨x', hx', y', hy', rfl⟩; exact .role r hx' hy'
    | eq x y => simp only [atomicReplacements, List.mem_flatMap, List.mem_map,
        mem_optReplList_iff] at h; rcases h with ⟨x', hx', y', hy', rfl⟩; exact .eq hx' hy'
    | _ => simp [atomicReplacements] at h
  · intro h; cases h with
    | role r hx hy => simp only [atomicReplacements, List.mem_flatMap, List.mem_map,
        mem_optReplList_iff]; exact ⟨_, hx, _, hy, rfl⟩
    | eq hx hy => simp only [atomicReplacements, List.mem_flatMap, List.mem_map,
        mem_optReplList_iff]; exact ⟨_, hx, _, hy, rfl⟩

lemma atomicReplacements_allowedIn [DecidableEq Ind] {cfg : CalcSpec RelSym} {a b : Ind}
    {F F' : ExtFormula CName RName Ind RelSym} (hF : F.AllowedIn cfg)
    (hmem : F' ∈ atomicReplacements a b F) : F'.AllowedIn cfg := by
  rcases mem_atomicReplacements_iff.mp hmem with ⟨r, _, _⟩ | ⟨_, _⟩ <;> simpa using hF

/-- Phase index at which an antecedent external formula `F` may be deleted (`none` if preserved). -/
@[expose] def delPhaseAntEF : ExtFormula CName RName Ind RelSym → Option ℕ
  | .comp _ _ _ _ => some 14 | .ineq _ _ => some 37 | .negRole _ _ _ => some 39 | _ => none
lemma delPhaseAntEF_def (F : ExtFormula CName RName Ind RelSym) : delPhaseAntEF F = match F with
    | .comp _ _ _ _ => some 14 | .ineq _ _ => some 37 | .negRole _ _ _ => some 39
    | _ => none := by cases F <;> rfl

/-- Phase index at which an antecedent internal formula `x` may be deleted (`none` if preserved). -/
@[expose] def delPhaseAntIF (cfg : CalcSpec RelSym) (x : IntFormula CName RName Ind) :
    Option ℕ := match x.concept with
  | .neg _ => some 0 | .dis _ _ => some 2 | .con _ _ => some 4 | .ex _ _ => some 8
  | .atLeast _ _ _ => some (if cfg.hasQualNum then 27 else 31) | .self _ => some 42 | _ => none
lemma delPhaseAntIF_def (cfg : CalcSpec RelSym) (x : IntFormula CName RName Ind) :
    delPhaseAntIF cfg x = match x.concept with
      | .neg _ => some 0 | .dis _ _ => some 2 | .con _ _ => some 4 | .ex _ _ => some 8
      | .atLeast _ _ _ => some (if cfg.hasQualNum then 27 else 31)
      | .self _ => some 42 | _ => none := rfl

/-- Phase index at which a consequent internal formula `x` may be deleted (`none` if preserved). -/
@[expose] def delPhaseConIF (cfg : CalcSpec RelSym) (x : IntFormula CName RName Ind) :
    Option ℕ := match x.concept with
  | .neg _ => some 1 | .dis _ _ => some 3 | .con _ _ => some 5 | .all _ _ => some 11
  | .atMost _ _ _ => some (if cfg.hasQualNum then 26 else 30) | .self _ => some 43 | _ => none
lemma delPhaseConIF_def (cfg : CalcSpec RelSym) (x : IntFormula CName RName Ind) :
    delPhaseConIF cfg x = match x.concept with
      | .neg _ => some 1 | .dis _ _ => some 3 | .con _ _ => some 5 | .all _ _ => some 11
      | .atMost _ _ _ => some (if cfg.hasQualNum then 26 else 30)
      | .self _ => some 43 | _ => none := rfl

/-- Phase index at which a consequent external formula `F` may be deleted (`none` if preserved). -/
@[expose] def delPhaseConEF : ExtFormula CName RName Ind RelSym → Option ℕ
  | .gci _ _ => some 7 | .rra _ _ => some 13 | .cria _ _ => some 17
  | .ineq _ _ => some 38 | .negRole _ _ _ => some 40 | _ => none
lemma delPhaseConEF_def (F : ExtFormula CName RName Ind RelSym) : delPhaseConEF F = match F with
    | .gci _ _ => some 7 | .rra _ _ => some 13 | .cria _ _ => some 17
    | .ineq _ _ => some 38 | .negRole _ _ _ => some 40 | _ => none := by cases F <;> rfl

/-- Invariant preserved by a single proof-search step during phase `p`: `seen` grows monotonically
and every formula not deleted during phase `p` stays present in its sequent component. -/
structure StepPres (cfg : CalcSpec RelSym) (p : ℕ)
    (b c : SearchNode CName RName Ind RelSym) : Prop where
  /-- `seen` grows monotonically. -/
  seen_sub : b.seen ⊆ c.seen
  /-- Antecedent EFs not deleted in phase `p` are preserved. -/
  antEF_pres : ∀ F, delPhaseAntEF F ≠ some p → F ∈ b.seq.antEF → F ∈ c.seq.antEF
  /-- Antecedent IFs not deleted in phase `p` are preserved. -/
  antIF_pres : ∀ X, delPhaseAntIF cfg X ≠ some p → X ∈ b.seq.antIF → X ∈ c.seq.antIF
  /-- Consequent IFs not deleted in phase `p` are preserved. -/
  conIF_pres : ∀ X, delPhaseConIF cfg X ≠ some p → X ∈ b.seq.conIF → X ∈ c.seq.conIF
  /-- Consequent EFs not deleted in phase `p` are preserved. -/
  conEF_pres : ∀ F, delPhaseConEF F ≠ some p → F ∈ b.seq.conEF → F ∈ c.seq.conEF

lemma stepPres_refl (cfg : CalcSpec RelSym) (p : ℕ)
    (b : SearchNode CName RName Ind RelSym) : StepPres cfg p b b :=
  ⟨Finset.Subset.rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

lemma stepPres_trans {cfg : CalcSpec RelSym} {p : ℕ}
    {a b c : SearchNode CName RName Ind RelSym}
    (hab : StepPres cfg p a b) (hbc : StepPres cfg p b c) : StepPres cfg p a c :=
  ⟨hab.seen_sub.trans hbc.seen_sub, fun F hK hF => hbc.antEF_pres F hK (hab.antEF_pres F hK hF),
   fun X hK hX => hbc.antIF_pres X hK (hab.antIF_pres X hK hX),
   fun X hK hX => hbc.conIF_pres X hK (hab.conIF_pres X hK hX),
   fun F hK hF => hbc.conEF_pres F hK (hab.conEF_pres F hK hF)⟩

/-- Soundness and invariant contract for an atomic proof-search step `f` executed in phase `p`. -/
structure ValidStep [DecidableEq Ind] (cfg : CalcSpec RelSym) (p : ℕ)
    (f : SearchNode CName RName Ind RelSym → List (SearchNode CName RName Ind RelSym)) : Prop where
  /-- If all children are derivable, the parent is derivable. -/
  derivable : ∀ b, indsSequent b.seq.toSequent ⊆ b.seen →
    (∀ c ∈ f b, Derivable cfg c.seq.toSequent) → Derivable cfg b.seq.toSequent
  /-- Language restriction is preserved. -/
  allowed : ∀ b, cfg.IsWellFormed → b.seq.toSequent.AllowedIn cfg →
    ∀ c ∈ f b, c.seq.toSequent.AllowedIn cfg
  /-- All individuals occurring in a child sequent are tracked in its `seen` set. -/
  inds : ∀ b, indsSequent b.seq.toSequent ⊆ b.seen →
    ∀ c ∈ f b, indsSequent c.seq.toSequent ⊆ c.seen
  /-- Every child satisfies `StepPres cfg p b c`. -/
  pres : ∀ b c, c ∈ f b → StepPres cfg p b c

lemma foldBranch_validStep [DecidableEq Ind] {cfg : CalcSpec RelSym} {p : ℕ} {α : Type*}
    {items : List α}
    {step : α → SearchNode CName RName Ind RelSym → List (SearchNode CName RName Ind RelSym)}
    (hstep : ∀ x ∈ items, ValidStep cfg p (step x)) :
    ValidStep cfg p (fun b => foldBranch items step [b]) where
  derivable b hb hfin := by
    have hinv : ∀ acc, (∀ u ∈ acc, indsSequent u.seq.toSequent ⊆ u.seen) →
        (∀ c ∈ foldBranch items step acc, Derivable cfg c.seq.toSequent) →
        ∀ u ∈ acc, Derivable cfg u.seq.toSequent := by
      clear hb hfin b
      induction items with
      | nil => intro acc _ hc u hu; exact hc u hu
      | cons x xs ih =>
        intro acc hacc hc u hu; have hx := hstep x (.head _)
        have hflat := ih (fun y hy => hstep y (.tail _ hy)) (acc.flatMap (step x))
          (fun _ hv => let ⟨w, hw, hvw⟩ := List.mem_flatMap.mp hv; hx.inds w (hacc w hw) _ hvw)
          hc
        exact hx.derivable u (hacc u hu) fun _ hv => hflat _ (List.mem_flatMap.mpr ⟨u, hu, hv⟩)
    exact hinv [b] (by simpa using hb) hfin b (List.mem_singleton_self b)
  allowed b hwf hb c hc :=
    foldBranch_preserves (fun u => u.seq.toSequent.AllowedIn cfg) items [b]
      (fun x hx u hu v hv => (hstep x hx).allowed u hwf hu v hv) (by simpa using hb) c hc
  inds b hb c hc :=
    foldBranch_preserves (fun u => indsSequent u.seq.toSequent ⊆ u.seen) items [b]
      (fun x hx u hu v hv => (hstep x hx).inds u hu v hv) (by simpa using hb) c hc
  pres b c hc := by
    have hrel : ∀ acc, ∀ c ∈ foldBranch items step acc, ∃ u ∈ acc, StepPres cfg p u c := by
      clear hc b
      induction items with
      | nil => intro acc c hc; exact ⟨c, hc, stepPres_refl cfg p c⟩
      | cons x xs ih =>
        intro acc c hc
        obtain ⟨v, hv, hvc⟩ := ih (fun y hy => hstep y (.tail _ hy)) (acc.flatMap (step x)) c hc
        rcases List.mem_flatMap.mp hv with ⟨u, hu, huv⟩
        exact ⟨u, hu, stepPres_trans ((hstep x (.head _)).pres u v huv) hvc⟩
    obtain ⟨u, hu, huc⟩ := hrel [b] c hc; simp only [List.mem_singleton] at hu; subst hu; exact huc

lemma foldBranch_stepPres_ensures [DecidableEq Ind] {cfg : CalcSpec RelSym} {p : ℕ}
    {α : Type*} {items : List α}
    {step : α → SearchNode CName RName Ind RelSym → List (SearchNode CName RName Ind RelSym)}
    {n : SearchNode CName RName Ind RelSym} (hstep : ∀ x ∈ items, ValidStep cfg p (step x))
    (P : SearchNode CName RName Ind RelSym → Prop)
    (hP : ∀ b c, StepPres cfg p b c → P b → P c) {x₀ : α} (hx₀ : x₀ ∈ items)
    (hFire : ∀ b, StepPres cfg p n b → ∀ c ∈ step x₀ b, P c) :
    ∀ c ∈ foldBranch items step [n], P c :=
  foldBranch_ensures_suffix (fun rem b => StepPres cfg p n b ∧ ∀ y ∈ rem, y ∈ items)
    (fun _ b => P b) (fun x _ b ⟨hb, hmem⟩ c hc =>
      ⟨stepPres_trans hb ((hstep x (hmem x (.head _))).pres b c hc),
       fun y hy => hmem y (.tail _ hy)⟩)
    (fun x _ b ⟨_, hmem⟩ hp c hc => hP b c ((hstep x (hmem x (.head _))).pres b c hc) hp)
    (fun _ b ⟨hb, _⟩ c hc => hFire b hb c hc) items [n] hx₀
    (fun b hb => by rw [List.mem_singleton.mp hb]; exact ⟨stepPres_refl cfg p n, fun _ h => h⟩)

lemma count_lt_pres {α β : Type*} [DecidableEq α] {proj : β → List α}
    {step : α → β → List β}
    (hcnt : ∀ x b c, c ∈ step x b → ∀ z,
      (if z = x then List.count z (proj b) - 1 else List.count z (proj b)) ≤ List.count z (proj c))
    {z x : α} {xs : List α} {b c : β} (hc : c ∈ step x b)
    (h : List.count z (x :: xs) < List.count z (proj b)) :
    List.count z xs < List.count z (proj c) := by
  have hle := hcnt x b c hc z
  split_ifs at hle with hzx
  · subst hzx; rw [List.count_cons_self] at h; omega
  · rw [List.count_cons_of_ne (Ne.symm hzx)] at h; omega

lemma count_append_erase_ge {α : Type*} [DecidableEq α] (d l : List α) (x z : α) :
    (if z = x then List.count z l - 1 else List.count z l) ≤ List.count z (d ++ l.erase x) := by
  rw [List.count_append, List.count_erase]
  by_cases hzx : z = x
  · subst hzx; simp
  · simp [hzx, Ne.symm hzx]

lemma foldBranch_del_ensures [DecidableEq Ind] {α : Type*} [DecidableEq α]
    {cfg : CalcSpec RelSym} {p : ℕ}
    (proj : SearchNode CName RName Ind RelSym → List α)
    {step : α → SearchNode CName RName Ind RelSym → List (SearchNode CName RName Ind RelSym)}
    (hstep : ∀ x, ValidStep cfg p (step x))
    (hcnt : ∀ x b c, c ∈ step x b → ∀ z,
      (if z = x then List.count z (proj b) - 1 else List.count z (proj b)) ≤ List.count z (proj c))
    (P : List α → SearchNode CName RName Ind RelSym → Prop)
    (hP : ∀ x xs b c, StepPres cfg p b c → c ∈ step x b → P (x :: xs) b → P xs c)
    {n : SearchNode CName RName Ind RelSym} {x₀ : α} (hx₀ : x₀ ∈ proj n)
    (hFire : ∀ xs b, x₀ ∈ proj b →
      (∀ z, List.count z (x₀ :: xs) ≤ List.count z (proj b)) → ∀ c ∈ step x₀ b, P xs c) :
    ∀ c ∈ foldBranch (proj n) step [n], P [] c :=
  foldBranch_ensures_suffix
    (fun rem b => StepPres cfg p n b ∧ ∀ z, List.count z rem ≤ List.count z (proj b)) P
    (fun x _ b ⟨hsp, hinv⟩ c hc =>
      ⟨stepPres_trans hsp ((hstep x).pres b c hc), fun z => by
        have h1 := hinv z; have h2 := hcnt x b c hc z
        split_ifs at h2 with hzx
        · subst hzx; rw [List.count_cons_self] at h1; omega
        · rw [List.count_cons_of_ne (Ne.symm hzx)] at h1; omega⟩)
    (fun x xs b _ hp c hc => hP x xs b c ((hstep x).pres b c hc) hc hp)
    (fun xs b ⟨_, hinv⟩ c hc => by
      have hx0b : x₀ ∈ proj b := by
        have := hinv x₀; rw [List.count_cons_self] at this; exact List.count_pos_iff.mp (by omega)
      exact hFire xs b hx0b hinv c hc)
    (proj n) [n] hx₀
    (fun b hb => by rw [List.mem_singleton.mp hb]; exact ⟨stepPres_refl cfg p n, fun _ => le_rfl⟩)

/-- Construct a child search node from `b` and new list sequent `s'`, updating `seen`. -/
@[expose] def mkNode [DecidableEq Ind] (b : SearchNode CName RName Ind RelSym)
    (s' : ListSequent CName RName Ind RelSym) : SearchNode CName RName Ind RelSym :=
  ⟨s', b.seen ∪ indsSequent s'.toSequent⟩
@[simp] lemma mkNode_seq [DecidableEq Ind] (b : SearchNode CName RName Ind RelSym)
    (s' : ListSequent CName RName Ind RelSym) : (mkNode b s').seq = s' := rfl
@[simp] lemma mkNode_seen [DecidableEq Ind] (b : SearchNode CName RName Ind RelSym)
    (s' : ListSequent CName RName Ind RelSym) :
    (mkNode b s').seen = b.seen ∪ indsSequent s'.toSequent := rfl

lemma mem_erase_of_del_ne {α : Type*} [DecidableEq α] (tag : α → Option ℕ) (p : ℕ)
    {x y : α} {l : List α} (hy : tag y = some p) (hx : tag x ≠ some p) (hxl : x ∈ l) :
    x ∈ l.erase y := (List.mem_erase_of_ne (fun h => by subst h; exact hx hy)).mpr hxl

lemma toSequent_eq_erase_antEF [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] {ls : ListSequent CName RName Ind RelSym}
    {F : ExtFormula CName RName Ind RelSym} (hF : F ∈ ls.antEF) :
    ls.toSequent = ⟨F ::ₘ ↑(ls.antEF.erase F), ↑ls.antIF, ↑ls.conIF, ↑ls.conEF⟩ := by
  rw [toSequent_eq]; simp [Multiset.coe_eq_coe.mpr (List.perm_cons_erase hF)]
lemma toSequent_eq_erase_antIF [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    {ls : ListSequent CName RName Ind RelSym} {X : IntFormula CName RName Ind}
    (hX : X ∈ ls.antIF) :
    ls.toSequent = ⟨↑ls.antEF, X ::ₘ ↑(ls.antIF.erase X), ↑ls.conIF, ↑ls.conEF⟩ := by
  rw [toSequent_eq]; simp [Multiset.coe_eq_coe.mpr (List.perm_cons_erase hX)]
lemma toSequent_eq_erase_conIF [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    {ls : ListSequent CName RName Ind RelSym} {X : IntFormula CName RName Ind}
    (hX : X ∈ ls.conIF) :
    ls.toSequent = ⟨↑ls.antEF, ↑ls.antIF, X ::ₘ ↑(ls.conIF.erase X), ↑ls.conEF⟩ := by
  rw [toSequent_eq]; simp [Multiset.coe_eq_coe.mpr (List.perm_cons_erase hX)]
lemma toSequent_eq_erase_conEF [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] {ls : ListSequent CName RName Ind RelSym}
    {F : ExtFormula CName RName Ind RelSym} (hF : F ∈ ls.conEF) :
    ls.toSequent = ⟨↑ls.antEF, ↑ls.antIF, ↑ls.conIF, F ::ₘ ↑(ls.conEF.erase F)⟩ := by
  rw [toSequent_eq]; simp [Multiset.coe_eq_coe.mpr (List.perm_cons_erase hF)]

/-- Transport a `Deriv` across erasing an active antecedent external formula `F`. -/
def deriv_antEF_erase [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] {cfg : CalcSpec RelSym} {ls : ListSequent CName RName Ind RelSym}
    {F : ExtFormula CName RName Ind RelSym} (hF : F ∈ ls.antEF)
    (d : Deriv cfg ⟨F ::ₘ ↑(ls.antEF.erase F), ↑ls.antIF, ↑ls.conIF, ↑ls.conEF⟩) :
    Deriv cfg ls.toSequent := (toSequent_eq_erase_antEF hF) ▸ d
/-- Transport a `Deriv` across erasing an active antecedent internal formula `X`. -/
def deriv_antIF_erase [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    {cfg : CalcSpec RelSym} {ls : ListSequent CName RName Ind RelSym}
    {X : IntFormula CName RName Ind} (hX : X ∈ ls.antIF)
    (d : Deriv cfg ⟨↑ls.antEF, X ::ₘ ↑(ls.antIF.erase X), ↑ls.conIF, ↑ls.conEF⟩) :
    Deriv cfg ls.toSequent := (toSequent_eq_erase_antIF hX) ▸ d
/-- Transport a `Deriv` across erasing an active consequent internal formula `X`. -/
def deriv_conIF_erase [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    {cfg : CalcSpec RelSym} {ls : ListSequent CName RName Ind RelSym}
    {X : IntFormula CName RName Ind} (hX : X ∈ ls.conIF)
    (d : Deriv cfg ⟨↑ls.antEF, ↑ls.antIF, X ::ₘ ↑(ls.conIF.erase X), ↑ls.conEF⟩) :
    Deriv cfg ls.toSequent := (toSequent_eq_erase_conIF hX) ▸ d
/-- Transport a `Deriv` across erasing an active consequent external formula `F`. -/
def deriv_conEF_erase [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] {cfg : CalcSpec RelSym} {ls : ListSequent CName RName Ind RelSym}
    {F : ExtFormula CName RName Ind RelSym} (hF : F ∈ ls.conEF)
    (d : Deriv cfg ⟨↑ls.antEF, ↑ls.antIF, ↑ls.conIF, F ::ₘ ↑(ls.conEF.erase F)⟩) :
    Deriv cfg ls.toSequent := (toSequent_eq_erase_conEF hF) ▸ d

lemma stepPres_mkNode [DecidableEq Ind] {cfg : CalcSpec RelSym} {p : ℕ}
    {b : SearchNode CName RName Ind RelSym} {r s p' q}
    (hr : ∀ F, delPhaseAntEF F ≠ some p → F ∈ b.seq.antEF → F ∈ r)
    (hs : ∀ X, delPhaseAntIF cfg X ≠ some p → X ∈ b.seq.antIF → X ∈ s)
    (hp : ∀ X, delPhaseConIF cfg X ≠ some p → X ∈ b.seq.conIF → X ∈ p')
    (hq : ∀ F, delPhaseConEF F ≠ some p → F ∈ b.seq.conEF → F ∈ q) :
    StepPres cfg p b (mkNode b ⟨r, s, p', q⟩) := ⟨Finset.subset_union_left, hr, hs, hp, hq⟩

lemma allowedIn_mkNode {cfg : CalcSpec RelSym} {ls : ListSequent CName RName Ind RelSym}
    (hb : ls.toSequent.AllowedIn cfg) {r s p q}
    (hr : ∀ F ∈ r, F ∈ ls.antEF ∨ F.AllowedIn cfg)
    (hs : ∀ X ∈ s, X ∈ ls.antIF ∨ X.AllowedIn cfg)
    (hp : ∀ X ∈ p, X ∈ ls.conIF ∨ X.AllowedIn cfg)
    (hq : ∀ F ∈ q, F ∈ ls.conEF ∨ F.AllowedIn cfg) :
    (⟨r, s, p, q⟩ : ListSequent CName RName Ind RelSym).toSequent.AllowedIn cfg := by
  rw [allowedIn_iff] at hb ⊢
  exact ⟨fun F hF => (hr F hF).elim (hb.1 F) id, fun X hX => (hs X hX).elim (hb.2.1 X) id,
    fun X hX => (hp X hX).elim (hb.2.2.1 X) id, fun F hF => (hq F hF).elim (hb.2.2.2 F) id⟩

lemma evalSyntax_allowedIn {cfg : CalcSpec RelSym} (hwf : cfg.IsWellFormed)
    {rel : RelSym} {roles : List (Role RName)} {sch : DDRSchema} {f : Fin sch.varCount → Ind}
    (hsch : cfg.ddrSchema rel = some sch) (hlen : roles.length = sch.roleArity)
    (hroles : ∀ r ∈ roles, r.AllowedIn cfg) {x : DDAtom sch.roleArity sch.varCount}
    (hx : x ∈ sch.ant ∨ x ∈ sch.con) :
    (x.evalSyntax (CName := CName) (RelSym := RelSym) roles f).AllowedIn cfg := by
  cases x with
  | role idx _ _ =>
    simp only [DDAtom.evalSyntax_role, ExtFormula.allowedIn_role]
    have hlt : idx.1 < roles.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact hroles _ (List.getElem_mem hlt)
  | eq a b =>
    simp only [DDAtom.evalSyntax_eq, ExtFormula.allowedIn_eq]
    refine hwf.ddr_eq rel sch hsch ?_; rw [DDRSchema.usesEq_def, Bool.or_eq_true]
    exact hx.elim (fun h => .inl (List.any_eq_true.mpr ⟨.eq a b, h, rfl⟩))
      (fun h => .inr (List.any_eq_true.mpr ⟨.eq a b, h, rfl⟩))

lemma validStep_const [DecidableEq Ind] (cfg : CalcSpec RelSym) (p : ℕ) :
    ValidStep cfg p (fun b : SearchNode CName RName Ind RelSym => [b]) where
  derivable _ _ hc := hc _ (List.mem_singleton_self _)
  allowed _ _ hb _ hc := by simp only [List.mem_singleton] at hc; subst hc; exact hb
  inds _ hb _ hc := by simp only [List.mem_singleton] at hc; subst hc; exact hb
  pres _ _ hc := by simp only [List.mem_singleton] at hc; subst hc; exact stepPres_refl cfg p _

lemma validStep_builder [DecidableEq Ind] {cfg : CalcSpec RelSym} {p : ℕ}
    {ok : SearchNode CName RName Ind RelSym → Bool}
    {comb : ListSequent CName RName Ind RelSym → ListSequent CName RName Ind RelSym →
      ListSequent CName RName Ind RelSym}
    {add : SearchNode CName RName Ind RelSym → List (ListSequent CName RName Ind RelSym)}
    (hca : ∀ s d, s.toSequent.AllowedIn cfg → d.toSequent.AllowedIn cfg →
      (comb s d).toSequent.AllowedIn cfg)
    (hcp : ∀ b d, StepPres cfg p b (mkNode b (comb b.seq d)))
    (hd : ∀ b, indsSequent b.seq.toSequent ⊆ b.seen → ok b = true →
      (∀ d ∈ add b, Derivable cfg (comb b.seq d).toSequent) → Derivable cfg b.seq.toSequent)
    (ha : ∀ b, cfg.IsWellFormed → b.seq.toSequent.AllowedIn cfg → ok b = true →
      ∀ d ∈ add b, d.toSequent.AllowedIn cfg) :
    ValidStep cfg p (fun b =>
      if ok b then ((add b).map (comb b.seq)).map (mkNode b) else [b]) where
  derivable b hb hc := by
    split_ifs at hc with h
    · exact hd b hb h fun d hd' => hc _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨d, hd', rfl⟩, rfl⟩)
    · exact hc _ (List.mem_singleton_self _)
  allowed b hwf hb c hc := by
    split_ifs at hc with h
    · rcases List.mem_map.mp hc with ⟨_, hs', rfl⟩
      rcases List.mem_map.mp hs' with ⟨d, hd', rfl⟩; exact hca b.seq d hb (ha b hwf hb h d hd')
    · rw [List.mem_singleton.mp hc]; exact hb
  inds b hb c hc := by
    split_ifs at hc with h
    · rcases List.mem_map.mp hc with ⟨_, _, rfl⟩; exact Finset.subset_union_right
    · rw [List.mem_singleton.mp hc]; exact hb
  pres b c hc := by
    split_ifs at hc with h
    · rcases List.mem_map.mp hc with ⟨_, hs', rfl⟩
      rcases List.mem_map.mp hs' with ⟨d, _, rfl⟩; exact hcp b d
    · rw [List.mem_singleton.mp hc]; exact stepPres_refl cfg p _

/-- Singleton list-sequent containing an antecedent external formula `F`. -/
@[expose] def seqEF (F : ExtFormula CName RName Ind RelSym) :
    ListSequent CName RName Ind RelSym := ⟨[F], [], [], []⟩
@[simp] lemma seqEF_eq (F : ExtFormula CName RName Ind RelSym) :
    (seqEF F : ListSequent CName RName Ind RelSym) = ⟨[F], [], [], []⟩ := rfl
/-- Singleton list-sequent containing an antecedent internal formula `X`. -/
@[expose] def seqIF (X : IntFormula CName RName Ind) :
    ListSequent CName RName Ind RelSym := ⟨[], [X], [], []⟩
@[simp] lemma seqIF_eq (X : IntFormula CName RName Ind) :
    (seqIF X : ListSequent CName RName Ind RelSym) = ⟨[], [X], [], []⟩ := rfl
/-- Singleton list-sequent containing a consequent internal formula `X`. -/
@[expose] def seqCF (X : IntFormula CName RName Ind) :
    ListSequent CName RName Ind RelSym := ⟨[], [], [X], []⟩
@[simp] lemma seqCF_eq (X : IntFormula CName RName Ind) :
    (seqCF X : ListSequent CName RName Ind RelSym) = ⟨[], [], [X], []⟩ := rfl
/-- Singleton list-sequent containing a consequent external formula `F`. -/
@[expose] def seqCE (F : ExtFormula CName RName Ind RelSym) :
    ListSequent CName RName Ind RelSym := ⟨[], [], [], [F]⟩
@[simp] lemma seqCE_eq (F : ExtFormula CName RName Ind RelSym) :
    (seqCE F : ListSequent CName RName Ind RelSym) = ⟨[], [], [], [F]⟩ := rfl
/-- Prepend the component lists of `d` onto `s`. -/
@[expose] def appendSeq (s d : ListSequent CName RName Ind RelSym) :
    ListSequent CName RName Ind RelSym :=
  ⟨d.antEF ++ s.antEF, d.antIF ++ s.antIF, d.conIF ++ s.conIF, d.conEF ++ s.conEF⟩
@[simp] lemma appendSeq_eq (s d : ListSequent CName RName Ind RelSym) : appendSeq s d =
    ⟨d.antEF ++ s.antEF, d.antIF ++ s.antIF, d.conIF ++ s.conIF, d.conEF ++ s.conEF⟩ := rfl

section DelSeq
variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
/-- Prepend `d` onto `s` while erasing `X` from `s.antIF`. -/
@[expose] def delIFSeq (s : ListSequent CName RName Ind RelSym) (X : IntFormula CName RName Ind)
    (d : ListSequent CName RName Ind RelSym) : ListSequent CName RName Ind RelSym :=
  ⟨d.antEF ++ s.antEF, d.antIF ++ s.antIF.erase X, d.conIF ++ s.conIF, d.conEF ++ s.conEF⟩
@[simp] lemma delIFSeq_eq (s : ListSequent CName RName Ind RelSym) (X : IntFormula CName RName Ind)
    (d : ListSequent CName RName Ind RelSym) : delIFSeq s X d =
    ⟨d.antEF ++ s.antEF, d.antIF ++ s.antIF.erase X, d.conIF ++ s.conIF, d.conEF ++ s.conEF⟩ :=
  rfl
/-- Prepend `d` onto `s` while erasing `X` from `s.conIF`. -/
@[expose] def delCFSeq (s : ListSequent CName RName Ind RelSym) (X : IntFormula CName RName Ind)
    (d : ListSequent CName RName Ind RelSym) : ListSequent CName RName Ind RelSym :=
  ⟨d.antEF ++ s.antEF, d.antIF ++ s.antIF, d.conIF ++ s.conIF.erase X, d.conEF ++ s.conEF⟩
@[simp] lemma delCFSeq_eq (s : ListSequent CName RName Ind RelSym) (X : IntFormula CName RName Ind)
    (d : ListSequent CName RName Ind RelSym) : delCFSeq s X d =
    ⟨d.antEF ++ s.antEF, d.antIF ++ s.antIF, d.conIF ++ s.conIF.erase X, d.conEF ++ s.conEF⟩ :=
  rfl
variable [DecidableEq RelSym]
/-- Prepend `d` onto `s` while erasing `F` from `s.antEF`. -/
@[expose] def delEFSeq (s : ListSequent CName RName Ind RelSym)
    (F : ExtFormula CName RName Ind RelSym) (d : ListSequent CName RName Ind RelSym) :
    ListSequent CName RName Ind RelSym :=
  ⟨d.antEF ++ s.antEF.erase F, d.antIF ++ s.antIF, d.conIF ++ s.conIF, d.conEF ++ s.conEF⟩
@[simp] lemma delEFSeq_eq (s : ListSequent CName RName Ind RelSym)
    (F : ExtFormula CName RName Ind RelSym) (d : ListSequent CName RName Ind RelSym) :
    delEFSeq s F d =
      ⟨d.antEF ++ s.antEF.erase F, d.antIF ++ s.antIF, d.conIF ++ s.conIF, d.conEF ++ s.conEF⟩ :=
  rfl
/-- Prepend `d` onto `s` while erasing `F` from `s.conEF`. -/
@[expose] def delCESeq (s : ListSequent CName RName Ind RelSym)
    (F : ExtFormula CName RName Ind RelSym) (d : ListSequent CName RName Ind RelSym) :
    ListSequent CName RName Ind RelSym :=
  ⟨d.antEF ++ s.antEF, d.antIF ++ s.antIF, d.conIF ++ s.conIF, d.conEF ++ s.conEF.erase F⟩
@[simp] lemma delCESeq_eq (s : ListSequent CName RName Ind RelSym)
    (F : ExtFormula CName RName Ind RelSym) (d : ListSequent CName RName Ind RelSym) :
    delCESeq s F d =
      ⟨d.antEF ++ s.antEF, d.antIF ++ s.antIF, d.conIF ++ s.conIF, d.conEF ++ s.conEF.erase F⟩ :=
  rfl
end DelSeq

private lemma allowedIn_append_sub {cfg : CalcSpec RelSym}
    {s d : ListSequent CName RName Ind RelSym}
    (hs : s.toSequent.AllowedIn cfg) (hd : d.toSequent.AllowedIn cfg)
    {r' : List (ExtFormula CName RName Ind RelSym)} {s' p' : List (IntFormula CName RName Ind)}
    {q' : List (ExtFormula CName RName Ind RelSym)}
    (hr' : ∀ f ∈ r', f ∈ s.antEF) (hs' : ∀ x ∈ s', x ∈ s.antIF)
    (hp' : ∀ x ∈ p', x ∈ s.conIF) (hq' : ∀ f ∈ q', f ∈ s.conEF) :
    (⟨d.antEF ++ r', d.antIF ++ s', d.conIF ++ p', d.conEF ++ q'⟩ :
      ListSequent CName RName Ind RelSym).toSequent.AllowedIn cfg := by
  rw [allowedIn_iff] at hs hd ⊢
  refine ⟨fun f hf => (List.mem_append.mp hf).elim (hd.1 f) (fun h => hs.1 f (hr' f h)),
    fun x hx => (List.mem_append.mp hx).elim (hd.2.1 x) (fun h => hs.2.1 x (hs' x h)),
    fun x hx => (List.mem_append.mp hx).elim (hd.2.2.1 x) (fun h => hs.2.2.1 x (hp' x h)),
    fun f hf => (List.mem_append.mp hf).elim (hd.2.2.2 f) (fun h => hs.2.2.2 f (hq' f h))⟩

private lemma validStep_del [DecidableEq Ind] {cfg : CalcSpec RelSym} {p : ℕ}
    {guard : SearchNode CName RName Ind RelSym → Bool}
    {memP : SearchNode CName RName Ind RelSym → Prop} [DecidablePred memP]
    {comb : ListSequent CName RName Ind RelSym → ListSequent CName RName Ind RelSym →
      ListSequent CName RName Ind RelSym}
    {add : SearchNode CName RName Ind RelSym → List (ListSequent CName RName Ind RelSym)}
    (hca : ∀ s d, s.toSequent.AllowedIn cfg → d.toSequent.AllowedIn cfg →
      (comb s d).toSequent.AllowedIn cfg)
    (hcp : ∀ b d, StepPres cfg p b (mkNode b (comb b.seq d)))
    (hd : ∀ b, indsSequent b.seq.toSequent ⊆ b.seen → guard b = true → memP b →
      (∀ d ∈ add b, Derivable cfg (comb b.seq d).toSequent) → Derivable cfg b.seq.toSequent)
    (ha : ∀ b, cfg.IsWellFormed → b.seq.toSequent.AllowedIn cfg → guard b = true →
      memP b → ∀ d ∈ add b, d.toSequent.AllowedIn cfg) :
    ValidStep cfg p (fun b => if guard b && decide (memP b) then
      ((add b).map (comb b.seq)).map (mkNode b) else [b]) :=
  validStep_builder hca hcp
    (fun b hbs h => by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hd b hbs h.1 h.2)
    (fun b hwf hb h => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ha b hwf hb h.1 h.2)

lemma validStep_full [DecidableEq Ind] {cfg : CalcSpec RelSym} {p : ℕ}
    {ok : SearchNode CName RName Ind RelSym → Bool}
    {add : SearchNode CName RName Ind RelSym → List (ListSequent CName RName Ind RelSym)}
    (hd : ∀ b, ok b = true →
      (∀ d ∈ add b, Derivable cfg (appendSeq b.seq d).toSequent) → Derivable cfg b.seq.toSequent)
    (ha : ∀ b, cfg.IsWellFormed → b.seq.toSequent.AllowedIn cfg → ok b = true →
      ∀ d ∈ add b, d.toSequent.AllowedIn cfg) :
    ValidStep cfg p (fun b =>
      if ok b then ((add b).map (appendSeq b.seq)).map (mkNode b) else [b]) :=
  validStep_builder
    (fun s _ hs hd' => allowedIn_append_sub hs hd' (r' := s.antEF) (s' := s.antIF)
      (p' := s.conIF) (q' := s.conEF) (fun _ => id) (fun _ => id) (fun _ => id) (fun _ => id))
    (fun _ _ => stepPres_mkNode (fun _ _ => List.mem_append_right _)
      (fun _ _ => List.mem_append_right _) (fun _ _ => List.mem_append_right _)
      (fun _ _ => List.mem_append_right _)) (fun b _ => hd b) ha

lemma validStep_delIF [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    {cfg : CalcSpec RelSym} {p : ℕ} {guard : SearchNode CName RName Ind RelSym → Bool}
    {X : IntFormula CName RName Ind} (hdel : delPhaseAntIF cfg X = some p)
    {add : SearchNode CName RName Ind RelSym → List (ListSequent CName RName Ind RelSym)}
    (hd : ∀ b, indsSequent b.seq.toSequent ⊆ b.seen → guard b = true → X ∈ b.seq.antIF →
      (∀ d ∈ add b, Derivable cfg (delIFSeq b.seq X d).toSequent) → Derivable cfg b.seq.toSequent)
    (ha : ∀ b, cfg.IsWellFormed → b.seq.toSequent.AllowedIn cfg → guard b = true →
      X ∈ b.seq.antIF → ∀ d ∈ add b, d.toSequent.AllowedIn cfg) :
    ValidStep cfg p (fun b => if guard b && decide (X ∈ b.seq.antIF) then
      ((add b).map (delIFSeq b.seq X)).map (mkNode b) else [b]) :=
  validStep_del
    (fun s _ hs hd' => allowedIn_append_sub hs hd' (r' := s.antEF) (s' := s.antIF.erase X)
      (p' := s.conIF) (q' := s.conEF)
      (fun _ => id) (fun _ hy => List.mem_of_mem_erase hy) (fun _ => id) (fun _ => id))
    (fun _ _ => stepPres_mkNode (fun _ _ => List.mem_append_right _)
      (fun _ hy hf =>
        List.mem_append_right _ (mem_erase_of_del_ne (delPhaseAntIF cfg) p hdel hy hf))
      (fun _ _ => List.mem_append_right _) (fun _ _ => List.mem_append_right _)) hd ha

lemma validStep_delCF [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    {cfg : CalcSpec RelSym} {p : ℕ} {guard : SearchNode CName RName Ind RelSym → Bool}
    {X : IntFormula CName RName Ind} (hdel : delPhaseConIF cfg X = some p)
    {add : SearchNode CName RName Ind RelSym → List (ListSequent CName RName Ind RelSym)}
    (hd : ∀ b, indsSequent b.seq.toSequent ⊆ b.seen → guard b = true → X ∈ b.seq.conIF →
      (∀ d ∈ add b, Derivable cfg (delCFSeq b.seq X d).toSequent) → Derivable cfg b.seq.toSequent)
    (ha : ∀ b, cfg.IsWellFormed → b.seq.toSequent.AllowedIn cfg → guard b = true →
      X ∈ b.seq.conIF → ∀ d ∈ add b, d.toSequent.AllowedIn cfg) :
    ValidStep cfg p (fun b => if guard b && decide (X ∈ b.seq.conIF) then
      ((add b).map (delCFSeq b.seq X)).map (mkNode b) else [b]) :=
  validStep_del
    (fun s _ hs hd' => allowedIn_append_sub hs hd' (r' := s.antEF) (s' := s.antIF)
      (p' := s.conIF.erase X) (q' := s.conEF)
      (fun _ => id) (fun _ => id) (fun _ hy => List.mem_of_mem_erase hy) (fun _ => id))
    (fun _ _ => stepPres_mkNode (fun _ _ => List.mem_append_right _)
      (fun _ _ => List.mem_append_right _)
      (fun _ hy hf =>
        List.mem_append_right _ (mem_erase_of_del_ne (delPhaseConIF cfg) p hdel hy hf))
      (fun _ _ => List.mem_append_right _)) hd ha

lemma validStep_delEF [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] {cfg : CalcSpec RelSym} {p : ℕ}
    {guard : SearchNode CName RName Ind RelSym → Bool}
    {F : ExtFormula CName RName Ind RelSym} (hdel : delPhaseAntEF F = some p)
    {add : SearchNode CName RName Ind RelSym → List (ListSequent CName RName Ind RelSym)}
    (hd : ∀ b, indsSequent b.seq.toSequent ⊆ b.seen → guard b = true → F ∈ b.seq.antEF →
      (∀ d ∈ add b, Derivable cfg (delEFSeq b.seq F d).toSequent) → Derivable cfg b.seq.toSequent)
    (ha : ∀ b, cfg.IsWellFormed → b.seq.toSequent.AllowedIn cfg → guard b = true →
      F ∈ b.seq.antEF → ∀ d ∈ add b, d.toSequent.AllowedIn cfg) :
    ValidStep cfg p (fun b => if guard b && decide (F ∈ b.seq.antEF) then
      ((add b).map (delEFSeq b.seq F)).map (mkNode b) else [b]) :=
  validStep_del
    (fun s _ hs hd' => allowedIn_append_sub hs hd' (r' := s.antEF.erase F) (s' := s.antIF)
      (p' := s.conIF) (q' := s.conEF)
      (fun _ hf => List.mem_of_mem_erase hf) (fun _ => id) (fun _ => id) (fun _ => id))
    (fun _ _ => stepPres_mkNode
      (fun _ hy hf => List.mem_append_right _ (mem_erase_of_del_ne delPhaseAntEF p hdel hy hf))
      (fun _ _ => List.mem_append_right _) (fun _ _ => List.mem_append_right _)
      (fun _ _ => List.mem_append_right _)) hd ha

lemma validStep_delCE [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind]
    [DecidableEq RelSym] {cfg : CalcSpec RelSym} {p : ℕ}
    {guard : SearchNode CName RName Ind RelSym → Bool}
    {F : ExtFormula CName RName Ind RelSym} (hdel : delPhaseConEF F = some p)
    {add : SearchNode CName RName Ind RelSym → List (ListSequent CName RName Ind RelSym)}
    (hd : ∀ b, indsSequent b.seq.toSequent ⊆ b.seen → guard b = true → F ∈ b.seq.conEF →
      (∀ d ∈ add b, Derivable cfg (delCESeq b.seq F d).toSequent) → Derivable cfg b.seq.toSequent)
    (ha : ∀ b, cfg.IsWellFormed → b.seq.toSequent.AllowedIn cfg → guard b = true →
      F ∈ b.seq.conEF → ∀ d ∈ add b, d.toSequent.AllowedIn cfg) :
    ValidStep cfg p (fun b => if guard b && decide (F ∈ b.seq.conEF) then
      ((add b).map (delCESeq b.seq F)).map (mkNode b) else [b]) :=
  validStep_del
    (fun s _ hs hd' => allowedIn_append_sub hs hd' (r' := s.antEF) (s' := s.antIF)
      (p' := s.conIF) (q' := s.conEF.erase F)
      (fun _ => id) (fun _ => id) (fun _ => id) (fun _ hf => List.mem_of_mem_erase hf))
    (fun _ _ => stepPres_mkNode (fun _ _ => List.mem_append_right _)
      (fun _ _ => List.mem_append_right _) (fun _ _ => List.mem_append_right _)
      (fun _ hy hf => List.mem_append_right _ (mem_erase_of_del_ne delPhaseConEF p hdel hy hf)))
    hd ha

end Combinators

end

end Papers.arxiv_2206_09020
