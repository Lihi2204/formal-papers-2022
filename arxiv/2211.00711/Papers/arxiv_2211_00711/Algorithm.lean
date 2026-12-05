module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Guillemot, "Alternative
   polynomial-time algorithm for Bipartite Matching", arXiv:2211.00711,
   https://arxiv.org/abs/2211.00711. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_00711.GraphGame

/-!
# Algorithm 1 (`ComputeAssignment`) and Correctness

This module formalizes Algorithm 1 (`\label{algo1}`, `main.tex:135-157`) and Section 2.4
(Correctness: Lemma 1 and Proposition 3) of Sylvain Guillemot, *"Alternative polynomial-time
algorithm for Bipartite Matching"* (`arXiv:2211.00711`, `main.tex:135-206`).

## Main definitions

* `Papers.«arxiv-2211.00711».AlgoState`, `Papers.«arxiv-2211.00711».ChoiceRule`,
  `Papers.«arxiv-2211.00711».StepEvent`, `Papers.«arxiv-2211.00711».algoStepWithEvent`,
  `Papers.«arxiv-2211.00711».algoTrace`, `Papers.«arxiv-2211.00711».transEvent`:
  state, transition step, and execution trace of Algorithm 1.
* `Papers.«arxiv-2211.00711».IsAlgoMatch` and `Papers.«arxiv-2211.00711».ValidTuple`: matches
  and valid tuples `(σ, τ)` for `(Q, R)` (`main.tex:163-167`).
* `Papers.«arxiv-2211.00711».touchStepsUpTo`: the set `S_v` of active steps touching `v`.

## Main results

* `Papers.«arxiv-2211.00711».lem1` (`\label{lem1}`, `main.tex:171-178`): the four loop
  invariants (a)–(d) of Algorithm 1.
* `Papers.«arxiv-2211.00711».prop3` (`\label{prop3}`, `main.tex:202-203`): whenever Algorithm 1
  terminates, the returned `(R, σ)` is an assignment for `(G', v₀)`.
-/

public section

namespace Papers.arxiv_2211_00711

section AlgorithmDefs

variable {V' : Type*}

/-- State of Algorithm 1 (`\label{algo1}`, `main.tex:135-157`). The current path `P = v₀…v_k`
is stored in stack order `revP = [v_k, …, v₁, v₀]` so push and pop act at the head. -/
@[ext]
structure AlgoState (V' : Type*) where
  /-- Reversed path stack `[v_k, …, v₀]`. -/
  revP : List V'
  /-- Reached vertex set `R`. -/
  R : Finset V'
  /-- Current partial assignment `σ`. -/
  σ : V' → Option V'
  /-- Current inverse map `τ`. -/
  τ : V' → Option V'

/-- The forward path `P = v₀ v₁ … v_k` corresponding to an `AlgoState`. -/
def AlgoState.path (st : AlgoState V') : List V' :=
  st.revP.reverse

/-- The decided set `Q = R \ V(P)` (`main.tex:161`). -/
def AlgoState.Q [DecidableEq V'] (st : AlgoState V') : Finset V' :=
  st.R \ st.revP.toFinset

/-- Membership characterization for `AlgoState.Q`. -/
theorem AlgoState.mem_Q [DecidableEq V'] {st : AlgoState V'} {v : V'} :
    v ∈ st.Q ↔ v ∈ st.R ∧ v ∉ st.revP := by
  simp [AlgoState.Q]

/-- A selection rule choosing an element from any nonempty candidate set `Z` (Line 12). -/
structure ChoiceRule (V' : Type*) where
  /-- The chosen vertex in a nonempty set `S`. -/
  choose : ∀ S : Finset V', S.Nonempty → V'
  /-- The chosen vertex belongs to `S`. -/
  choose_mem : ∀ S (hS : S.Nonempty), choose S hS ∈ S

/-- Deterministic minimum-element choice rule for any linearly ordered vertex type. -/
def minChoiceRule [LinearOrder V'] : ChoiceRule V' where
  choose S hS := S.min' hS
  choose_mem S hS := Finset.min'_mem S hS

/-- Classical arbitrary choice rule for any vertex type. -/
noncomputable def arbitraryChoiceRule : ChoiceRule V' where
  choose _ hS := hS.choose
  choose_mem _ hS := hS.choose_spec

/-- Event performed in one transition of Algorithm 1 (`main.tex:212`). -/
inductive StepEvent (V' : Type*)
  | halted : StepEvent V'
  | del (x y : V') : StepEvent V'
  | insSingle (z : V') : StepEvent V'
  | insPair (z w : V') : StepEvent V'
  deriving DecidableEq

/-- Whether `StepEvent` is a deletion or introduction of a pair containing `v` (`main.tex:212`). -/
@[expose] def StepEvent.touches (e : StepEvent V') (v : V') : Prop :=
  match e with
  | .halted => False
  | .del x y => v = x ∨ v = y
  | .insSingle z => v = z
  | .insPair z w => v = z ∨ v = w

@[simp] theorem StepEvent.touches_halted (v : V') : ¬ (StepEvent.halted).touches v :=
  id

@[simp] theorem StepEvent.touches_del (x y v : V') :
    (StepEvent.del x y).touches v ↔ v = x ∨ v = y := Iff.rfl

@[simp] theorem StepEvent.touches_insSingle (z v : V') :
    (StepEvent.insSingle z).touches v ↔ v = z := Iff.rfl

@[simp] theorem StepEvent.touches_insPair (z w v : V') :
    (StepEvent.insPair z w).touches v ↔ v = z ∨ v = w := Iff.rfl

instance [DecidableEq V'] (e : StepEvent V') (v : V') : Decidable (e.touches v) := by
  cases e with
  | halted => exact isFalse (StepEvent.touches_halted v)
  | del x y => exact decidable_of_iff (v = x ∨ v = y) (StepEvent.touches_del x y v).symm
  | insSingle z => exact decidable_of_iff (v = z) (StepEvent.touches_insSingle z v).symm
  | insPair z w => exact decidable_of_iff (v = z ∨ v = w) (StepEvent.touches_insPair z w v).symm

/-- Candidate set `Z = { u ∈ V' \ V(P) | u v_k ∈ E' ∧ σ(u) = ⊥ }` (Line 6, `main.tex:144`). -/
def candSet (G' : SimpleGraph V') [Fintype V'] [DecidableEq V'] [DecidableRel G'.Adj]
    (st : AlgoState V') (vk : V') : Finset V' :=
  Finset.univ.filter fun u ↦ u ∉ st.revP ∧ G'.Adj u vk ∧ st.σ u = none

/-- Membership characterization for `candSet`. -/
theorem mem_candSet {G' : SimpleGraph V'} [Fintype V'] [DecidableEq V'] [DecidableRel G'.Adj]
    {st : AlgoState V'} {vk u : V'} :
    u ∈ candSet G' st vk ↔ u ∉ st.revP ∧ G'.Adj u vk ∧ st.σ u = none := by
  simp [candSet]

/-- Initial state of Algorithm 1 (`main.tex:139-141`): `R = {v₀, v₁}`, `P = v₀ v₁`, `σ = τ = ⊥`. -/
def algoInit [DecidableEq V'] (v₀ v₁ : V') : AlgoState V' where
  revP := [v₁, v₀]
  R := {v₀, v₁}
  σ := fun _ ↦ none
  τ := fun _ ↦ none

@[simp] theorem algoInit_revP [DecidableEq V'] (v₀ v₁ : V') :
    (algoInit v₀ v₁).revP = [v₁, v₀] := by rfl

@[simp] theorem algoInit_R [DecidableEq V'] (v₀ v₁ : V') :
    (algoInit v₀ v₁).R = {v₀, v₁} := by rfl

@[simp] theorem algoInit_σ [DecidableEq V'] (v₀ v₁ u : V') :
    (algoInit v₀ v₁).σ u = none := by rfl

@[simp] theorem algoInit_τ [DecidableEq V'] (v₀ v₁ u : V') :
    (algoInit v₀ v₁).τ u = none := by rfl

/-- One iteration of the while loop of Algorithm 1 (Lines 4–15, `main.tex:142-154`), returning
the next state and the `StepEvent`. Once `|P| < 1` (`revP.length < 2`), the state stays fixed
with event `.halted`. -/
def algoStepWithEvent (G' : SimpleGraph V') [Fintype V'] [DecidableEq V'] [DecidableRel G'.Adj]
    (rule : ChoiceRule V') (st : AlgoState V') : AlgoState V' × StepEvent V' :=
  match st.revP with
  | vk :: vkm1 :: rest =>
    let Z := candSet G' st vk
    if hZ : Z.Nonempty then
      let z := rule.choose Z hZ
      match st.τ z with
      | none =>
        ({ revP := z :: st.revP, R := insert z st.R, σ := st.σ, τ := st.τ }, .insSingle z)
      | some w =>
        ({ revP := w :: z :: st.revP, R := insert z st.R, σ := st.σ, τ := st.τ }, .insPair z w)
    else
      let σ' := Function.update (Function.update st.σ vkm1 (some vk)) vk none
      let τ' := Function.update (Function.update st.τ vk (some vkm1)) vkm1 none
      ({ revP := rest, R := st.R, σ := σ', τ := τ' }, .del vkm1 vk)
  | _ => (st, .halted)

/-- The state `(P^s, R^s, σ^s, τ^s)` at the end of step `s` (`main.tex:161`). -/
def algoTrace (G' : SimpleGraph V') [Fintype V'] [DecidableEq V'] [DecidableRel G'.Adj]
    (v₀ v₁ : V') (rule : ChoiceRule V') : ℕ → AlgoState V'
  | 0 => algoInit v₀ v₁
  | s + 1 => (algoStepWithEvent G' rule (algoTrace G' v₀ v₁ rule s)).1

@[simp] theorem algoTrace_zero {G' : SimpleGraph V'} [Fintype V'] [DecidableEq V']
    [DecidableRel G'.Adj] (v₀ v₁ : V') (rule : ChoiceRule V') :
    algoTrace G' v₀ v₁ rule 0 = algoInit v₀ v₁ := by rfl

@[simp] theorem algoTrace_succ {G' : SimpleGraph V'} [Fintype V'] [DecidableEq V']
    [DecidableRel G'.Adj] (v₀ v₁ : V') (rule : ChoiceRule V') (s : ℕ) :
    algoTrace G' v₀ v₁ rule (s + 1) =
      (algoStepWithEvent G' rule (algoTrace G' v₀ v₁ rule s)).1 := by rfl

/-- The event executed in step `s + 1` (transition from `algoTrace s` to `algoTrace (s + 1)`). -/
def transEvent (G' : SimpleGraph V') [Fintype V'] [DecidableEq V'] [DecidableRel G'.Adj]
    (v₀ v₁ : V') (rule : ChoiceRule V') (s : ℕ) : StepEvent V' :=
  (algoStepWithEvent G' rule (algoTrace G' v₀ v₁ rule s)).2

/-- Characterization of `transEvent` as the second projection of `algoStepWithEvent`. -/
theorem transEvent_eq {G' : SimpleGraph V'} [Fintype V'] [DecidableEq V'] [DecidableRel G'.Adj]
    (v₀ v₁ : V') (rule : ChoiceRule V') (s : ℕ) :
    transEvent G' v₀ v₁ rule s =
      (algoStepWithEvent G' rule (algoTrace G' v₀ v₁ rule s)).2 := by rfl

/-- The set `S_v` of active steps `t < T` touching vertex `v` (`main.tex:217`). -/
def touchStepsUpTo (G' : SimpleGraph V') [Fintype V'] [DecidableEq V'] [DecidableRel G'.Adj]
    (v₀ v₁ : V') (rule : ChoiceRule V') (T : ℕ) (v : V') : Finset (Fin T) :=
  Finset.univ.filter fun t ↦ (transEvent G' v₀ v₁ rule t.1).touches v

/-- Membership characterization for `touchStepsUpTo`. -/
theorem mem_touchStepsUpTo {G' : SimpleGraph V'} [Fintype V'] [DecidableEq V']
    [DecidableRel G'.Adj] {v₀ v₁ : V'} {rule : ChoiceRule V'} {T : ℕ} {v : V'} {t : Fin T} :
    t ∈ touchStepsUpTo G' v₀ v₁ rule T v ↔ (transEvent G' v₀ v₁ rule t.1).touches v := by
  simp [touchStepsUpTo]

/-- A pair `(u, v)` is a match of `(σ, τ)` iff `u ≠ v`, `σ u = some v`, `τ u = none`,
`σ v = none`, and `τ v = some u` (`main.tex:163`). -/
def IsAlgoMatch (σ τ : V' → Option V') (u v : V') : Prop :=
  u ≠ v ∧ σ u = some v ∧ τ u = none ∧ σ v = none ∧ τ v = some u

/-- Characterization of `IsAlgoMatch`. -/
theorem isAlgoMatch_iff {σ τ : V' → Option V'} {u v : V'} :
    IsAlgoMatch σ τ u v ↔ u ≠ v ∧ σ u = some v ∧ τ u = none ∧ σ v = none ∧ τ v = some u :=
  Iff.rfl

/-- A tuple `(σ, τ)` is a valid tuple for `(Q, R)` iff (1) any vertex with `σ ≠ ⊥` or `τ ≠ ⊥`
lies in `R`, and (2) `Q` is partitioned into pairwise disjoint matches of `(σ, τ)`
(`main.tex:163-167`). -/
def ValidTuple (σ τ : V' → Option V') (Q R : Set V') : Prop :=
  (∀ u, σ u ≠ none ∨ τ u ≠ none → u ∈ R) ∧
  ∃ P : Set (Set V'), P.Pairwise Disjoint ∧ ⋃₀ P = Q ∧
    ∀ p ∈ P, ∃ u v, p = {u, v} ∧ IsAlgoMatch σ τ u v

/-- Pointwise characterization of `ValidTuple`: because `σ` and `τ` are functions, disjointness
of the match partition is automatic once every vertex in `Q` has a match partner in `Q`. -/
theorem validTuple_iff_pointwise {σ τ : V' → Option V'} {Q R : Set V'} :
    ValidTuple σ τ Q R ↔
      (∀ u, σ u ≠ none ∨ τ u ≠ none → u ∈ R) ∧
      (∀ u ∈ Q, ∃ v ∈ Q, IsAlgoMatch σ τ u v ∨ IsAlgoMatch σ τ v u) := by
  constructor
  · rintro ⟨h1, P, _, hU, hP⟩
    refine ⟨h1, fun u hu ↦ ?_⟩
    rw [← hU] at hu
    obtain ⟨p, hpP, hup⟩ := Set.mem_sUnion.mp hu
    obtain ⟨a, b, rfl, hm⟩ := hP p hpP
    rcases hup with rfl | rfl
    · refine ⟨b, ?_, Or.inl hm⟩
      rw [← hU]; exact Set.mem_sUnion.mpr ⟨{u, b}, hpP, Or.inr rfl⟩
    · refine ⟨a, ?_, Or.inr hm⟩
      rw [← hU]; exact Set.mem_sUnion.mpr ⟨{a, u}, hpP, Or.inl rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, {p : Set V' | ∃ a ∈ Q, ∃ b ∈ Q, p = {a, b} ∧ IsAlgoMatch σ τ a b}, ?_, ?_, ?_⟩
    · rintro p₁ ⟨a₁, _, b₁, _, rfl, hm₁⟩ p₂ ⟨a₂, _, b₂, _, rfl, hm₂⟩ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      apply hne
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
      · subst h
        have hb : b₁ = b₂ := Option.some.inj (hm₁.2.1.symm.trans hm₂.2.1)
        subst hb; rfl
      · subst h
        exact False.elim (Option.some_ne_none _ (hm₁.2.1.symm.trans hm₂.2.2.2.1))
      · subst h
        exact False.elim (Option.some_ne_none _ (hm₂.2.1.symm.trans hm₁.2.2.2.1))
      · subst h
        have ha : a₁ = a₂ := Option.some.inj (hm₁.2.2.2.2.symm.trans hm₂.2.2.2.2)
        subst ha; rfl
    · ext x
      simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨a, ha, b, hb, rfl, _⟩, rfl | rfl⟩ <;> assumption
      · intro hx
        obtain ⟨y, hy, hxy | hyx⟩ := h2 x hx
        · exact ⟨{x, y}, ⟨x, hx, y, hy, rfl, hxy⟩, Or.inl rfl⟩
        · exact ⟨{y, x}, ⟨y, hy, x, hx, rfl, hyx⟩, Or.inr rfl⟩
    · rintro p ⟨a, _, b, _, rfl, hm⟩
      exact ⟨a, b, rfl, hm⟩

/-- Reversing a chain of a symmetric relation preserves `List.IsChain`. -/
theorem isChain_reverse_of_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.IsChain R → l.reverse.IsChain R := by
  intro l h
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b tl' =>
      rw [List.isChain_cons_cons] at h
      have htl := ih h.2
      rw [List.reverse_cons]
      refine htl.append (List.isChain_singleton a) ?_
      intro x hx y hy
      have hy' : y = a := Option.some.inj (Option.mem_def.mp hy).symm
      have hx' : x = b := by
        rw [List.getLast?_reverse] at hx
        exact Option.some.inj (Option.mem_def.mp hx).symm
      rw [hx', hy']
      exact hsym a b h.1

/-- Complete case decomposition of `algoStepWithEvent`. -/
theorem algoStepWithEvent_cases {G' : SimpleGraph V'} [Fintype V'] [DecidableEq V']
    [DecidableRel G'.Adj] (rule : ChoiceRule V') (st : AlgoState V') :
    (st.revP.length < 2 ∧ algoStepWithEvent G' rule st = (st, .halted)) ∨
    (∃ vk vkm1 rest, st.revP = vk :: vkm1 :: rest ∧
      ¬ (candSet G' st vk).Nonempty ∧
      algoStepWithEvent G' rule st =
        ({ revP := rest, R := st.R,
           σ := Function.update (Function.update st.σ vkm1 (some vk)) vk none,
           τ := Function.update (Function.update st.τ vk (some vkm1)) vkm1 none },
         .del vkm1 vk)) ∨
    (∃ vk vkm1 rest, st.revP = vk :: vkm1 :: rest ∧
      ∃ hZ : (candSet G' st vk).Nonempty,
        let z := rule.choose (candSet G' st vk) hZ
        (st.τ z = none ∧
          algoStepWithEvent G' rule st =
            ({ revP := z :: st.revP, R := insert z st.R, σ := st.σ, τ := st.τ },
             .insSingle z)) ∨
        (∃ w, st.τ z = some w ∧
          algoStepWithEvent G' rule st =
            ({ revP := w :: z :: st.revP, R := insert z st.R, σ := st.σ, τ := st.τ },
             .insPair z w))) := by
  unfold algoStepWithEvent
  cases hP : st.revP with
  | nil => left; exact ⟨by simp, rfl⟩
  | cons vk tl =>
    cases tl with
    | nil => left; exact ⟨by simp, rfl⟩
    | cons vkm1 rest =>
      by_cases hZ : (candSet G' st vk).Nonempty
      · right; right
        refine ⟨vk, vkm1, rest, rfl, hZ, ?_⟩
        simp only [hZ, dite_true]
        cases st.τ (rule.choose (candSet G' st vk) hZ) with
        | none => left; exact ⟨rfl, rfl⟩
        | some w => right; exact ⟨w, rfl, rfl⟩
      · right; left
        exact ⟨vk, vkm1, rest, rfl, hZ, by simp [hZ]⟩

end AlgorithmDefs

section Correctness

variable {V : Type*}

/-- Full inductive invariant for Algorithm 1 on `(augGraph G V₁, v₀)` extending Lemma 1 (a)–(d)
with boundary properties of `v₀` and `v₁` needed for Proposition 3 and Lemma 2. -/
structure AlgoInv (G : SimpleGraph V) (V₁ : Set V) [DecidableEq V]
    (st : AlgoState (AugVertex V)) : Prop where
  /-- `revP` has no duplicate vertices. -/
  nodup : st.revP.Nodup
  /-- Consecutive vertices of `revP` are adjacent in `G'`. -/
  chain : st.revP.IsChain (augGraph G V₁).Adj
  /-- Every vertex on `revP` belongs to `R`. -/
  subR : ∀ u ∈ st.revP, u ∈ st.R
  /-- `v₀ ∈ R`. -/
  v₀R : AugVertex.v₀ ∈ st.R
  /-- `v₁ ∈ R`. -/
  v₁R : AugVertex.v₁ ∈ st.R
  /-- Whenever `revP` is nonempty, its bottom element is `v₀`. -/
  end_v₀ : st.revP ≠ [] → st.revP.getLast? = some .v₀
  /-- While `v₀` remains on `revP`, `σ v₀ = τ v₀ = none`. -/
  v₀_on_P : AugVertex.v₀ ∈ st.revP → st.σ .v₀ = none ∧ st.τ .v₀ = none
  /-- `τ v₀ = none` throughout the execution. -/
  v₀_τ_none : st.τ .v₀ = none
  /-- If the algorithm stops with `P = [v₀]`, then `σ v₁ ≠ none`. -/
  singleton_v₁ : st.revP = [.v₀] → st.σ .v₁ ≠ none
  /-- `(σ, τ)` is a valid tuple for `(Q, R)`. -/
  valid : ValidTuple st.σ st.τ (st.Q : Set (AugVertex V)) (st.R : Set (AugVertex V))
  /-- Condition (c) of Lemma 1. -/
  c : ∀ v ∈ st.Q, ∀ u, st.σ v = some u →
    (augGraph G V₁).Adj v u ∧ u ∈ st.Q ∧ st.σ u = none
  /-- Condition (d) of Lemma 1. -/
  d : ∀ v ∈ st.Q, st.σ v = none → ∀ u, (augGraph G V₁).Adj v u →
    u ∉ st.revP → u ∈ st.Q ∧ st.σ u ≠ none

/-- Helper: `v₀` and `v₁` sit at the bottom of `revP` whenever `2 ≤ revP.length`. -/
private theorem algoInv_end_v₁ [DecidableEq V] {G : SimpleGraph V} {V₁ : Set V}
    {st : AlgoState (AugVertex V)} (h : AlgoInv G V₁ st)
    {vk vkm1 : AugVertex V} {rest : List (AugVertex V)} (hP : st.revP = vk :: vkm1 :: rest) :
    (rest = [] → vkm1 = .v₀) ∧ (rest = [.v₀] → vkm1 = .v₁) := by
  have hlast := h.end_v₀ (by simp [hP])
  have hch := h.chain
  rw [hP] at hlast hch
  constructor
  · rintro rfl
    simpa using hlast
  · rintro rfl
    have hadj : (augGraph G V₁).Adj vkm1 .v₀ := by
      rw [List.isChain_cons_cons] at hch
      exact (List.isChain_cons_cons.mp hch.2).1
    exact augGraph_adj_v₀_iff.mp hadj.symm

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {V₁ : Set V}
variable [DecidableRel G.Adj] [DecidablePred (· ∈ V₁)]

/-- Helper: preservation of `AlgoInv` across one step of Algorithm 1. -/
private theorem algoInv_step (rule : ChoiceRule (AugVertex V))
    {st : AlgoState (AugVertex V)} (h : AlgoInv G V₁ st) :
    AlgoInv G V₁ (algoStepWithEvent (augGraph G V₁) rule st).1 := by
  rcases algoStepWithEvent_cases (G' := augGraph G V₁) rule st with
    ⟨_, hstep⟩ | ⟨vk, vkm1, rest, hP, hZ, hstep⟩ | ⟨vk, vkm1, rest, hP, hZ, hcase⟩
  · rw [hstep]; exact h
  · -- Case 1 of Lemma 1: `Z = ∅`
    rw [hstep]; dsimp only
    have hZempty : ∀ u, u ∉ st.revP → (augGraph G V₁).Adj u vk → st.σ u ≠ none := by
      intro u huP hadj hσu
      exact hZ ⟨u, mem_candSet.mpr ⟨huP, hadj, hσu⟩⟩
    have hnd := h.nodup
    have hch := h.chain
    rw [hP] at hnd hch
    have hvk_ne_vkm1 : vk ≠ vkm1 := fun heq ↦ (List.nodup_cons.mp hnd).1 (by simp [heq])
    have hvk_not_rest : vk ∉ rest := fun hmem ↦ (List.nodup_cons.mp hnd).1 (by simp [hmem])
    have hvkm1_not_rest : vkm1 ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
    have hadj_edge : (augGraph G V₁).Adj vk vkm1 := (List.isChain_cons_cons.mp hch).1
    have hch_rest : rest.IsChain (augGraph G V₁).Adj :=
      ((List.isChain_cons_cons.mp hch).2).tail
    have hvkR : vk ∈ st.R := h.subR vk (by simp [hP])
    have hvkm1R : vkm1 ∈ st.R := h.subR vkm1 (by simp [hP])
    have hvk_notQ : vk ∉ st.Q := fun hQ ↦ (AlgoState.mem_Q.mp hQ).2 (by simp [hP])
    have hvkm1_notQ : vkm1 ∉ st.Q := fun hQ ↦ (AlgoState.mem_Q.mp hQ).2 (by simp [hP])
    set σ' := Function.update (Function.update st.σ vkm1 (some vk)) vk none
    set τ' := Function.update (Function.update st.τ vk (some vkm1)) vkm1 none
    have hσ'_vk : σ' vk = none := by simp [σ']
    have hσ'_vkm1 : σ' vkm1 = some vk := by simp [σ', hvk_ne_vkm1.symm]
    have hτ'_vkm1 : τ' vkm1 = none := by simp [τ']
    have hτ'_vk : τ' vk = some vkm1 := by simp [τ', hvk_ne_vkm1]
    have hσ'_other : ∀ u, u ≠ vk → u ≠ vkm1 → σ' u = st.σ u := fun u h1 h2 ↦ by
      simp [σ', h1, h2]
    have hτ'_other : ∀ u, u ≠ vk → u ≠ vkm1 → τ' u = st.τ u := fun u h1 h2 ↦ by
      simp [τ', h1, h2]
    have hQ_eq : ({ revP := rest, R := st.R, σ := σ', τ := τ' } :
        AlgoState (AugVertex V)).Q = insert vk (insert vkm1 st.Q) := by
      ext u
      simp only [AlgoState.mem_Q, Finset.mem_insert, hP, List.mem_cons, not_or]
      constructor
      · rintro ⟨huR, hurest⟩
        by_cases h1 : u = vk
        · exact Or.inl h1
        · by_cases h2 : u = vkm1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨huR, h1, h2, hurest⟩)
      · rintro (rfl | rfl | ⟨huR, _, _, hurest⟩)
        · exact ⟨hvkR, hvk_not_rest⟩
        · exact ⟨hvkm1R, hvkm1_not_rest⟩
        · exact ⟨huR, hurest⟩
    have hvalid_pt := validTuple_iff_pointwise.mp h.valid
    have hend := algoInv_end_v₁ h hP
    have hv₀_ne_vk : AugVertex.v₀ ≠ vk := by
      intro heq
      have hlast := h.end_v₀ (by simp [hP])
      rw [hP, List.getLast?_cons_of_ne_nil (by simp)] at hlast
      exact (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_of_getLast? hlast)
    refine
      { nodup := hnd_rest
        chain := hch_rest
        subR := fun u hu ↦ h.subR u (by simp [hP, hu])
        v₀R := h.v₀R
        v₁R := h.v₁R
        end_v₀ := fun hne ↦ by
          have hlast := h.end_v₀ (by simp [hP])
          rw [hP, List.getLast?_cons_of_ne_nil (by simp),
            List.getLast?_cons_of_ne_nil hne] at hlast
          exact hlast
        v₀_on_P := fun hv₀ ↦ by
          dsimp only at hv₀ ⊢
          have hv₀_ne_vkm1 : AugVertex.v₀ ≠ vkm1 := fun heq ↦ hvkm1_not_rest (heq ▸ hv₀)
          rw [hσ'_other _ hv₀_ne_vk hv₀_ne_vkm1, hτ'_other _ hv₀_ne_vk hv₀_ne_vkm1]
          exact h.v₀_on_P (by simp [hP, hv₀])
        v₀_τ_none := by
          dsimp only
          by_cases hv₀_vkm1 : AugVertex.v₀ = vkm1
          · rw [hv₀_vkm1]; exact hτ'_vkm1
          · rw [hτ'_other _ hv₀_ne_vk hv₀_vkm1]; exact h.v₀_τ_none
        singleton_v₁ := fun hrest ↦ by
          dsimp only at hrest ⊢
          have hv₁eq : vkm1 = .v₁ := hend.2 hrest
          rw [← hv₁eq, hσ'_vkm1]; exact Option.some_ne_none _
        valid := by
          rw [hQ_eq, validTuple_iff_pointwise]
          dsimp only
          refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
          · by_cases h1 : u = vk
            · exact h1 ▸ hvkR
            · by_cases h2 : u = vkm1
              · exact h2 ▸ hvkm1R
              · rw [hσ'_other u h1 h2, hτ'_other u h1 h2] at hu
                exact hvalid_pt.1 u hu
          · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu ⊢
            rcases hu with rfl | rfl | huQ
            · refine ⟨vkm1, Or.inr (Or.inl rfl), Or.inr
                ⟨hvk_ne_vkm1.symm, hσ'_vkm1, hτ'_vkm1, hσ'_vk, hτ'_vk⟩⟩
            · refine ⟨vk, Or.inl rfl, Or.inl
                ⟨hvk_ne_vkm1.symm, hσ'_vkm1, hτ'_vkm1, hσ'_vk, hτ'_vk⟩⟩
            · have hu1 : u ≠ vk := fun heq ↦ hvk_notQ (heq ▸ huQ)
              have hu2 : u ≠ vkm1 := fun heq ↦ hvkm1_notQ (heq ▸ huQ)
              obtain ⟨y, hyQ, hm | hm⟩ := hvalid_pt.2 u huQ
              · have hy1 : y ≠ vk := fun heq ↦ hvk_notQ (heq ▸ hyQ)
                have hy2 : y ≠ vkm1 := fun heq ↦ hvkm1_notQ (heq ▸ hyQ)
                refine ⟨y, Or.inr (Or.inr hyQ), Or.inl ⟨hm.1, ?_, ?_, ?_, ?_⟩⟩
                · rw [hσ'_other u hu1 hu2]; exact hm.2.1
                · rw [hτ'_other u hu1 hu2]; exact hm.2.2.1
                · rw [hσ'_other y hy1 hy2]; exact hm.2.2.2.1
                · rw [hτ'_other y hy1 hy2]; exact hm.2.2.2.2
              · have hy1 : y ≠ vk := fun heq ↦ hvk_notQ (heq ▸ hyQ)
                have hy2 : y ≠ vkm1 := fun heq ↦ hvkm1_notQ (heq ▸ hyQ)
                refine ⟨y, Or.inr (Or.inr hyQ), Or.inr ⟨hm.1, ?_, ?_, ?_, ?_⟩⟩
                · rw [hσ'_other y hy1 hy2]; exact hm.2.1
                · rw [hτ'_other y hy1 hy2]; exact hm.2.2.1
                · rw [hσ'_other u hu1 hu2]; exact hm.2.2.2.1
                · rw [hτ'_other u hu1 hu2]; exact hm.2.2.2.2
        c := by
          rw [hQ_eq]
          intro v hv u hσv
          dsimp only at hσv ⊢
          simp only [Finset.mem_insert] at hv ⊢
          rcases hv with rfl | rfl | hvQ
          · rw [hσ'_vk] at hσv; cases hσv
          · rw [hσ'_vkm1] at hσv
            cases Option.some.inj hσv
            exact ⟨hadj_edge.symm, Or.inl rfl, hσ'_vk⟩
          · have hv1 : v ≠ vk := fun heq ↦ hvk_notQ (heq ▸ hvQ)
            have hv2 : v ≠ vkm1 := fun heq ↦ hvkm1_notQ (heq ▸ hvQ)
            rw [hσ'_other v hv1 hv2] at hσv
            obtain ⟨hadj, huQ, hσu⟩ := h.c v hvQ u hσv
            have hu1 : u ≠ vk := fun heq ↦ hvk_notQ (heq ▸ huQ)
            have hu2 : u ≠ vkm1 := fun heq ↦ hvkm1_notQ (heq ▸ huQ)
            exact ⟨hadj, Or.inr (Or.inr huQ), by rw [hσ'_other u hu1 hu2]; exact hσu⟩
        d := by
          rw [hQ_eq]
          intro v hv hσv u hadj hu_not_rest
          dsimp only at hσv hu_not_rest ⊢
          simp only [Finset.mem_insert] at hv ⊢
          rcases hv with hvk_eq | hvkm1_eq | hvQ
          · subst hvk_eq
            by_cases hu_vkm1 : u = vkm1
            · subst hu_vkm1
              exact ⟨Or.inr (Or.inl rfl), by rw [hσ'_vkm1]; exact Option.some_ne_none _⟩
            · have hu_vk : u ≠ v := fun heq ↦ (augGraph G V₁).loopless.irrefl _ (heq ▸ hadj)
              have hu_notP : u ∉ st.revP := by simp [hP, hu_vk, hu_vkm1, hu_not_rest]
              have hσu : st.σ u ≠ none := hZempty u hu_notP hadj.symm
              have huR : u ∈ st.R := hvalid_pt.1 u (Or.inl hσu)
              have huQ : u ∈ st.Q := AlgoState.mem_Q.mpr ⟨huR, hu_notP⟩
              exact ⟨Or.inr (Or.inr huQ), by rw [hσ'_other u hu_vk hu_vkm1]; exact hσu⟩
          · subst hvkm1_eq
            rw [hσ'_vkm1] at hσv; cases hσv
          · have hv1 : v ≠ vk := fun heq ↦ hvk_notQ (heq ▸ hvQ)
            have hv2 : v ≠ vkm1 := fun heq ↦ hvkm1_notQ (heq ▸ hvQ)
            rw [hσ'_other v hv1 hv2] at hσv
            by_cases hu_vkm1 : u = vkm1
            · subst hu_vkm1
              exact ⟨Or.inr (Or.inl rfl), by rw [hσ'_vkm1]; exact Option.some_ne_none _⟩
            · by_cases hu_vk : u = vk
              · subst hu_vk
                have hv_notP : v ∉ st.revP := (AlgoState.mem_Q.mp hvQ).2
                exact False.elim (hZempty v hv_notP hadj hσv)
              · have hu_notP : u ∉ st.revP := by simp [hP, hu_vk, hu_vkm1, hu_not_rest]
                obtain ⟨huQ, hσu⟩ := h.d v hvQ hσv u hadj hu_notP
                exact ⟨Or.inr (Or.inr huQ), by rw [hσ'_other u hu_vk hu_vkm1]; exact hσu⟩ }
  · -- Case 2 of Lemma 1: `Z ≠ ∅`
    set z := rule.choose (candSet (augGraph G V₁) st vk) hZ
    have hzZ : z ∈ candSet (augGraph G V₁) st vk := rule.choose_mem _ hZ
    obtain ⟨hz_notP, hz_adj, hz_σ⟩ := mem_candSet.mp hzZ
    have hvalid_pt := validTuple_iff_pointwise.mp h.valid
    rcases hcase with ⟨hτz, hstep⟩ | ⟨w, hτz, hstep⟩
    · -- Subcase `w = ⊥`
      rw [hstep]; dsimp only
      have hz_notR : z ∉ st.R := by
        intro hzR
        have hzQ : z ∈ st.Q := AlgoState.mem_Q.mpr ⟨hzR, hz_notP⟩
        obtain ⟨y, _, hm | hm⟩ := hvalid_pt.2 z hzQ
        · exact Option.some_ne_none _ (hm.2.1.symm.trans hz_σ)
        · exact Option.some_ne_none _ (hm.2.2.2.2.symm.trans hτz)
      have hQ_eq : ({ revP := z :: st.revP, R := insert z st.R, σ := st.σ, τ := st.τ } :
          AlgoState (AugVertex V)).Q = st.Q := by
        ext u
        simp only [AlgoState.mem_Q, Finset.mem_insert, List.mem_cons, not_or]
        constructor
        · rintro ⟨rfl | huR, hne, huP⟩
          · exact False.elim (hne rfl)
          · exact ⟨huR, huP⟩
        · rintro ⟨huR, huP⟩
          exact ⟨Or.inr huR, fun heq ↦ hz_notR (heq ▸ huR), huP⟩
      refine
        { nodup := List.nodup_cons.mpr ⟨hz_notP, h.nodup⟩
          chain := by rw [hP]; exact List.isChain_cons_cons.mpr ⟨hz_adj, hP ▸ h.chain⟩
          subR := fun u hu ↦ by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (h.subR u hu')
          v₀R := Finset.mem_insert_of_mem h.v₀R
          v₁R := Finset.mem_insert_of_mem h.v₁R
          end_v₀ := fun _ ↦ by
            rw [List.getLast?_cons_of_ne_nil (by simp [hP])]
            exact h.end_v₀ (by simp [hP])
          v₀_on_P := fun hv₀ ↦ by
            rcases List.mem_cons.mp hv₀ with hzv₀ | hv₀'
            · exact False.elim (hz_notR (hzv₀ ▸ h.v₀R))
            · exact h.v₀_on_P hv₀'
          v₀_τ_none := h.v₀_τ_none
          singleton_v₁ := fun heq ↦ by simp [hP] at heq
          valid := by
            rw [hQ_eq, validTuple_iff_pointwise]
            exact ⟨fun u hu ↦ Finset.mem_insert_of_mem (hvalid_pt.1 u hu), hvalid_pt.2⟩
          c := by rw [hQ_eq]; exact h.c
          d := by
            rw [hQ_eq]
            intro v hv hσv u hadj huP
            exact h.d v hv hσv u hadj (fun hu' ↦ huP (List.mem_cons_of_mem z hu')) }
    · -- Subcase `w ≠ ⊥`
      rw [hstep]; dsimp only
      have hzR : z ∈ st.R := hvalid_pt.1 z (Or.inr (by simp [hτz]))
      have hzQ : z ∈ st.Q := AlgoState.mem_Q.mpr ⟨hzR, hz_notP⟩
      have hwm : w ∈ st.Q ∧ IsAlgoMatch st.σ st.τ w z := by
        obtain ⟨y, hyQ, hm | hm⟩ := hvalid_pt.2 z hzQ
        · exact False.elim (Option.some_ne_none _ (hm.2.1.symm.trans hz_σ))
        · have hyw : y = w := Option.some.inj (hm.2.2.2.2.symm.trans hτz)
          subst hyw; exact ⟨hyQ, hm⟩
      obtain ⟨hwQ, hw_match⟩ := hwm
      have hwR : w ∈ st.R := (AlgoState.mem_Q.mp hwQ).1
      have hw_notP : w ∉ st.revP := (AlgoState.mem_Q.mp hwQ).2
      have hzw_adj : (augGraph G V₁).Adj w z := (h.c w hwQ z hw_match.2.1).1
      have hR_eq : insert z st.R = st.R := Finset.insert_eq_of_mem hzR
      have hQ_eq : ({ revP := w :: z :: st.revP, R := insert z st.R, σ := st.σ, τ := st.τ } :
          AlgoState (AugVertex V)).Q = (st.Q.erase z).erase w := by
        ext u
        simp only [AlgoState.mem_Q, hR_eq, List.mem_cons, not_or, Finset.mem_erase]
        tauto
      refine
        { nodup := List.nodup_cons.mpr ⟨fun hw' ↦ by
              rcases List.mem_cons.mp hw' with rfl | hw''
              · exact hw_match.1 rfl
              · exact hw_notP hw'',
            List.nodup_cons.mpr ⟨hz_notP, h.nodup⟩⟩
          chain := by
            rw [hP]
            exact List.isChain_cons_cons.mpr ⟨hzw_adj,
              List.isChain_cons_cons.mpr ⟨hz_adj, hP ▸ h.chain⟩⟩
          subR := fun u hu ↦ by
            rw [hR_eq]
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hwR
            · rcases List.mem_cons.mp hu' with rfl | hu''
              · exact hzR
              · exact h.subR u hu''
          v₀R := by rw [hR_eq]; exact h.v₀R
          v₁R := by rw [hR_eq]; exact h.v₁R
          end_v₀ := fun _ ↦ by
            rw [List.getLast?_cons_of_ne_nil (by simp [hP]),
              List.getLast?_cons_of_ne_nil (by simp [hP])]
            exact h.end_v₀ (by simp [hP])
          v₀_on_P := fun hv₀ ↦ by
            have hne_z : AugVertex.v₀ ≠ z := fun heq ↦ by
              have := h.v₀_τ_none; rw [heq, hτz] at this; cases this
            have hne_w : AugVertex.v₀ ≠ w := fun heq ↦
              hw_notP (heq ▸ List.mem_of_getLast? (h.end_v₀ (by simp [hP])))
            rcases List.mem_cons.mp hv₀ with h1 | h2
            · exact False.elim (hne_w h1)
            · rcases List.mem_cons.mp h2 with h3 | h4
              · exact False.elim (hne_z h3)
              · exact h.v₀_on_P h4
          v₀_τ_none := h.v₀_τ_none
          singleton_v₁ := fun heq ↦ by simp [hP] at heq
          valid := by
            rw [hQ_eq, hR_eq, validTuple_iff_pointwise]
            refine ⟨hvalid_pt.1, fun u hu ↦ ?_⟩
            simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff,
              Finset.mem_coe] at hu ⊢
            obtain ⟨⟨huQ, huz⟩, huw⟩ := hu
            obtain ⟨y, hyQ, hm | hm⟩ := hvalid_pt.2 u huQ
            · have hyw : y ≠ w := fun heq ↦ by
                subst heq
                exact Option.some_ne_none _ (hw_match.2.1.symm.trans hm.2.2.2.1)
              have hyz : y ≠ z := fun heq ↦ by
                subst heq
                exact huw (Option.some.inj (hm.2.2.2.2.symm.trans hw_match.2.2.2.2))
              exact ⟨y, ⟨⟨hyQ, hyz⟩, hyw⟩, Or.inl hm⟩
            · have hyz : y ≠ z := fun heq ↦ by
                subst heq
                exact Option.some_ne_none _ (hm.2.1.symm.trans hz_σ)
              have hyw : y ≠ w := fun heq ↦ by
                subst heq
                exact huz (Option.some.inj (hm.2.1.symm.trans hw_match.2.1))
              exact ⟨y, ⟨⟨hyQ, hyz⟩, hyw⟩, Or.inr hm⟩
          c := by
            rw [hQ_eq]
            intro v hv u hσv
            simp only [Finset.mem_erase] at hv ⊢
            obtain ⟨hvw, hvz, hvQ⟩ := hv
            obtain ⟨hadj, huQ, hσu⟩ := h.c v hvQ u hσv
            have huw : u ≠ w := fun heq ↦ by
              subst heq
              exact Option.some_ne_none _ (hw_match.2.1.symm.trans hσu)
            have huz : u ≠ z := fun heq ↦ by
              subst heq
              obtain ⟨y, _, hm | hm⟩ := hvalid_pt.2 v hvQ
              · have hyz : y = z := Option.some.inj (hm.2.1.symm.trans hσv)
                subst hyz
                exact hvw (Option.some.inj (hm.2.2.2.2.symm.trans hτz))
              · exact Option.some_ne_none _ (hσv.symm.trans hm.2.2.2.1)
            exact ⟨hadj, ⟨huw, huz, huQ⟩, hσu⟩
          d := by
            rw [hQ_eq]
            intro v hv hσv u hadj huP
            simp only [Finset.mem_erase] at hv ⊢
            obtain ⟨_, _, hvQ⟩ := hv
            simp only [List.mem_cons, not_or] at huP
            obtain ⟨huw, huz, huP'⟩ := huP
            obtain ⟨huQ, hσu⟩ := h.d v hvQ hσv u hadj huP'
            exact ⟨⟨huw, huz, huQ⟩, hσu⟩ }

/-- `AlgoInv` holds at every step `s` of Algorithm 1. -/
theorem algoInv_trace (rule : ChoiceRule (AugVertex V)) (s : ℕ) :
    AlgoInv G V₁ (algoTrace (augGraph G V₁) .v₀ .v₁ rule s) := by
  induction s with
  | zero =>
    have hQempty : (algoInit (AugVertex.v₀ : AugVertex V) .v₁).Q = ∅ := by
      ext x; simp [AlgoState.mem_Q, algoInit]; tauto
    refine
      { nodup := by simp [algoTrace, algoInit]
        chain := by simp [algoTrace, algoInit]
        subR := fun u hu ↦ by simp [algoTrace, algoInit] at hu ⊢; tauto
        v₀R := by simp [algoTrace, algoInit]
        v₁R := by simp [algoTrace, algoInit]
        end_v₀ := fun _ ↦ by simp [algoTrace, algoInit]
        v₀_on_P := fun _ ↦ by simp [algoTrace, algoInit]
        v₀_τ_none := by simp [algoTrace, algoInit]
        singleton_v₁ := fun h ↦ by simp [algoTrace, algoInit] at h
        valid := by
          rw [validTuple_iff_pointwise]
          exact ⟨fun u hu ↦ by simp [algoTrace, algoInit] at hu,
            fun u hu ↦ by simp [algoTrace, hQempty] at hu⟩
        c := fun v hv ↦ by simp [algoTrace, hQempty] at hv
        d := fun v hv ↦ by simp [algoTrace, hQempty] at hv }
  | succ s ih =>
    exact algoInv_step rule ih

/-- **Lemma 1** (`\label{lem1}`, `main.tex:171-178`): at the end of every step `s` of
Algorithm 1, (a) `P^s` is a path in `G'` with `V(P^s) ⊆ R^s`, (b) `(σ^s, τ^s)` is a valid tuple
for `(Q^s, R^s)`, (c) every `v ∈ Q^s` with `σ^s(v) = u` has `u ∈ N_{G'}(v) ∩ Q^s` and
`σ^s(u) = ⊥`, and (d) every `v ∈ Q^s` with `σ^s(v) = ⊥` and `u ∈ N_{G'}(v) \ V(P^s)` has
`u ∈ Q^s` and `σ^s(u) ≠ ⊥`. -/
theorem lem1 (rule : ChoiceRule (AugVertex V)) (s : ℕ) :
    let st := algoTrace (augGraph G V₁) .v₀ .v₁ rule s
    (IsGraphPath (augGraph G V₁) st.path ∧ ∀ u ∈ st.path, u ∈ st.R) ∧
    ValidTuple st.σ st.τ (st.Q : Set (AugVertex V)) (st.R : Set (AugVertex V)) ∧
    (∀ v ∈ st.Q, ∀ u, st.σ v = some u →
      (augGraph G V₁).Adj v u ∧ u ∈ st.Q ∧ st.σ u = none) ∧
    (∀ v ∈ st.Q, st.σ v = none → ∀ u, (augGraph G V₁).Adj v u →
      u ∉ st.path → u ∈ st.Q ∧ st.σ u ≠ none) := by
  have h := algoInv_trace (G := G) (V₁ := V₁) rule s
  refine ⟨⟨isGraphPath_iff.mpr ⟨List.nodup_reverse.mpr h.nodup,
      isChain_reverse_of_symm (fun _ _ hadj ↦ hadj.symm) h.chain⟩,
      fun u hu ↦ h.subR u (List.mem_reverse.mp hu)⟩,
    h.valid, h.c, ?_⟩
  intro v hv hσv u hadj hu
  exact h.d v hv hσv u hadj (fun hm ↦ hu (List.mem_reverse.mpr hm))

/-- **Proposition 3** (`\label{prop3}`, `main.tex:202-203`): whenever Algorithm 1 has terminated
at step `s` (`|P^s| < 1`, i.e., `st.revP.length < 2`), `(R^s, σ^s)` is a valid assignment for
`(G', v₀)`. -/
theorem prop3 (rule : ChoiceRule (AugVertex V)) {s : ℕ}
    (hdone : (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).revP.length < 2) :
    ∃ A : GraphAssignment (augGraph G V₁) .v₀,
      A.R = ((algoTrace (augGraph G V₁) .v₀ .v₁ rule s).R : Set (AugVertex V)) ∧
      A.σ = (algoTrace (augGraph G V₁) .v₀ .v₁ rule s).σ := by
  have h := algoInv_trace (G := G) (V₁ := V₁) rule s
  set st := algoTrace (augGraph G V₁) .v₀ .v₁ rule s
  have hP_cases : st.revP = [] ∨ st.revP = [.v₀] := by
    cases hP : st.revP with
    | nil => exact Or.inl rfl
    | cons a l =>
      cases l with
      | nil =>
        have hlast := h.end_v₀ (by simp [hP])
        rw [hP] at hlast
        cases Option.some.inj hlast
        exact Or.inr rfl
      | cons b l' =>
        rw [hP] at hdone; simp at hdone
  have hvalid_pt := validTuple_iff_pointwise.mp h.valid
  have hσ_in_Q : ∀ w u, st.σ w = some u → w ∈ st.Q := by
    intro w u hσw
    have hwR : w ∈ st.R := hvalid_pt.1 w (Or.inl (by simp [hσw]))
    apply AlgoState.mem_Q.mpr ⟨hwR, ?_⟩
    rcases hP_cases with hnil | hsing
    · simp [hnil]
    · rw [hsing, List.mem_singleton]
      rintro rfl
      have hv₀ := (h.v₀_on_P (by simp [hsing])).1
      rw [hv₀] at hσw; cases hσw
  refine ⟨{
    R := (st.R : Set (AugVertex V))
    σ := st.σ
    v₀_mem := h.v₀R
    c1 := fun v _ u hσv ↦ by
      have hvQ : v ∈ st.Q := hσ_in_Q v u hσv
      obtain ⟨hadj, huQ, hσu⟩ := h.c v hvQ u hσv
      exact ⟨hadj, (AlgoState.mem_Q.mp huQ).1, hσu⟩
    c2 := fun v hv hσv u hadj ↦ by
      rcases hP_cases with hnil | hsing
      · have hvQ : v ∈ st.Q := AlgoState.mem_Q.mpr ⟨hv, by simp [hnil]⟩
        obtain ⟨huQ, hσu⟩ := h.d v hvQ hσv u hadj (by simp [hnil])
        exact ⟨(AlgoState.mem_Q.mp huQ).1, hσu⟩
      · by_cases hv₀ : v = .v₀
        · subst hv₀
          have hu₁ : u = .v₁ := augGraph_adj_v₀_iff.mp hadj
          subst hu₁
          exact ⟨h.v₁R, h.singleton_v₁ hsing⟩
        · have hvQ : v ∈ st.Q := AlgoState.mem_Q.mpr ⟨hv, by simp [hsing, hv₀]⟩
          by_cases hu₀ : u = .v₀
          · subst hu₀
            have hv₁ : v = .v₁ := augGraph_adj_v₀_iff.mp hadj.symm
            subst hv₁
            exact False.elim (h.singleton_v₁ hsing hσv)
          · obtain ⟨huQ, hσu⟩ := h.d v hvQ hσv u hadj (by simp [hsing, hu₀])
            exact ⟨(AlgoState.mem_Q.mp huQ).1, hσu⟩
    c3_card := fun v _ w₁ hw₁ w₂ hw₂ ↦ by
      have hw₁Q : w₁ ∈ st.Q := hσ_in_Q w₁ v hw₁
      have hw₂Q : w₂ ∈ st.Q := hσ_in_Q w₂ v hw₂
      obtain ⟨y₁, _, hm₁ | hm₁⟩ := hvalid_pt.2 w₁ hw₁Q
      · have hy₁ : y₁ = v := Option.some.inj (hm₁.2.1.symm.trans hw₁)
        obtain ⟨y₂, _, hm₂ | hm₂⟩ := hvalid_pt.2 w₂ hw₂Q
        · have hy₂ : y₂ = v := Option.some.inj (hm₂.2.1.symm.trans hw₂)
          have hτ₁ : st.τ v = some w₁ := hy₁ ▸ hm₁.2.2.2.2
          have hτ₂ : st.τ v = some w₂ := hy₂ ▸ hm₂.2.2.2.2
          exact Option.some.inj (hτ₁.symm.trans hτ₂)
        · exact False.elim (Option.some_ne_none _ (hw₂.symm.trans hm₂.2.2.2.1))
      · exact False.elim (Option.some_ne_none _ (hw₁.symm.trans hm₁.2.2.2.1))
    c3_v₀ := fun w hw ↦ by
      have hwQ : w ∈ st.Q := hσ_in_Q w .v₀ hw
      obtain ⟨y, _, hm | hm⟩ := hvalid_pt.2 w hwQ
      · have hy : y = .v₀ := Option.some.inj (hm.2.1.symm.trans hw)
        subst hy
        have := h.v₀_τ_none
        rw [hm.2.2.2.2] at this
        cases this
      · exact Option.some_ne_none _ (hw.symm.trans hm.2.2.2.1)
  }, rfl, rfl⟩

end Correctness

end Papers.arxiv_2211_00711
