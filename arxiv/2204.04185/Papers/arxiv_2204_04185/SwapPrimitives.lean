module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04185.Defs

import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Swap-Protocol Combinators and Appendix A Train Advancement (`alg:train`)

Provides reusable `SwapLayer`/`SwapProtocol` combinators and formalizes Appendix A Algorithm 1
(`alg:train`) and Lemma A.3 (`trains`) of *Quantum Routing with Teleportation* (`arXiv:2204.04185`).

## Main definitions

* `Papers.arxiv_2204_04185.SwapLayer.ofDisjointEdges`: builds a `SwapLayer G` from any list of
  vertex-disjoint adjacent pairs.
* `Papers.arxiv_2204_04185.SwapProtocol.ofLocal`, `conjugateLocal`, `pad`, `liftInduced`,
  `parallelDisjoint`: depth-preserving local, padded, induced-subgraph, and parallel combinators.
* `Papers.arxiv_2204_04185.trainAdvanceFull`, `trainAdvanceSlot`: Appendix A Algorithm 1
  (`alg:train`) advancing vertex-disjoint simple paths by 1 vertex in exact full depth 5
  (inter-vertex depth 2).

## Main results

* `Papers.arxiv_2204_04185.trainAdvanceFull_length`, `trainAdvanceFull_interDepth`,
  `trainAdvanceFull_eval_data`: Lemma A.3 (`trains`).
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph

/-! ### 1. Disjoint-edge swap layers and parallel protocol combinators -/

section SwapBuilders

variable {V : Type*} {G : SimpleGraph V} {a : ℕ}

private theorem nodup_flatMap_pair_unique {es : List (V × V)}
    (hnd : (es.flatMap fun e ↦ [e.1, e.2]).Nodup) :
    (∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁.1 = e₂.1 → e₁ = e₂) ∧
    (∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁.2 = e₂.2 → e₁ = e₂) ∧
    (∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁.1 ≠ e₂.2) := by
  induction es with
  | nil =>
    exact ⟨fun _ h ↦ (List.not_mem_nil h).elim, fun _ h ↦ (List.not_mem_nil h).elim,
      fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd
    obtain ⟨h1, h2, h3⟩ := ih hnd.2.2
    refine ⟨?_, ?_, ?_⟩
    · intro e₁ he₁ e₂ he₂ heq
      rcases List.mem_cons.mp he₁ with rfl | he₁' <;> rcases List.mem_cons.mp he₂ with rfl | he₂'
      · rfl
      · exact (hnd.1.2 (List.mem_flatMap.mpr
          ⟨e₂, he₂', by rw [← heq]; exact List.mem_cons_self⟩)).elim
      · exact (hnd.1.2 (List.mem_flatMap.mpr
          ⟨e₁, he₁', by rw [heq]; exact List.mem_cons_self⟩)).elim
      · exact h1 e₁ he₁' e₂ he₂' heq
    · intro e₁ he₁ e₂ he₂ heq
      rcases List.mem_cons.mp he₁ with rfl | he₁' <;> rcases List.mem_cons.mp he₂ with rfl | he₂'
      · rfl
      · exact (hnd.2.1 (List.mem_flatMap.mpr
          ⟨e₂, he₂', by rw [← heq]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩)).elim
      · exact (hnd.2.1 (List.mem_flatMap.mpr
          ⟨e₁, he₁', by rw [heq]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩)).elim
      · exact h2 e₁ he₁' e₂ he₂' heq
    · intro e₁ he₁ e₂ he₂ heq
      rcases List.mem_cons.mp he₁ with rfl | he₁' <;> rcases List.mem_cons.mp he₂ with rfl | he₂'
      · exact hnd.1.1 heq
      · exact hnd.1.2 (List.mem_flatMap.mpr
          ⟨e₂, he₂', by rw [← heq]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩)
      · exact hnd.2.1 (List.mem_flatMap.mpr
          ⟨e₁, he₁', by rw [heq]; exact List.mem_cons_self⟩)
      · exact h3 e₁ he₁' e₂ he₂' heq

/-- Build a `SwapLayer G` from a list of vertex-disjoint adjacent pairs. -/
noncomputable def SwapLayer.ofDisjointEdges (es : List (V × V))
    (hnd : (es.flatMap fun e ↦ [e.1, e.2]).Nodup)
    (hadj : ∀ e ∈ es, G.Adj e.1 e.2) : SwapLayer G := by
  classical
  let f : V → V := fun w ↦
    if h₁ : ∃ e ∈ es, e.1 = w then h₁.choose.2
    else if h₂ : ∃ e ∈ es, e.2 = w then h₂.choose.1
    else w
  have hu := nodup_flatMap_pair_unique hnd
  have hf_fst : ∀ e ∈ es, f e.1 = e.2 := by
    intro e he
    have h₁ : ∃ e' ∈ es, e'.1 = e.1 := ⟨e, he, rfl⟩
    simp only [f, h₁, ↓reduceDIte]
    exact congrArg Prod.snd (hu.1 h₁.choose h₁.choose_spec.1 e he h₁.choose_spec.2)
  have hf_snd : ∀ e ∈ es, f e.2 = e.1 := by
    intro e he
    have hnot : ¬∃ e' ∈ es, e'.1 = e.2 := fun ⟨e', he', heq⟩ ↦ hu.2.2 e' he' e he heq
    have h₂ : ∃ e' ∈ es, e'.2 = e.2 := ⟨e, he, rfl⟩
    simp only [f, hnot, ↓reduceDIte, h₂]
    exact congrArg Prod.fst (hu.2.1 h₂.choose h₂.choose_spec.1 e he h₂.choose_spec.2)
  have hf_other : ∀ w, w ∉ (es.flatMap fun e ↦ [e.1, e.2]) → f w = w := by
    intro w hw
    have hnot1 : ¬∃ e ∈ es, e.1 = w := fun ⟨e, he, heq⟩ ↦
      hw (List.mem_flatMap.mpr ⟨e, he, by rw [← heq]; exact List.mem_cons_self⟩)
    have hnot2 : ¬∃ e ∈ es, e.2 = w := fun ⟨e, he, heq⟩ ↦
      hw (List.mem_flatMap.mpr
        ⟨e, he, by rw [← heq]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩)
    simp only [f, hnot1, hnot2, ↓reduceDIte]
  have hinv : Function.Involutive f := by
    intro w
    by_cases h₁ : ∃ e ∈ es, e.1 = w
    · rcases h₁ with ⟨e, he, rfl⟩
      rw [hf_fst e he, hf_snd e he]
    · by_cases h₂ : ∃ e ∈ es, e.2 = w
      · rcases h₂ with ⟨e, he, rfl⟩
        rw [hf_snd e he, hf_fst e he]
      · have hnot : w ∉ es.flatMap fun e ↦ [e.1, e.2] := by
          intro hm
          rw [List.mem_flatMap] at hm
          rcases hm with ⟨e, he, hw⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact h₁ ⟨e, he, rfl⟩
          · exact h₂ ⟨e, he, rfl⟩
        rw [hf_other w hnot, hf_other w hnot]
  exact
    { perm := hinv.toPerm f
      involutive := hinv
      adj_of_ne := by
        intro w hne
        change f w ≠ w at hne
        change G.Adj w (f w)
        by_cases h₁ : ∃ e ∈ es, e.1 = w
        · rcases h₁ with ⟨e, he, rfl⟩
          rw [hf_fst e he]
          exact hadj e he
        · by_cases h₂ : ∃ e ∈ es, e.2 = w
          · rcases h₂ with ⟨e, he, rfl⟩
            rw [hf_snd e he]
            exact (hadj e he).symm
          · exfalso
            apply hne
            apply hf_other
            intro hm
            rw [List.mem_flatMap] at hm
            rcases hm with ⟨e, he, hw⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · exact h₁ ⟨e, he, rfl⟩
            · exact h₂ ⟨e, he, rfl⟩ }

theorem SwapLayer.ofDisjointEdges_perm_fst (es : List (V × V))
    (hnd : (es.flatMap fun e ↦ [e.1, e.2]).Nodup)
    (hadj : ∀ e ∈ es, G.Adj e.1 e.2) {e : V × V} (he : e ∈ es) :
    (SwapLayer.ofDisjointEdges es hnd hadj).perm e.1 = e.2 := by
  classical
  have hu := nodup_flatMap_pair_unique hnd
  have h₁ : ∃ e' ∈ es, e'.1 = e.1 := ⟨e, he, rfl⟩
  change (if h : ∃ e' ∈ es, e'.1 = e.1 then h.choose.2
    else if h : ∃ e' ∈ es, e'.2 = e.1 then h.choose.1 else e.1) = e.2
  simp only [h₁, ↓reduceDIte]
  exact congrArg Prod.snd (hu.1 h₁.choose h₁.choose_spec.1 e he h₁.choose_spec.2)

theorem SwapLayer.ofDisjointEdges_perm_snd (es : List (V × V))
    (hnd : (es.flatMap fun e ↦ [e.1, e.2]).Nodup)
    (hadj : ∀ e ∈ es, G.Adj e.1 e.2) {e : V × V} (he : e ∈ es) :
    (SwapLayer.ofDisjointEdges es hnd hadj).perm e.2 = e.1 := by
  have h1 := SwapLayer.ofDisjointEdges_perm_fst es hnd hadj he
  rw [← h1]
  exact (SwapLayer.ofDisjointEdges es hnd hadj).involutive e.1

theorem SwapLayer.ofDisjointEdges_perm_other (es : List (V × V))
    (hnd : (es.flatMap fun e ↦ [e.1, e.2]).Nodup)
    (hadj : ∀ e ∈ es, G.Adj e.1 e.2) {w : V} (hw : w ∉ es.flatMap fun e ↦ [e.1, e.2]) :
    (SwapLayer.ofDisjointEdges es hnd hadj).perm w = w := by
  classical
  have hnot1 : ¬∃ e ∈ es, e.1 = w := fun ⟨e, he, heq⟩ ↦
    hw (List.mem_flatMap.mpr ⟨e, he, by rw [← heq]; exact List.mem_cons_self⟩)
  have hnot2 : ¬∃ e ∈ es, e.2 = w := fun ⟨e, he, heq⟩ ↦
    hw (List.mem_flatMap.mpr
      ⟨e, he, by rw [← heq]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩)
  change (if h : ∃ e ∈ es, e.1 = w then h.choose.2
    else if h : ∃ e ∈ es, e.2 = w then h.choose.1 else w) = w
  simp only [hnot1, hnot2, ↓reduceDIte]

/-- Depth-0 `SwapProtocol` performing only a local data–ancilla permutation at each vertex. -/
def SwapProtocol.ofLocal (G : SimpleGraph V) (loc : V → Equiv.Perm (Fin (a + 1))) :
    SwapProtocol G a where
  initLocal := loc
  steps := []

@[simp]
theorem SwapProtocol.depth_ofLocal (loc : V → Equiv.Perm (Fin (a + 1))) :
    (SwapProtocol.ofLocal G loc).depth = 0 := by
  rfl

@[simp]
theorem SwapProtocol.eval_ofLocal (loc : V → Equiv.Perm (Fin (a + 1))) :
    (SwapProtocol.ofLocal G loc).eval = SwapLayer.localSitePerm loc := by
  rw [SwapProtocol.eval_eq]
  change (SwapLayer.localSitePerm loc).trans (SwapProtocol.evalSteps []) = _
  rw [SwapProtocol.evalSteps_nil, Equiv.trans_refl]

/-- Conjugate a `SwapProtocol` by a depth-0 local permutation `loc` (preserving depth). -/
def SwapProtocol.conjugateLocal (loc : V → Equiv.Perm (Fin (a + 1))) (P : SwapProtocol G a) :
    SwapProtocol G a :=
  (SwapProtocol.ofLocal G loc).append (P.append (SwapProtocol.ofLocal G (fun v ↦ (loc v).symm)))

@[simp]
theorem SwapProtocol.depth_conjugateLocal (loc : V → Equiv.Perm (Fin (a + 1)))
    (P : SwapProtocol G a) :
    (P.conjugateLocal loc).depth = P.depth := by
  simp [conjugateLocal]

theorem SwapProtocol.eval_conjugateLocal (loc : V → Equiv.Perm (Fin (a + 1)))
    (P : SwapProtocol G a) (v : V) (k : Fin (a + 1)) :
    (P.conjugateLocal loc).eval (v, k) =
      ((P.eval (v, loc v k)).1, (loc (P.eval (v, loc v k)).1).symm (P.eval (v, loc v k)).2) := by
  rw [conjugateLocal, eval_append, eval_append, eval_ofLocal, eval_ofLocal]
  simp only [Equiv.trans_apply, SwapLayer.localSitePerm_apply]
  cases P.eval (v, loc v k)
  simp only [SwapLayer.localSitePerm_apply]

/-- Pad a `SwapProtocol` with identity swap layers to reach an exact target depth `d ≥ P.depth`. -/
def SwapProtocol.pad (P : SwapProtocol G a) (d : ℕ) : SwapProtocol G a where
  initLocal := P.initLocal
  steps := P.steps ++ List.replicate (d - P.depth) (SwapLayer.id G, fun _ ↦ 1)

theorem SwapProtocol.depth_pad {P : SwapProtocol G a} {d : ℕ} (h : P.depth ≤ d) :
    (P.pad d).depth = d := by
  have h1 : (P.pad d).depth = P.steps.length + (d - P.depth) := by
    simp [pad, depth]
  rw [h1, ← SwapProtocol.depth_eq]
  omega

theorem SwapProtocol.eval_pad (P : SwapProtocol G a) (d : ℕ) :
    (P.pad d).eval = P.eval := by
  have hrep : ∀ n : ℕ, SwapProtocol.evalSteps
      (List.replicate n (SwapLayer.id G, (fun _ ↦ 1 : V → Equiv.Perm (Fin (a + 1))))) =
      Equiv.refl _ := by
    intro n
    induction n with
    | zero => exact SwapProtocol.evalSteps_nil
    | succ n ih =>
      rw [List.replicate_succ, SwapProtocol.evalSteps_cons, ih, Equiv.trans_refl]
      ext p
      · rcases p with ⟨v, k⟩
        simp only [Equiv.trans_apply, Equiv.refl_apply]
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hk]
      · rcases p with ⟨v, k⟩
        simp only [Equiv.trans_apply, Equiv.refl_apply]
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hk]
  rw [SwapProtocol.eval_eq, SwapProtocol.eval_eq]
  change (SwapLayer.localSitePerm P.initLocal).trans
      (SwapProtocol.evalSteps (P.steps ++ _)) = _
  rw [SwapProtocol.evalSteps_append, hrep, Equiv.trans_refl]

/-- Lift a `SwapLayer` on an induced subgraph `G.induce S` to `G` (fixing vertices outside `S`). -/
noncomputable def SwapLayer.liftInduced (S : Set V)
    (L : SwapLayer (G.induce S)) : SwapLayer G := by
  classical
  let f : V → V := fun v ↦ if hv : v ∈ S then (L.perm ⟨v, hv⟩).1 else v
  have hinv : Function.Involutive f := by
    intro v
    by_cases hv : v ∈ S
    · simp only [f, hv, ↓reduceDIte, (L.perm ⟨v, hv⟩).2]
      exact congrArg Subtype.val (L.involutive ⟨v, hv⟩)
    · simp only [f, hv, ↓reduceDIte]
  exact
    { perm := hinv.toPerm f
      involutive := hinv
      adj_of_ne := by
        intro v hne
        change f v ≠ v at hne
        change G.Adj v (f v)
        by_cases hv : v ∈ S
        · simp only [f, hv, ↓reduceDIte] at hne ⊢
          have hne' : L.perm ⟨v, hv⟩ ≠ ⟨v, hv⟩ := fun h ↦ hne (congrArg Subtype.val h)
          exact L.adj_of_ne ⟨v, hv⟩ hne'
        · simp only [f, hv, ↓reduceDIte] at hne
          exact (hne rfl).elim }

theorem SwapLayer.liftInduced_perm_mem (S : Set V) (L : SwapLayer (G.induce S))
    {v : V} (hv : v ∈ S) :
    (L.liftInduced S).perm v = (L.perm ⟨v, hv⟩).1 := by
  classical
  change (if h : v ∈ S then (L.perm ⟨v, h⟩).1 else v) = _
  simp only [hv, ↓reduceDIte]

theorem SwapLayer.liftInduced_perm_not_mem (S : Set V) (L : SwapLayer (G.induce S))
    {v : V} (hv : v ∉ S) :
    (L.liftInduced S).perm v = v := by
  classical
  change (if h : v ∈ S then (L.perm ⟨v, h⟩).1 else v) = v
  simp only [hv, ↓reduceDIte]

/-- Lift a `SwapProtocol` on `G.induce S` to `G`, acting as the identity outside `S`. -/
noncomputable def SwapProtocol.liftInduced (S : Set V)
    (P : SwapProtocol (G.induce S) a) : SwapProtocol G a := by
  classical
  exact
    { initLocal := fun v ↦ if hv : v ∈ S then P.initLocal ⟨v, hv⟩ else 1
      steps := P.steps.map fun s ↦
        (s.1.liftInduced S, fun v ↦ if hv : v ∈ S then s.2 ⟨v, hv⟩ else 1) }

@[simp]
theorem SwapProtocol.depth_liftInduced (S : Set V) (P : SwapProtocol (G.induce S) a) :
    (P.liftInduced S).depth = P.depth := by
  simp [liftInduced, depth]

theorem SwapProtocol.eval_liftInduced_mem (S : Set V)
    (P : SwapProtocol (G.induce S) a) {v : V} (hv : v ∈ S) (k : Fin (a + 1)) :
    (P.liftInduced S).eval (v, k) = ((P.eval (⟨v, hv⟩, k)).1.1, (P.eval (⟨v, hv⟩, k)).2) := by
  classical
  have hsteps : ∀ (s : List (SwapLayer (G.induce S) × (S → Equiv.Perm (Fin (a + 1)))))
      (u : S) (j : Fin (a + 1)),
      evalSteps (s.map fun x ↦ (x.1.liftInduced S, fun w ↦ if hw : w ∈ S then x.2 ⟨w, hw⟩ else 1))
        (u.1, j) =
      ((evalSteps s (u, j)).1.1, (evalSteps s (u, j)).2) := by
    intro s
    induction s with
    | nil =>
      intro u j
      simp only [List.map_nil, evalSteps_nil, Equiv.refl_apply]
    | cons hd tl ih =>
      rcases hd with ⟨L, post⟩
      intro u j
      simp only [List.map_cons, evalSteps_cons, Equiv.trans_apply]
      by_cases hj : j = 0
      · subst hj
        simp only [SwapLayer.toSitePerm_zero, SwapLayer.liftInduced_perm_mem S L u.2,
          SwapLayer.localSitePerm_apply, (L.perm u).2, ↓reduceDIte]
        exact ih (L.perm u) _
      · simp only [SwapLayer.toSitePerm_ne_zero _ _ _ hj, SwapLayer.localSitePerm_apply, u.2,
          ↓reduceDIte]
        exact ih u _
  rw [SwapProtocol.eval_eq, SwapProtocol.eval_eq]
  simp only [liftInduced, Equiv.trans_apply, SwapLayer.localSitePerm_apply, hv, ↓reduceDIte]
  exact hsteps P.steps ⟨v, hv⟩ (P.initLocal ⟨v, hv⟩ k)

theorem SwapProtocol.eval_liftInduced_not_mem (S : Set V)
    (P : SwapProtocol (G.induce S) a) {v : V} (hv : v ∉ S) (k : Fin (a + 1)) :
    (P.liftInduced S).eval (v, k) = (v, k) := by
  classical
  have hsteps : ∀ (s : List (SwapLayer (G.induce S) × (S → Equiv.Perm (Fin (a + 1)))))
      (j : Fin (a + 1)),
      evalSteps (s.map fun x ↦ (x.1.liftInduced S, fun w ↦ if hw : w ∈ S then x.2 ⟨w, hw⟩ else 1))
        (v, j) = (v, j) := by
    intro s
    induction s with
    | nil =>
      intro j
      simp only [List.map_nil, evalSteps_nil, Equiv.refl_apply]
    | cons hd tl ih =>
      rcases hd with ⟨L, post⟩
      intro j
      simp only [List.map_cons, evalSteps_cons, Equiv.trans_apply]
      by_cases hj : j = 0
      · subst hj
        simp only [SwapLayer.toSitePerm_zero, SwapLayer.liftInduced_perm_not_mem S L hv,
          SwapLayer.localSitePerm_apply, hv, ↓reduceDIte, Equiv.Perm.one_apply]
        exact ih 0
      · simp only [SwapLayer.toSitePerm_ne_zero _ _ _ hj, SwapLayer.localSitePerm_apply, hv,
          ↓reduceDIte, Equiv.Perm.one_apply]
        exact ih j
  rw [SwapProtocol.eval_eq]
  simp only [liftInduced, Equiv.trans_apply, SwapLayer.localSitePerm_apply, hv, ↓reduceDIte,
    Equiv.Perm.one_apply]
  exact hsteps P.steps k

/-- Combine a family of `SwapLayer`s on pairwise-disjoint induced subgraphs into one parallel
`SwapLayer G`. -/
noncomputable def SwapLayer.parallelDisjoint {ι : Type*}
    (I : Finset ι) (C : ι → Set V)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (L : ∀ i : ι, SwapLayer (G.induce (C i))) : SwapLayer G := by
  classical
  let f : V → V := fun v ↦
    if h : ∃ i ∈ I, v ∈ C i then ((L h.choose).perm ⟨v, h.choose_spec.2⟩).1 else v
  have hf_mem : ∀ {i : ι} (hi : i ∈ I) {v : V} (hv : v ∈ C i),
      f v = ((L i).perm ⟨v, hv⟩).1 := by
    intro i hi v hv
    have hex : ∃ j ∈ I, v ∈ C j := ⟨i, hi, hv⟩
    simp only [f, hex, ↓reduceDIte]
    have huniq : hex.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj _ hex.choose_spec.1 i hi hne) hex.choose_spec.2 hv
    subst huniq
    rfl
  have hf_other : ∀ {v : V}, (∀ i ∈ I, v ∉ C i) → f v = v := by
    intro v hv
    have hnot : ¬∃ i ∈ I, v ∈ C i := fun ⟨i, hi, hm⟩ ↦ hv i hi hm
    simp only [f, hnot, ↓reduceDIte]
  have hinv : Function.Involutive f := by
    intro v
    by_cases hex : ∃ i ∈ I, v ∈ C i
    · rcases hex with ⟨i, hi, hv⟩
      rw [hf_mem hi hv, hf_mem hi ((L i).perm ⟨v, hv⟩).2]
      exact congrArg Subtype.val ((L i).involutive ⟨v, hv⟩)
    · push Not at hex
      rw [hf_other hex, hf_other hex]
  exact
    { perm := hinv.toPerm f
      involutive := hinv
      adj_of_ne := by
        intro v hne
        change f v ≠ v at hne
        change G.Adj v (f v)
        by_cases hex : ∃ i ∈ I, v ∈ C i
        · rcases hex with ⟨i, hi, hv⟩
          rw [hf_mem hi hv] at hne ⊢
          have hne' : (L i).perm ⟨v, hv⟩ ≠ ⟨v, hv⟩ := fun h ↦ hne (congrArg Subtype.val h)
          exact (L i).adj_of_ne ⟨v, hv⟩ hne'
        · push Not at hex
          exact (hne (hf_other hex)).elim }

theorem SwapLayer.parallelDisjoint_perm_mem {ι : Type*}
    (I : Finset ι) (C : ι → Set V)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (L : ∀ i : ι, SwapLayer (G.induce (C i))) {i : ι} (hi : i ∈ I) {v : V} (hv : v ∈ C i) :
    (SwapLayer.parallelDisjoint I C hdisj L).perm v = ((L i).perm ⟨v, hv⟩).1 := by
  classical
  change (if h : ∃ j ∈ I, v ∈ C j then ((L h.choose).perm ⟨v, h.choose_spec.2⟩).1 else v) = _
  have hex : ∃ j ∈ I, v ∈ C j := ⟨i, hi, hv⟩
  simp only [hex, ↓reduceDIte]
  have huniq : hex.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj _ hex.choose_spec.1 i hi hne) hex.choose_spec.2 hv
  subst huniq
  rfl

theorem SwapLayer.parallelDisjoint_perm_other {ι : Type*}
    (I : Finset ι) (C : ι → Set V)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (L : ∀ i : ι, SwapLayer (G.induce (C i))) {v : V} (hv : ∀ i ∈ I, v ∉ C i) :
    (SwapLayer.parallelDisjoint I C hdisj L).perm v = v := by
  classical
  change (if h : ∃ j ∈ I, v ∈ C j then ((L h.choose).perm ⟨v, h.choose_spec.2⟩).1 else v) = v
  have hnot : ¬∃ j ∈ I, v ∈ C j := fun ⟨j, hj, hm⟩ ↦ hv j hj hm
  simp only [hnot, ↓reduceDIte]

/-- Run a family of `SwapProtocol`s on pairwise-disjoint induced subgraphs in parallel in depth `d`,
where `d` upper-bounds every component protocol's depth. -/
noncomputable def SwapProtocol.parallelDisjoint {ι : Type*}
    (I : Finset ι) (C : ι → Set V)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (d : ℕ) (P : ∀ i : ι, SwapProtocol (G.induce (C i)) a) : SwapProtocol G a := by
  classical
  let padP : ∀ i : ι, SwapProtocol (G.induce (C i)) a := fun i ↦ (P i).pad d
  let mergeLoc : (∀ i : ι, C i → Equiv.Perm (Fin (a + 1))) → V → Equiv.Perm (Fin (a + 1)) :=
    fun loc v ↦ if h : ∃ i ∈ I, v ∈ C i then loc h.choose ⟨v, h.choose_spec.2⟩ else 1
  exact
    { initLocal := mergeLoc (fun i ↦ (padP i).initLocal)
      steps := (List.finRange d).map fun t ↦
        (SwapLayer.parallelDisjoint I C hdisj fun i ↦
            if ht : t.1 < (padP i).steps.length then ((padP i).steps[t.1]'ht).1
            else SwapLayer.id _,
          mergeLoc fun i ↦
            if ht : t.1 < (padP i).steps.length then ((padP i).steps[t.1]'ht).2
            else fun _ ↦ 1) }

@[simp]
theorem SwapProtocol.depth_parallelDisjoint {ι : Type*}
    (I : Finset ι) (C : ι → Set V)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (d : ℕ) (P : ∀ i : ι, SwapProtocol (G.induce (C i)) a) :
    (SwapProtocol.parallelDisjoint I C hdisj d P).depth = d := by
  simp [parallelDisjoint, depth]

theorem SwapProtocol.eval_parallelDisjoint_mem {ι : Type*}
    (I : Finset ι) (C : ι → Set V)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (d : ℕ) (P : ∀ i : ι, SwapProtocol (G.induce (C i)) a)
    (hd : ∀ i ∈ I, (P i).depth ≤ d)
    {i : ι} (hi : i ∈ I) {v : V} (hv : v ∈ C i) (k : Fin (a + 1)) :
    (SwapProtocol.parallelDisjoint I C hdisj d P).eval (v, k) =
      (((P i).eval (⟨v, hv⟩, k)).1.1, ((P i).eval (⟨v, hv⟩, k)).2) := by
  classical
  let padP : ∀ j : ι, SwapProtocol (G.induce (C j)) a := fun j ↦ (P j).pad d
  have hlen : (padP i).steps.length = d := SwapProtocol.depth_pad (hd i hi)
  have hmergeLoc_mem : ∀ (loc : ∀ j : ι, C j → Equiv.Perm (Fin (a + 1))) (u : C i),
      (if h : ∃ j ∈ I, u.1 ∈ C j then loc h.choose ⟨u.1, h.choose_spec.2⟩ else 1) = loc i u := by
    intro loc u
    have hex : ∃ j ∈ I, u.1 ∈ C j := ⟨i, hi, u.2⟩
    simp only [hex, ↓reduceDIte]
    have huniq : hex.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj _ hex.choose_spec.1 i hi hne) hex.choose_spec.2 u.2
    have hloc_eq : ∀ (j : ι) (hj : u.1 ∈ C j), j = i → loc j ⟨u.1, hj⟩ = loc i u := by
      rintro j hj rfl
      rfl
    exact hloc_eq hex.choose hex.choose_spec.2 huniq
  have hstep_gen : ∀ (m : ℕ) (hm : m ≤ d) (u : C i) (j : Fin (a + 1)),
      SwapProtocol.evalSteps
        (((List.finRange d).drop (d - m)).map fun t ↦
          (SwapLayer.parallelDisjoint I C hdisj fun i' ↦
              if ht : t.1 < (padP i').steps.length then ((padP i').steps[t.1]'ht).1
              else SwapLayer.id _,
            fun w ↦
              if h : ∃ i' ∈ I, w ∈ C i' then
                (if ht : t.1 < (padP h.choose).steps.length then
                  ((padP h.choose).steps[t.1]'ht).2
                else fun _ ↦ 1) ⟨w, h.choose_spec.2⟩
              else 1)) (u.1, j) =
      ((SwapProtocol.evalSteps ((padP i).steps.drop (d - m)) (u, j)).1.1,
        (SwapProtocol.evalSteps ((padP i).steps.drop (d - m)) (u, j)).2) := by
    intro m
    induction m with
    | zero =>
      intro _ u j
      have hd1 : (List.finRange d).drop (d - 0) = [] := by simp
      have hd2 : (padP i).steps.drop (d - 0) = [] := by simp [hlen]
      rw [hd1, hd2, List.map_nil, evalSteps_nil, evalSteps_nil]
      rfl
    | succ m ih =>
      intro hm u j
      have hlt : d - (m + 1) < d := by omega
      have hlt' : d - (m + 1) < (padP i).steps.length := by omega
      have hdrop1 : (List.finRange d).drop (d - (m + 1)) =
          ⟨d - (m + 1), hlt⟩ :: (List.finRange d).drop (d - m) := by
        rw [List.drop_eq_getElem_cons (by simp [hlt])]
        have hsucc : d - (m + 1) + 1 = d - m := by omega
        simp [hsucc]
      have hdrop2 : (padP i).steps.drop (d - (m + 1)) =
          (padP i).steps[d - (m + 1)]'hlt' :: (padP i).steps.drop (d - m) := by
        rw [List.drop_eq_getElem_cons hlt']
        have hsucc : d - (m + 1) + 1 = d - m := by omega
        rw [hsucc]
      rw [hdrop1, hdrop2, List.map_cons, evalSteps_cons, evalSteps_cons]
      simp only [Equiv.trans_apply]
      set L := ((padP i).steps[d - (m + 1)]'hlt').1
      by_cases hj : j = 0
      · subst hj
        simp only [SwapLayer.toSitePerm_zero,
          SwapLayer.parallelDisjoint_perm_mem I C hdisj _ hi u.2, hlt', ↓reduceDIte,
          SwapLayer.localSitePerm_apply]
        have hloc := hmergeLoc_mem (fun i' ↦
          if ht : d - (m + 1) < (padP i').steps.length then
            ((padP i').steps[d - (m + 1)]'ht).2
          else fun _ ↦ 1) (L.perm u)
        simp only [hlt', ↓reduceDIte] at hloc
        rw [hloc]
        exact ih (Nat.le_of_succ_le hm) (L.perm u) _
      · simp only [SwapLayer.toSitePerm_ne_zero _ _ _ hj, SwapLayer.localSitePerm_apply]
        have hloc := hmergeLoc_mem (fun i' ↦
          if ht : d - (m + 1) < (padP i').steps.length then
            ((padP i').steps[d - (m + 1)]'ht).2
          else fun _ ↦ 1) u
        simp only [hlt', ↓reduceDIte] at hloc
        rw [hloc]
        exact ih (Nat.le_of_succ_le hm) u _
  have heq := hstep_gen d le_rfl ⟨v, hv⟩ ((padP i).initLocal ⟨v, hv⟩ k)
  simp only [Nat.sub_self, List.drop_zero] at heq
  have hpad_eval := SwapProtocol.eval_pad (P i) d
  have hinit := hmergeLoc_mem (fun j ↦ (padP j).initLocal) ⟨v, hv⟩
  rw [SwapProtocol.eval_eq]
  simp only [parallelDisjoint, Equiv.trans_apply, SwapLayer.localSitePerm_apply]
  rw [hinit, heq]
  have hpe : (padP i).eval (⟨v, hv⟩, k) = (P i).eval (⟨v, hv⟩, k) := by
    rw [show padP i = (P i).pad d from rfl, hpad_eval]
  rw [← hpe, SwapProtocol.eval_eq]
  simp only [Equiv.trans_apply, SwapLayer.localSitePerm_apply]

theorem SwapProtocol.eval_parallelDisjoint_other {ι : Type*}
    (I : Finset ι) (C : ι → Set V)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (d : ℕ) (P : ∀ i : ι, SwapProtocol (G.induce (C i)) a)
    {v : V} (hv : ∀ i ∈ I, v ∉ C i) (k : Fin (a + 1)) :
    (SwapProtocol.parallelDisjoint I C hdisj d P).eval (v, k) = (v, k) := by
  classical
  have hnot : ¬∃ i ∈ I, v ∈ C i := fun ⟨i, hi, hm⟩ ↦ hv i hi hm
  have hsteps : ∀ (ts : List (Fin d)) (j : Fin (a + 1)),
      SwapProtocol.evalSteps
        (ts.map fun t ↦
          (SwapLayer.parallelDisjoint I C hdisj fun i' ↦
              if ht : t.1 < ((P i').pad d).steps.length then (((P i').pad d).steps[t.1]'ht).1
              else SwapLayer.id _,
            fun w ↦
              if h : ∃ i' ∈ I, w ∈ C i' then
                (if ht : t.1 < ((P h.choose).pad d).steps.length then
                  (((P h.choose).pad d).steps[t.1]'ht).2 else fun _ ↦ 1) ⟨w, h.choose_spec.2⟩
              else 1)) (v, j) = (v, j) := by
    intro ts
    induction ts with
    | nil =>
      intro j
      simp only [List.map_nil, evalSteps_nil, Equiv.refl_apply]
    | cons t tl ih =>
      intro j
      simp only [List.map_cons, evalSteps_cons, Equiv.trans_apply]
      by_cases hj : j = 0
      · subst hj
        simp only [SwapLayer.toSitePerm_zero,
          SwapLayer.parallelDisjoint_perm_other I C hdisj _ hv,
          SwapLayer.localSitePerm_apply, hnot, ↓reduceDIte, Equiv.Perm.one_apply]
        exact ih 0
      · simp only [SwapLayer.toSitePerm_ne_zero _ _ _ hj, SwapLayer.localSitePerm_apply,
          hnot, ↓reduceDIte, Equiv.Perm.one_apply]
        exact ih j
  rw [SwapProtocol.eval_eq]
  simp only [parallelDisjoint, Equiv.trans_apply, SwapLayer.localSitePerm_apply,
    hnot, ↓reduceDIte, Equiv.Perm.one_apply]
  exact hsteps (List.finRange d) k

end SwapBuilders

/-! ### 2. Appendix A Algorithm 1 (`alg:train`) and Lemma A.3 (`trains`) -/

section TrainAdvance

variable {V : Type*} {G : SimpleGraph V} {a : ℕ}

private def pathParityEdges (ps : List (List V)) (par : ℕ) : List (V × V) :=
  ps.flatMap fun p ↦
    ((List.finRange (p.length - 1)).filter fun i ↦ i.1 % 2 = par).map fun i ↦
      (p[i.1]'(by omega), p[i.1 + 1]'(by omega))

private theorem pathParityEdges_nodup {ps : List (List V)} (hnd : ps.flatten.Nodup) (par : ℕ) :
    ((pathParityEdges ps par).flatMap fun e ↦ [e.1, e.2]).Nodup := by
  have hsub : ∀ (p : List V), p.Nodup →
      ((((List.finRange (p.length - 1)).filter fun i ↦ i.1 % 2 = par).map fun i ↦
        (p[i.1]'(by omega), p[i.1 + 1]'(by omega))).flatMap fun e ↦ [e.1, e.2]).Nodup := by
    intro p hpnd
    rw [List.flatMap_map]
    have hidx_nd : (((List.finRange (p.length - 1)).filter fun i ↦ i.1 % 2 = par).flatMap
        fun i : Fin (p.length - 1) ↦ [(⟨i.1, by omega⟩ : Fin p.length),
          (⟨i.1 + 1, by omega⟩ : Fin p.length)]).Nodup := by
      have hbase := (List.nodup_finRange (p.length - 1)).filter (fun i ↦ i.1 % 2 = par)
      rw [List.nodup_flatMap]
      refine ⟨fun i _ ↦ ?_, ?_⟩
      · simp [Fin.ext_iff]
      · refine hbase.pairwise_of_forall_ne fun i hi j hj hne ↦ ?_
        have hi' : i.1 % 2 = par := by simpa using (List.mem_filter.mp hi).2
        have hj' : j.1 % 2 = par := by simpa using (List.mem_filter.mp hj).2
        have hne' : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
        intro x hx1 hx2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
          have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega
    have hmap_eq : (((List.finRange (p.length - 1)).filter fun i ↦ i.1 % 2 = par).flatMap
        fun i ↦ [p[i.1]'(by omega), p[i.1 + 1]'(by omega)]) =
        ((((List.finRange (p.length - 1)).filter fun i ↦ i.1 % 2 = par).flatMap
          fun i : Fin (p.length - 1) ↦ [(⟨i.1, by omega⟩ : Fin p.length),
            (⟨i.1 + 1, by omega⟩ : Fin p.length)]).map fun j : Fin p.length ↦ p[j.1]'j.isLt) := by
      rw [List.map_flatMap]
      rfl
    rw [hmap_eq]
    refine hidx_nd.map_on ?_
    intro j₁ _ j₂ _ heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hpnd).mp heq)
  rw [pathParityEdges, List.flatMap_assoc, List.nodup_flatMap]
  have hpw := List.nodup_flatten.mp hnd
  refine ⟨fun p hp ↦ hsub p (hpw.1 p hp), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ hpw.2
  intro p₁ p₂ _ _ hdisj x hx1 hx2
  have hx1' : x ∈ p₁ := by
    rw [List.mem_flatMap] at hx1
    rcases hx1 with ⟨e, he, hxe⟩
    rw [List.mem_map] at he
    rcases he with ⟨i, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxe
    rcases hxe with rfl | rfl <;> exact List.getElem_mem _
  have hx2' : x ∈ p₂ := by
    rw [List.mem_flatMap] at hx2
    rcases hx2 with ⟨e, he, hxe⟩
    rw [List.mem_map] at he
    rcases he with ⟨i, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxe
    rcases hxe with rfl | rfl <;> exact List.getElem_mem _
  exact hdisj hx1' hx2'

private theorem pathParityEdges_adj {ps : List (List V)}
    (hadj : ∀ p ∈ ps, ∀ (i : ℕ) (hi : i + 1 < p.length),
      G.Adj (p[i]'(by omega)) p[i + 1])
    (par : ℕ) {e : V × V} (he : e ∈ pathParityEdges ps par) : G.Adj e.1 e.2 := by
  rw [pathParityEdges, List.mem_flatMap] at he
  rcases he with ⟨p, hp, he'⟩
  rw [List.mem_map] at he'
  rcases he' with ⟨i, _, rfl⟩
  exact hadj p hp i.1 (by omega)

private noncomputable def trainOddLocal (s : Fin a) (ps : List (List V)) (v : V) :
    Equiv.Perm (Fin (a + 1)) := by
  classical
  exact if ∃ p ∈ ps, ∃ i : Fin p.length, i.1 % 2 = 1 ∧ p[i.1]'i.isLt = v
    then Equiv.swap 0 s.succ else 1

private theorem trainOddLocal_involutive (s : Fin a) (ps : List (List V)) (v : V) :
    Function.Involutive (trainOddLocal s ps v) := by
  classical
  intro k
  dsimp only [trainOddLocal]
  split_ifs
  · exact Equiv.swap_apply_self _ _ k
  · rfl

/-- **Appendix A, Algorithm 1 (`alg:train`)**: advance every train in a vertex-disjoint family of
simple paths `ps` by 1 vertex in exact full gate depth 5 (inter-vertex depth 2) using scratch
ancilla slot `s : Fin a`. -/
noncomputable def trainAdvanceFull (G : SimpleGraph V) (s : Fin a) (ps : List (List V))
    (hnd : ps.flatten.Nodup)
    (hadj : ∀ p ∈ ps, ∀ (i : ℕ) (hi : i + 1 < p.length),
      G.Adj (p[i]'(by omega)) p[i + 1]) :
    FullSwapProtocol G a :=
  [ .localSwap (trainOddLocal s ps) (trainOddLocal_involutive s ps)
  , .inter (SwapLayer.ofDisjointEdges (pathParityEdges ps 0)
      (pathParityEdges_nodup hnd 0) (fun _ he ↦ pathParityEdges_adj hadj 0 he))
  , .localSwap (trainOddLocal s ps) (trainOddLocal_involutive s ps)
  , .inter (SwapLayer.ofDisjointEdges (pathParityEdges ps 1)
      (pathParityEdges_nodup hnd 1) (fun _ he ↦ pathParityEdges_adj hadj 1 he))
  , .localSwap (trainOddLocal s ps) (trainOddLocal_involutive s ps) ]

/-- **Appendix A, Lemma A.3 (`trains`)**: `trainAdvanceFull` has exact full gate depth 5. -/
theorem trainAdvanceFull_length (G : SimpleGraph V) (s : Fin a) (ps : List (List V))
    (hnd : ps.flatten.Nodup)
    (hadj : ∀ p ∈ ps, ∀ (i : ℕ) (hi : i + 1 < p.length),
      G.Adj (p[i]'(by omega)) p[i + 1]) :
    (trainAdvanceFull G s ps hnd hadj).length = 5 := by
  rfl

/-- `trainAdvanceFull` has exact inter-vertex swap depth 2. -/
theorem trainAdvanceFull_interDepth (G : SimpleGraph V) (s : Fin a) (ps : List (List V))
    (hnd : ps.flatten.Nodup)
    (hadj : ∀ p ∈ ps, ∀ (i : ℕ) (hi : i + 1 < p.length),
      G.Adj (p[i]'(by omega)) p[i + 1]) :
    (trainAdvanceFull G s ps hnd hadj).interDepth = 2 := by
  simp [trainAdvanceFull]

/-- **Appendix A, Lemma A.3 (`trains`)**: every data token `(p[i], 0)` with `i + 1 < p.length`
advances to `(p[i + 1], 0)`. -/
theorem trainAdvanceFull_eval_data (G : SimpleGraph V) (s : Fin a) (ps : List (List V))
    (hnd : ps.flatten.Nodup)
    (hadj : ∀ p ∈ ps, ∀ (i : ℕ) (hi : i + 1 < p.length),
      G.Adj (p[i]'(by omega)) p[i + 1])
    {p : List V} (hp : p ∈ ps) {i : ℕ} (hi : i + 1 < p.length) :
    (trainAdvanceFull G s ps hnd hadj).eval (p[i]'(by omega), 0) = (p[i + 1], 0) := by
  classical
  have huniq : ∀ {p₁ p₂ : List V}, p₁ ∈ ps → p₂ ∈ ps →
      ∀ {i₁ : Fin p₁.length} {i₂ : Fin p₂.length},
      p₁[i₁.1]'i₁.isLt = p₂[i₂.1]'i₂.isLt → p₁ = p₂ ∧ i₁.1 = i₂.1 := by
    intro p₁ p₂ hp₁ hp₂ i₁ i₂ heq
    have hpw := List.nodup_flatten.mp hnd
    have heq_p : p₁ = p₂ := by
      by_contra hne
      have hdisj : List.Disjoint p₁ p₂ := by
        have hperm := List.pairwise_iff_getElem.mp hpw.2
        obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem hp₁
        obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem hp₂
        rcases lt_or_gt_of_ne (fun h : k₁ = k₂ ↦ hne (by subst h; rfl)) with hlt | hlt
        · exact hperm k₁ k₂ hk₁ hk₂ hlt
        · exact (hperm k₂ k₁ hk₂ hk₁ hlt).symm
      exact hdisj (List.getElem_mem i₁.isLt) (heq.symm ▸ List.getElem_mem i₂.isLt)
    subst heq_p
    exact ⟨rfl, (List.Nodup.getElem_inj_iff (hpw.1 p₁ hp₁)).mp heq⟩
  have hodd_iff : ∀ (j : Fin p.length),
      (∃ q ∈ ps, ∃ m : Fin q.length, m.1 % 2 = 1 ∧ q[m.1]'m.isLt = p[j.1]'j.isLt) ↔
        j.1 % 2 = 1 := by
    intro j
    constructor
    · rintro ⟨q, hq, m, hm, heq⟩
      obtain ⟨rfl, hmj⟩ := huniq hq hp heq
      rwa [← hmj]
    · intro hj
      exact ⟨p, hp, j, hj, rfl⟩
  simp only [trainAdvanceFull, FullSwapProtocol.eval_cons, FullSwapProtocol.eval_nil,
    FullSwapStep.toSitePerm_localSwap, FullSwapStep.toSitePerm_inter, Equiv.trans_apply,
    Equiv.refl_apply]
  have hs0 : s.succ ≠ 0 := Fin.succ_ne_zero s
  by_cases hpar : i % 2 = 0
  · have hnot_i : ¬(∃ q ∈ ps, ∃ m : Fin q.length,
        m.1 % 2 = 1 ∧ q[m.1]'m.isLt = p[i]'(by omega)) := by
      rw [hodd_iff ⟨i, by omega⟩]; dsimp only; omega
    have hodd_i1 : ∃ q ∈ ps, ∃ m : Fin q.length,
        m.1 % 2 = 1 ∧ q[m.1]'m.isLt = p[i + 1] := by
      rw [hodd_iff ⟨i + 1, hi⟩]; dsimp only; omega
    have he_mem : (p[i]'(by omega), p[i + 1]) ∈ pathParityEdges ps 0 := by
      rw [pathParityEdges, List.mem_flatMap]
      refine ⟨p, hp, List.mem_map.mpr ⟨⟨i, by omega⟩, ?_, rfl⟩⟩
      simp [hpar]
    have heven := SwapLayer.ofDisjointEdges_perm_fst (pathParityEdges ps 0)
      (pathParityEdges_nodup hnd 0) (fun _ he ↦ pathParityEdges_adj hadj 0 he) he_mem
    have hloc1 : trainOddLocal s ps (p[i]'(by omega)) = 1 := by
      simp [trainOddLocal, hnot_i]
    have hloc2 : trainOddLocal s ps p[i + 1] = Equiv.swap 0 s.succ := by
      simp [trainOddLocal, hodd_i1]
    simp only [SwapLayer.localSitePerm_apply, hloc1, Equiv.Perm.one_apply,
      SwapLayer.toSitePerm_zero, heven, hloc2, Equiv.swap_apply_left,
      SwapLayer.toSitePerm_ne_zero _ _ _ hs0, Equiv.swap_apply_right]
  · have hpar1 : i % 2 = 1 := by omega
    have hodd_i : ∃ q ∈ ps, ∃ m : Fin q.length,
        m.1 % 2 = 1 ∧ q[m.1]'m.isLt = p[i]'(by omega) := by
      rw [hodd_iff ⟨i, by omega⟩]; exact hpar1
    have hnot_i1 : ¬(∃ q ∈ ps, ∃ m : Fin q.length,
        m.1 % 2 = 1 ∧ q[m.1]'m.isLt = p[i + 1]) := by
      rw [hodd_iff ⟨i + 1, hi⟩]; dsimp only; omega
    have ho_mem : (p[i]'(by omega), p[i + 1]) ∈ pathParityEdges ps 1 := by
      rw [pathParityEdges, List.mem_flatMap]
      refine ⟨p, hp, List.mem_map.mpr ⟨⟨i, by omega⟩, ?_, rfl⟩⟩
      simp [hpar1]
    have hodd := SwapLayer.ofDisjointEdges_perm_fst (pathParityEdges ps 1)
      (pathParityEdges_nodup hnd 1) (fun _ he ↦ pathParityEdges_adj hadj 1 he) ho_mem
    have hloc1 : trainOddLocal s ps (p[i]'(by omega)) = Equiv.swap 0 s.succ := by
      simp [trainOddLocal, hodd_i]
    have hloc2 : trainOddLocal s ps p[i + 1] = 1 := by
      simp [trainOddLocal, hnot_i1]
    simp only [SwapLayer.localSitePerm_apply, hloc1, Equiv.swap_apply_left,
      SwapLayer.toSitePerm_ne_zero _ _ _ hs0, Equiv.swap_apply_right,
      SwapLayer.toSitePerm_zero, hodd, hloc2, Equiv.Perm.one_apply]

/-- `trainAdvanceFull` leaves every vertex outside `ps.flatten` fixed on all slots. -/
theorem trainAdvanceFull_eval_outside (G : SimpleGraph V) (s : Fin a) (ps : List (List V))
    (hnd : ps.flatten.Nodup)
    (hadj : ∀ p ∈ ps, ∀ (i : ℕ) (hi : i + 1 < p.length),
      G.Adj (p[i]'(by omega)) p[i + 1])
    {v : V} (hv : v ∉ ps.flatten) (k : Fin (a + 1)) :
    (trainAdvanceFull G s ps hnd hadj).eval (v, k) = (v, k) := by
  classical
  have hnot_odd : ¬(∃ q ∈ ps, ∃ m : Fin q.length, m.1 % 2 = 1 ∧ q[m.1]'m.isLt = v) := by
    rintro ⟨q, hq, m, _, rfl⟩
    exact hv (List.mem_flatten.mpr ⟨q, hq, List.getElem_mem _⟩)
  have hloc : trainOddLocal s ps v = 1 := by
    simp [trainOddLocal, hnot_odd]
  have hnot_par : ∀ par, v ∉ (pathParityEdges ps par).flatMap fun e ↦ [e.1, e.2] := by
    intro par hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨e, he, hve⟩
    rw [pathParityEdges, List.mem_flatMap] at he
    rcases he with ⟨q, hq, he'⟩
    rw [List.mem_map] at he'
    rcases he' with ⟨i, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hve
    rcases hve with rfl | rfl <;> exact hv (List.mem_flatten.mpr ⟨q, hq, List.getElem_mem _⟩)
  have hev := SwapLayer.ofDisjointEdges_perm_other (pathParityEdges ps 0)
    (pathParityEdges_nodup hnd 0) (fun _ he ↦ pathParityEdges_adj hadj 0 he) (hnot_par 0)
  have hod := SwapLayer.ofDisjointEdges_perm_other (pathParityEdges ps 1)
    (pathParityEdges_nodup hnd 1) (fun _ he ↦ pathParityEdges_adj hadj 1 he) (hnot_par 1)
  simp only [trainAdvanceFull, FullSwapProtocol.eval_cons, FullSwapProtocol.eval_nil,
    FullSwapStep.toSitePerm_localSwap, FullSwapStep.toSitePerm_inter, Equiv.trans_apply,
    Equiv.refl_apply, SwapLayer.localSitePerm_apply, hloc, Equiv.Perm.one_apply]
  by_cases hk : k = 0
  · subst hk
    simp only [SwapLayer.toSitePerm_zero, hev, hod, SwapLayer.localSitePerm_apply, hloc,
      Equiv.Perm.one_apply]
  · simp only [SwapLayer.toSitePerm_ne_zero _ _ _ hk, SwapLayer.localSitePerm_apply, hloc,
      Equiv.Perm.one_apply]

/-- `trainAdvanceFull` fixes every ancilla slot `k ∉ {0, s.succ}` at every vertex. -/
theorem trainAdvanceFull_eval_other_slot (G : SimpleGraph V) (s : Fin a) (ps : List (List V))
    (hnd : ps.flatten.Nodup)
    (hadj : ∀ p ∈ ps, ∀ (i : ℕ) (hi : i + 1 < p.length),
      G.Adj (p[i]'(by omega)) p[i + 1])
    (v : V) {k : Fin (a + 1)} (hk0 : k ≠ 0) (hks : k ≠ s.succ) :
    (trainAdvanceFull G s ps hnd hadj).eval (v, k) = (v, k) := by
  classical
  have hloc_fix : trainOddLocal s ps v k = k := by
    unfold trainOddLocal
    split_ifs
    · exact Equiv.swap_apply_of_ne_of_ne hk0 hks
    · rfl
  simp only [trainAdvanceFull, FullSwapProtocol.eval_cons, FullSwapProtocol.eval_nil,
    FullSwapStep.toSitePerm_localSwap, FullSwapStep.toSitePerm_inter, Equiv.trans_apply,
    Equiv.refl_apply, SwapLayer.localSitePerm_apply, hloc_fix,
    SwapLayer.toSitePerm_ne_zero _ _ _ hk0]

private theorem perm_one_symm_apply (k : Fin (a + 1)) :
    (1 : Equiv.Perm (Fin (a + 1))).symm k = k := rfl

/-- Advance trains stored in any ancilla slot `slot.succ` using a distinct scratch ancilla
`scratch.succ` (`slot ≠ scratch`) in inter-vertex depth 2, leaving slot 0 and every other ancilla
slot completely untouched. -/
noncomputable def trainAdvanceSlot (G : SimpleGraph V) {slot scratch : Fin a}
    (_hne : slot ≠ scratch) (ps : List (List V)) (hnd : ps.flatten.Nodup)
    (hadj : ∀ p ∈ ps, ∀ (i : ℕ) (hi : i + 1 < p.length),
      G.Adj (p[i]'(by omega)) p[i + 1]) :
    SwapProtocol G a := by
  classical
  exact (trainAdvanceFull G scratch ps hnd hadj).toSwapProtocol.conjugateLocal
    (fun v ↦ if v ∈ ps.flatten then Equiv.swap 0 slot.succ else 1)

@[simp]
theorem trainAdvanceSlot_depth (G : SimpleGraph V) {slot scratch : Fin a}
    (hne : slot ≠ scratch) (ps : List (List V)) (hnd : ps.flatten.Nodup)
    (hadj : ∀ p ∈ ps, ∀ (i : ℕ) (hi : i + 1 < p.length),
      G.Adj (p[i]'(by omega)) p[i + 1]) :
    (trainAdvanceSlot G hne ps hnd hadj).depth = 2 := by
  simp [trainAdvanceSlot, FullSwapProtocol.depth_toSwapProtocol, trainAdvanceFull_interDepth]

theorem trainAdvanceSlot_eval_slot (G : SimpleGraph V) {slot scratch : Fin a}
    (hne : slot ≠ scratch) (ps : List (List V)) (hnd : ps.flatten.Nodup)
    (hadj : ∀ p ∈ ps, ∀ (i : ℕ) (hi : i + 1 < p.length),
      G.Adj (p[i]'(by omega)) p[i + 1])
    {p : List V} (hp : p ∈ ps) {i : ℕ} (hi : i + 1 < p.length) :
    (trainAdvanceSlot G hne ps hnd hadj).eval (p[i]'(by omega), slot.succ) =
      (p[i + 1], slot.succ) := by
  classical
  have hm1 : p[i]'(by omega) ∈ ps.flatten := List.mem_flatten.mpr ⟨p, hp, List.getElem_mem _⟩
  have hm2 : p[i + 1] ∈ ps.flatten := List.mem_flatten.mpr ⟨p, hp, List.getElem_mem _⟩
  rw [trainAdvanceSlot, SwapProtocol.eval_conjugateLocal]
  simp only [hm1, ↓reduceIte, Equiv.swap_apply_right, FullSwapProtocol.eval_toSwapProtocol,
    trainAdvanceFull_eval_data G scratch ps hnd hadj hp hi, hm2, Equiv.symm_swap,
    Equiv.swap_apply_left]

theorem trainAdvanceSlot_eval_outside (G : SimpleGraph V) {slot scratch : Fin a}
    (hne : slot ≠ scratch) (ps : List (List V)) (hnd : ps.flatten.Nodup)
    (hadj : ∀ p ∈ ps, ∀ (i : ℕ) (hi : i + 1 < p.length),
      G.Adj (p[i]'(by omega)) p[i + 1])
    {v : V} (hv : v ∉ ps.flatten) (k : Fin (a + 1)) :
    (trainAdvanceSlot G hne ps hnd hadj).eval (v, k) = (v, k) := by
  classical
  rw [trainAdvanceSlot, SwapProtocol.eval_conjugateLocal]
  simp only [hv, ↓reduceIte, Equiv.Perm.one_apply, FullSwapProtocol.eval_toSwapProtocol,
    trainAdvanceFull_eval_outside G scratch ps hnd hadj hv k, perm_one_symm_apply]

theorem trainAdvanceSlot_eval_other_slot (G : SimpleGraph V) {slot scratch : Fin a}
    (hne : slot ≠ scratch) (ps : List (List V)) (hnd : ps.flatten.Nodup)
    (hadj : ∀ p ∈ ps, ∀ (i : ℕ) (hi : i + 1 < p.length),
      G.Adj (p[i]'(by omega)) p[i + 1])
    (v : V) {k : Fin (a + 1)} (hks : k ≠ slot.succ) (hkc : k ≠ scratch.succ) :
    (trainAdvanceSlot G hne ps hnd hadj).eval (v, k) = (v, k) := by
  classical
  rw [trainAdvanceSlot, SwapProtocol.eval_conjugateLocal]
  by_cases hv : v ∈ ps.flatten
  · simp only [hv, ↓reduceIte, FullSwapProtocol.eval_toSwapProtocol]
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : (slot.succ : Fin (a + 1)) ≠ 0 := Fin.succ_ne_zero slot
      have h2 : (slot.succ : Fin (a + 1)) ≠ scratch.succ :=
        fun h ↦ hne (Fin.succ_injective _ h)
      simp only [Equiv.swap_apply_left,
        trainAdvanceFull_eval_other_slot G scratch ps hnd hadj v h1 h2,
        hv, ↓reduceIte, Equiv.symm_swap, Equiv.swap_apply_right]
    · simp only [Equiv.swap_apply_of_ne_of_ne hk0 hks,
        trainAdvanceFull_eval_other_slot G scratch ps hnd hadj v hk0 hkc,
        hv, ↓reduceIte, Equiv.symm_swap]
  · simp only [hv, ↓reduceIte, Equiv.Perm.one_apply, FullSwapProtocol.eval_toSwapProtocol,
      trainAdvanceFull_eval_outside G scratch ps hnd hadj hv k, perm_one_symm_apply]

/-- Single-edge swap protocol swapping `(u, 0) ↔ (v, 0)` along an edge `G.Adj u v` in depth 1. -/
noncomputable def edgeSwapProto (G : SimpleGraph V) (a : ℕ) {u v : V}
    (hadj : G.Adj u v) : SwapProtocol G a :=
  SwapProtocol.ofLayer
    (SwapLayer.ofDisjointEdges [(u, v)] (by simp [hadj.ne])
      (fun e he ↦ by simp only [List.mem_singleton] at he; subst he; exact hadj)) a

@[simp]
theorem depth_edgeSwapProto {u v : V} (hadj : G.Adj u v) :
    (edgeSwapProto G a hadj).depth = 1 :=
  SwapProtocol.depth_ofLayer _

theorem eval_edgeSwapProto [DecidableEq V] {u v : V} (hadj : G.Adj u v) :
    (edgeSwapProto G a hadj).eval = Equiv.swap (u, (0 : Fin (a + 1))) (v, 0) := by
  ext ⟨w, k⟩
  · simp only [edgeSwapProto, SwapProtocol.eval_ofLayer]
    by_cases hk : k = 0
    · subst hk
      simp only [SwapLayer.toSitePerm_zero]
      by_cases hwu : w = u
      · subst hwu
        rw [SwapLayer.ofDisjointEdges_perm_fst _ _ _ (List.mem_singleton_self _),
          Equiv.swap_apply_left]
      · by_cases hwv : w = v
        · subst hwv
          rw [SwapLayer.ofDisjointEdges_perm_snd _ _ _ (List.mem_singleton_self _),
            Equiv.swap_apply_right]
        · have hnot : w ∉ ([(u, v)].flatMap fun e ↦ [e.1, e.2]) := by simp [hwu, hwv]
          rw [SwapLayer.ofDisjointEdges_perm_other _ _ _ hnot,
            Equiv.swap_apply_of_ne_of_ne (by simp [hwu]) (by simp [hwv])]
    · simp only [SwapLayer.toSitePerm_ne_zero _ _ _ hk]
      rw [Equiv.swap_apply_of_ne_of_ne (by simp [hk]) (by simp [hk])]
  · simp only [edgeSwapProto, SwapProtocol.eval_ofLayer]
    by_cases hk : k = 0
    · subst hk
      simp only [SwapLayer.toSitePerm_zero]
      by_cases hwu : w = u
      · subst hwu; simp
      · by_cases hwv : w = v
        · subst hwv; simp
        · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hwu]) (by simp [hwv])]
    · simp only [SwapLayer.toSitePerm_ne_zero _ _ _ hk]
      rw [Equiv.swap_apply_of_ne_of_ne (by simp [hk]) (by simp [hk])]

/-- Depth-1 protocol swapping `(r, 0) ↔ (c, s.succ)` along edge `G.Adj r c`, fixing every other
register `(w, k)` (in particular leaving `(c, 0)` untouched). -/
noncomputable def pushSlotProto [DecidableEq V] (G : SimpleGraph V) (s : Fin a)
    {r c : V} (hadj : G.Adj r c) : SwapProtocol G a :=
  let loc : V → Equiv.Perm (Fin (a + 1)) := fun v ↦ if v = c then Equiv.swap 0 s.succ else 1
  (edgeSwapProto G a hadj).conjugateLocal loc

@[simp]
theorem depth_pushSlotProto [DecidableEq V] (s : Fin a) {r c : V} (hadj : G.Adj r c) :
    (pushSlotProto G s hadj).depth = 1 := by
  simp [pushSlotProto, depth_edgeSwapProto]

theorem eval_pushSlotProto [DecidableEq V] (s : Fin a) {r c : V} (hadj : G.Adj r c) :
    (pushSlotProto G s hadj).eval = Equiv.swap (r, (0 : Fin (a + 1))) (c, s.succ) := by
  have hrc : r ≠ c := hadj.ne
  have hs0 : s.succ ≠ 0 := Fin.succ_ne_zero s
  ext p
  · rcases p with ⟨w, k⟩
    rw [pushSlotProto, SwapProtocol.eval_conjugateLocal, eval_edgeSwapProto]
    by_cases hwr : w = r
    · subst hwr
      simp only [hrc, ↓reduceIte, Equiv.Perm.one_apply]
      by_cases hk : k = 0
      · subst hk; simp
      · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hk]) (by simp [hk]),
          Equiv.swap_apply_of_ne_of_ne (by simp [hk]) (by simp [hrc])]
    · by_cases hwc : w = c
      · subst hwc
        simp only [↓reduceIte]
        by_cases hks : k = s.succ
        · subst hks; simp
        · by_cases hk0 : k = 0
          · subst hk0
            rw [Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (by simp [hs0]) (by simp [hs0]),
              Equiv.swap_apply_of_ne_of_ne (by simp [hrc.symm]) (by simp [hs0.symm])]
          · rw [Equiv.swap_apply_of_ne_of_ne hk0 hks,
              Equiv.swap_apply_of_ne_of_ne (by simp [hk0]) (by simp [hk0]),
              Equiv.swap_apply_of_ne_of_ne (by simp [hrc.symm]) (by simp [hks])]
      · simp only [hwc, ↓reduceIte, Equiv.Perm.one_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by simp [hwr]) (by simp [hwc]),
          Equiv.swap_apply_of_ne_of_ne (by simp [hwr]) (by simp [hwc])]
  · rcases p with ⟨w, k⟩
    rw [pushSlotProto, SwapProtocol.eval_conjugateLocal, eval_edgeSwapProto]
    by_cases hwr : w = r
    · subst hwr
      simp only [hrc, ↓reduceIte, Equiv.Perm.one_apply]
      by_cases hk : k = 0
      · subst hk; simp
      · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hk]) (by simp [hk]),
          Equiv.swap_apply_of_ne_of_ne (by simp [hk]) (by simp [hrc])]
        simp [hrc, perm_one_symm_apply]
    · by_cases hwc : w = c
      · subst hwc
        simp only [↓reduceIte]
        by_cases hks : k = s.succ
        · subst hks; simp [hrc, perm_one_symm_apply]
        · by_cases hk0 : k = 0
          · subst hk0
            rw [Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (by simp [hs0]) (by simp [hs0]),
              Equiv.swap_apply_of_ne_of_ne (by simp [hrc.symm]) (by simp [hs0.symm])]
            simp
          · rw [Equiv.swap_apply_of_ne_of_ne hk0 hks,
              Equiv.swap_apply_of_ne_of_ne (by simp [hk0]) (by simp [hk0]),
              Equiv.swap_apply_of_ne_of_ne (by simp [hrc.symm]) (by simp [hks])]
            simp [Equiv.swap_apply_of_ne_of_ne hk0 hks]
      · simp only [hwc, ↓reduceIte, Equiv.Perm.one_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by simp [hwr]) (by simp [hwc]),
          Equiv.swap_apply_of_ne_of_ne (by simp [hwr]) (by simp [hwc])]
        simp [hwc, perm_one_symm_apply]

theorem list_reverse_adj {l : List V}
    (hadj : ∀ (i : ℕ) (hi : i + 1 < l.length), G.Adj (l[i]'(by omega)) l[i + 1]) :
    ∀ (i : ℕ) (hi : i + 1 < l.reverse.length),
      G.Adj (l.reverse[i]'(by omega)) l.reverse[i + 1] := by
  intro i hi
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega)]
  have hlt : l.length - 1 - (i + 1) + 1 < l.length := by omega
  have heq : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
  have ha := (hadj (l.length - 1 - (i + 1)) hlt).symm
  simpa only [heq] using ha

end TrainAdvance

end Papers.arxiv_2204_04185
