module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "State Complexity
   of Chromatic Memory in Infinite-Duration Games", arXiv:2201.09297,
   https://arxiv.org/abs/2201.09297. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09297.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Chromatic Memory Upper Bounds for Winning Conditions and Preference Relations

Formalization of Sections 3, 4, and 5 of Alexander Kozachinskiy,
*"State Complexity of Chromatic Memory in Infinite-Duration Games"* (`arXiv:2201.09297`,
`main.tex`).

## Main definitions

* `IsGoodEdge`: the `(f, v, c)`-good edge condition (`main.tex:406-411`) shared by both chromatic
  memory constructions.

## Main results

* `exists_chromatic_strategy_subset_colors`: Theorem 1 (`thm:first_upper`, `main.tex:258-261`) —
  any `q`-state strategy on an `n`-node arena has a chromatic `(q + 1)^n`-state strategy with
  `col(S₂, U) ⊆ col(S₁, U)`.
* `exists_chromatic_strategy_winning`: Corollary 2 (`col:condition`, `main.tex:265-268`) —
  preservation of winning nodes for any winning condition `W ⊆ C^ω` with `(q + 1)^n` chromatic
  states.
* `exists_chromatic_strategy_preorder_subset`: Theorem 3 (`thm:second_upper`, `main.tex:304-308`) —
  preorder-respecting `(q * n + 1)^n`-state chromatic simulation for any total preorder on `V`.
* `exists_chromatic_strategy_atLeastAsGood`: Corollary 4 (`col:pref`, `main.tex:310-313`) —
  every `q`-state strategy can be matched from every node w.r.t. any preference relation using
  `(q * n + 1)^n` chromatic states.
-/

public section

namespace Papers.arxiv_2201_09297

open Cslib

variable {V C : Type*}

/-- An edge `e` of `A` is `(f, v, c)`-good with respect to `S₁` (implemented by `mem`) if
`target(e) = v`, `col(e) = c`, `f(source(e)) ≠ ⊥`, and whenever `source(e) ∈ V₀`, `e` equals the
next move of `S₁` from `(source(e), f(source(e)))` (`main.tex:406-411`). -/
def IsGoodEdge {A : Arena V C} {M : Type*} (S₁ : Strategy A) (mem : MemoryStructure A M)
    (f : V → Option M) (v : V) (c : C) (e : A.edges) : Prop :=
  e.val.target = v ∧ e.val.col = c ∧
    ∃ m : M, f e.val.source = some m ∧
      ∀ hv : e.val.source ∈ A.player0, e = S₁.nextMove mem e.val.source hv m

private theorem soundness_snoc_step {A : Arena V C} {M : Type*} {S₁ : Strategy A}
    {mem : MemoryStructure A M} (hS₁ : S₁.IsMemoryStrategy mem)
    {f : V → Option M} {v : V} {c : C} {e : A.edges} {m : M}
    (hgood : IsGoodEdge S₁ mem f v c e) (hfm : f e.val.source = some m)
    {p' : FinitePath A} {e' : A.edges} (hsrc' : e'.val.source = p'.target) (hcol' : e'.val.col = c)
    {p₁' : FinitePath A} (htarget₁ : p₁'.target = e.val.source)
    (hcons₁ : p₁'.IsConsistent S₁) (hcol₁ : p₁'.colors = p'.colors)
    (hstate₁ : mem.mtr mem.start p₁'.edges = m) :
    ∃ p₁ : FinitePath A,
      p₁.source = p₁'.source ∧
      p₁.target = v ∧
      p₁.IsConsistent S₁ ∧
      p₁.colors = (p'.snoc e' hsrc').colors ∧
      mem.mtr mem.start p₁.edges = mem.tr m e := by
  rcases hgood with ⟨htgt, hcol, m', hfm', hmove⟩
  have hmeq : m' = m := Option.some.inj (hfm'.symm.trans hfm)
  subst hmeq
  let p₁ : FinitePath A := p₁'.snoc e htarget₁.symm
  refine ⟨p₁, FinitePath.snoc_source _ _ _, ?_, ?_, ?_, ?_⟩
  · simpa [p₁] using htgt
  · rw [FinitePath.isConsistent_snoc_iff]
    refine ⟨hcons₁, fun hv ↦ ?_⟩
    have hv' : e.val.source ∈ A.player0 := htarget₁ ▸ hv
    have heq := hmove hv'
    rw [← hstate₁] at heq
    have hnext : S₁.nextMove mem e.val.source hv' (mem.mtr mem.start p₁'.edges) =
        S₁.nextMove mem p₁'.target hv (mem.mtr mem.start p₁'.edges) := by
      have hcongr : ∀ {w₁ w₂ : V} (hw₁ : w₁ ∈ A.player0) (hw₂ : w₂ ∈ A.player0),
          w₁ = w₂ → S₁.nextMove mem w₁ hw₁ (mem.mtr mem.start p₁'.edges) =
            S₁.nextMove mem w₂ hw₂ (mem.mtr mem.start p₁'.edges) := by
        rintro w _ hw₁ hw₂ rfl
        rfl
      exact hcongr hv' hv htarget₁.symm
    rw [heq, hnext, Strategy.nextMove_eq_move hS₁ p₁' hv]
  · simp [p₁, hcol₁, hcol, hcol']
  · simp [p₁, hstate₁]

section FirstUpperBound

private noncomputable def firstSigma {A : Arena V C} {M : Type*} (S₁ : Strategy A)
    (mem : MemoryStructure A M) (f : V → Option M) (c : C) (v : V) : Option M := by
  classical
  exact if h : ∃ e : A.edges, IsGoodEdge S₁ mem f v c e then
    let e := h.choose
    let hm := h.choose_spec.2.2
    some (mem.tr hm.choose e)
  else
    none

private noncomputable def firstMem {A : Arena V C} {M : Type*} (U : Set V) (S₁ : Strategy A)
    (mem : MemoryStructure A M) : MemoryStructure A (V → Option M) where
  start v := by
    classical
    exact if v ∈ U then some mem.start else none
  tr f e := firstSigma S₁ mem f e.val.col

private theorem firstMem_isChromatic {A : Arena V C} {M : Type*} (U : Set V) (S₁ : Strategy A)
    (mem : MemoryStructure A M) : (firstMem U S₁ mem).IsChromatic :=
  (MemoryStructure.isChromatic_iff _).mpr ⟨firstSigma S₁ mem, fun _ _ ↦ rfl⟩

private noncomputable def firstNext {A : Arena V C} {M : Type*} (S₁ : Strategy A)
    (mem : MemoryStructure A M) (v : V) (hv : v ∈ A.player0) (f : V → Option M) : A.edges :=
  match f v with
  | some m => S₁.nextMove mem v hv m
  | none => A.defaultOutEdge v

private theorem firstNext_source {A : Arena V C} {M : Type*} (S₁ : Strategy A)
    (mem : MemoryStructure A M) (v : V) (hv : v ∈ A.player0) (f : V → Option M) :
    (firstNext S₁ mem v hv f).val.source = v := by
  unfold firstNext
  cases f v with
  | some m => exact S₁.nextMove_source mem v hv m
  | none => exact A.defaultOutEdge_source v

private noncomputable def firstStrategy {A : Arena V C} {M : Type*} (U : Set V) (S₁ : Strategy A)
    (mem : MemoryStructure A M) : Strategy A :=
  Strategy.ofMemory (firstMem U S₁ mem) (firstNext S₁ mem) (firstNext_source S₁ mem)

private theorem firstStrategy_invariant {A : Arena V C} {M : Type*} (U : Set V) {S₁ : Strategy A}
    {mem : MemoryStructure A M} (hS₁ : S₁.IsMemoryStrategy mem)
    (p : FinitePath A) (hpU : p.source ∈ U) (hpCons : p.IsConsistent (firstStrategy U S₁ mem)) :
    let f := (firstMem U S₁ mem).mtr (firstMem U S₁ mem).start p.edges
    (∀ v m, f v = some m →
      ∃ p₁ : FinitePath A, p₁.source ∈ U ∧ p₁.target = v ∧ p₁.IsConsistent S₁ ∧
        p₁.colors = p.colors ∧ mem.mtr mem.start p₁.edges = m) ∧
    (f p.target).isSome := by
  classical
  induction p using FinitePath.reverseRecOn with
  | nil s =>
    intro f
    have hf : f = (firstMem U S₁ mem).start := by simp [f]
    refine ⟨?_, ?_⟩
    · intro v m hfv
      simp only [hf, firstMem] at hfv
      split_ifs at hfv with hvU
      · injection hfv with hmeq
        subst hmeq
        exact ⟨FinitePath.nil v, by simpa using hvU, FinitePath.target_nil v,
          FinitePath.isConsistent_nil v S₁, by simp, by simp⟩
    · simp only [hf, FinitePath.target_nil, firstMem]
      simpa using hpU
  | snoc p' e' hsrc ih =>
    have hp'U : p'.source ∈ U := by simpa using hpU
    rw [FinitePath.isConsistent_snoc_iff] at hpCons
    obtain ⟨hp'Cons, he'Move⟩ := hpCons
    obtain ⟨ihSound, ihComp⟩ := ih hp'U hp'Cons
    let f := (firstMem U S₁ mem).mtr (firstMem U S₁ mem).start p'.edges
    let g := (firstMem U S₁ mem).mtr (firstMem U S₁ mem).start (p'.snoc e' hsrc).edges
    have hg : g = firstSigma S₁ mem f e'.val.col := by
      simp [g, f, firstMem]
    change (∀ v m, g v = some m → _) ∧ (g (p'.snoc e' hsrc).target).isSome
    refine ⟨?_, ?_⟩
    · intro v m' hgv
      rw [hg] at hgv
      unfold firstSigma at hgv
      split_ifs at hgv with hex
      · injection hgv with hmeq
        let e := hex.choose
        have hgood : IsGoodEdge S₁ mem f v e'.val.col e := hex.choose_spec
        let hm := hgood.2.2
        have hfm : f e.val.source = some hm.choose := hm.choose_spec.1
        obtain ⟨p₁', hp₁'U, hp₁'Tgt, hp₁'Cons, hp₁'Col, hp₁'State⟩ :=
          ihSound e.val.source hm.choose hfm
        obtain ⟨p₁, hp₁Src, hp₁Tgt, hp₁Cons, hp₁Col, hp₁State⟩ :=
          soundness_snoc_step hS₁ hgood hfm hsrc rfl hp₁'Tgt hp₁'Cons hp₁'Col hp₁'State
        exact ⟨p₁, hp₁Src ▸ hp₁'U, hp₁Tgt, hp₁Cons, hp₁Col, hp₁State.trans hmeq⟩
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ihComp
      have he'Good : IsGoodEdge S₁ mem f (p'.snoc e' hsrc).target e'.val.col e' := by
        refine ⟨by simp, rfl, m, by simpa [hsrc] using hm, fun hv ↦ ?_⟩
        have hv' : p'.target ∈ A.player0 := hsrc ▸ hv
        have he'Eq := he'Move hv'
        simp only [firstStrategy, Strategy.ofMemory_move] at he'Eq
        have hfval : f p'.target = some m := hm
        have hnextEq : firstNext S₁ mem p'.target hv' f = S₁.nextMove mem p'.target hv' m := by
          simp [firstNext, hfval]
        have hcongr : ∀ {w₁ w₂ : V} (hw₁ : w₁ ∈ A.player0) (hw₂ : w₂ ∈ A.player0),
            w₁ = w₂ → S₁.nextMove mem w₁ hw₁ m = S₁.nextMove mem w₂ hw₂ m := by
          rintro w _ hw₁ hw₂ rfl
          rfl
        exact calc
          e' = firstNext S₁ mem p'.target hv' f := he'Eq
          _ = S₁.nextMove mem p'.target hv' m := hnextEq
          _ = S₁.nextMove mem e'.val.source hv m := hcongr hv' hv hsrc.symm
      rw [hg]
      have hex : ∃ e : A.edges, IsGoodEdge S₁ mem f (p'.snoc e' hsrc).target e'.val.col e :=
        ⟨e', he'Good⟩
      simp only [firstSigma, hex, ↓reduceDIte, Option.isSome_some]

/-- **Theorem 1** (`thm:first_upper`, `main.tex:258-261`):
For any finite `n`-node arena `A`, node subset `U ⊆ V`, and `q`-state Player 0 strategy `S₁`,
there exists a chromatic `(q + 1)^n`-state Player 0 strategy `S₂` with `col(S₂, U) ⊆ col(S₁, U)`.
-/
theorem exists_chromatic_strategy_subset_colors (A : Arena V C) (U : Set V)
    {n q : ℕ} (hV : Nat.card V = n) (S₁ : Strategy A) (hS₁ : S₁.IsStateStrategy q) :
    ∃ S₂ : Strategy A,
      S₂.IsChromaticStateStrategy ((q + 1) ^ n) ∧ A.colorsOn S₂ U ⊆ A.colorsOn S₁ U := by
  classical
  have : Finite V := A.finite_nodes
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨mem, hmem⟩ := (Strategy.isStateStrategy_iff_fin S₁ q).mp hS₁
  let S₂ := firstStrategy U S₁ mem
  refine ⟨S₂, ?_, ?_⟩
  · have hcard : Nat.card (V → Option (Fin q)) = (q + 1) ^ n := by
      rw [Nat.card_pi]
      simp only [Finite.card_option, Nat.card_fin, Finset.prod_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hV]
    exact Strategy.isChromaticStateStrategy_of_memory hcard (firstMem U S₁ mem)
      (firstMem_isChromatic U S₁ mem) (Strategy.isMemoryStrategy_ofMemory _ _ _)
  · intro α hα
    rw [Arena.mem_colorsOn_iff] at hα ⊢
    obtain ⟨v, hvU, hαv⟩ := hα
    obtain ⟨P, hPsrc, hPCons, rfl⟩ := (Arena.mem_colorsFrom_iff S₂ v α).mp hαv
    have hprefix : ∀ k : ℕ, ∃ p₁ : FinitePath A,
        p₁.source ∈ U ∧ p₁.IsConsistent S₁ ∧ p₁.colors = P.colors.take k := by
      intro k
      have hkSrc : (P.prefixPath k).source ∈ U := by simpa [hPsrc] using hvU
      have hkCons : (P.prefixPath k).IsConsistent S₂ :=
        (P.isConsistent_iff_forall_prefixPath S₂).mp hPCons k
      obtain ⟨hSound, hComp⟩ := firstStrategy_invariant U hmem (P.prefixPath k) hkSrc hkCons
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hComp
      obtain ⟨p₁, hp₁U, _, hp₁Cons, hp₁Col, _⟩ := hSound (P.prefixPath k).target m hm
      exact ⟨p₁, hp₁U, hp₁Cons, by simpa using hp₁Col⟩
    obtain ⟨P₁, hP₁U, hP₁Cons, hP₁Col⟩ :=
      A.exists_infPath_of_forall_prefix_finitePath S₁ U P.colors hprefix
    exact ⟨P₁.source, hP₁U, (Arena.mem_colorsFrom_iff S₁ P₁.source P.colors).mpr
      ⟨P₁, rfl, hP₁Cons, hP₁Col⟩⟩

/-- **Corollary 2** (`col:condition`, `main.tex:265-268`):
For any winning condition `W ⊆ C^ω`, any `n`-node arena `A`, and any `q`-state strategy `S₁`,
there exists a chromatic `(q + 1)^n`-state strategy `S₂` that wins from every node where `S₁` wins.
-/
theorem exists_chromatic_strategy_winning (W : Set (ωSequence C)) (A : Arena V C)
    {n q : ℕ} (hV : Nat.card V = n) (S₁ : Strategy A) (hS₁ : S₁.IsStateStrategy q) :
    ∃ S₂ : Strategy A,
      S₂.IsChromaticStateStrategy ((q + 1) ^ n) ∧
      ∀ v : V, A.IsWinningFrom S₁ v W → A.IsWinningFrom S₂ v W := by
  let U : Set V := { v : V | A.IsWinningFrom S₁ v W }
  obtain ⟨S₂, hS₂Chr, hSub⟩ := exists_chromatic_strategy_subset_colors A U hV S₁ hS₁
  refine ⟨S₂, hS₂Chr, fun v hv ↦ (A.isWinningFrom_iff S₂ v W).mpr fun α hα ↦ ?_⟩
  have hmem : α ∈ A.colorsOn S₁ U := hSub ((Arena.mem_colorsOn_iff S₂ U α).mpr ⟨v, hv, hα⟩)
  obtain ⟨u, hu, hαu⟩ := (Arena.mem_colorsOn_iff S₁ U α).mp hmem
  exact ((A.isWinningFrom_iff S₁ u W).mp hu) hαu

end FirstUpperBound

section SecondUpperBound

private def stateProjSnd {M : Type*} (f : V → Option (V × M)) (v : V) : Option M :=
  (f v).map Prod.snd

private noncomputable def goodEdgeFinset {A : Arena V C} {M : Type*} (S₁ : Strategy A)
    (mem : MemoryStructure A M) (f : V → Option (V × M)) (v : V) (c : C) : Finset A.edges := by
  classical
  have : Finite A.edges := A.edges_finite.to_subtype
  have : Fintype A.edges := Fintype.ofFinite A.edges
  exact Finset.univ.filter (fun e : A.edges ↦ IsGoodEdge S₁ mem (stateProjSnd f) v c e)

private theorem mem_goodEdgeFinset_iff {A : Arena V C} {M : Type*} (S₁ : Strategy A)
    (mem : MemoryStructure A M) (f : V → Option (V × M)) (v : V) (c : C) (e : A.edges) :
    e ∈ goodEdgeFinset S₁ mem f v c ↔ IsGoodEdge S₁ mem (stateProjSnd f) v c e := by
  classical
  unfold goodEdgeFinset
  simp

private noncomputable def secondSigma {A : Arena V C} {M : Type*}
    (le : V → V → Prop) (hpre : IsPreorder V le) (htot : Std.Total le)
    (S₁ : Strategy A) (mem : MemoryStructure A M)
    (f : V → Option (V × M)) (c : C) (v : V) : Option (V × M) := by
  classical
  let goodSet := goodEdgeFinset S₁ mem f v c
  exact if hne : goodSet.Nonempty then
    let φ : A.edges → V := fun e ↦
      match f e.val.source with
      | some p => p.1
      | none => v
    let hmax := exists_maximal_of_total_preorder le hpre htot goodSet hne φ
    let e := hmax.choose
    match f e.val.source with
    | some p => some (p.1, mem.tr p.2 e)
    | none => none
  else
    none

private theorem secondSigma_eq_some_iff {A : Arena V C} {M : Type*}
    (le : V → V → Prop) (hpre : IsPreorder V le) (htot : Std.Total le)
    (S₁ : Strategy A) (mem : MemoryStructure A M)
    (f : V → Option (V × M)) (c : C) (v : V) {u : V} {m' : M}
    (h : secondSigma le hpre htot S₁ mem f c v = some (u, m')) :
    ∃ (e : A.edges) (m : M),
      IsGoodEdge S₁ mem (stateProjSnd f) v c e ∧
      f e.val.source = some (u, m) ∧
      m' = mem.tr m e := by
  classical
  unfold secondSigma at h
  dsimp only at h
  split_ifs at h with hne
  · set goodSet := goodEdgeFinset S₁ mem f v c
    set φ : A.edges → V := fun e ↦ match f e.val.source with | some p => p.1 | none => v
    set hmax := exists_maximal_of_total_preorder le hpre htot goodSet hne φ
    set e := hmax.choose
    have hgood : IsGoodEdge S₁ mem (stateProjSnd f) v c e :=
      (mem_goodEdgeFinset_iff S₁ mem f v c e).mp hmax.choose_spec.1
    cases hfe : f e.val.source with
    | none =>
      rw [hfe] at h
      cases h
    | some p =>
      rw [hfe] at h
      injection h with hpair
      rcases p with ⟨u₀, m₀⟩
      injection hpair with hu hm
      subst hu
      exact ⟨e, m₀, hgood, hfe, hm.symm⟩

private theorem secondSigma_of_good {A : Arena V C} {M : Type*}
    (le : V → V → Prop) (hpre : IsPreorder V le) (htot : Std.Total le)
    (S₁ : Strategy A) (mem : MemoryStructure A M)
    (f : V → Option (V × M)) (c : C) (v : V) {e₀ : A.edges} {u₀ : V} {m₀ : M}
    (hgood₀ : IsGoodEdge S₁ mem (stateProjSnd f) v c e₀)
    (hfe₀ : f e₀.val.source = some (u₀, m₀)) :
    ∃ (u : V) (m' : M),
      secondSigma le hpre htot S₁ mem f c v = some (u, m') ∧ le u₀ u := by
  classical
  set goodSet := goodEdgeFinset S₁ mem f v c
  have he₀Mem : e₀ ∈ goodSet := (mem_goodEdgeFinset_iff S₁ mem f v c e₀).mpr hgood₀
  have hne : goodSet.Nonempty := ⟨e₀, he₀Mem⟩
  set φ : A.edges → V := fun e ↦ match f e.val.source with | some p => p.1 | none => v
  set hmax := exists_maximal_of_total_preorder le hpre htot goodSet hne φ
  set e := hmax.choose
  have hgood : IsGoodEdge S₁ mem (stateProjSnd f) v c e :=
    (mem_goodEdgeFinset_iff S₁ mem f v c e).mp hmax.choose_spec.1
  have hleMax : le (φ e₀) (φ e) := hmax.choose_spec.2 e₀ he₀Mem
  obtain ⟨m, hfm, _⟩ := hgood.2.2
  cases hfe : f e.val.source with
  | none =>
    simp [stateProjSnd, hfe] at hfm
  | some p =>
    refine ⟨p.1, mem.tr p.2 e, ?_, ?_⟩
    · unfold secondSigma
      dsimp only
      split_ifs with hne'
      · change (match f e.val.source with | some q => some (q.1, mem.tr q.2 e) | none => none) = _
        rw [hfe]
      · exact absurd hne hne'
    · simpa [φ, hfe₀, hfe] using hleMax

private noncomputable def secondMem {A : Arena V C} {M : Type*}
    (le : V → V → Prop) (hpre : IsPreorder V le) (htot : Std.Total le)
    (S₁ : Strategy A) (mem : MemoryStructure A M) : MemoryStructure A (V → Option (V × M)) where
  start v := some (v, mem.start)
  tr f e := secondSigma le hpre htot S₁ mem f e.val.col

private theorem secondMem_isChromatic {A : Arena V C} {M : Type*}
    (le : V → V → Prop) (hpre : IsPreorder V le) (htot : Std.Total le)
    (S₁ : Strategy A) (mem : MemoryStructure A M) :
    (secondMem le hpre htot S₁ mem).IsChromatic :=
  (MemoryStructure.isChromatic_iff _).mpr ⟨secondSigma le hpre htot S₁ mem, fun _ _ ↦ rfl⟩

private noncomputable def secondNext {A : Arena V C} {M : Type*} (S₁ : Strategy A)
    (mem : MemoryStructure A M) (v : V) (hv : v ∈ A.player0)
    (f : V → Option (V × M)) : A.edges :=
  match f v with
  | some (_, m) => S₁.nextMove mem v hv m
  | none => A.defaultOutEdge v

private theorem secondNext_source {A : Arena V C} {M : Type*} (S₁ : Strategy A)
    (mem : MemoryStructure A M) (v : V) (hv : v ∈ A.player0)
    (f : V → Option (V × M)) :
    (secondNext S₁ mem v hv f).val.source = v := by
  unfold secondNext
  cases f v with
  | some p => exact S₁.nextMove_source mem v hv p.2
  | none => exact A.defaultOutEdge_source v

private noncomputable def secondStrategy {A : Arena V C} {M : Type*}
    (le : V → V → Prop) (hpre : IsPreorder V le) (htot : Std.Total le)
    (S₁ : Strategy A) (mem : MemoryStructure A M) : Strategy A :=
  Strategy.ofMemory (secondMem le hpre htot S₁ mem) (secondNext S₁ mem) (secondNext_source S₁ mem)

private theorem secondStrategy_invariant {A : Arena V C} {M : Type*}
    (le : V → V → Prop) (hpre : IsPreorder V le) (htot : Std.Total le)
    {S₁ : Strategy A} {mem : MemoryStructure A M} (hS₁ : S₁.IsMemoryStrategy mem)
    (p : FinitePath A) (hpCons : p.IsConsistent (secondStrategy le hpre htot S₁ mem)) :
    let f := (secondMem le hpre htot S₁ mem).mtr (secondMem le hpre htot S₁ mem).start p.edges
    (∀ v u m, f v = some (u, m) →
      ∃ p₁ : FinitePath A, p₁.source = u ∧ p₁.target = v ∧ p₁.IsConsistent S₁ ∧
        p₁.colors = p.colors ∧ mem.mtr mem.start p₁.edges = m) ∧
    (∃ u m, f p.target = some (u, m) ∧ le p.source u) := by
  induction p using FinitePath.reverseRecOn with
  | nil s =>
    intro f
    have hf : f = (secondMem le hpre htot S₁ mem).start := by simp [f]
    refine ⟨?_, ?_⟩
    · intro v u m hfv
      simp only [hf, secondMem, Option.some.injEq, Prod.mk.injEq] at hfv
      rcases hfv with ⟨rfl, rfl⟩
      exact ⟨FinitePath.nil v, FinitePath.nil_source v, FinitePath.target_nil v,
        FinitePath.isConsistent_nil v S₁, by simp, by simp⟩
    · exact ⟨s, mem.start, by simp [hf, secondMem], by simpa using hpre.refl s⟩
  | snoc p' e' hsrc ih =>
    rw [FinitePath.isConsistent_snoc_iff] at hpCons
    obtain ⟨hp'Cons, he'Move⟩ := hpCons
    obtain ⟨ihSound, ihComp⟩ := ih hp'Cons
    let f := (secondMem le hpre htot S₁ mem).mtr (secondMem le hpre htot S₁ mem).start p'.edges
    let g := (secondMem le hpre htot S₁ mem).mtr (secondMem le hpre htot S₁ mem).start
      (p'.snoc e' hsrc).edges
    have hg : g = secondSigma le hpre htot S₁ mem f e'.val.col := by
      simp [g, f, secondMem]
    change (∀ v u m, g v = some (u, m) → _) ∧
      (∃ u m, g (p'.snoc e' hsrc).target = some (u, m) ∧ le (p'.snoc e' hsrc).source u)
    refine ⟨?_, ?_⟩
    · intro v u m' hgv
      rw [hg] at hgv
      obtain ⟨e, m, hgood, hfe, hm'⟩ := secondSigma_eq_some_iff le hpre htot S₁ mem f _ v hgv
      obtain ⟨p₁', hp₁'Src, hp₁'Tgt, hp₁'Cons, hp₁'Col, hp₁'State⟩ :=
        ihSound e.val.source u m hfe
      have hfm : stateProjSnd f e.val.source = some m := by simp [stateProjSnd, hfe]
      obtain ⟨p₁, hp₁Src, hp₁Tgt, hp₁Cons, hp₁Col, hp₁State⟩ :=
        soundness_snoc_step hS₁ hgood hfm hsrc rfl hp₁'Tgt hp₁'Cons hp₁'Col hp₁'State
      refine ⟨p₁, hp₁Src.trans hp₁'Src, hp₁Tgt, hp₁Cons, hp₁Col, ?_⟩
      rw [hp₁State, hm']
    · obtain ⟨u₀, m₀, hfp', hle₀⟩ := ihComp
      have hfe' : f e'.val.source = some (u₀, m₀) := by simpa [hsrc] using hfp'
      have he'Good : IsGoodEdge S₁ mem (stateProjSnd f) (p'.snoc e' hsrc).target e'.val.col e' := by
        refine ⟨by simp, rfl, m₀, by simp [stateProjSnd, hfe'], fun hv ↦ ?_⟩
        have hv' : p'.target ∈ A.player0 := hsrc ▸ hv
        have he'Eq := he'Move hv'
        simp only [secondStrategy, Strategy.ofMemory_move] at he'Eq
        have hfval : f p'.target = some (u₀, m₀) := hfp'
        have hnextEq : secondNext S₁ mem p'.target hv' f = S₁.nextMove mem p'.target hv' m₀ := by
          simp [secondNext, hfval]
        have hcongr : ∀ {w₁ w₂ : V} (hw₁ : w₁ ∈ A.player0) (hw₂ : w₂ ∈ A.player0),
            w₁ = w₂ → S₁.nextMove mem w₁ hw₁ m₀ = S₁.nextMove mem w₂ hw₂ m₀ := by
          rintro w _ hw₁ hw₂ rfl
          rfl
        exact calc
          e' = secondNext S₁ mem p'.target hv' f := he'Eq
          _ = S₁.nextMove mem p'.target hv' m₀ := hnextEq
          _ = S₁.nextMove mem e'.val.source hv m₀ := hcongr hv' hv hsrc.symm
      obtain ⟨u, m', hgu, hleU⟩ :=
        secondSigma_of_good le hpre htot S₁ mem f e'.val.col (p'.snoc e' hsrc).target he'Good hfe'
      refine ⟨u, m', ?_, by simpa using hpre.trans p'.source u₀ u hle₀ hleU⟩
      rw [hg]
      exact hgu

/-- **Theorem 3** (`thm:second_upper`, `main.tex:304-308`):
For any finite `n`-node arena `A`, any total preorder `le` on `V`, and any `q`-state strategy `S₁`,
there exists a chromatic `(q * n + 1)^n`-state strategy `S₂` such that for every node `v`,
`col(S₂, v) ⊆ ⋃ u ∈ {u | le v u}, col(S₁, u)`. -/
theorem exists_chromatic_strategy_preorder_subset (A : Arena V C)
    (le : V → V → Prop) (hpre : IsPreorder V le) (htot : Std.Total le)
    {n q : ℕ} (hV : Nat.card V = n) (S₁ : Strategy A) (hS₁ : S₁.IsStateStrategy q) :
    ∃ S₂ : Strategy A,
      S₂.IsChromaticStateStrategy ((q * n + 1) ^ n) ∧
      ∀ v : V, A.colorsFrom S₂ v ⊆ ⋃ u ∈ { u : V | le v u }, A.colorsFrom S₁ u := by
  classical
  have : Finite V := A.finite_nodes
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨mem, hmem⟩ := (Strategy.isStateStrategy_iff_fin S₁ q).mp hS₁
  let S₂ := secondStrategy le hpre htot S₁ mem
  refine ⟨S₂, ?_, ?_⟩
  · have hcard : Nat.card (V → Option (V × Fin q)) = (q * n + 1) ^ n := by
      rw [Nat.card_pi]
      simp only [Finite.card_option, Nat.card_prod, Nat.card_fin, Finset.prod_const,
        Finset.card_univ, ← Nat.card_eq_fintype_card, hV, Nat.mul_comm n q]
    exact Strategy.isChromaticStateStrategy_of_memory hcard (secondMem le hpre htot S₁ mem)
      (secondMem_isChromatic le hpre htot S₁ mem) (Strategy.isMemoryStrategy_ofMemory _ _ _)
  · intro v α hα
    obtain ⟨P, hPsrc, hPCons, rfl⟩ := (Arena.mem_colorsFrom_iff S₂ v α).mp hα
    let U : Set V := { u : V | le v u }
    have hprefix : ∀ k : ℕ, ∃ p₁ : FinitePath A,
        p₁.source ∈ U ∧ p₁.IsConsistent S₁ ∧ p₁.colors = P.colors.take k := by
      intro k
      have hkCons : (P.prefixPath k).IsConsistent S₂ :=
        (P.isConsistent_iff_forall_prefixPath S₂).mp hPCons k
      obtain ⟨hSound, u, m, hftgt, hle⟩ :=
        secondStrategy_invariant le hpre htot hmem (P.prefixPath k) hkCons
      obtain ⟨p₁, hp₁Src, _, hp₁Cons, hp₁Col, _⟩ := hSound (P.prefixPath k).target u m hftgt
      have huU : p₁.source ∈ U := by
        rw [hp₁Src]
        simpa [U, hPsrc] using hle
      exact ⟨p₁, huU, hp₁Cons, by simpa using hp₁Col⟩
    obtain ⟨P₁, hP₁U, hP₁Cons, hP₁Col⟩ :=
      A.exists_infPath_of_forall_prefix_finitePath S₁ U P.colors hprefix
    exact Set.mem_biUnion hP₁U
      ((Arena.mem_colorsFrom_iff S₁ P₁.source P.colors).mpr ⟨P₁, rfl, hP₁Cons, hP₁Col⟩)

/-- **Corollary 4** (`col:pref`, `main.tex:310-313`):
For any preference relation `pref` (total preorder on `C^ω`), any `n`-node arena `A`, and any
`q`-state strategy `S₁`, there exists a chromatic `(q * n + 1)^n`-state strategy `S₂` that is at
least as good as `S₁` w.r.t. `pref` from every node `v`. -/
theorem exists_chromatic_strategy_atLeastAsGood
    (pref : ωSequence C → ωSequence C → Prop)
    (hpre : IsPreorder (ωSequence C) pref) (htot : Std.Total pref)
    (A : Arena V C) {n q : ℕ} (hV : Nat.card V = n)
    (S₁ : Strategy A) (hS₁ : S₁.IsStateStrategy q) :
    ∃ S₂ : Strategy A,
      S₂.IsChromaticStateStrategy ((q * n + 1) ^ n) ∧
      ∀ v : V, A.IsAtLeastAsGoodFrom pref S₂ S₁ v := by
  let nodeLe : V → V → Prop := fun u v ↦
    ∀ β ∈ A.colorsFrom S₁ v, ∃ α ∈ A.colorsFrom S₁ u, pref α β
  have hNodePre : IsPreorder V nodeLe :=
    { refl := fun u β hβ ↦ ⟨β, hβ, hpre.refl β⟩
      trans := fun u v w huv hvw γ hγ ↦ by
        obtain ⟨β, hβ, hβγ⟩ := hvw γ hγ
        obtain ⟨α, hα, hαβ⟩ := huv β hβ
        exact ⟨α, hα, hpre.trans α β γ hαβ hβγ⟩ }
  have hNodeTot : Std.Total nodeLe :=
    { total := fun u v ↦ by
        by_cases h : nodeLe u v
        · exact Or.inl h
        · right
          simp only [nodeLe] at h
          push Not at h
          obtain ⟨β, hβ, hnot⟩ := h
          intro α hα
          exact ⟨β, hβ, (htot.total α β).resolve_left (hnot α hα)⟩ }
  obtain ⟨S₂, hS₂Chr, hSub⟩ :=
    exists_chromatic_strategy_preorder_subset A nodeLe hNodePre hNodeTot hV S₁ hS₁
  refine ⟨S₂, hS₂Chr, fun v ↦ (A.isAtLeastAsGoodFrom_iff pref S₂ S₁ v).mpr fun β hβ ↦ ?_⟩
  obtain ⟨u, hvu, hβu⟩ := Set.mem_iUnion₂.mp (hSub v hβ)
  exact hvu β hβu

end SecondUpperBound

end Papers.arxiv_2201_09297
