module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta-Wei Tu, "Subquadratic Weighted Matroid
   Intersection Under Rank Oracles", arXiv:2212.00508, https://arxiv.org/abs/2212.00508.
   Original paper copyright (c) 2022 Ta-Wei Tu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00508.DijkstraRelax
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-!
# Buffered Dijkstra Shortest-Path Algorithm Under Rank Oracles

This module formalizes Section 3.2 (`lemma:dijkstra`, `main.tex:558-762`) of Ta-Wei Tu,
*Subquadratic Weighted Matroid Intersection Under Rank Oracles* (`arXiv:2212.00508`): the
two-buffer Dijkstra algorithm computing exact shortest-path distance potentials `d : α → β` and
a shortest least-edge `st`-path in `G_{w^ε, S}` using `O(n √r log n)` rank oracle queries.

## Main definitions

* `dijkstraStep`, `dijkstraLoop`: main iteration and bounded-fuel loop.
* `extractDistPotential`, `extractShortestSTPath`: post-processing from the final state.
* `bufferedDijkstraProg`: `FreeM (RankPairQuery α)` program implementing `lemma:dijkstra`.

## Main results

* `lemma_dijkstra` (`lemma:dijkstra`, `main.tex:558`): `bufferedDijkstraProg` computes a valid
  distance potential `IsValidDistPotential` and a shortest least-edge `st`-path (whenever one
  exists), using `≤ 8 * xs.length * (Nat.sqrt S₁.card + 1) * (Nat.log 2 xs.length + 1)`
  rank oracle queries.
-/

public section

namespace Papers.arxiv_2212_00508

open Cslib

section DijkstraAlgorithm

/-- Single iteration of the two-buffer Dijkstra algorithm (`main.tex:666-708`). Returns
`(st', true)` when a new reachable vertex was visited and `(st, false)` when done. -/
def dijkstraStep {α β : Type} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (vs : List α) (S₁ S₂ : Finset α) (w₁ w₂ : α → β) (T : ℕ)
    (st : DijkstraState α β) :
    FreeM (RankPairQuery α) (DijkstraState α β × Bool) :=
  let unvisited := vs.filter (fun u ↦ decide (u ∉ st.F))
  match pickMinVertex st.dist unvisited with
  | none => pure (st, false)
  | some v =>
    match st.dist v with
    | ⊤ => pure (st, false)
    | (_ : β ×ₗ ℕ) => do
      let F' := insert v st.F
      let B₁_mid := if v ∈ S₁ then v :: st.B₁ else st.B₁
      let B₂_mid := if v ∉ S₂ then v :: st.B₂ else st.B₂
      let R₁ := vs.filter (fun u ↦ decide (u ∉ F' ∧ u ∉ S₁))
      let ((d₁, p₁), B₁') ← dijkstraPhase₁ S₁ R₁ B₁_mid w₁ w₂ T st.dist st.par
      let R₂ := vs.filter (fun u ↦ decide (u ∉ F' ∧ u ∈ S₂))
      let ((d₂, p₂), B₂') ← dijkstraPhase₂ S₂ R₂ B₂_mid w₁ w₂ T d₁ p₁
      pure ({ F := F', B₁ := B₁', B₂ := B₂', dist := d₂, par := p₂ }, true)

/-- Bounded-fuel main loop of the two-buffer Dijkstra algorithm. -/
def dijkstraLoop {α β : Type} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (vs : List α) (S₁ S₂ : Finset α) (w₁ w₂ : α → β) (T : ℕ) :
    ℕ → DijkstraState α β → FreeM (RankPairQuery α) (DijkstraState α β)
  | 0, st => pure st
  | fuel + 1, st => do
    let (st', cont) ← dijkstraStep vs S₁ S₂ w₁ w₂ T st
    if cont then dijkstraLoop vs S₁ S₂ w₁ w₂ T fuel st' else pure st'

/-- Extract the finite distance potential `d : α → β` from the final Dijkstra state, capping
unreachable vertices at the maximum finite distance over `vs` (`main.tex:531-533`). -/
def extractDistPotential {α β : Type}
    [AddCommGroup β] [LinearOrder β]
    (vs : List α) (st : DijkstraState α β) : α → β :=
  let dMax := vs.foldl (fun acc u ↦
    match st.dist u with
    | (p : β ×ₗ ℕ) => max acc (ofLex p).1
    | ⊤ => acc) 0
  fun x ↦
    match st.dist x with
    | (p : β ×ₗ ℕ) => (ofLex p).1
    | ⊤ => dMax

/-- Extract a shortest least-edge `st`-path `(v₀, es)` from the final Dijkstra state, or `none`
if no `st`-path exists (`main.tex:759-761`). -/
def extractShortestSTPath {α β : Type} [DecidableEq α]
    [LinearOrder β]
    (vs : List α) (S₁ S₂ : Finset α) (st : DijkstraState α β) :
    Option (α × List (ExchEdge α)) :=
  let targets := vs.filter (fun u ↦ decide (u ∈ S₂ ∧ u ∉ S₁))
  match pickMinVertex st.dist targets with
  | none => none
  | some t =>
    match st.dist t with
    | ⊤ => none
    | (p : β ×ₗ ℕ) => some (reconstructPath st.par (ofLex p).2 t)

/-- **Two-buffer Dijkstra algorithm (`lemma:dijkstra`, `main.tex:558-762`)**: computes a valid
distance potential `d : α → β` and (if one exists) a shortest least-edge `st`-path in
`G_{w^ε, S}` using `O(n √r log n)` rank oracle queries. -/
def bufferedDijkstraProg {α β : Type} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (xs : List α) (S₁ S₂ : Finset α) (w₁ w₂ : α → β) :
    FreeM (RankPairQuery α) ((α → β) × Option (α × List (ExchEdge α))) := do
  let vs := xs.dedup
  let T := max 1 (Nat.sqrt S₁.card)
  let initDist : α → WithTop (β ×ₗ ℕ) := fun x ↦
    if x ∈ S₁ \ S₂ then ((toLex ((0 : β), 0) : β ×ₗ ℕ) : WithTop (β ×ₗ ℕ)) else ⊤
  let st₀ : DijkstraState α β :=
    { F := ∅, B₁ := [], B₂ := [], dist := initDist, par := fun _ ↦ none }
  let st ← dijkstraLoop vs S₁ S₂ w₁ w₂ T vs.length st₀
  pure (extractDistPotential vs st, extractShortestSTPath vs S₁ S₂ st)

end DijkstraAlgorithm

section DijkstraProof

variable {α β : Type} [DecidableEq α] [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]

omit [DecidableEq α] in
private lemma walkVertex_eq_walkEnd_take (v₀ : α) (es : List (ExchEdge α)) (i : ℕ) :
    walkVertex v₀ es i = walkEnd v₀ (es.take i) := by
  cases i with
  | zero => simp
  | succ i =>
    by_cases hi : i < es.length
    · rw [walkVertex_succ v₀ es hi, List.take_succ_eq_append_getElem hi,
        IsValidWalk.walkEnd_append, walkEnd_cons, walkEnd_nil]
    · have hle : es.length ≤ i + 1 := by omega
      rw [walkVertex_eq_end_of_le v₀ es hle, List.take_of_length_le hle]

private lemma walkLexKey_nonneg {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    {v₀ : α} {es : List (ExchEdge α)} (hvalid : IsValidWalk M₁ M₂ V S₁ S₂ v₀ es) :
    ((toLex ((0 : β), 0) : β ×ₗ ℕ) : WithTop (β ×ₗ ℕ)) ≤
      (walkLexKey w₁ w₂ es : WithTop (β ×ₗ ℕ)) := by
  rw [WithTop.coe_le_coe, walkLexKey_eq, Prod.Lex.le_iff]
  simp only [ofLex_toLex]
  have hw := hvalid.walkWeight_nonneg hS₁ hS₂
  rcases lt_or_eq_of_le hw with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Nat.zero_le _⟩

private lemma walkLexKey_take_le {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    {v₀ : α} {es : List (ExchEdge α)} (hvalid : IsValidWalk M₁ M₂ V S₁ S₂ v₀ es) (i : ℕ) :
    (walkLexKey w₁ w₂ (es.take i) : WithTop (β ×ₗ ℕ)) ≤
      (walkLexKey w₁ w₂ es : WithTop (β ×ₗ ℕ)) := by
  rw [WithTop.coe_le_coe, walkLexKey_eq, walkLexKey_eq, Prod.Lex.le_iff]
  simp only [ofLex_toLex]
  have hdrop : 0 ≤ walkWeight w₁ w₂ (es.drop i) := (hvalid.drop i).walkWeight_nonneg hS₁ hS₂
  have hsplit : walkWeight w₁ w₂ es =
      walkWeight w₁ w₂ (es.take i) + walkWeight w₁ w₂ (es.drop i) := by
    conv_lhs => rw [← List.take_append_drop i es, walkWeight_append]
  have hwle : walkWeight w₁ w₂ (es.take i) ≤ walkWeight w₁ w₂ es := by
    rw [hsplit]; exact le_add_of_nonneg_right hdrop
  rcases lt_or_eq_of_le hwle with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, by rw [List.length_take]; exact Nat.min_le_right i es.length⟩

omit [DecidableEq α] [LinearOrder β] [IsOrderedAddMonoid β] in
private lemma addEdgeCost_walkLexKey_take {w₁ w₂ : α → β} (es : List (ExchEdge α))
    {j : ℕ} (hj : j < es.length) :
    addEdgeCost (exchEdgeWeight w₁ w₂ (es[j]'hj))
      (walkLexKey w₁ w₂ (es.take j) : WithTop (β ×ₗ ℕ)) =
      (walkLexKey w₁ w₂ (es.take (j + 1)) : WithTop (β ×ₗ ℕ)) := by
  rw [addEdgeCost_coe, walkLexKey_eq, walkLexKey_eq, List.take_succ_eq_append_getElem hj,
    walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero, List.length_append,
    List.length_singleton]
  rfl

/-- Loop invariant for `dijkstraLoop` (`main.tex:651-657`). -/
private structure DijkstraInv (M₁ M₂ : Matroid α) (V S₁ S₂ : Finset α) (w₁ w₂ : α → β)
    (st : DijkstraState α β) : Prop where
  hFsub : st.F ⊆ V
  hB₁sub : ∀ b ∈ st.B₁, b ∈ st.F ∧ b ∈ S₁
  hB₁nd : st.B₁.Nodup
  hB₂sub : ∀ b ∈ st.B₂, b ∈ st.F ∧ b ∉ S₂
  hB₂nd : st.B₂.Nodup
  hsrc : ∀ x ∈ S₁ \ S₂, st.dist x = ((toLex ((0 : β), 0) : β ×ₗ ℕ) : WithTop (β ×ₗ ℕ))
  hpar : ParValid M₁ M₂ V S₁ S₂ w₁ w₂ st.F st.dist st.par
  hF_exact : ∀ x ∈ st.F, st.dist x ≠ ⊤ ∧
    ∀ v₀ es, IsSXWalk M₁ M₂ V S₁ S₂ x v₀ es →
      st.dist x ≤ (walkLexKey w₁ w₂ es : WithTop (β ×ₗ ℕ))
  hI1 : ∀ e : ExchEdge α, IsExchEdge M₁ M₂ V S₁ S₂ e →
    e.tail ∈ st.F → e.head ∉ st.F →
    (e.kind = .e1 → e.tail ∉ st.B₁) → (e.kind = .e2 → e.tail ∉ st.B₂) →
    st.dist e.head ≤ addEdgeCost (exchEdgeWeight w₁ w₂ e) (st.dist e.tail)
  hI2 : ∀ e : ExchEdge α, IsExchEdge M₁ M₂ V S₁ S₂ e →
    e.tail ∈ st.F → e.head ∉ st.F →
    ∃ w ∈ V \ st.F, st.dist w ≤ addEdgeCost (exchEdgeWeight w₁ w₂ e) (st.dist e.tail)

/-- Key Dijkstra crossing lemma: any `sx`-walk ending at an unvisited vertex `u ∈ V \ F`
is lower-bounded by `st.dist w` for some unvisited `w ∈ V \ F`. -/
private theorem exists_unvisited_le_walk {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    {w₁ w₂ : α → β} {st : DijkstraState α β}
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    (hS₁V : S₁ ⊆ V) (hinv : DijkstraInv M₁ M₂ V S₁ S₂ w₁ w₂ st)
    {u v₀ : α} {es : List (ExchEdge α)} (hu : u ∉ st.F)
    (hwalk : IsSXWalk M₁ M₂ V S₁ S₂ u v₀ es) :
    ∃ w ∈ V \ st.F, st.dist w ≤ (walkLexKey w₁ w₂ es : WithTop (β ×ₗ ℕ)) := by
  obtain ⟨hv₀, hvalid, hend⟩ := isSXWalk_iff.mp hwalk
  by_cases hv₀F : v₀ ∈ st.F
  · have hex : ∃ i, i ≤ es.length ∧ walkVertex v₀ es i ∉ st.F :=
      ⟨es.length, le_rfl, by rw [walkVertex_eq_end_of_le _ _ le_rfl, hend]; exact hu⟩
    classical
    let i := Nat.find hex
    have hi_spec : i ≤ es.length ∧ walkVertex v₀ es i ∉ st.F := Nat.find_spec hex
    have hi_pos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      have := hi_spec.2
      rw [hi0, walkVertex_zero] at this
      exact this hv₀F
    set j := i - 1
    have hj_lt : j < es.length := by omega
    have hj_succ : j + 1 = i := by omega
    have hjF : walkVertex v₀ es j ∈ st.F := by
      by_contra hjnotF
      exact Nat.find_min hex (show j < i by omega) ⟨by omega, hjnotF⟩
    set e := es[j]'hj_lt
    have hedge : IsExchEdge M₁ M₂ V S₁ S₂ e := hvalid.all_edges e (List.getElem_mem hj_lt)
    have htail : e.tail = walkVertex v₀ es j := hvalid.tail_eq_walkVertex hj_lt
    have hhead : e.head = walkVertex v₀ es i := by
      rw [← hj_succ, walkVertex_succ v₀ es hj_lt]
    have htailF : e.tail ∈ st.F := htail ▸ hjF
    have hheadNotF : e.head ∉ st.F := hhead ▸ hi_spec.2
    obtain ⟨w, hw, hwle⟩ := hinv.hI2 e hedge htailF hheadNotF
    refine ⟨w, hw, le_trans hwle ?_⟩
    have hwalk_j : IsSXWalk M₁ M₂ V S₁ S₂ e.tail v₀ (es.take j) :=
      isSXWalk_iff.mpr
        ⟨hv₀, hvalid.take j, (walkVertex_eq_walkEnd_take v₀ es j).symm.trans htail.symm⟩
    have hdj : st.dist e.tail ≤ (walkLexKey w₁ w₂ (es.take j) : WithTop (β ×ₗ ℕ)) :=
      (hinv.hF_exact e.tail htailF).2 v₀ (es.take j) hwalk_j
    have h1 := addEdgeCost_mono_dist (exchEdgeWeight w₁ w₂ e) hdj
    rw [addEdgeCost_walkLexKey_take es hj_lt] at h1
    exact le_trans h1 (walkLexKey_take_le hS₁ hS₂ hvalid (j + 1))
  · refine ⟨v₀, Finset.mem_sdiff.mpr ⟨hS₁V (Finset.mem_sdiff.mp hv₀).1, hv₀F⟩, ?_⟩
    rw [hinv.hsrc v₀ hv₀]
    exact walkLexKey_nonneg hS₁ hS₂ hvalid

/-- Amortized query potential for `dijkstraLoop`. -/
private def queryPotential (V S₁ S₂ : Finset α) (T : ℕ) (st : DijkstraState α β) : ℕ :=
  (((V \ st.F).card * (2 * T) +
    (((S₁ \ st.F).card + st.B₁.length) / T) * V.card +
    (((V \ st.F).card + st.B₂.length) / T) * S₂.card) * (Nat.log 2 V.card + 1))

private theorem dijkstraStep_spec
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {vs : List α} {S₁ S₂ : Finset α} {w₁ w₂ : α → β} {T : ℕ}
    (hnd : vs.Nodup) (hV₁ : M₁.E = (vs.toFinset : Set α)) (hV₂ : M₂.E = (vs.toFinset : Set α))
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    (hT : 1 ≤ T) (st : DijkstraState α β)
    (hinv : DijkstraInv M₁ M₂ vs.toFinset S₁ S₂ w₁ w₂ st) :
    let res := (dijkstraStep vs S₁ S₂ w₁ w₂ T st).eval oracle
    (res.2 = false →
      res.1 = st ∧ (∀ u ∈ vs.toFinset \ st.F, st.dist u = ⊤) ∧
      (dijkstraStep vs S₁ S₂ w₁ w₂ T st).countQueries oracle = 0) ∧
    (res.2 = true →
      DijkstraInv M₁ M₂ vs.toFinset S₁ S₂ w₁ w₂ res.1 ∧
      (vs.toFinset \ res.1.F).card + 1 = (vs.toFinset \ st.F).card ∧
      (dijkstraStep vs S₁ S₂ w₁ w₂ T st).countQueries oracle +
        queryPotential vs.toFinset S₁ S₂ T res.1 ≤
        queryPotential vs.toFinset S₁ S₂ T st) := by
  set V := vs.toFinset
  have hVcard : vs.length = V.card := (List.toFinset_card_of_nodup hnd).symm
  have hS₁V : S₁ ⊆ V := fun x hx ↦ Finset.mem_coe.mp (hV₁ ▸ hS₁.indep.subset_ground hx)
  have hS₂V : S₂ ⊆ V := fun x hx ↦ Finset.mem_coe.mp (hV₂ ▸ hS₂.indep.subset_ground hx)
  set unvisited := vs.filter (fun u ↦ decide (u ∉ st.F))
  cases hpick : pickMinVertex st.dist unvisited with
  | none =>
    have hempty : unvisited = [] := (pickMinVertex_eq_none_iff st.dist unvisited).mp hpick
    have hstep : dijkstraStep vs S₁ S₂ w₁ w₂ T st = pure (st, false) := by
      unfold dijkstraStep; dsimp only; rw [hpick]
    refine ⟨fun _ ↦ ⟨by simp [hstep], ?_, by simp [hstep]⟩,
      fun ht ↦ by simp [hstep] at ht⟩
    intro u hu; exfalso
    have humem : u ∈ unvisited := List.mem_filter.mpr
      ⟨List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1, by simpa using (Finset.mem_sdiff.mp hu).2⟩
    rw [hempty] at humem; cases humem
  | some v =>
    obtain ⟨hv_unv, hv_min⟩ := pickMinVertex_spec hpick
    have hvV : v ∈ V := List.mem_toFinset.mpr (List.mem_filter.mp hv_unv).1
    have hvNotF : v ∉ st.F := by simpa using (List.mem_filter.mp hv_unv).2
    cases hdv : st.dist v with
    | top =>
      have hstep : dijkstraStep vs S₁ S₂ w₁ w₂ T st = pure (st, false) := by
        unfold dijkstraStep; dsimp only; rw [hpick]; dsimp only; rw [hdv]
      refine ⟨fun _ ↦ ⟨by simp [hstep], ?_, by simp [hstep]⟩,
        fun ht ↦ by simp [hstep] at ht⟩
      intro u hu
      have hu_unv : u ∈ unvisited := List.mem_filter.mpr
        ⟨List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1, by simpa using (Finset.mem_sdiff.mp hu).2⟩
      have hle := hv_min u hu_unv; rw [hdv] at hle; exact top_unique hle
    | coe pv =>
      set F' := insert v st.F
      set B₁_mid := if v ∈ S₁ then v :: st.B₁ else st.B₁
      set B₂_mid := if v ∉ S₂ then v :: st.B₂ else st.B₂
      set R₁ := vs.filter (fun u ↦ decide (u ∉ F' ∧ u ∉ S₁))
      set R₂ := vs.filter (fun u ↦ decide (u ∉ F' ∧ u ∈ S₂))
      set r₁ := (dijkstraPhase₁ S₁ R₁ B₁_mid w₁ w₂ T st.dist st.par).eval oracle
      set d₁ := r₁.1.1; set p₁ := r₁.1.2; set B₁' := r₁.2
      set r₂ := (dijkstraPhase₂ S₂ R₂ B₂_mid w₁ w₂ T d₁ p₁).eval oracle
      set d₂ := r₂.1.1; set p₂ := r₂.1.2; set B₂' := r₂.2
      have hstep_eq : dijkstraStep vs S₁ S₂ w₁ w₂ T st =
          (do
            let x₁ ← dijkstraPhase₁ S₁ R₁ B₁_mid w₁ w₂ T st.dist st.par
            let x₂ ← dijkstraPhase₂ S₂ R₂ B₂_mid w₁ w₂ T x₁.1.1 x₁.1.2
            pure ({ F := F', B₁ := x₁.2, B₂ := x₂.2, dist := x₂.1.1, par := x₂.1.2 }, true)) := by
        unfold dijkstraStep; dsimp only; rw [hpick]; dsimp only; rw [hdv]
      have heval : (dijkstraStep vs S₁ S₂ w₁ w₂ T st).eval oracle =
          ({ F := F', B₁ := B₁', B₂ := B₂', dist := d₂, par := p₂ }, true) := by
        rw [hstep_eq, FreeM.eval_bind, FreeM.eval_bind, FreeM.eval_pure]
      have hq_eq : (dijkstraStep vs S₁ S₂ w₁ w₂ T st).countQueries oracle =
          (dijkstraPhase₁ S₁ R₁ B₁_mid w₁ w₂ T st.dist st.par).countQueries oracle +
            (dijkstraPhase₂ S₂ R₂ B₂_mid w₁ w₂ T d₁ p₁).countQueries oracle := by
        rw [hstep_eq, FreeM.countQueries_bind, FreeM.countQueries_bind, FreeM.countQueries_pure,
          add_zero]
      refine ⟨fun hf ↦ by simp [heval] at hf, fun _ ↦ ?_⟩
      have hF'sub : F' ⊆ V := Finset.insert_subset_iff.mpr ⟨hvV, hinv.hFsub⟩
      have hF'card : (V \ F').card + 1 = (V \ st.F).card := by
        have hv_sdiff : v ∈ V \ st.F := Finset.mem_sdiff.mpr ⟨hvV, hvNotF⟩
        have heq : V \ F' = (V \ st.F).erase v := by
          ext u; simp only [F', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [heq, Finset.card_erase_add_one hv_sdiff]
      have hB₁_mid_sub : ∀ b ∈ B₁_mid, b ∈ F' ∧ b ∈ S₁ := by
        intro b hb; dsimp only [B₁_mid] at hb
        by_cases hvS₁ : v ∈ S₁
        · simp only [hvS₁, ↓reduceIte] at hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact ⟨Finset.mem_insert_self _ _, hvS₁⟩
          · exact ⟨Finset.mem_insert_of_mem (hinv.hB₁sub b hb').1, (hinv.hB₁sub b hb').2⟩
        · simp only [hvS₁, ↓reduceIte] at hb
          exact ⟨Finset.mem_insert_of_mem (hinv.hB₁sub b hb).1, (hinv.hB₁sub b hb).2⟩
      have hB₁_mid_nd : B₁_mid.Nodup := by
        dsimp only [B₁_mid]; by_cases hvS₁ : v ∈ S₁
        · simp only [hvS₁, ↓reduceIte]
          exact List.nodup_cons.mpr ⟨fun hvB ↦ hvNotF (hinv.hB₁sub v hvB).1, hinv.hB₁nd⟩
        · simp only [hvS₁, ↓reduceIte]; exact hinv.hB₁nd
      have hB₂_mid_sub : ∀ b ∈ B₂_mid, b ∈ F' ∧ b ∉ S₂ := by
        intro b hb; dsimp only [B₂_mid] at hb
        by_cases hvS₂ : v ∈ S₂
        · simp only [hvS₂, not_true_eq_false, ↓reduceIte] at hb
          exact ⟨Finset.mem_insert_of_mem (hinv.hB₂sub b hb).1, (hinv.hB₂sub b hb).2⟩
        · simp only [hvS₂, not_false_eq_true, ↓reduceIte] at hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact ⟨Finset.mem_insert_self _ _, hvS₂⟩
          · exact ⟨Finset.mem_insert_of_mem (hinv.hB₂sub b hb').1, (hinv.hB₂sub b hb').2⟩
      have hB₂_mid_nd : B₂_mid.Nodup := by
        dsimp only [B₂_mid]; by_cases hvS₂ : v ∈ S₂
        · simp only [hvS₂, not_true_eq_false, ↓reduceIte]; exact hinv.hB₂nd
        · simp only [hvS₂, not_false_eq_true, ↓reduceIte]
          exact List.nodup_cons.mpr ⟨fun hvB ↦ hvNotF (hinv.hB₂sub v hvB).1, hinv.hB₂nd⟩
      have hR₁V : ∀ u ∈ R₁, u ∈ V := fun u hu ↦ List.mem_toFinset.mpr (List.mem_filter.mp hu).1
      have hR₁F : ∀ u ∈ R₁, u ∉ F' := fun u hu ↦ (of_decide_eq_true (List.mem_filter.mp hu).2).1
      have hR₁S₁ : ∀ u ∈ R₁, u ∉ S₁ := fun u hu ↦ (of_decide_eq_true (List.mem_filter.mp hu).2).2
      have hR₁len : R₁.length ≤ V.card := by rw [← hVcard]; exact List.length_filter_le _ _
      have hR₁cov : ∀ u ∈ V, u ∉ F' → u ∉ S₁ → u ∈ R₁ := fun u hu hF hS ↦
        List.mem_filter.mpr ⟨List.mem_toFinset.mp hu, by simp [hF, hS]⟩
      have hR₂V : ∀ u ∈ R₂, u ∈ V := fun u hu ↦ List.mem_toFinset.mpr (List.mem_filter.mp hu).1
      have hR₂F : ∀ u ∈ R₂, u ∉ F' := fun u hu ↦ (of_decide_eq_true (List.mem_filter.mp hu).2).1
      have hR₂S₂ : ∀ u ∈ R₂, u ∈ S₂ := fun u hu ↦ (of_decide_eq_true (List.mem_filter.mp hu).2).2
      have hR₂lenS : R₂.length ≤ S₂.card := list_length_le_card_of_nodup (hnd.filter _) hR₂S₂
      have hR₂lenV : R₂.length ≤ V.card := by rw [← hVcard]; exact List.length_filter_le _ _
      have hR₂cov : ∀ u ∈ V, u ∉ F' → u ∈ S₂ → u ∈ R₂ := fun u hu hF hS ↦
        List.mem_filter.mpr ⟨List.mem_toFinset.mp hu, by simp [hF, hS]⟩
      have hB₁_mid_len : B₁_mid.length ≤ V.card :=
        list_length_le_card_of_nodup hB₁_mid_nd (fun b hb ↦ hF'sub (hB₁_mid_sub b hb).1)
      have hB₂_mid_len : B₂_mid.length ≤ V.card :=
        list_length_le_card_of_nodup hB₂_mid_nd (fun b hb ↦ hF'sub (hB₂_mid_sub b hb).1)
      have hpar_F' : ParValid M₁ M₂ V S₁ S₂ w₁ w₂ F' st.dist st.par := by
        rw [parValid_iff]
        intro x p hx
        rcases parValid_iff.mp hinv.hpar x p hx with h | ⟨e, hpe, he, hh, ht, hc⟩
        · exact Or.inl h
        · exact Or.inr ⟨e, hpe, he, hh, Finset.mem_insert_of_mem ht, hc⟩
      have hv_exact : ∀ v₀ es, IsSXWalk M₁ M₂ V S₁ S₂ v v₀ es →
          st.dist v ≤ (walkLexKey w₁ w₂ es : WithTop (β ×ₗ ℕ)) := by
        intro v₀ es hwalk
        obtain ⟨w, hw, hwle⟩ := exists_unvisited_le_walk hS₁ hS₂ hS₁V hinv hvNotF hwalk
        have hw_unv : w ∈ unvisited := List.mem_filter.mpr
          ⟨List.mem_toFinset.mp (Finset.mem_sdiff.mp hw).1,
           by simpa using (Finset.mem_sdiff.mp hw).2⟩
        exact le_trans (hv_min w hw_unv) hwle
      have hprog₁ := dijkstraPhase₁_spec (T := T) hM₁ hV₁ hS₁.indep hB₁_mid_sub hB₁_mid_nd
        hB₁_mid_len hR₁V hR₁F hR₁S₁ hR₁len hR₁cov hpar_F'
      have hprog₂ := dijkstraPhase₂_spec (T := T) hM₂ hV₂ hS₂.indep hF'sub hB₂_mid_sub hB₂_mid_nd
        hB₂_mid_len hR₂V hR₂F hR₂S₂ hR₂lenS hR₂lenV hR₂cov hprog₁.2.2.1
      have hd₂_le : ∀ u, d₂ u ≤ st.dist u := fun u ↦ le_trans (hprog₂.1 u) (hprog₁.1 u)
      have hd₂_F' : ∀ u ∈ F', d₂ u = st.dist u := fun u hu ↦
        (hprog₂.2.1 u hu).trans (hprog₁.2.1 u hu)
      have hsrc' : ∀ x ∈ S₁ \ S₂, d₂ x = ((toLex ((0 : β), 0) : β ×ₗ ℕ) : WithTop (β ×ₗ ℕ)) := by
        intro x hx
        have hle0 : d₂ x ≤ ((toLex ((0 : β), 0) : β ×ₗ ℕ) : WithTop (β ×ₗ ℕ)) :=
          hinv.hsrc x hx ▸ hd₂_le x
        cases hdx : d₂ x with
        | top => rw [hdx] at hle0; simp at hle0
        | coe px =>
          have hge0 : ((toLex ((0 : β), 0) : β ×ₗ ℕ) : WithTop (β ×ₗ ℕ)) ≤ d₂ x := by
            have hpar₂ : ParValid M₁ M₂ V S₁ S₂ w₁ w₂ F' d₂ p₂ := hprog₂.2.2.1
            obtain ⟨hwalk, hkey⟩ := reconstructPath_spec hS₁V hS₂V hpar₂ (ofLex px).2 x
              (ofLex px).1 hdx
            have hpx_eq : toLex ((ofLex px).1, (ofLex px).2) = px := rfl
            rw [hpx_eq] at hkey
            rw [hdx, ← hkey]
            exact walkLexKey_nonneg hS₁ hS₂ (isSXWalk_iff.mp hwalk).2.1
          exact le_antisymm (hdx ▸ hle0) (hdx ▸ hge0)
      have hF'_exact : ∀ x ∈ F', d₂ x ≠ ⊤ ∧
          ∀ v₀ es, IsSXWalk M₁ M₂ V S₁ S₂ x v₀ es →
            d₂ x ≤ (walkLexKey w₁ w₂ es : WithTop (β ×ₗ ℕ)) := by
        intro x hx
        rw [hd₂_F' x hx]
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact ⟨by rw [hdv]; simp, hv_exact⟩
        · exact hinv.hF_exact x hxF
      have hI1' : ∀ e : ExchEdge α, IsExchEdge M₁ M₂ V S₁ S₂ e →
          e.tail ∈ F' → e.head ∉ F' →
          (e.kind = .e1 → e.tail ∉ B₁') → (e.kind = .e2 → e.tail ∉ B₂') →
          d₂ e.head ≤ addEdgeCost (exchEdgeWeight w₁ w₂ e) (d₂ e.tail) := by
        intro e hedge htF' hhNotF' hnotB₁ hnotB₂
        rw [hd₂_F' e.tail htF']
        cases hk : e.kind with
        | e1 =>
          by_cases htB : e.tail ∈ B₁_mid
          · exact le_trans (hprog₂.1 e.head)
              ((hprog₁.2.2.2.2.2.1 e hedge hk htB hhNotF').1 (hnotB₁ hk))
          · have htS₁ : e.tail ∈ S₁ := by
              rcases e with ⟨t, h, k⟩; cases hk; exact (isExchEdge_e1_iff.mp hedge).1
            have htv : e.tail ≠ v := fun h ↦ by
              apply htB; dsimp only [B₁_mid]; simp [← h, htS₁]
            have htF : e.tail ∈ st.F := (Finset.mem_insert.mp htF').resolve_left htv
            have htNotOld : e.tail ∉ st.B₁ := fun h ↦ htB (by
              dsimp only [B₁_mid]; split_ifs
              · exact List.mem_cons_of_mem _ h
              · exact h)
            have hhNotF : e.head ∉ st.F := fun h ↦ hhNotF' (Finset.mem_insert_of_mem h)
            exact le_trans (hd₂_le e.head)
              (hinv.hI1 e hedge htF hhNotF (fun _ ↦ htNotOld) (fun h ↦ by rw [hk] at h; cases h))
        | e2 =>
          by_cases htB : e.tail ∈ B₂_mid
          · rw [← hprog₁.2.1 e.tail htF']
            exact (hprog₂.2.2.2.2.2.1 e hedge hk htB hhNotF').1 (hnotB₂ hk)
          · have htNotS₂ : e.tail ∉ S₂ := by
              rcases e with ⟨t, h, k⟩; cases hk
              exact (Finset.mem_sdiff.mp (isExchEdge_e2_iff.mp hedge).1).2
            have htv : e.tail ≠ v := fun h ↦ by
              apply htB; dsimp only [B₂_mid]; simp [← h, htNotS₂]
            have htF : e.tail ∈ st.F := (Finset.mem_insert.mp htF').resolve_left htv
            have htNotOld : e.tail ∉ st.B₂ := fun h ↦ htB (by
              dsimp only [B₂_mid]; by_cases hvS₂ : v ∈ S₂
              · simp [hvS₂, h]
              · simp [hvS₂, h])
            have hhNotF : e.head ∉ st.F := fun h ↦ hhNotF' (Finset.mem_insert_of_mem h)
            exact le_trans (hd₂_le e.head)
              (hinv.hI1 e hedge htF hhNotF (fun h ↦ by rw [hk] at h; cases h) (fun _ ↦ htNotOld))
      have hI2' : ∀ e : ExchEdge α, IsExchEdge M₁ M₂ V S₁ S₂ e →
          e.tail ∈ F' → e.head ∉ F' →
          ∃ w ∈ V \ F', d₂ w ≤ addEdgeCost (exchEdgeWeight w₁ w₂ e) (d₂ e.tail) := by
        intro e hedge htF' hhNotF'
        rw [hd₂_F' e.tail htF']
        cases hk : e.kind with
        | e1 =>
          by_cases htB : e.tail ∈ B₁_mid
          · obtain ⟨w, hw, hwle⟩ := (hprog₁.2.2.2.2.2.1 e hedge hk htB hhNotF').2
            exact ⟨w, hw, le_trans (hprog₂.1 w) hwle⟩
          · have htS₁ : e.tail ∈ S₁ := by
              rcases e with ⟨t, h, k⟩; cases hk; exact (isExchEdge_e1_iff.mp hedge).1
            have htv : e.tail ≠ v := fun h ↦ by
              apply htB; dsimp only [B₁_mid]; simp [← h, htS₁]
            have htF : e.tail ∈ st.F := (Finset.mem_insert.mp htF').resolve_left htv
            have htNotOld : e.tail ∉ st.B₁ := fun h ↦ htB (by
              dsimp only [B₁_mid]; split_ifs
              · exact List.mem_cons_of_mem _ h
              · exact h)
            have hhNotF : e.head ∉ st.F := fun h ↦ hhNotF' (Finset.mem_insert_of_mem h)
            exact ⟨e.head, Finset.mem_sdiff.mpr ⟨exchEdge_head_mem hS₂V hedge, hhNotF'⟩,
              le_trans (hd₂_le e.head)
                (hinv.hI1 e hedge htF hhNotF (fun _ ↦ htNotOld)
                  (fun h ↦ by rw [hk] at h; cases h))⟩
        | e2 =>
          by_cases htB : e.tail ∈ B₂_mid
          · rw [← hprog₁.2.1 e.tail htF']
            exact (hprog₂.2.2.2.2.2.1 e hedge hk htB hhNotF').2
          · have htNotS₂ : e.tail ∉ S₂ := by
              rcases e with ⟨t, h, k⟩; cases hk
              exact (Finset.mem_sdiff.mp (isExchEdge_e2_iff.mp hedge).1).2
            have htv : e.tail ≠ v := fun h ↦ by
              apply htB; dsimp only [B₂_mid]; simp [← h, htNotS₂]
            have htF : e.tail ∈ st.F := (Finset.mem_insert.mp htF').resolve_left htv
            have htNotOld : e.tail ∉ st.B₂ := fun h ↦ htB (by
              dsimp only [B₂_mid]; by_cases hvS₂ : v ∈ S₂
              · simp [hvS₂, h]
              · simp [hvS₂, h])
            have hhNotF : e.head ∉ st.F := fun h ↦ hhNotF' (Finset.mem_insert_of_mem h)
            exact ⟨e.head, Finset.mem_sdiff.mpr ⟨exchEdge_head_mem hS₂V hedge, hhNotF'⟩,
              le_trans (hd₂_le e.head)
                (hinv.hI1 e hedge htF hhNotF (fun h ↦ by rw [hk] at h; cases h)
                  (fun _ ↦ htNotOld))⟩
      have hinv' : DijkstraInv M₁ M₂ V S₁ S₂ w₁ w₂
          { F := F', B₁ := B₁', B₂ := B₂', dist := d₂, par := p₂ } :=
        ⟨hF'sub, hprog₁.2.2.2.1, hprog₁.2.2.2.2.1, hprog₂.2.2.2.1, hprog₂.2.2.2.2.1,
         hsrc', hprog₂.2.2.1, hF'_exact, hI1', hI2'⟩
      have hpot : (dijkstraStep vs S₁ S₂ w₁ w₂ T st).countQueries oracle +
          queryPotential V S₁ S₂ T { F := F', B₁ := B₁', B₂ := B₂', dist := d₂, par := p₂ } ≤
          queryPotential V S₁ S₂ T st := by
        rw [hq_eq]
        set L := Nat.log 2 V.card + 1
        have hc₁_eq : (S₁ \ F').card + B₁_mid.length = (S₁ \ st.F).card + st.B₁.length := by
          dsimp only [B₁_mid]; split_ifs with hvS₁
          · have hv_s : v ∈ S₁ \ st.F := Finset.mem_sdiff.mpr ⟨hvS₁, hvNotF⟩
            have heq : S₁ \ F' = (S₁ \ st.F).erase v := by
              ext u; simp only [F', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
            rw [heq, List.length_cons]
            have := Finset.card_erase_add_one hv_s; omega
          · have heq : S₁ \ F' = S₁ \ st.F := by
              ext u; simp only [F', Finset.mem_sdiff, Finset.mem_insert]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 (Or.inr h3)⟩,
                fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h3.elim (fun h ↦ hvS₁ (h ▸ h1)) h2⟩⟩
            rw [heq]
        have hc₂_le : (V \ F').card + B₂_mid.length ≤ (V \ st.F).card + st.B₂.length := by
          dsimp only [B₂_mid]; by_cases hvS₂ : v ∈ S₂ <;> simp [hvS₂] <;> omega
        have hq₁_pot : (dijkstraPhase₁ S₁ R₁ B₁_mid w₁ w₂ T st.dist st.par).countQueries oracle +
            (((S₁ \ F').card + B₁'.length) / T) * V.card * L ≤
            (T + (((S₁ \ st.F).card + st.B₁.length) / T) * V.card) * L := by
          have h1 := hprog₁.2.2.2.2.2.2
          split_ifs at h1 with hT₁
          · have hB₁'_eq : B₁' = [] := h1.1
            have hq₁_le : (dijkstraPhase₁ S₁ R₁ B₁_mid w₁ w₂ T st.dist st.par).countQueries oracle ≤
                V.card * L := h1.2
            rw [hB₁'_eq, List.length_nil, add_zero]
            have hdiv : (S₁ \ F').card / T + 1 ≤ ((S₁ \ st.F).card + st.B₁.length) / T := by
              rw [← hc₁_eq]
              calc (S₁ \ F').card / T + 1
                  = ((S₁ \ F').card + T) / T := (Nat.add_div_right _ (by omega)).symm
                _ ≤ ((S₁ \ F').card + B₁_mid.length) / T :=
                  Nat.div_le_div_right (Nat.add_le_add_left hT₁ _)
            have hmul : ((S₁ \ F').card / T) * V.card + V.card ≤
                (((S₁ \ st.F).card + st.B₁.length) / T) * V.card := by
              calc ((S₁ \ F').card / T) * V.card + V.card
                  = ((S₁ \ F').card / T + 1) * V.card := by rw [Nat.succ_mul]
                _ ≤ (((S₁ \ st.F).card + st.B₁.length) / T) * V.card :=
                  Nat.mul_le_mul_right V.card hdiv
            have hstep1 := Nat.mul_le_mul_right L hmul
            rw [Nat.add_mul] at hstep1; rw [Nat.add_mul]; omega
          · have hB₁'_eq : B₁' = B₁_mid := h1.1
            have hq₁_le : (dijkstraPhase₁ S₁ R₁ B₁_mid w₁ w₂ T st.dist st.par).countQueries oracle ≤
                T * L := h1.2
            rw [hB₁'_eq, hc₁_eq, Nat.add_mul]; omega
        have hq₂_pot : (dijkstraPhase₂ S₂ R₂ B₂_mid w₁ w₂ T d₁ p₁).countQueries oracle +
            (((V \ F').card + B₂'.length) / T) * S₂.card * L ≤
            (T + (((V \ st.F).card + st.B₂.length) / T) * S₂.card) * L := by
          have h2 := hprog₂.2.2.2.2.2.2
          split_ifs at h2 with hT₂
          · have hB₂'_eq : B₂' = [] := h2.1
            have hq₂_le : (dijkstraPhase₂ S₂ R₂ B₂_mid w₁ w₂ T d₁ p₁).countQueries oracle ≤
                S₂.card * L := h2.2
            rw [hB₂'_eq, List.length_nil, add_zero]
            have hdiv : (V \ F').card / T + 1 ≤ ((V \ st.F).card + st.B₂.length) / T := by
              have hle : (V \ F').card + T ≤ (V \ st.F).card + st.B₂.length := by omega
              calc (V \ F').card / T + 1
                  = ((V \ F').card + T) / T := (Nat.add_div_right _ (by omega)).symm
                _ ≤ ((V \ st.F).card + st.B₂.length) / T := Nat.div_le_div_right hle
            have hmul : ((V \ F').card / T) * S₂.card + S₂.card ≤
                (((V \ st.F).card + st.B₂.length) / T) * S₂.card := by
              calc ((V \ F').card / T) * S₂.card + S₂.card
                  = ((V \ F').card / T + 1) * S₂.card := by rw [Nat.succ_mul]
                _ ≤ (((V \ st.F).card + st.B₂.length) / T) * S₂.card :=
                  Nat.mul_le_mul_right S₂.card hdiv
            have hstep2 := Nat.mul_le_mul_right L hmul
            rw [Nat.add_mul] at hstep2; rw [Nat.add_mul]; omega
          · have hB₂'_eq : B₂' = B₂_mid := h2.1
            have hq₂_le : (dijkstraPhase₂ S₂ R₂ B₂_mid w₁ w₂ T d₁ p₁).countQueries oracle ≤
                T * L := h2.2
            rw [hB₂'_eq, Nat.add_mul]
            have hdiv : ((V \ F').card + B₂_mid.length) / T ≤
                ((V \ st.F).card + st.B₂.length) / T := Nat.div_le_div_right hc₂_le
            have hmul := Nat.mul_le_mul_right L (Nat.mul_le_mul_right S₂.card hdiv)
            omega
        unfold queryPotential; dsimp only
        rw [show Nat.log 2 V.card + 1 = L from rfl]
        simp only [Nat.add_mul] at hq₁_pot hq₂_pot ⊢
        have hF_drop : (V \ F').card * (2 * T) * L + T * L + T * L =
            (V \ st.F).card * (2 * T) * L := by
          rw [← hF'card, Nat.add_mul, Nat.add_mul, one_mul, two_mul, Nat.add_mul]; omega
        omega
      simpa [heval] using ⟨hinv', hF'card, hpot⟩

private theorem dijkstraLoop_spec
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {vs : List α} {S₁ S₂ : Finset α} {w₁ w₂ : α → β} {T : ℕ}
    (hnd : vs.Nodup) (hV₁ : M₁.E = (vs.toFinset : Set α)) (hV₂ : M₂.E = (vs.toFinset : Set α))
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂) (hT : 1 ≤ T) :
    ∀ fuel st, DijkstraInv M₁ M₂ vs.toFinset S₁ S₂ w₁ w₂ st →
      (vs.toFinset \ st.F).card ≤ fuel →
      let st' := (dijkstraLoop vs S₁ S₂ w₁ w₂ T fuel st).eval oracle
      DijkstraInv M₁ M₂ vs.toFinset S₁ S₂ w₁ w₂ st' ∧
      (∀ u ∈ vs.toFinset \ st'.F, st'.dist u = ⊤) ∧
      (dijkstraLoop vs S₁ S₂ w₁ w₂ T fuel st).countQueries oracle ≤
        queryPotential vs.toFinset S₁ S₂ T st := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hinv hrem
    have hempty : vs.toFinset \ st.F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hrem)
    simp only [dijkstraLoop, FreeM.eval_pure, FreeM.countQueries_pure]
    exact ⟨hinv, fun u hu ↦ by rw [hempty] at hu; exact absurd hu (Finset.notMem_empty u),
      Nat.zero_le _⟩
  | succ f ih =>
    intro st hinv hrem
    have hstep := dijkstraStep_spec hM₁ hM₂ hnd hV₁ hV₂ hS₁ hS₂ hT st hinv
    set res := (dijkstraStep vs S₁ S₂ w₁ w₂ T st).eval oracle
    cases hcont : res.2 with
    | false =>
      obtain ⟨hreq, htop, hq0⟩ := hstep.1 hcont
      have hev : (dijkstraLoop vs S₁ S₂ w₁ w₂ T (f + 1) st).eval oracle = res.1 := by
        unfold dijkstraLoop; rw [FreeM.eval_bind]
        change FreeM.eval oracle
          (if res.2 then dijkstraLoop vs S₁ S₂ w₁ w₂ T f res.1 else pure res.1) = res.1
        rw [hcont]; simp
      have hcq : (dijkstraLoop vs S₁ S₂ w₁ w₂ T (f + 1) st).countQueries oracle =
          (dijkstraStep vs S₁ S₂ w₁ w₂ T st).countQueries oracle := by
        unfold dijkstraLoop; rw [FreeM.countQueries_bind]
        change _ + FreeM.countQueries oracle
          (if res.2 then dijkstraLoop vs S₁ S₂ w₁ w₂ T f res.1 else pure res.1) = _
        rw [hcont]; simp
      dsimp only; rw [hev, hcq, hreq, hq0]
      exact ⟨hinv, htop, Nat.zero_le _⟩
    | true =>
      obtain ⟨hinv', hcard', hpot'⟩ := hstep.2 hcont
      have hrem' : (vs.toFinset \ res.1.F).card ≤ f := by omega
      obtain ⟨hinv_end, htop_end, hq_end⟩ := ih res.1 hinv' hrem'
      have hev : (dijkstraLoop vs S₁ S₂ w₁ w₂ T (f + 1) st).eval oracle =
          (dijkstraLoop vs S₁ S₂ w₁ w₂ T f res.1).eval oracle := by
        conv_lhs => unfold dijkstraLoop
        rw [FreeM.eval_bind]
        change FreeM.eval oracle
          (if res.2 then dijkstraLoop vs S₁ S₂ w₁ w₂ T f res.1 else pure res.1) = _
        simp only [hcont, ↓reduceIte]
      have hcq : (dijkstraLoop vs S₁ S₂ w₁ w₂ T (f + 1) st).countQueries oracle =
          (dijkstraStep vs S₁ S₂ w₁ w₂ T st).countQueries oracle +
            (dijkstraLoop vs S₁ S₂ w₁ w₂ T f res.1).countQueries oracle := by
        conv_lhs => unfold dijkstraLoop
        rw [FreeM.countQueries_bind]
        change _ + FreeM.countQueries oracle
          (if res.2 then dijkstraLoop vs S₁ S₂ w₁ w₂ T f res.1 else pure res.1) = _
        simp only [hcont, ↓reduceIte]
      dsimp only; rw [hev, hcq]
      exact ⟨hinv_end, htop_end, by omega⟩

private theorem extractDistPotential_spec {M₁ M₂ : Matroid α} {vs : List α}
    {S₁ S₂ : Finset α} {w₁ w₂ : α → β} {st : DijkstraState α β}
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    (hS₁V : S₁ ⊆ vs.toFinset) (hS₂V : S₂ ⊆ vs.toFinset)
    (hinv : DijkstraInv M₁ M₂ vs.toFinset S₁ S₂ w₁ w₂ st)
    (htop : ∀ u ∈ vs.toFinset \ st.F, st.dist u = ⊤) :
    IsValidDistPotential M₁ M₂ vs.toFinset S₁ S₂ w₁ w₂ (extractDistPotential vs st) := by
  set V := vs.toFinset
  set f : β → α → β := fun acc u ↦
    match st.dist u with
    | (p : β ×ₗ ℕ) => max acc (ofLex p).1
    | ⊤ => acc
  set dMax := vs.foldl f 0
  have hfold_mono : ∀ (l : List α) (a : β), a ≤ l.foldl f a := by
    intro l; induction l with
    | nil => intro a; exact le_rfl
    | cons x xs ih =>
      intro a; simp only [List.foldl_cons]
      have hfa : a ≤ f a x := by
        dsimp only [f]; cases st.dist x with
        | top => exact le_rfl
        | coe p => exact le_max_left _ _
      exact le_trans hfa (ih (f a x))
  have hfold_ge : ∀ (l : List α) (a : β) u (p : β ×ₗ ℕ),
      u ∈ l → st.dist u = (p : WithTop (β ×ₗ ℕ)) → (ofLex p).1 ≤ l.foldl f a := by
    intro l; induction l with
    | nil => intro _ _ _ hu; cases hu
    | cons x xs ih =>
      intro a u p hu hdu; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hu with rfl | huxs
      · have hle : (ofLex p).1 ≤ f a u := by dsimp only [f]; rw [hdu]; exact le_max_right _ _
        exact le_trans hle (hfold_mono xs (f a u))
      · exact ih (f a x) u p huxs hdu
  have hd_le_dMax : ∀ u ∈ V, extractDistPotential vs st u ≤ dMax := by
    intro u hu; unfold extractDistPotential
    cases hdu : st.dist u with
    | top => exact le_rfl
    | coe p => exact hfold_ge vs 0 u p (List.mem_toFinset.mp hu) hdu
  have hreach_F : ∀ x ∈ V, ∀ v₀ es, IsSXWalk M₁ M₂ V S₁ S₂ x v₀ es → x ∈ st.F := by
    intro x _ v₀ es hwalk; by_contra hxNotF
    obtain ⟨w, hw, hwle⟩ := exists_unvisited_le_walk hS₁ hS₂ hS₁V hinv hxNotF hwalk
    rw [htop w hw] at hwle; simp at hwle
  refine isValidDistPotential_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro x hx; unfold extractDistPotential; rw [hinv.hsrc x hx]; rfl
  · intro e hedge
    by_cases htF : e.tail ∈ st.F
    · have hhF : e.head ∈ st.F := by
        by_contra hhNotF
        obtain ⟨w, hw, hwle⟩ := hinv.hI2 e hedge htF hhNotF
        rw [htop w hw] at hwle
        cases hdt : st.dist e.tail with
        | top => exact (hinv.hF_exact e.tail htF).1 hdt
        | coe pt => rw [hdt, addEdgeCost_coe] at hwle; simp at hwle
      cases hdt : st.dist e.tail with
      | top => exact absurd hdt (hinv.hF_exact e.tail htF).1
      | coe pt =>
        cases hdh : st.dist e.head with
        | top => exact absurd hdh (hinv.hF_exact e.head hhF).1
        | coe ph =>
          obtain ⟨hwalk_t, hkey_t⟩ := reconstructPath_spec hS₁V hS₂V hinv.hpar (ofLex pt).2 e.tail
            (ofLex pt).1 hdt
          obtain ⟨hv₀, hval_t, hend_t⟩ := isSXWalk_iff.mp hwalk_t
          have hval_e : IsValidWalk M₁ M₂ V S₁ S₂ e.tail [e] :=
            isValidWalk_cons_iff.mpr ⟨exchEdge_tail_mem hS₁V hedge, rfl, hedge,
              isValidWalk_nil_iff.mpr (exchEdge_head_mem hS₂V hedge)⟩
          have hwalk_h : IsSXWalk M₁ M₂ V S₁ S₂ e.head
              (reconstructPath st.par (ofLex pt).2 e.tail).1
              ((reconstructPath st.par (ofLex pt).2 e.tail).2 ++ [e]) :=
            isSXWalk_iff.mpr ⟨hv₀, hval_t.append (hend_t.symm ▸ hval_e), by
              rw [IsValidWalk.walkEnd_append, hend_t, walkEnd_cons, walkEnd_nil]⟩
          have hle := (hinv.hF_exact e.head hhF).2 _ _ hwalk_h
          rw [hdh, WithTop.coe_le_coe, walkLexKey_eq, Prod.Lex.le_iff] at hle
          have hw_t : walkWeight w₁ w₂ (reconstructPath st.par (ofLex pt).2 e.tail).2 =
              (ofLex pt).1 := by
            rw [walkLexKey_eq] at hkey_t; exact congrArg (fun q ↦ (ofLex q).1) hkey_t
          have hwh : walkWeight w₁ w₂
              ((reconstructPath st.par (ofLex pt).2 e.tail).2 ++ [e]) =
              (ofLex pt).1 + exchEdgeWeight w₁ w₂ e := by
            rw [walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero, hw_t]
          have hd_le : (ofLex ph).1 ≤ (ofLex pt).1 + exchEdgeWeight w₁ w₂ e := by
            simp only [ofLex_toLex, hwh] at hle
            rcases hle with hlt | ⟨heq, -⟩
            · exact le_of_lt hlt
            · exact le_of_eq heq
          unfold extractDistPotential; rw [hdt, hdh]; exact hd_le
    · have hdt : st.dist e.tail = ⊤ :=
        htop e.tail (Finset.mem_sdiff.mpr ⟨exchEdge_tail_mem hS₁V hedge, htF⟩)
      have hd_tail : extractDistPotential vs st e.tail = dMax := by
        unfold extractDistPotential; rw [hdt]
      rw [hd_tail]
      exact le_trans (hd_le_dMax e.head (exchEdge_head_mem hS₂V hedge))
        (le_add_of_nonneg_right (exchEdgeWeight_nonneg hS₁ hS₂ hedge))
  · intro x hx v₀ es hwalk
    have hxF : x ∈ st.F := hreach_F x hx v₀ es hwalk
    have hle := (hinv.hF_exact x hxF).2 v₀ es hwalk
    cases hdx : st.dist x with
    | top => exact absurd hdx (hinv.hF_exact x hxF).1
    | coe px =>
      rw [hdx, WithTop.coe_le_coe, walkLexKey_eq, Prod.Lex.le_iff] at hle
      simp only [ofLex_toLex] at hle
      unfold extractDistPotential; rw [hdx]
      rcases hle with hlt | ⟨heq, -⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
  · intro x hx ⟨v₀, es, hwalk⟩
    have hxF : x ∈ st.F := hreach_F x hx v₀ es hwalk
    cases hdx : st.dist x with
    | top => exact absurd hdx (hinv.hF_exact x hxF).1
    | coe px =>
      obtain ⟨hwalk', hkey'⟩ := reconstructPath_spec hS₁V hS₂V hinv.hpar (ofLex px).2 x
        (ofLex px).1 hdx
      have hpx_eq : toLex ((ofLex px).1, (ofLex px).2) = px := rfl
      rw [hpx_eq] at hkey'
      refine ⟨(reconstructPath st.par (ofLex px).2 x).1,
        (reconstructPath st.par (ofLex px).2 x).2,
        isShortestSXWalk_iff.mpr ⟨hwalk', fun u₀ es' hwalk'' ↦ ?_⟩, ?_⟩
      · have hle := (hinv.hF_exact x hxF).2 u₀ es' hwalk''
        rw [hdx, ← hkey', WithTop.coe_le_coe] at hle; exact hle
      · rw [walkLexKey_eq] at hkey'
        unfold extractDistPotential; rw [hdx]
        exact congrArg (fun q ↦ (ofLex q).1) hkey'

private theorem extractShortestSTPath_spec {M₁ M₂ : Matroid α} {vs : List α}
    {S₁ S₂ : Finset α} {w₁ w₂ : α → β} {st : DijkstraState α β}
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    (hS₁V : S₁ ⊆ vs.toFinset) (hS₂V : S₂ ⊆ vs.toFinset)
    (hinv : DijkstraInv M₁ M₂ vs.toFinset S₁ S₂ w₁ w₂ st)
    (htop : ∀ u ∈ vs.toFinset \ st.F, st.dist u = ⊤) :
    match extractShortestSTPath vs S₁ S₂ st with
    | some (v₀, es) => IsShortestSTPath M₁ M₂ vs.toFinset S₁ S₂ w₁ w₂ v₀ es
    | none => ¬ ∃ v₀ es, IsSTPath M₁ M₂ vs.toFinset S₁ S₂ v₀ es := by
  set V := vs.toFinset
  set targets := vs.filter (fun u ↦ decide (u ∈ S₂ ∧ u ∉ S₁))
  have hreach_F : ∀ x ∈ V, ∀ v₀ es, IsSXWalk M₁ M₂ V S₁ S₂ x v₀ es → x ∈ st.F := by
    intro x _ v₀ es hwalk; by_contra hxNotF
    obtain ⟨w, hw, hwle⟩ := exists_unvisited_le_walk hS₁ hS₂ hS₁V hinv hxNotF hwalk
    rw [htop w hw] at hwle; simp at hwle
  unfold extractShortestSTPath; dsimp only
  cases hpick : pickMinVertex st.dist targets with
  | none =>
    have hempty : targets = [] := (pickMinVertex_eq_none_iff st.dist targets).mp hpick
    rintro ⟨v₀, es, hst⟩
    obtain ⟨-, -, hend⟩ := isSTPath_iff.mp hst
    have ht_mem : walkEnd v₀ es ∈ targets := List.mem_filter.mpr
      ⟨List.mem_toFinset.mp (hS₂V (Finset.mem_sdiff.mp hend).1),
       by simp [(Finset.mem_sdiff.mp hend).1, (Finset.mem_sdiff.mp hend).2]⟩
    rw [hempty] at ht_mem; cases ht_mem
  | some t =>
    dsimp only
    obtain ⟨ht_mem, ht_min⟩ := pickMinVertex_spec hpick
    have htS : t ∈ S₂ \ S₁ := Finset.mem_sdiff.mpr (of_decide_eq_true (List.mem_filter.mp ht_mem).2)
    cases hdt : st.dist t with
    | top =>
      dsimp only
      rintro ⟨v₀, es, hst⟩
      obtain ⟨hv₀, hval, hend⟩ := isSTPath_iff.mp hst
      have ht'_V : walkEnd v₀ es ∈ V := hS₂V (Finset.mem_sdiff.mp hend).1
      have ht'_F : walkEnd v₀ es ∈ st.F :=
        hreach_F (walkEnd v₀ es) ht'_V v₀ es (isSXWalk_iff.mpr ⟨hv₀, hval, rfl⟩)
      have ht'_mem : walkEnd v₀ es ∈ targets := List.mem_filter.mpr
        ⟨List.mem_toFinset.mp ht'_V,
         by simp [(Finset.mem_sdiff.mp hend).1, (Finset.mem_sdiff.mp hend).2]⟩
      have hle := ht_min (walkEnd v₀ es) ht'_mem
      rw [hdt] at hle
      exact (hinv.hF_exact (walkEnd v₀ es) ht'_F).1 (top_unique hle)
    | coe pt =>
      dsimp only
      obtain ⟨hwalk, hkey⟩ := reconstructPath_spec hS₁V hS₂V hinv.hpar (ofLex pt).2 t
        (ofLex pt).1 hdt
      have hpt_eq : toLex ((ofLex pt).1, (ofLex pt).2) = pt := rfl
      rw [hpt_eq] at hkey
      obtain ⟨hv₀, hval, hend⟩ := isSXWalk_iff.mp hwalk
      refine isShortestSTPath_iff.mpr ⟨isSTPath_iff.mpr ⟨hv₀, hval, hend.symm ▸ htS⟩, ?_⟩
      intro u₀ es' hst'
      obtain ⟨hu₀, hval', hend'⟩ := isSTPath_iff.mp hst'
      have ht'_V : walkEnd u₀ es' ∈ V := hS₂V (Finset.mem_sdiff.mp hend').1
      have ht'_F : walkEnd u₀ es' ∈ st.F :=
        hreach_F (walkEnd u₀ es') ht'_V u₀ es' (isSXWalk_iff.mpr ⟨hu₀, hval', rfl⟩)
      have ht'_mem : walkEnd u₀ es' ∈ targets := List.mem_filter.mpr
        ⟨List.mem_toFinset.mp ht'_V,
         by simp [(Finset.mem_sdiff.mp hend').1, (Finset.mem_sdiff.mp hend').2]⟩
      have h1 : (pt : WithTop (β ×ₗ ℕ)) ≤ st.dist (walkEnd u₀ es') := hdt ▸ ht_min _ ht'_mem
      have h2 := (hinv.hF_exact (walkEnd u₀ es') ht'_F).2 u₀ es'
        (isSXWalk_iff.mpr ⟨hu₀, hval', rfl⟩)
      have h3 := le_trans h1 h2
      rw [← hkey, WithTop.coe_le_coe] at h3
      exact h3

/-- **Lemma 3.4 (`lemma:dijkstra`, `main.tex:558`)**: `bufferedDijkstraProg` computes exact
shortest-path distance potentials `d : α → β` (satisfying `IsValidDistPotential`) and a shortest
least-edge `st`-path in `G_{w^ε, S}` (whenever one exists; in particular whenever `S₁ ≠ S₂`),
using `≤ 8 * xs.length * (Nat.sqrt S₁.card + 1) * (Nat.log 2 xs.length + 1)` rank queries. -/
theorem lemma_dijkstra
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {xs : List α} {S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    (hV₁ : M₁.E = (xs.toFinset : Set α)) (hV₂ : M₂.E = (xs.toFinset : Set α))
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    (hcard : S₁.card = S₂.card) :
    let res := (bufferedDijkstraProg xs S₁ S₂ w₁ w₂).eval oracle
    IsValidDistPotential M₁ M₂ xs.toFinset S₁ S₂ w₁ w₂ res.1 ∧
    (match res.2 with
     | some (v₀, es) => IsShortestSTPath M₁ M₂ xs.toFinset S₁ S₂ w₁ w₂ v₀ es
     | none => ¬ ∃ v₀ es, IsSTPath M₁ M₂ xs.toFinset S₁ S₂ v₀ es) ∧
    (bufferedDijkstraProg xs S₁ S₂ w₁ w₂).countQueries oracle ≤
      8 * xs.length * (Nat.sqrt S₁.card + 1) * (Nat.log 2 xs.length + 1) := by
  set vs := xs.dedup
  have hnd : vs.Nodup := List.nodup_dedup xs
  have htoFin : vs.toFinset = xs.toFinset := List.toFinset_dedup
  have hV₁' : M₁.E = (vs.toFinset : Set α) := htoFin ▸ hV₁
  have hV₂' : M₂.E = (vs.toFinset : Set α) := htoFin ▸ hV₂
  have hS₁V : S₁ ⊆ vs.toFinset := fun x hx ↦ Finset.mem_coe.mp (hV₁' ▸ hS₁.indep.subset_ground hx)
  have hS₂V : S₂ ⊆ vs.toFinset := fun x hx ↦ Finset.mem_coe.mp (hV₂' ▸ hS₂.indep.subset_ground hx)
  set T := max 1 (Nat.sqrt S₁.card)
  have hT : 1 ≤ T := le_max_left 1 _
  let initDist : α → WithTop (β ×ₗ ℕ) := fun x ↦
    if x ∈ S₁ \ S₂ then ((toLex ((0 : β), 0) : β ×ₗ ℕ) : WithTop (β ×ₗ ℕ)) else ⊤
  let st₀ : DijkstraState α β :=
    { F := ∅, B₁ := [], B₂ := [], dist := initDist, par := fun _ ↦ none }
  have hinv₀ : DijkstraInv M₁ M₂ vs.toFinset S₁ S₂ w₁ w₂ st₀ := by
    refine ⟨Finset.empty_subset _, fun _ h ↦ absurd h List.not_mem_nil, List.nodup_nil,
      fun _ h ↦ absurd h List.not_mem_nil, List.nodup_nil, ?_, ?_,
      fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ _ ht ↦ absurd ht (Finset.notMem_empty _),
      fun _ _ ht ↦ absurd ht (Finset.notMem_empty _)⟩
    · intro x hx; dsimp only [st₀, initDist]; simp only [hx, ↓reduceIte]
    · rw [parValid_iff]; intro x p hx; dsimp only [st₀, initDist] at hx
      split_ifs at hx with hxsrc
      · left; exact ⟨hxsrc, (WithTop.coe_eq_coe.mp hx).symm⟩
      · simp at hx
  have hrem₀ : (vs.toFinset \ st₀.F).card ≤ vs.length := by
    simp only [st₀, Finset.sdiff_empty, List.toFinset_card_of_nodup hnd, le_rfl]
  obtain ⟨hinv_end, htop_end, hq_end⟩ :=
    dijkstraLoop_spec hM₁ hM₂ hnd hV₁' hV₂' hS₁ hS₂ hT vs.length st₀ hinv₀ hrem₀
  have hdist_ok := extractDistPotential_spec hS₁ hS₂ hS₁V hS₂V hinv_end htop_end
  have hpath_ok := extractShortestSTPath_spec hS₁ hS₂ hS₁V hS₂V hinv_end htop_end
  simp only [bufferedDijkstraProg, FreeM.eval_bind, FreeM.eval_pure, FreeM.countQueries_bind,
    FreeM.countQueries_pure, add_zero]
  rw [← htoFin]
  refine ⟨hdist_ok, hpath_ok, ?_⟩
  set n := vs.toFinset.card
  set r := S₁.card
  have hn_le : n ≤ xs.length := by
    rw [show n = vs.length from List.toFinset_card_of_nodup hnd]
    exact (List.dedup_sublist xs).length_le
  have hr_le : r ≤ T * (T + 2) := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hsq_pos : 1 ≤ Nat.sqrt r := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hr0)
      have hTeq : T = Nat.sqrt r := max_eq_right hsq_pos
      have hlt : r < (T + 1) * (T + 1) := hTeq ▸ Nat.lt_succ_sqrt r
      have hexp : (T + 1) * (T + 1) = T * (T + 2) + 1 := by ring
      rw [hexp] at hlt; omega
  have hr_div : r / T ≤ T + 2 := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hr_le)
  have hnr_div : (n / T) * r ≤ n * (T + 2) := by
    calc (n / T) * r
        ≤ (n / T) * (T * (T + 2)) := Nat.mul_le_mul_left _ hr_le
      _ = ((n / T) * T) * (T + 2) := by rw [Nat.mul_assoc]
      _ ≤ n * (T + 2) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self n T)
  have hT_le : T ≤ Nat.sqrt r + 1 := by
    dsimp only [T]; exact max_le (Nat.le_add_left 1 _) (Nat.le_succ _)
  have hcoeff : n * (2 * T) + (r / T) * n + (n / T) * r ≤ 8 * xs.length * (Nat.sqrt r + 1) := by
    have h1 : (r / T) * n ≤ n * (T + 2) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left n hr_div
    have h2 : n * (2 * T) + n * (T + 2) + n * (T + 2) = n * (4 * T + 4) := by ring
    have h3 : 4 * T + 4 ≤ 8 * (Nat.sqrt r + 1) := by omega
    have h4 : n * (4 * T + 4) ≤ xs.length * (8 * (Nat.sqrt r + 1)) := Nat.mul_le_mul hn_le h3
    have h5 : xs.length * (8 * (Nat.sqrt r + 1)) = 8 * xs.length * (Nat.sqrt r + 1) := by ring
    omega
  have hlog : Nat.log 2 n + 1 ≤ Nat.log 2 xs.length + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right hn_le) 1
  have hpot_eq : queryPotential vs.toFinset S₁ S₂ T st₀ =
      (n * (2 * T) + (r / T) * n + (n / T) * r) * (Nat.log 2 n + 1) := by
    unfold queryPotential
    simp only [st₀, Finset.sdiff_empty, List.length_nil, add_zero, ← hcard]; rfl
  exact le_trans hq_end (hpot_eq ▸ Nat.mul_le_mul hcoeff hlog)

end DijkstraProof

end Papers.arxiv_2212_00508
