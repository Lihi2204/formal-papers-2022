module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Petr A. Golovach, Tanmay
   Inamdar, Nidhi Purohit, Saket Saurabh, "Exact Exponential Algorithms for Clustering
   Problems", arXiv:2208.06847, https://arxiv.org/abs/2208.06847. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06847.WeightedMatchingBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Core Definitions, Parity Propagation, and Potentials for Edmonds' MWPM Algorithm

Defines `WeightedGraph.isValidBool`, `halfNonneg`, `minIntOption`, `subBlossoms`,
`blossomChildrenGraph`, `BlossomFactorCritical`, `DualInv`, `initDualState`, `dualStep`,
`maxDualAbs`, and the termination potential `totalPotential` (`≤ dualStepBound N`), together with
the universal parity-propagation lemma (`parity_const_on_D_of_lift`) and unconditional bit-size
growth bound (`dualStep_maxDualAbs_le`).
-/

public section

namespace Papers.arxiv_2208_06847

open Finset SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### Executable Helpers -/

/-- Executable validity checker for `WeightedGraph`. -/
@[expose] def WeightedGraph.isValidBool (G : WeightedGraph) : Bool :=
  decide (G.weight.length = G.numVerts) &&
  G.weight.all (fun row ↦ decide (row.length = G.numVerts)) &&
  (List.range G.numVerts).all fun u ↦
    decide (G.wEdge u u = none) &&
    (List.range G.numVerts).all fun v ↦ decide (G.wEdge u v = G.wEdge v u)

/-- `G.isValidBool = true` iff `G.IsValid`. -/
theorem WeightedGraph.isValidBool_eq_true_iff (G : WeightedGraph) :
    G.isValidBool = true ↔ G.IsValid := by
  unfold isValidBool IsValid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hlen, hrows⟩, hdiag_sym⟩
    refine ⟨hlen, hrows, fun u v ↦ ?_, fun u ↦ ?_⟩
    · by_cases hu : u < G.numVerts
      · by_cases hv : v < G.numVerts
        · exact (hdiag_sym u hu).2 v hv
        · have h1 : G.wEdge u v = none := by
            unfold wEdge
            have hru : (G.weight.getD u []).length = G.numVerts := by
              rw [List.getD_eq_getElem _ _ (hlen ▸ hu)]
              exact hrows _ (List.getElem_mem _)
            exact List.getD_eq_default _ none (by omega)
          have h2 : G.wEdge v u = none := by
            unfold wEdge
            rw [List.getD_eq_default G.weight [] (by omega)]; rfl
          rw [h1, h2]
      · have h1 : G.wEdge u v = none := by
          unfold wEdge; rw [List.getD_eq_default G.weight [] (by omega)]; rfl
        have h2 : G.wEdge v u = none := by
          by_cases hv : v < G.numVerts
          · unfold wEdge
            have hrv : (G.weight.getD v []).length = G.numVerts := by
              rw [List.getD_eq_getElem _ _ (hlen ▸ hv)]
              exact hrows _ (List.getElem_mem _)
            exact List.getD_eq_default _ none (by omega)
          · unfold wEdge; rw [List.getD_eq_default G.weight [] (by omega)]; rfl
        rw [h1, h2]
    · by_cases hu : u < G.numVerts
      · exact (hdiag_sym u hu).1
      · unfold wEdge; rw [List.getD_eq_default G.weight [] (by omega)]; rfl
  · rintro ⟨hlen, hrows, hsym, hdiag⟩
    exact ⟨⟨hlen, hrows⟩, fun u _ ↦ ⟨hdiag u, fun v _ ↦ hsym u v⟩⟩

/-- Executable halving of a nonnegative integer (`z / 2`) via binary right shift. -/
@[expose] def halfNonneg (z : ℤ) : ℤ :=
  ((z.toNat >>> 1 : ℕ) : ℤ)

/-- For `0 ≤ z`, `halfNonneg z = z / 2`. -/
theorem halfNonneg_eq_div_two {z : ℤ} (hz : 0 ≤ z) : halfNonneg z = z / 2 := by
  unfold halfNonneg
  rw [Nat.shiftRight_eq_div_pow, pow_one]
  omega

/-- Minimum element of a list of integers (`none` if empty). -/
@[expose] def minIntOption (l : List ℤ) : Option ℤ :=
  l.foldl (fun acc x ↦ match acc with
    | none => some x
    | some m => if decide (x < m) then some x else some m) none

private theorem foldl_minIntOption_some (l : List ℤ) (m : ℤ) :
    ∃ r : ℤ, l.foldl (fun acc x ↦ match acc with
      | none => some x
      | some m => if decide (x < m) then some x else some m) (some m) = some r ∧
      (r = m ∨ r ∈ l) ∧ r ≤ m ∧ ∀ x ∈ l, r ≤ x := by
  induction l generalizing m with
  | nil => exact ⟨m, rfl, Or.inl rfl, le_rfl, fun _ h ↦ by cases h⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    by_cases hlt : a < m
    · simp only [decide_eq_true hlt, ↓reduceIte]
      obtain ⟨r, hfold, hmem, hle, hall⟩ := ih a
      refine ⟨r, hfold, ?_, hle.trans hlt.le, fun x hx ↦ ?_⟩
      · rcases hmem with rfl | ht
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ ht)
      · rcases List.mem_cons.mp hx with rfl | ht
        · exact hle
        · exact hall x ht
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨r, hfold, hmem, hle, hall⟩ := ih m
      refine ⟨r, hfold, ?_, hle, fun x hx ↦ ?_⟩
      · rcases hmem with rfl | ht
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ ht)
      · rcases List.mem_cons.mp hx with rfl | ht
        · omega
        · exact hall x ht

/-- `minIntOption l = none` iff `l = []`. -/
theorem minIntOption_eq_none_iff (l : List ℤ) : minIntOption l = none ↔ l = [] := by
  cases l with
  | nil => simp [minIntOption]
  | cons a t =>
    simp only [minIntOption, List.foldl_cons, reduceCtorEq, iff_false]
    obtain ⟨r, hr, _⟩ := foldl_minIntOption_some t a
    rw [hr]
    simp

/-- `minIntOption l = some m` implies `m ∈ l` and `∀ x ∈ l, m ≤ x`. -/
theorem minIntOption_spec {l : List ℤ} {m : ℤ} (h : minIntOption l = some m) :
    m ∈ l ∧ ∀ x ∈ l, m ≤ x := by
  cases l with
  | nil => simp [minIntOption] at h
  | cons a t =>
    simp only [minIntOption, List.foldl_cons] at h
    obtain ⟨r, hr, hmem, hle, hall⟩ := foldl_minIntOption_some t a
    rw [hr] at h
    cases h
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rcases hmem with rfl | ht
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ ht
    · rcases List.mem_cons.mp hx with rfl | ht
      · exact hle
      · exact hall x ht

/-! ### Blossom Children Graph, Invariant, Step, and Potentials -/

/-- Proper sub-blossoms strictly contained in `B`. -/
@[expose] def subBlossoms (blossoms : List (List ℕ × ℤ)) (B : List ℕ) : List (List ℕ × ℤ) :=
  blossoms.filter fun bz ↦ isProperSubList bz.1 B

/-- Contracted tight graph on the maximal proper children of blossom `B`. -/
@[expose] def blossomChildrenGraph (G : WeightedGraph) (y : List ℤ)
    (blossoms : List (List ℕ × ℤ)) (B : List ℕ) : Graph :=
  let subs := subBlossoms blossoms B
  let vs := (List.range G.numVerts).filter fun v ↦
    B.contains v && decide (repNode subs v = v)
  let es := B.flatMap fun u ↦
    (B.filter fun v ↦
      decide (repNode subs u ≠ repNode subs v) &&
        isTightEdge G y blossoms u v).map fun v ↦
          (repNode subs u, repNode subs v)
  Graph.mk vs es

/-- Every blossom in `blossoms` is factor-critical in its contracted children tight graph. -/
@[expose] def BlossomFactorCritical (G : WeightedGraph) (y : List ℤ)
    (blossoms : List (List ℕ × ℤ)) : Prop :=
  ∀ bz ∈ blossoms,
    let H := blossomChildrenGraph G y blossoms bz.1
    ∀ c ∈ H.vertices.toFinset,
      H.toSimpleGraph.maxMatchedOn (H.vertices.toFinset.erase c) =
        (H.vertices.toFinset.erase c).card

/-- Full primal-dual invariant maintained by `dualStep`. -/
@[expose] def DualInv (G : WeightedGraph) (st : DualState) : Prop :=
  BlossomFamilyValid G.numVerts st.blossoms ∧
  DualFeasible G st.y st.blossoms ∧
  BlossomFactorCritical G st.y st.blossoms ∧
  (∃ p : ℤ, ∀ v < G.numVerts,
    repNode st.blossoms v ∈ computeD (contractedTightGraph G st.y st.blossoms) →
      st.y.getD v 0 % 2 = p % 2) ∧
  (st.done = 1 → computeD (contractedTightGraph G st.y st.blossoms) = []) ∧
  (st.done = 2 → ∀ hG : G.IsValid, ¬ Nonempty (GraphPM (G.toSimpleGraph hG))) ∧
  st.done ≤ 2

/-- Initial primal-dual state (`y = 0`, no blossoms, `done = 0`). -/
@[expose] def initDualState (G : WeightedGraph) : DualState :=
  DualState.mk (List.replicate G.numVerts 0) [] 0

/-- Maximum absolute value of any vertex dual or blossom dual in `st`. -/
@[expose] def maxDualAbs (st : DualState) : ℕ :=
  let l1 := st.y.map Int.natAbs
  let l2 := st.blossoms.map fun bz ↦ bz.2.natAbs
  (l1 ++ l2).foldl (fun acc x ↦ if decide (acc ≤ x) then x else acc) 0

/-- One step of Edmonds' primal-dual algorithm. -/
@[expose] def dualStep (G : WeightedGraph) (st : DualState) : DualState :=
  if st.done ≠ 0 then st
  else
    let H := contractedTightGraph G st.y st.blossoms
    let D := computeD H
    if D.isEmpty then
      { st with done := 1 }
    else
      let comps := computeDComps H D
      match comps.find? fun K ↦ decide (1 < K.length) with
      | some K =>
        let BK := (List.range G.numVerts).filter fun v ↦ K.contains (repNode st.blossoms v)
        { st with blossoms := (BK, 0) :: st.blossoms }
      | none =>
        let A := computeA H D
        let outs := outermostBlossoms st.blossoms
        match outs.find? fun bz ↦ A.contains (bz.1.headD 0) && decide (bz.2 = 0) with
        | some bz =>
          { st with blossoms := st.blossoms.filter fun bz' ↦ decide (bz'.1 ≠ bz.1) }
        | none =>
          let cands1 := (List.range G.numVerts).flatMap fun u ↦
            if D.contains (repNode st.blossoms u) then
              (List.range G.numVerts).flatMap fun v ↦
                if decide (repNode st.blossoms u ≠ repNode st.blossoms v) &&
                    D.contains (repNode st.blossoms v) then
                  match G.wEdge u v with
                  | none => []
                  | some w =>
                    [halfNonneg ((2 * (w : ℤ)) - st.y.getD u 0 - st.y.getD v 0)]
                else []
            else []
          let cands2 := (List.range G.numVerts).flatMap fun u ↦
            if D.contains (repNode st.blossoms u) then
              (List.range G.numVerts).flatMap fun v ↦
                if !D.contains (repNode st.blossoms v) &&
                    !A.contains (repNode st.blossoms v) then
                  match G.wEdge u v with
                  | none => []
                  | some w => [(2 * (w : ℤ)) - st.y.getD u 0 - st.y.getD v 0]
                else []
            else []
          let cands3 := (outs.filter fun bz ↦ A.contains (bz.1.headD 0)).map fun bz ↦
            halfNonneg bz.2
          match minIntOption (cands1 ++ cands2 ++ cands3) with
          | none => { st with done := 2 }
          | some delta =>
            let y' := (List.range G.numVerts).map fun v ↦
              let r := repNode st.blossoms v
              if D.contains r then st.y.getD v 0 + delta
              else if A.contains r then st.y.getD v 0 - delta
              else st.y.getD v 0
            let blossoms' := st.blossoms.map fun bz ↦
              if outs.contains bz then
                let r := bz.1.headD 0
                if D.contains r then (bz.1, bz.2 + 2 * delta)
                else if A.contains r then (bz.1, bz.2 - 2 * delta)
                else bz
              else bz
            { y := y', blossoms := blossoms', done := 0 }

/-- Unmatched vertex count (deficiency) of the contracted tight graph `G_tilde`. -/
@[expose] noncomputable def dualDeficiency (G : WeightedGraph) (st : DualState) : ℕ :=
  let H := contractedTightGraph G st.y st.blossoms
  H.vertices.toFinset.card - H.toSimpleGraph.maxMatchedOn H.vertices.toFinset

/-- Number of original vertices belonging to `D(G_tilde)`. -/
@[expose] def numVD (G : WeightedGraph) (st : DualState) : ℕ :=
  let D := computeD (contractedTightGraph G st.y st.blossoms)
  ((List.range G.numVerts).filter fun v ↦ D.contains (repNode st.blossoms v)).length

/-- Number of blossoms in `st.blossoms` not entirely contained in `V(D)`. -/
@[expose] def numNonDBlossoms (G : WeightedGraph) (st : DualState) : ℕ :=
  let D := computeD (contractedTightGraph G st.y st.blossoms)
  (st.blossoms.filter fun bz ↦ !(bz.1.all fun v ↦ D.contains (repNode st.blossoms v))).length

/-- `1` if some outermost `A`-blossom has dual `z = 0`, else `0`. -/
@[expose] def zeroABlossomBit (G : WeightedGraph) (st : DualState) : ℕ :=
  let H := contractedTightGraph G st.y st.blossoms
  let A := computeA H (computeD H)
  if (outermostBlossoms st.blossoms).any fun bz ↦
      A.contains (bz.1.headD 0) && decide (bz.2 = 0) then 1 else 0

/-- Within-constant-deficiency potential `Ψ(st) ∈ [0, 6 * N + 1]`. -/
@[expose] def potentialPsi (G : WeightedGraph) (st : DualState) : ℕ :=
  let D := computeD (contractedTightGraph G st.y st.blossoms)
  2 * ((2 * numVD G st - D.length) + (G.numVerts - numNonDBlossoms G st)) +
    zeroABlossomBit G st

/-- Combined strictly increasing termination potential `∈ [0, (N + 1) * (6 * N + 2))`. -/
@[expose] noncomputable def totalPotential (G : WeightedGraph) (st : DualState) : ℕ :=
  (G.numVerts - dualDeficiency G st) * (6 * G.numVerts + 2) + potentialPsi G st

/-- Explicit quadratic step bound for `runDualLoop`. -/
@[expose] def dualStepBound (N : ℕ) : ℕ :=
  (N + 1) * (6 * N + 2) + 1

/-! ### Initial State & Basic Graph Lemmas -/

/-- `initDualState G` satisfies `DualInv G`. -/
theorem dualInv_initDualState (G : WeightedGraph) : DualInv G (initDualState G) := by
  refine ⟨⟨(fun _ h ↦ by cases h), by simp [initDualState], (fun _ h ↦ by cases h)⟩,
    ⟨by simp [initDualState], fun u v w _ ↦ by simp [initDualState, blossomSum_nil]⟩,
    (fun _ h ↦ by cases h),
    ⟨0, fun v _ _ ↦ by simp [initDualState]⟩,
    (fun h ↦ by cases h), (fun h ↦ by cases h), by simp [initDualState]⟩

/-- `isTightEdge` is symmetric on a valid weighted graph. -/
theorem isTightEdge_symm {G : WeightedGraph} (hG : G.IsValid) (y : List ℤ)
    (blossoms : List (List ℕ × ℤ)) (u v : ℕ) :
    isTightEdge G y blossoms u v = isTightEdge G y blossoms v u := by
  have hsum : blossomSum blossoms u v = blossomSum blossoms v u := blossomSum_comm blossoms u v
  cases hw : G.wEdge v u with
  | none =>
    have hw' : G.wEdge u v = none := (hG.2.2.1 u v).trans hw
    rw [isTightEdge_eq_of_wEdge_none hw', isTightEdge_eq_of_wEdge_none hw]
  | some w =>
    have hw' : G.wEdge u v = some w := (hG.2.2.1 u v).trans hw
    rw [isTightEdge_eq_of_wEdge_some hw', isTightEdge_eq_of_wEdge_some hw, hsum]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    omega

/-- Exact adjacency characterization of `contractedTightGraph`. -/
theorem adj_contractedTightGraph_iff {G : WeightedGraph} (hG : G.IsValid) (y : List ℤ)
    (blossoms : List (List ℕ × ℤ)) (r₁ r₂ : ℕ) :
    (contractedTightGraph G y blossoms).toSimpleGraph.Adj r₁ r₂ ↔
      r₁ ≠ r₂ ∧ ∃ u < G.numVerts, ∃ v < G.numVerts,
        repNode blossoms u = r₁ ∧ repNode blossoms v = r₂ ∧
        isTightEdge G y blossoms u v = true := by
  rw [Graph.toSimpleGraph_adj]
  simp only [mem_contractedTightGraph_edges_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, ⟨u, hu, v, hv, _, ht, rfl, rfl⟩ | ⟨u, hu, v, hv, _, ht, rfl, rfl⟩⟩
    · exact ⟨hne, u, hu, v, hv, rfl, rfl, ht⟩
    · exact ⟨hne, v, hv, u, hu, rfl, rfl, by rwa [isTightEdge_symm hG]⟩
  · rintro ⟨hne, u, hu, v, hv, hru, hrv, ht⟩
    exact ⟨hne, Or.inl ⟨u, hu, v, hv, by rw [hru, hrv]; exact hne, ht, hru, hrv⟩⟩

/-- Adjacency characterization of `blossomChildrenGraph`. -/
theorem adj_blossomChildrenGraph_iff {G : WeightedGraph} (hG : G.IsValid) (y : List ℤ)
    (blossoms : List (List ℕ × ℤ)) (B : List ℕ) (r₁ r₂ : ℕ) :
    (blossomChildrenGraph G y blossoms B).toSimpleGraph.Adj r₁ r₂ ↔
      r₁ ≠ r₂ ∧ ∃ u ∈ B, ∃ v ∈ B,
        repNode (subBlossoms blossoms B) u = r₁ ∧
        repNode (subBlossoms blossoms B) v = r₂ ∧
        isTightEdge G y blossoms u v = true := by
  rw [Graph.toSimpleGraph_adj]
  simp only [blossomChildrenGraph, List.mem_flatMap, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, ⟨u, hu, v, ⟨hv, _, ht⟩, rfl, rfl⟩ | ⟨u, hu, v, ⟨hv, _, ht⟩, rfl, rfl⟩⟩
    · exact ⟨hne, u, hu, v, hv, rfl, rfl, ht⟩
    · exact ⟨hne, v, hv, u, hu, rfl, rfl, by rwa [isTightEdge_symm hG]⟩
  · rintro ⟨hne, u, hu, v, hv, hru, hrv, ht⟩
    exact ⟨hne, Or.inl ⟨u, hu, v, ⟨hv, by rw [hru, hrv]; exact hne, ht⟩, hru, hrv⟩⟩

/-! ### Potential Bounds -/

/-- `dualDeficiency G st ≤ G.numVerts`. -/
theorem dualDeficiency_le (G : WeightedGraph) (st : DualState) :
    dualDeficiency G st ≤ G.numVerts := by
  unfold dualDeficiency
  dsimp only
  have h1 : (contractedTightGraph G st.y st.blossoms).vertices.toFinset.card ≤ G.numVerts := by
    have hsub : (contractedTightGraph G st.y st.blossoms).vertices.toFinset ⊆
        Finset.range G.numVerts := fun v hv ↦ by
      have hf := List.mem_filter.mp (List.mem_toFinset.mp hv)
      exact Finset.mem_range.mpr (List.mem_range.mp hf.1)
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
  omega

/-- `D.length ≤ numVD G st ≤ G.numVerts`. -/
theorem length_computeD_le_numVD (G : WeightedGraph) (st : DualState) :
    (computeD (contractedTightGraph G st.y st.blossoms)).length ≤ numVD G st ∧
    numVD G st ≤ G.numVerts := by
  set H := contractedTightGraph G st.y st.blossoms
  set D := computeD H
  refine ⟨?_, ?_⟩
  · unfold numVD
    dsimp only
    rw [← List.toFinset_card_of_nodup (nodup_computeD H),
      ← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    refine Finset.card_le_card fun r hr ↦ ?_
    have hrD : r ∈ D := List.mem_toFinset.mp hr
    have hrS := H.toSimpleGraph.gallaiEdmondsD_subset H.vertices.toFinset
      ((mem_computeD_iff H r).mp hrD)
    have hfilt := List.mem_filter.mp (List.mem_toFinset.mp hrS)
    have hrrep : repNode st.blossoms r = r := decide_eq_true_eq.mp hfilt.2
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨hfilt.1, List.contains_iff_mem.mpr (by rw [hrrep]; exact hrD)⟩)
  · unfold numVD
    exact (List.length_filter_le _ _).trans (by rw [List.length_range])

/-- `numVD G st = ∑ r ∈ D.toFinset, (fiberNodes G.numVerts st.blossoms r).length`. -/
theorem numVD_eq_sum_fiber {G : WeightedGraph} {st : DualState} :
    numVD G st = ∑ r ∈ (computeD (contractedTightGraph G st.y st.blossoms)).toFinset,
      (fiberNodes G.numVerts st.blossoms r).length := by
  set D := computeD (contractedTightGraph G st.y st.blossoms)
  have hdisj : (D.toFinset : Set ℕ).PairwiseDisjoint
      (fun r ↦ (fiberNodes G.numVerts st.blossoms r).toFinset) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 := decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hv₁)).2
    have h2 := decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hv₂)).2
    exact hne (h1.symm.trans h2)
  have hbiU : D.toFinset.biUnion (fun r ↦ (fiberNodes G.numVerts st.blossoms r).toFinset) =
      ((List.range G.numVerts).filter fun v ↦ D.contains (repNode st.blossoms v)).toFinset := by
    ext v
    simp only [Finset.mem_biUnion, List.mem_toFinset, mem_fiberNodes_iff, List.mem_filter,
      List.mem_range, List.contains_iff_mem]
    exact ⟨fun ⟨r, hr, hv, hrv⟩ ↦ ⟨hv, hrv ▸ hr⟩,
      fun ⟨hv, hr⟩ ↦ ⟨repNode st.blossoms v, hr, hv, rfl⟩⟩
  unfold numVD
  dsimp only
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _), ← hbiU,
    Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [List.toFinset_card_of_nodup (nodup_fiberNodes _ _ _)]

/-- `potentialPsi G st < 6 * G.numVerts + 2`. -/
theorem potentialPsi_lt (G : WeightedGraph) (st : DualState) :
    potentialPsi G st < 6 * G.numVerts + 2 := by
  have hVD := (length_computeD_le_numVD G st).2
  have hbit : zeroABlossomBit G st ≤ 1 := by
    unfold zeroABlossomBit; dsimp only; split_ifs <;> omega
  unfold potentialPsi
  dsimp only
  omega

/-- `totalPotential G st < dualStepBound G.numVerts`. -/
theorem totalPotential_lt_stepBound (G : WeightedGraph) (st : DualState) :
    totalPotential G st < dualStepBound G.numVerts := by
  have hpsi := potentialPsi_lt G st
  have hle : G.numVerts - dualDeficiency G st ≤ G.numVerts := Nat.sub_le _ _
  have hmul : (G.numVerts - dualDeficiency G st) * (6 * G.numVerts + 2) ≤
      G.numVerts * (6 * G.numVerts + 2) := Nat.mul_le_mul_right _ hle
  unfold totalPotential dualStepBound
  nlinarith

/-- Lexicographic progress: either `dualDeficiency` strictly drops, or `dualDeficiency` is
preserved and `potentialPsi` strictly increases, implies `totalPotential` strictly increases. -/
theorem totalPotential_lt_of_def_or_psi {G : WeightedGraph} {st st' : DualState}
    (h : dualDeficiency G st' < dualDeficiency G st ∨
      (dualDeficiency G st' = dualDeficiency G st ∧ potentialPsi G st < potentialPsi G st')) :
    totalPotential G st < totalPotential G st' := by
  unfold totalPotential
  rcases h with hlt | ⟨heq, hpsi⟩
  · have hdle := dualDeficiency_le G st
    have hstep : G.numVerts - dualDeficiency G st + 1 ≤ G.numVerts - dualDeficiency G st' := by
      omega
    have hmul : (G.numVerts - dualDeficiency G st + 1) * (6 * G.numVerts + 2) ≤
        (G.numVerts - dualDeficiency G st') * (6 * G.numVerts + 2) :=
      Nat.mul_le_mul_right _ hstep
    have hp := potentialPsi_lt G st
    nlinarith
  · rw [heq]; omega

/-! ### Parity Propagation and Factor-Critical Connectedness -/

private theorem even_blossomSum {N : ℕ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N blossoms) (u v : ℕ) : Even (blossomSum blossoms u v) :=
  even_blossomSum_of_all (fun bz hbz ↦ (hV.1 bz hbz).2.2.2.2.2) u v

/-- Any tight edge connects two vertices with the same dual parity `y_u % 2 = y_v % 2`. -/
theorem parity_of_tight_edge {G : WeightedGraph} {y : List ℤ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid G.numVerts blossoms) {u v : ℕ}
    (ht : isTightEdge G y blossoms u v = true) :
    y.getD u 0 % 2 = y.getD v 0 % 2 := by
  obtain ⟨w, _, heq⟩ := isTightEdge_eq_true_iff.mp ht
  obtain ⟨k, hk⟩ := even_blossomSum hV u v
  omega

/-- Every factor-critical graph on an odd finite set `S` is connected. -/
theorem factorCritical_connected {W : Type*} [DecidableEq W]
    {H : SimpleGraph W} {S : Finset W} (hodd : Odd S.card)
    (hfc : ∀ c ∈ S, H.maxMatchedOn (S.erase c) = (S.erase c).card)
    {a b : W} (ha : a ∈ S) (hb : b ∈ S) :
    (H.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  classical
  by_contra hnot
  let U : Finset W := S.filter fun x ↦ ∃ hx : x ∈ S, (H.induce S).Reachable ⟨a, ha⟩ ⟨x, hx⟩
  let V : Finset W := S \ U
  have haU : a ∈ U := Finset.mem_filter.mpr ⟨ha, ha, SimpleGraph.Reachable.refl _⟩
  have hbV : b ∈ V := Finset.mem_sdiff.mpr ⟨hb, fun h ↦ hnot (Finset.mem_filter.mp h).2.2⟩
  have hUS : U ⊆ S := Finset.filter_subset _ S
  have hUV_card : U.card + V.card = S.card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card hUS
  have hno_edge : ∀ x ∈ U, ∀ y ∈ V, ¬H.Adj x y := fun x hx y hy hadj ↦ by
    obtain ⟨hxS, _, hreach⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hyNotU⟩ := Finset.mem_sdiff.mp hy
    have hadj' : (H.induce S).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hadj
    exact hyNotU (Finset.mem_filter.mpr ⟨hyS, hyS, hreach.trans hadj'.reachable⟩)
  have hodd_part : ∀ T : Finset W, T ⊆ S → Odd T.card →
      (∀ x ∈ T, ∀ y ∈ S \ T, ¬H.Adj x y) → ∀ c ∈ S, c ∉ T → False :=
    fun T hTS hTodd hcut c hc hcT ↦ by
      obtain ⟨m, hm, hmmax⟩ := H.exists_isMatchOn_maxMatchedOn (S.erase c)
      rw [hfc c hc] at hmmax
      have hTsub : T ⊆ S.erase c := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxc ↦ hcT (hxc ▸ hx), hTS hx⟩
      let mT : W → Option W := fun x ↦ if x ∈ T then m x else none
      have hmT : H.IsMatchOn T mT := by
        refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
        · simp only [mT] at hxy; split_ifs at hxy with hx
          have h1 := hm.1 x y hxy
          have hyT : y ∈ T := by
            by_contra hyNot
            exact hcut x hx y
              (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase h1.2.1, hyNot⟩) h1.2.2
          exact ⟨hx, hyT, h1.2.2⟩
        · simp only [mT] at hxy ⊢; split_ifs at hxy with hx
          have h1 := hm.1 x y hxy
          have hyT : y ∈ T := by
            by_contra hyNot
            exact hcut x hx y
              (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase h1.2.1, hyNot⟩) h1.2.2
          simp [hyT, hm.2 x y hxy]
      have hTcov : matchedOn T mT = T.card := by
        have hunm0 : unmatchedOn (S.erase c) m = 0 := by
          have := matchedOn_add_unmatchedOn (S.erase c) m; omega
        rw [unmatchedOn_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hunm0
        rw [matchedOn_def]
        have hfilt : T.filter (fun x ↦ (mT x).isSome) = T := by
          ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hx
          simp only [mT, hx, ↓reduceIte]
          exact Option.isSome_iff_ne_none.mpr (hunm0 (hTsub hx))
        rw [hfilt]
      obtain ⟨r, hr⟩ := hTcov ▸ even_matchedOn hmT
      obtain ⟨q, hq⟩ := hTodd
      omega
  obtain ⟨q, hq⟩ := hodd
  by_cases hUeven : Even U.card
  · obtain ⟨r, hr⟩ := hUeven
    have hVodd : Odd V.card := ⟨q - r, by omega⟩
    exact hodd_part V Finset.sdiff_subset hVodd
      (fun x hx y hy hadj ↦ hno_edge y (by simpa [V, Finset.sdiff_sdiff_eq_self hUS] using hy)
        x hx hadj.symm)
      a ha (fun haV ↦ (Finset.mem_sdiff.mp haV).2 haU)
  · have hUodd : Odd U.card := Nat.not_even_iff_odd.mp hUeven
    exact hodd_part U hUS hUodd (fun x hx y hy ↦ hno_edge x hx y hy)
      b hb (Finset.mem_sdiff.mp hbV).2

/-- `subBlossoms blossoms B` is a valid blossom family. -/
theorem blossomFamilyValid_subBlossoms {N : ℕ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid N blossoms) (B : List ℕ) :
    BlossomFamilyValid N (subBlossoms blossoms B) := by
  refine ⟨fun bz hbz ↦ hV.1 bz (List.mem_filter.mp hbz).1, ?_,
    fun b₁ h₁ b₂ h₂ ↦ hV.2.2 b₁ (List.mem_filter.mp h₁).1 b₂ (List.mem_filter.mp h₂).1⟩
  exact hV.2.1.sublist (List.Sublist.map Prod.fst List.filter_sublist)

/-- All vertices inside any blossom share the same dual parity `y % 2`. -/
theorem parity_eq_of_mem_blossom {G : WeightedGraph} (hG : G.IsValid)
    {y : List ℤ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid G.numVerts blossoms)
    (hFC : BlossomFactorCritical G y blossoms) :
    ∀ k, ∀ bz ∈ blossoms, bz.1.length ≤ k →
      ∀ u ∈ bz.1, ∀ v ∈ bz.1, y.getD u 0 % 2 = y.getD v 0 % 2 := by
  intro k
  induction k with
  | zero =>
    intro bz hbz hlen
    have h3 : 3 ≤ bz.1.length := (hV.1 bz hbz).2.2.2.1
    omega
  | succ k ih =>
    intro bz hbz hlen u hu v hv
    set subs := subBlossoms blossoms bz.1
    have hVsub := blossomFamilyValid_subBlossoms hV bz.1
    have hsame_rep : ∀ x ∈ bz.1, ∀ x' ∈ bz.1,
        repNode subs x = repNode subs x' → y.getD x 0 % 2 = y.getD x' 0 % 2 := by
      intro x hx x' hx' hreq
      rcases (repNode_eq_iff hVsub).mp hreq with rfl | ⟨b', hb', hxb', hx'b'⟩
      · rfl
      · have hb'sub := (List.mem_filter.mp hb').1
        have hb'mem := (List.mem_filter.mp hb'sub).1
        have hprop := (List.mem_filter.mp hb'sub).2
        have hss := (isProperSubList_iff (pairwise_lt_nodup (hV.1 b' hb'mem).1)
          (pairwise_lt_nodup (hV.1 bz hbz).1)).mp hprop
        have hlt : b'.1.length < bz.1.length := by
          have := Finset.card_lt_card hss
          rwa [List.toFinset_card_of_nodup (pairwise_lt_nodup (hV.1 b' hb'mem).1),
            List.toFinset_card_of_nodup (pairwise_lt_nodup (hV.1 bz hbz).1)] at this
        exact ih b' hb'mem (by omega) x hxb' x' hx'b'
    set H := blossomChildrenGraph G y blossoms bz.1
    have hrep_in : ∀ x ∈ bz.1, repNode subs x ∈ H.vertices.toFinset := fun x hx ↦ by
      simp only [H, blossomChildrenGraph, List.mem_toFinset, List.mem_filter, List.mem_range,
        Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq]
      have hrlt : repNode subs x < G.numVerts := repNode_lt hVsub ((hV.1 bz hbz).2.1 x hx)
      have hrB : repNode subs x ∈ bz.1 := by
        cases ho : outerBlossom subs x with
        | none => rw [repNode_eq_of_outerBlossom_none ho]; exact hx
        | some B' =>
          obtain ⟨z', hB', _⟩ := (outerBlossom_eq_some_iff hVsub).mp ho
          have hB'sub := (List.mem_filter.mp hB').1
          have hB'mem := (List.mem_filter.mp hB'sub).1
          have hss := (isProperSubList_iff (pairwise_lt_nodup (hV.1 (B', z') hB'mem).1)
            (pairwise_lt_nodup (hV.1 bz hbz).1)).mp (List.mem_filter.mp hB'sub).2
          have h3 : 3 ≤ B'.length := (hV.1 (B', z') hB'mem).2.2.2.1
          have hh := headD_mem_of_length_pos (by omega : 0 < B'.length) x
          rw [repNode_eq_of_outerBlossom_some ho]
          exact List.mem_toFinset.mp (hss.subset (List.mem_toFinset.mpr hh))
      exact ⟨hrlt, hrB, repNode_idem hVsub x⟩
    have hHodd : Odd H.vertices.toFinset.card := by
      have hcard_sum :
          ∑ r ∈ H.vertices.toFinset, (fiberNodes G.numVerts subs r).length = bz.1.length := by
        have hdisj : (H.vertices.toFinset : Set ℕ).PairwiseDisjoint
            (fun r ↦ (fiberNodes G.numVerts subs r).toFinset) := by
          intro r₁ _ r₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          have h1 : repNode subs x = r₁ :=
            decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hx₁)).2
          have h2 : repNode subs x = r₂ :=
            decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hx₂)).2
          exact hne (h1.symm.trans h2)
        have hbiU : H.vertices.toFinset.biUnion (fun r ↦ (fiberNodes G.numVerts subs r).toFinset) =
            bz.1.toFinset := by
          ext x
          simp only [Finset.mem_biUnion, List.mem_toFinset, mem_fiberNodes_iff]
          constructor
          · rintro ⟨r, hr, _, hrx⟩
            have h1 := List.mem_filter.mp hr
            have hrB : r ∈ bz.1 := List.contains_iff_mem.mp (Bool.and_eq_true _ _ |>.mp h1.2).1
            have hrr : repNode subs r = r :=
              decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp h1.2).2
            rcases (repNode_eq_iff hVsub).mp (hrx.trans hrr.symm) with rfl | ⟨b', hb', hxb', _⟩
            · exact hrB
            · have hb'sub := (List.mem_filter.mp hb').1
              have hb'mem := (List.mem_filter.mp hb'sub).1
              have hss := (isProperSubList_iff (pairwise_lt_nodup (hV.1 b' hb'mem).1)
                (pairwise_lt_nodup (hV.1 bz hbz).1)).mp (List.mem_filter.mp hb'sub).2
              exact List.mem_toFinset.mp (hss.subset (List.mem_toFinset.mpr hxb'))
          · intro hxB
            exact ⟨repNode subs x, List.mem_toFinset.mp (hrep_in x hxB),
              (hV.1 bz hbz).2.1 x hxB, rfl⟩
        have hsum_card : ∑ r ∈ H.vertices.toFinset, (fiberNodes G.numVerts subs r).toFinset.card =
            bz.1.toFinset.card := by
          rw [← Finset.card_biUnion hdisj, hbiU]
        rw [List.toFinset_card_of_nodup (pairwise_lt_nodup (hV.1 bz hbz).1)] at hsum_card
        rw [← hsum_card]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [List.toFinset_card_of_nodup (nodup_fiberNodes _ _ _)]
      have hmod2 : ∀ r ∈ H.vertices.toFinset, (fiberNodes G.numVerts subs r).length % 2 = 1 := by
        intro r hr
        have hrvT : r ∈ vTilde G.numVerts subs := by
          have h1 := List.mem_filter.mp (List.mem_toFinset.mp hr)
          exact List.mem_filter.mpr ⟨h1.1, (Bool.and_eq_true _ _ |>.mp h1.2).2⟩
        obtain ⟨q, hq⟩ := odd_length_fiberNodes hVsub hrvT
        rw [hq]; omega
      have hsum_mod :
          (∑ r ∈ H.vertices.toFinset, (fiberNodes G.numVerts subs r).length) % 2 =
            H.vertices.toFinset.card % 2 := by
        have h1 : ∀ s : Finset ℕ, (∀ r ∈ s, (fiberNodes G.numVerts subs r).length % 2 = 1) →
            (∑ r ∈ s, (fiberNodes G.numVerts subs r).length) % 2 = s.card % 2 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a t hat ihs =>
            intro hall
            rw [Finset.sum_insert hat, Finset.card_insert_of_notMem hat]
            have ha1 := hall a (Finset.mem_insert_self a t)
            have ht1 := ihs fun r hr ↦ hall r (Finset.mem_insert_of_mem hr)
            omega
        exact h1 H.vertices.toFinset hmod2
      obtain ⟨q, hq⟩ := (hV.1 bz hbz).2.2.1
      rw [hcard_sum] at hsum_mod
      exact Nat.odd_iff.mpr (by omega)
    obtain ⟨p⟩ := factorCritical_connected hHodd (hFC bz hbz) (hrep_in u hu) (hrep_in v hv)
    have hwalk_par : ∀ {a b : {x // x ∈ H.vertices.toFinset}},
        (H.toSimpleGraph.induce H.vertices.toFinset).Walk a b →
        ∀ x ∈ bz.1, repNode subs x = a.1 →
        ∀ x' ∈ bz.1, repNode subs x' = b.1 →
        y.getD x 0 % 2 = y.getD x' 0 % 2 := by
      intro a b w
      induction w with
      | nil =>
        intro x hx hxa x' hx' hx'a
        exact hsame_rep x hx x' hx' (hxa.trans hx'a.symm)
      | @cons a b c hadj q ihw =>
        intro x hx hxa x' hx' hx'c
        have hadj' : H.toSimpleGraph.Adj a.1 b.1 := hadj
        obtain ⟨_, u₁, hu₁, v₁, hv₁, hru₁, hrv₁, ht⟩ :=
          (adj_blossomChildrenGraph_iff hG y blossoms bz.1 a.1 b.1).mp hadj'
        have h1 : y.getD x 0 % 2 = y.getD u₁ 0 % 2 :=
          hsame_rep x hx u₁ hu₁ (hxa.trans hru₁.symm)
        have h2 : y.getD u₁ 0 % 2 = y.getD v₁ 0 % 2 := parity_of_tight_edge hV ht
        have h3 : y.getD v₁ 0 % 2 = y.getD x' 0 % 2 := ihw v₁ hv₁ hrv₁ x' hx' hx'c
        omega
    exact hwalk_par p u hu rfl v hv rfl

/-- Vertices sharing the same `repNode` have the same dual parity `y % 2`. -/
theorem parity_eq_of_repNode_eq {G : WeightedGraph} (hG : G.IsValid)
    {y : List ℤ} {blossoms : List (List ℕ × ℤ)}
    (hV : BlossomFamilyValid G.numVerts blossoms)
    (hFC : BlossomFactorCritical G y blossoms)
    {u v : ℕ} (hrep : repNode blossoms u = repNode blossoms v) :
    y.getD u 0 % 2 = y.getD v 0 % 2 := by
  rcases (repNode_eq_iff hV).mp hrep with rfl | ⟨bz, hbz, hu, hv⟩
  · rfl
  · exact parity_eq_of_mem_blossom hG hV hFC bz.1.length bz (List.mem_filter.mp hbz).1 le_rfl
      u hu v hv

/-- Universal parity preservation lemma: if `H'` admits a matching `m_old` whose unmatched vertices
all lie in `D_old` and `y'` has constant parity `p` on all vertices in `D_old`'s fibers, then `y'`
has constant parity `p` on all vertices in `D(H')`'s fibers. -/
theorem parity_const_on_D_of_lift {G : WeightedGraph} (hG : G.IsValid)
    {y' : List ℤ} {blossoms' : List (List ℕ × ℤ)}
    (hV' : BlossomFamilyValid G.numVerts blossoms')
    (hFC' : BlossomFactorCritical G y' blossoms')
    {D_old : Finset ℕ} {m_old : ℕ → Option ℕ} {p : ℤ}
    (hm_old : (contractedTightGraph G y' blossoms').toSimpleGraph.IsMatchOn
      (contractedTightGraph G y' blossoms').vertices.toFinset m_old)
    (hunm_in : ∀ x ∈ (contractedTightGraph G y' blossoms').vertices.toFinset,
      m_old x = none → x ∈ D_old)
    (hpar_old : ∀ v < G.numVerts, repNode blossoms' v ∈ D_old → y'.getD v 0 % 2 = p % 2) :
    ∀ v < G.numVerts,
      repNode blossoms' v ∈ computeD (contractedTightGraph G y' blossoms') →
      y'.getD v 0 % 2 = p % 2 := by
  classical
  set H' := contractedTightGraph G y' blossoms'
  set S' := H'.vertices.toFinset
  intro v hv hrvD
  have hrvGE : repNode blossoms' v ∈ H'.toSimpleGraph.gallaiEdmondsD S' :=
    (mem_computeD_iff H' (repNode blossoms' v)).mp hrvD
  obtain ⟨hrvS', m', hm', hm'max, hm'r⟩ := mem_gallaiEdmondsD.mp hrvGE
  let Comp : Finset ℕ := S'.filter fun x ↦
    ∃ hx : x ∈ S', (H'.toSimpleGraph.induce S').Reachable ⟨repNode blossoms' v, hrvS'⟩ ⟨x, hx⟩
  have hComp_sub : Comp ⊆ S' := Finset.filter_subset _ S'
  have hrInComp : repNode blossoms' v ∈ Comp :=
    Finset.mem_filter.mpr ⟨hrvS', hrvS', SimpleGraph.Reachable.refl _⟩
  have hComp_closed : ∀ x ∈ Comp, ∀ y ∈ S', H'.toSimpleGraph.Adj x y → y ∈ Comp :=
    fun x hx y hy hadj ↦ by
      obtain ⟨hxS, _, hreach⟩ := Finset.mem_filter.mp hx
      have hadj' : (H'.toSimpleGraph.induce S').Adj ⟨x, hxS⟩ ⟨y, hy⟩ := hadj
      exact Finset.mem_filter.mpr ⟨hy, hy, hreach.trans hadj'.reachable⟩
  have hex_old : ∃ d ∈ Comp, d ∈ D_old := by
    by_contra hnone
    push Not at hnone
    let m_splice : ℕ → Option ℕ := fun x ↦ if x ∈ Comp then m_old x else m' x
    have hm_splice : H'.toSimpleGraph.IsMatchOn S' m_splice := by
      refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
      · simp only [m_splice] at hxy; split_ifs at hxy with hx
        · exact hm_old.1 x y hxy
        · exact hm'.1 x y hxy
      · simp only [m_splice] at hxy ⊢; split_ifs at hxy with hx
        · have hyComp := hComp_closed x hx y (hm_old.1 x y hxy).2.1 (hm_old.1 x y hxy).2.2
          simp [hyComp, hm_old.2 x y hxy]
        · have hyNot : y ∉ Comp := fun hyC ↦
            hx (hComp_closed y hyC x (hm'.1 x y hxy).1 (hm'.1 x y hxy).2.2.symm)
          simp [hyNot, hm'.2 x y hxy]
    have hlt_matched : matchedOn S' m' < matchedOn S' m_splice := by
      have hsplit : ∀ f : ℕ → Option ℕ,
          matchedOn S' f = matchedOn Comp f + matchedOn (S' \ Comp) f := fun f ↦ by
        simp only [matchedOn_def]
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨fun ⟨hxS, hf⟩ ↦ by by_cases hxC : x ∈ Comp <;> simp [hxS, hxC, hf],
            fun h ↦ h.elim (fun ⟨hxC, hf⟩ ↦ ⟨hComp_sub hxC, hf⟩)
              (fun ⟨⟨hxS, _⟩, hf⟩ ↦ ⟨hxS, hf⟩)⟩
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 (Finset.mem_filter.mp hx1).1
      have hout_eq : matchedOn (S' \ Comp) m_splice = matchedOn (S' \ Comp) m' := by
        simp only [matchedOn_def]; congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_sdiff, m_splice]
        constructor
        · rintro ⟨⟨hxS, hxNot⟩, h⟩; simp only [hxNot, ↓reduceIte] at h; exact ⟨⟨hxS, hxNot⟩, h⟩
        · rintro ⟨⟨hxS, hxNot⟩, h⟩; exact ⟨⟨hxS, hxNot⟩, by simp [hxNot, h]⟩
      have hin_old : matchedOn Comp m_splice = Comp.card := by
        rw [matchedOn_def]
        have hfilt : Comp.filter (fun x ↦ (m_splice x).isSome) = Comp := by
          ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hxC
          simp only [m_splice, hxC, ↓reduceIte]
          by_contra hnot
          have hmn : m_old x = none := Option.not_isSome_iff_eq_none.mp (by simpa using hnot)
          exact hnone x hxC (hunm_in x (hComp_sub hxC) hmn)
        rw [hfilt]
      have hin_m' : matchedOn Comp m' < Comp.card := by
        have hss : Comp.filter (fun x ↦ (m' x).isSome) ⊂ Comp :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h ↦ by
            have := h ▸ hrInComp
            simp [hm'r] at this⟩
        exact Finset.card_lt_card hss
      rw [hsplit m', hsplit m_splice, hout_eq, hin_old]
      omega
    have hle := matchedOn_le_maxMatchedOn hm_splice
    omega
  obtain ⟨d, hdComp, hdOld⟩ := hex_old
  obtain ⟨hdS', _, ⟨w⟩⟩ := Finset.mem_filter.mp hdComp
  have hwalk : ∀ {a b : {x // x ∈ S'}},
      (H'.toSimpleGraph.induce S').Walk a b →
      ∀ u < G.numVerts, repNode blossoms' u = a.1 →
      ∀ u' < G.numVerts, repNode blossoms' u' = b.1 →
      y'.getD u 0 % 2 = y'.getD u' 0 % 2 := by
    intro a b walk
    induction walk with
    | nil =>
      intro u _ hua u' _ hu'a
      exact parity_eq_of_repNode_eq hG hV' hFC' (hua.trans hu'a.symm)
    | @cons a b c hadj q ihw =>
      intro u hu hua u' hu' hu'c
      have hadj' : H'.toSimpleGraph.Adj a.1 b.1 := hadj
      obtain ⟨_, x₁, hx₁, x₂, hx₂, hrx₁, hrx₂, ht⟩ :=
        (adj_contractedTightGraph_iff hG y' blossoms' a.1 b.1).mp hadj'
      have h1 := parity_eq_of_repNode_eq hG hV' hFC' (hua.trans hrx₁.symm)
      have h2 := parity_of_tight_edge hV' ht
      have h3 := ihw x₂ hx₂ hrx₂ u' hu' hu'c
      omega
  have hd_lt : d < G.numVerts := by
    have h1 := List.mem_filter.mp (List.mem_toFinset.mp hdS')
    exact List.mem_range.mp h1.1
  have hd_rep : repNode blossoms' d = d := by
    have h1 := List.mem_filter.mp (List.mem_toFinset.mp hdS')
    exact decide_eq_true_eq.mp h1.2
  have heq := hwalk w v hv rfl d hd_lt hd_rep
  rw [heq]
  exact hpar_old d hd_lt (by rw [hd_rep]; exact hdOld)

/-! ### Unconditional Bit-Size Growth Bound (`maxDualAbs`) -/

private theorem foldl_max_ge_init' (l : List ℕ) (a : ℕ) :
    a ≤ l.foldl (fun acc x ↦ if decide (acc ≤ x) then x else acc) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine le_trans ?_ (ih _)
    split_ifs with h
    · exact decide_eq_true_eq.mp h
    · exact le_rfl

private theorem le_foldl_max_of_mem' {l : List ℕ} {x : ℕ} (hx : x ∈ l) (a : ℕ) :
    x ≤ l.foldl (fun acc y ↦ if decide (acc ≤ y) then y else acc) a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · refine le_trans ?_ (foldl_max_ge_init' ys _)
      split_ifs with h
      · exact le_rfl
      · have : ¬(a ≤ x) := by simpa using h
        omega
    · exact ih hmem _

private theorem foldl_max_le_of_all {l : List ℕ} {a M : ℕ} (ha : a ≤ M)
    (hall : ∀ x ∈ l, x ≤ M) :
    l.foldl (fun acc y ↦ if decide (acc ≤ y) then y else acc) a ≤ M := by
  induction l generalizing a with
  | nil => exact ha
  | cons y ys ih =>
    simp only [List.foldl_cons]
    refine ih ?_ fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
    split_ifs
    · exact hall y (List.mem_cons_self ..)
    · exact ha

/-- Every vertex dual in `st.y` has `natAbs ≤ maxDualAbs st`. -/
theorem getD_natAbs_le_maxDualAbs (st : DualState) (v : ℕ) :
    (st.y.getD v 0).natAbs ≤ maxDualAbs st := by
  by_cases hv : v < st.y.length
  · rw [List.getD_eq_getElem _ _ hv]
    exact le_foldl_max_of_mem'
      (List.mem_append_left _ (List.mem_map.mpr ⟨st.y[v], List.getElem_mem hv, rfl⟩)) 0
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hv)]; simp

/-- Every blossom dual in `st.blossoms` has `natAbs ≤ maxDualAbs st`. -/
theorem blossom_natAbs_le_maxDualAbs {st : DualState} {bz : List ℕ × ℤ} (hbz : bz ∈ st.blossoms) :
    bz.2.natAbs ≤ maxDualAbs st := by
  unfold maxDualAbs; dsimp only
  have hmem : bz.2.natAbs ∈ st.y.map Int.natAbs ++ st.blossoms.map fun b ↦ b.2.natAbs :=
    List.mem_append_right _ (List.mem_map.mpr ⟨bz, hbz, rfl⟩)
  exact le_foldl_max_of_mem' hmem 0

/-- Unconditional single-step growth bound: `max (maxDualAbs (dualStep G st)) (2 * W + 1) ≤ 8 * B`.
Valid on ANY `DualState` (even without `DualInv`). -/
theorem dualStep_maxDualAbs_le (G : WeightedGraph) (st : DualState) :
    max (maxDualAbs (dualStep G st)) (2 * G.maxWeight + 1) ≤
      8 * max (maxDualAbs st) (2 * G.maxWeight + 1) := by
  set B := max (maxDualAbs st) (2 * G.maxWeight + 1)
  have hB1 : maxDualAbs st ≤ B := le_max_left _ _
  have hB2 : 2 * G.maxWeight + 1 ≤ B := le_max_right _ _
  unfold dualStep
  dsimp only
  split_ifs with hdone hD
  · omega
  · have hsame : maxDualAbs { st with done := 1 } = maxDualAbs st := rfl
    rw [hsame]; omega
  · split
    · refine max_le (le_trans ?_ (by omega : B ≤ 8 * B)) (by omega)
      unfold maxDualAbs; dsimp only
      refine foldl_max_le_of_all (Nat.zero_le B) fun x hx ↦ ?_
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1
        have hmem : z.natAbs ∈ st.y.map Int.natAbs ++ st.blossoms.map fun b ↦ b.2.natAbs :=
          List.mem_append_left _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
        exact (le_foldl_max_of_mem' hmem 0).trans hB1
      · obtain ⟨bz, hbz, rfl⟩ := List.mem_map.mp h2
        rcases List.mem_cons.mp hbz with rfl | hbz'
        · simp
        · exact (blossom_natAbs_le_maxDualAbs hbz').trans hB1
    · split
      · refine max_le (le_trans ?_ (by omega : B ≤ 8 * B)) (by omega)
        unfold maxDualAbs; dsimp only
        refine foldl_max_le_of_all (Nat.zero_le B) fun x hx ↦ ?_
        rcases List.mem_append.mp hx with h1 | h2
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1
          have hmem : z.natAbs ∈ st.y.map Int.natAbs ++ st.blossoms.map fun b ↦ b.2.natAbs :=
            List.mem_append_left _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
          exact (le_foldl_max_of_mem' hmem 0).trans hB1
        · obtain ⟨bz, hbz, rfl⟩ := List.mem_map.mp h2
          exact (blossom_natAbs_le_maxDualAbs (List.mem_filter.mp hbz).1).trans hB1
      · split
        · have hsame : maxDualAbs { st with done := 2 } = maxDualAbs st := rfl
          rw [hsame]; omega
        · next delta hmin =>
          obtain ⟨hmem, _⟩ := minIntOption_spec hmin
          have hdelta_abs : delta.natAbs ≤ 3 * B := by
            rcases List.mem_append.mp hmem with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h1
                split_ifs at hu
                · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hu
                  split_ifs at hv
                  · cases hw : G.wEdge u v with
                    | none => rw [hw] at hv; cases hv
                    | some w =>
                      rw [hw] at hv
                      have hdw : delta =
                          halfNonneg (2 * (w : ℤ) - st.y.getD u 0 - st.y.getD v 0) :=
                        List.mem_singleton.mp hv
                      have hwle := WeightedGraph.wEdge_le_maxWeight hw
                      have hyu := getD_natAbs_le_maxDualAbs st u
                      have hyv := getD_natAbs_le_maxDualAbs st v
                      rw [hdw]; unfold halfNonneg; rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
                  · cases hv
                · cases hu
              · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h2
                split_ifs at hu
                · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hu
                  split_ifs at hv
                  · cases hw : G.wEdge u v with
                    | none => rw [hw] at hv; cases hv
                    | some w =>
                      rw [hw] at hv
                      have hdw : delta = 2 * (w : ℤ) - st.y.getD u 0 - st.y.getD v 0 :=
                        List.mem_singleton.mp hv
                      have hwle := WeightedGraph.wEdge_le_maxWeight hw
                      have hyu := getD_natAbs_le_maxDualAbs st u
                      have hyv := getD_natAbs_le_maxDualAbs st v
                      omega
                  · cases hv
                · cases hu
            · obtain ⟨bz, hbz, rfl⟩ := List.mem_map.mp h3
              have hbz' := (List.mem_filter.mp (List.mem_filter.mp hbz).1).1
              have hzl := blossom_natAbs_le_maxDualAbs hbz'
              unfold halfNonneg; rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
          refine max_le (le_trans ?_ (by omega : 7 * B ≤ 8 * B)) (by omega)
          unfold maxDualAbs; dsimp only
          refine foldl_max_le_of_all (Nat.zero_le _) fun x hx ↦ ?_
          rcases List.mem_append.mp hx with h1 | h2
          · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1
            obtain ⟨v, _, rfl⟩ := List.mem_map.mp hz
            have hyv := getD_natAbs_le_maxDualAbs st v
            split_ifs <;> omega
          · obtain ⟨bz', hbz', rfl⟩ := List.mem_map.mp h2
            obtain ⟨bz, hbz, rfl⟩ := List.mem_map.mp hbz'
            have hzb := blossom_natAbs_le_maxDualAbs hbz
            split_ifs <;> (try dsimp only) <;> omega

/-! ### Semantic API Lemmas and Step Shape Bounds -/

theorem initDualState_y (G : WeightedGraph) :
    (initDualState G).y = List.replicate G.numVerts 0 := rfl

theorem initDualState_blossoms (G : WeightedGraph) :
    (initDualState G).blossoms = [] := rfl

theorem initDualState_done (G : WeightedGraph) :
    (initDualState G).done = 0 := rfl

theorem maxDualAbs_initDualState (G : WeightedGraph) : maxDualAbs (initDualState G) = 0 := by
  unfold maxDualAbs initDualState; dsimp only
  rw [List.map_nil, List.append_nil, List.map_replicate]
  suffices ∀ n : ℕ, (List.replicate n (0 : ℕ)).foldl
      (fun acc x ↦ if decide (acc ≤ x) then x else acc) 0 = 0 from this _
  intro n; induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.foldl_cons, Nat.le_refl, decide_true, ↓reduceIte, ih]

theorem subBlossoms_eq_filter (bl : List (List ℕ × ℤ)) (B : List ℕ) :
    subBlossoms bl B = bl.filter fun bz ↦ isProperSubList bz.1 B := rfl

theorem mem_blossomChildrenGraph_vertices_iff {G : WeightedGraph} {y : List ℤ}
    {bl : List (List ℕ × ℤ)} {B : List ℕ} {v : ℕ} :
    v ∈ (blossomChildrenGraph G y bl B).vertices ↔
      v < G.numVerts ∧ v ∈ B ∧ repNode (subBlossoms bl B) v = v := by
  simp only [blossomChildrenGraph, List.mem_filter, List.mem_range, Bool.and_eq_true,
    List.contains_iff_mem, decide_eq_true_eq]

theorem blossomChildrenGraph_congr {G : WeightedGraph} {y₁ y₂ : List ℤ}
    {bl₁ bl₂ : List (List ℕ × ℤ)} {B : List ℕ}
    (hsubs : subBlossoms bl₁ B = subBlossoms bl₂ B)
    (htight : ∀ u v, isTightEdge G y₁ bl₁ u v = isTightEdge G y₂ bl₂ u v) :
    blossomChildrenGraph G y₁ bl₁ B = blossomChildrenGraph G y₂ bl₂ B := by
  unfold blossomChildrenGraph
  simp only [hsubs, htight]

theorem blossomChildrenGraph_congr_rep {G : WeightedGraph} {y₁ y₂ : List ℤ}
    {bl₁ bl₂ : List (List ℕ × ℤ)} {B : List ℕ}
    (hrep : ∀ v, repNode (subBlossoms bl₁ B) v = repNode (subBlossoms bl₂ B) v)
    (htight : ∀ u ∈ B, ∀ v ∈ B, isTightEdge G y₁ bl₁ u v = isTightEdge G y₂ bl₂ u v) :
    blossomChildrenGraph G y₁ bl₁ B = blossomChildrenGraph G y₂ bl₂ B := by
  unfold blossomChildrenGraph
  dsimp only
  congr 1
  · exact List.filter_congr fun v _ ↦ by rw [hrep]
  · refine List.flatMap_congr fun u hu ↦ ?_
    have hfilt : (B.filter fun v ↦
        decide (repNode (subBlossoms bl₁ B) u ≠ repNode (subBlossoms bl₁ B) v) &&
          isTightEdge G y₁ bl₁ u v) =
      (B.filter fun v ↦
        decide (repNode (subBlossoms bl₂ B) u ≠ repNode (subBlossoms bl₂ B) v) &&
          isTightEdge G y₂ bl₂ u v) :=
      List.filter_congr fun v hv ↦ by simp only [hrep, htight u hu v hv]
    rw [hfilt]
    exact List.map_congr_left fun v _ ↦ by simp only [hrep]

theorem dualDeficiency_eq (G : WeightedGraph) (st : DualState) :
    dualDeficiency G st =
      (contractedTightGraph G st.y st.blossoms).vertices.toFinset.card -
        (contractedTightGraph G st.y st.blossoms).toSimpleGraph.maxMatchedOn
          (contractedTightGraph G st.y st.blossoms).vertices.toFinset := rfl

theorem numVD_eq (G : WeightedGraph) (st : DualState) :
    numVD G st = ((List.range G.numVerts).filter fun v ↦
      (computeD (contractedTightGraph G st.y st.blossoms)).contains
        (repNode st.blossoms v)).length := rfl

theorem numNonDBlossoms_eq (G : WeightedGraph) (st : DualState) :
    numNonDBlossoms G st = (st.blossoms.filter fun bz ↦
      !(bz.1.all fun v ↦
        (computeD (contractedTightGraph G st.y st.blossoms)).contains
          (repNode st.blossoms v))).length := rfl

theorem zeroABlossomBit_eq (G : WeightedGraph) (st : DualState) :
    zeroABlossomBit G st =
      if (outermostBlossoms st.blossoms).any fun bz ↦
          (computeA (contractedTightGraph G st.y st.blossoms)
            (computeD (contractedTightGraph G st.y st.blossoms))).contains (bz.1.headD 0) &&
            decide (bz.2 = 0) then 1 else 0 := rfl

theorem zeroABlossomBit_le_one (G : WeightedGraph) (st : DualState) :
    zeroABlossomBit G st ≤ 1 := by
  unfold zeroABlossomBit; dsimp only; split_ifs <;> omega

theorem potentialPsi_eq (G : WeightedGraph) (st : DualState) :
    potentialPsi G st =
      2 * ((2 * numVD G st - (computeD (contractedTightGraph G st.y st.blossoms)).length) +
        (G.numVerts - numNonDBlossoms G st)) + zeroABlossomBit G st := rfl

theorem dualStepBound_eq (N : ℕ) : dualStepBound N = (N + 1) * (6 * N + 2) + 1 := rfl

/-- Once `st.done ≠ 0`, `dualStep G st = st`. -/
theorem dualStep_of_done_ne_zero (G : WeightedGraph) {st : DualState} (h : st.done ≠ 0) :
    dualStep G st = st := by
  unfold dualStep; dsimp only; split_ifs; rfl

theorem dualStep_of_done_zero_empty (G : WeightedGraph) {st : DualState} (h0 : st.done = 0)
    (hD : (computeD (contractedTightGraph G st.y st.blossoms)).isEmpty = true) :
    dualStep G st = { st with done := 1 } := by
  unfold dualStep; dsimp only
  simp only [h0, hD, ne_eq, not_true_eq_false, ↓reduceIte]

theorem dualStep_of_find_comp (G : WeightedGraph) {st : DualState} (h0 : st.done = 0)
    (hD : (computeD (contractedTightGraph G st.y st.blossoms)).isEmpty = false)
    {K : List ℕ}
    (hfind : (computeDComps (contractedTightGraph G st.y st.blossoms)
      (computeD (contractedTightGraph G st.y st.blossoms))).find?
      (fun K ↦ decide (1 < K.length)) = some K) :
    dualStep G st = { st with blossoms :=
      ((List.range G.numVerts).filter fun v ↦ K.contains (repNode st.blossoms v), 0) ::
        st.blossoms } := by
  unfold dualStep; dsimp only
  simp only [h0, hD, hfind, ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]

theorem dualStep_of_find_zeroA (G : WeightedGraph) {st : DualState} (h0 : st.done = 0)
    (hD : (computeD (contractedTightGraph G st.y st.blossoms)).isEmpty = false)
    (hsing : (computeDComps (contractedTightGraph G st.y st.blossoms)
      (computeD (contractedTightGraph G st.y st.blossoms))).find?
      (fun K ↦ decide (1 < K.length)) = none)
    {bz : List ℕ × ℤ}
    (hfind : (outermostBlossoms st.blossoms).find? (fun bz ↦
      (computeA (contractedTightGraph G st.y st.blossoms)
        (computeD (contractedTightGraph G st.y st.blossoms))).contains (bz.1.headD 0) &&
        decide (bz.2 = 0)) = some bz) :
    dualStep G st = { st with blossoms := st.blossoms.filter fun bz' ↦ decide (bz'.1 ≠ bz.1) } := by
  unfold dualStep; dsimp only
  simp only [h0, hD, hsing, hfind, ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]

/-- Candidate step-size list for Op3 in `dualStep`. -/
@[expose] def dualStepOp3Cands (G : WeightedGraph) (st : DualState) : List ℤ :=
  let H := contractedTightGraph G st.y st.blossoms
  let D := computeD H
  let A := computeA H D
  let outs := outermostBlossoms st.blossoms
  let cands1 := (List.range G.numVerts).flatMap fun u ↦
    if D.contains (repNode st.blossoms u) then
      (List.range G.numVerts).flatMap fun v ↦
        if decide (repNode st.blossoms u ≠ repNode st.blossoms v) &&
            D.contains (repNode st.blossoms v) then
          match G.wEdge u v with
          | none => []
          | some w => [halfNonneg ((2 * (w : ℤ)) - st.y.getD u 0 - st.y.getD v 0)]
        else []
    else []
  let cands2 := (List.range G.numVerts).flatMap fun u ↦
    if D.contains (repNode st.blossoms u) then
      (List.range G.numVerts).flatMap fun v ↦
        if !D.contains (repNode st.blossoms v) && !A.contains (repNode st.blossoms v) then
          match G.wEdge u v with
          | none => []
          | some w => [(2 * (w : ℤ)) - st.y.getD u 0 - st.y.getD v 0]
        else []
    else []
  let cands3 := (outs.filter fun bz ↦ A.contains (bz.1.headD 0)).map fun bz ↦ halfNonneg bz.2
  cands1 ++ cands2 ++ cands3

theorem mem_dualStepOp3Cands_cands1 {G : WeightedGraph} {st : DualState}
    {u v w : ℕ} (hu : u < G.numVerts) (hv : v < G.numVerts) (hw : G.wEdge u v = some w)
    (huD : repNode st.blossoms u ∈ computeD (contractedTightGraph G st.y st.blossoms))
    (hvD : repNode st.blossoms v ∈ computeD (contractedTightGraph G st.y st.blossoms))
    (hne : repNode st.blossoms u ≠ repNode st.blossoms v) :
    halfNonneg ((2 * (w : ℤ)) - st.y.getD u 0 - st.y.getD v 0) ∈ dualStepOp3Cands G st := by
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  refine List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu, ?_⟩
  simp only [List.contains_iff_mem.mpr huD, ↓reduceIte]
  refine List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, ?_⟩
  simp only [decide_eq_true hne, List.contains_iff_mem.mpr hvD, Bool.true_and, ↓reduceIte, hw]
  exact List.mem_singleton_self _

theorem mem_dualStepOp3Cands_cands2 {G : WeightedGraph} {st : DualState}
    {u v w : ℕ} (hu : u < G.numVerts) (hv : v < G.numVerts) (hw : G.wEdge u v = some w)
    (huD : repNode st.blossoms u ∈ computeD (contractedTightGraph G st.y st.blossoms))
    (hvD : repNode st.blossoms v ∉ computeD (contractedTightGraph G st.y st.blossoms))
    (hvA : repNode st.blossoms v ∉ computeA (contractedTightGraph G st.y st.blossoms)
      (computeD (contractedTightGraph G st.y st.blossoms))) :
    (2 * (w : ℤ)) - st.y.getD u 0 - st.y.getD v 0 ∈ dualStepOp3Cands G st := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu, ?_⟩
  simp only [List.contains_iff_mem.mpr huD, ↓reduceIte]
  refine List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, ?_⟩
  have hnd : (computeD (contractedTightGraph G st.y st.blossoms)).contains
      (repNode st.blossoms v) = false :=
    Bool.eq_false_iff.mpr fun h ↦ hvD (List.contains_iff_mem.mp h)
  have hna : (computeA (contractedTightGraph G st.y st.blossoms)
      (computeD (contractedTightGraph G st.y st.blossoms))).contains
      (repNode st.blossoms v) = false :=
    Bool.eq_false_iff.mpr fun h ↦ hvA (List.contains_iff_mem.mp h)
  simp only [hnd, hna, Bool.not_false, Bool.true_and, ↓reduceIte, hw]
  exact List.mem_singleton_self _

theorem mem_dualStepOp3Cands_cands3 {G : WeightedGraph} {st : DualState}
    {bz : List ℕ × ℤ} (hbz : bz ∈ outermostBlossoms st.blossoms)
    (hA : bz.1.headD 0 ∈ computeA (contractedTightGraph G st.y st.blossoms)
      (computeD (contractedTightGraph G st.y st.blossoms))) :
    halfNonneg bz.2 ∈ dualStepOp3Cands G st :=
  List.mem_append_right _ (List.mem_map.mpr ⟨bz,
    List.mem_filter.mpr ⟨hbz, List.contains_iff_mem.mpr hA⟩, rfl⟩)

theorem dualStep_of_min_none (G : WeightedGraph) {st : DualState} (h0 : st.done = 0)
    (hD : (computeD (contractedTightGraph G st.y st.blossoms)).isEmpty = false)
    (hsing : (computeDComps (contractedTightGraph G st.y st.blossoms)
      (computeD (contractedTightGraph G st.y st.blossoms))).find?
      (fun K ↦ decide (1 < K.length)) = none)
    (hno0 : (outermostBlossoms st.blossoms).find? (fun bz ↦
      (computeA (contractedTightGraph G st.y st.blossoms)
        (computeD (contractedTightGraph G st.y st.blossoms))).contains (bz.1.headD 0) &&
        decide (bz.2 = 0)) = none)
    (hmin : minIntOption (dualStepOp3Cands G st) = none) :
    dualStep G st = { st with done := 2 } := by
  unfold dualStep; dsimp only
  simp only [h0, hD, hsing, hno0, ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]
  change (match minIntOption (dualStepOp3Cands G st) with | none => _ | some _ => _) = _
  rw [hmin]

theorem dualStep_of_min_some (G : WeightedGraph) {st : DualState} (h0 : st.done = 0)
    (hD : (computeD (contractedTightGraph G st.y st.blossoms)).isEmpty = false)
    (hsing : (computeDComps (contractedTightGraph G st.y st.blossoms)
      (computeD (contractedTightGraph G st.y st.blossoms))).find?
      (fun K ↦ decide (1 < K.length)) = none)
    (hno0 : (outermostBlossoms st.blossoms).find? (fun bz ↦
      (computeA (contractedTightGraph G st.y st.blossoms)
        (computeD (contractedTightGraph G st.y st.blossoms))).contains (bz.1.headD 0) &&
        decide (bz.2 = 0)) = none)
    {delta : ℤ} (hmin : minIntOption (dualStepOp3Cands G st) = some delta) :
    dualStep G st =
      let H := contractedTightGraph G st.y st.blossoms
      let D := computeD H
      let A := computeA H D
      let outs := outermostBlossoms st.blossoms
      { y := (List.range G.numVerts).map fun v ↦
          let r := repNode st.blossoms v
          if D.contains r then st.y.getD v 0 + delta
          else if A.contains r then st.y.getD v 0 - delta
          else st.y.getD v 0,
        blossoms := st.blossoms.map fun bz ↦
          if outs.contains bz then
            let r := bz.1.headD 0
            if D.contains r then (bz.1, bz.2 + 2 * delta)
            else if A.contains r then (bz.1, bz.2 - 2 * delta)
            else bz
          else bz,
        done := 0 } := by
  unfold dualStep; dsimp only
  simp only [h0, hD, hsing, hno0, ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]
  change (match minIntOption (dualStepOp3Cands G st) with | none => _ | some _ => _) = _
  rw [hmin]

/-- Unconditional structural shape bound preserved by `dualStep G` (even on invalid inputs). -/
theorem dualStep_shape (G : WeightedGraph) {st : DualState}
    (hy : st.y.length ≤ G.numVerts)
    (hbl : ∀ bz ∈ st.blossoms, bz.1.length ≤ G.numVerts ∧ ∀ v ∈ bz.1, v < G.numVerts)
    (hd : st.done ≤ 2) :
    (dualStep G st).y.length ≤ G.numVerts ∧
    (dualStep G st).blossoms.length ≤ st.blossoms.length + 1 ∧
    (∀ bz ∈ (dualStep G st).blossoms, bz.1.length ≤ G.numVerts ∧ ∀ v ∈ bz.1, v < G.numVerts) ∧
    (dualStep G st).done ≤ 2 := by
  unfold dualStep; dsimp only
  split_ifs with hdone hD
  · exact ⟨hy, Nat.le_succ _, hbl, hd⟩
  · exact ⟨hy, Nat.le_succ _, hbl, by dsimp only; omega⟩
  · split
    · next K _ =>
      refine ⟨hy, by simp, fun bz hbz ↦ ?_, hd⟩
      rcases List.mem_cons.mp hbz with rfl | hbz'
      · exact ⟨(List.length_filter_le _ _).trans (by simp),
          fun v hv ↦ List.mem_range.mp (List.mem_filter.mp hv).1⟩
      · exact hbl bz hbz'
    · split
      · refine ⟨hy, (List.length_filter_le _ _).trans (Nat.le_succ _),
          fun bz hbz ↦ hbl bz (List.mem_filter.mp hbz).1, hd⟩
      · split
        · exact ⟨hy, Nat.le_succ _, hbl, by dsimp only; omega⟩
        · next delta _ =>
          refine ⟨by simp, by simp, fun bz hbz ↦ ?_, by dsimp only; omega⟩
          obtain ⟨bz₀, hbz₀, rfl⟩ := List.mem_map.mp hbz
          have hfst : (if (outermostBlossoms st.blossoms).contains bz₀ then
            if (computeD (contractedTightGraph G st.y st.blossoms)).contains (bz₀.1.headD 0) then
              (bz₀.1, bz₀.2 + 2 * delta)
            else if (computeA (contractedTightGraph G st.y st.blossoms)
                (computeD (contractedTightGraph G st.y st.blossoms))).contains (bz₀.1.headD 0) then
              (bz₀.1, bz₀.2 - 2 * delta)
            else bz₀ else bz₀).1 = bz₀.1 := by split_ifs <;> rfl
          rw [hfst]; exact hbl bz₀ hbz₀

end Papers.arxiv_2208_06847
