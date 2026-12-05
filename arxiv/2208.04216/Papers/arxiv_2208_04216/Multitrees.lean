module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramtin Afshar, Michael T. Goodrich, "Exact
   Learning of Multitrees and Almost-Trees Using Path Queries", arXiv:2208.04216,
   https://arxiv.org/abs/2208.04216. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2208_04216.SpanningTree
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel Learning of Multitrees (`thm:multitree`)

This module formalizes Section 4.1 (**Theorem `thm:multitree`, `main.tex:584-605`**) of Afshar and
Goodrich (`arXiv:2208.04216`): exact learning of degree-`d` multitrees with `a` roots using
`O(a n log n)` path queries in `O(a log n)` parallel rounds with high probability.

## Main definitions

- `reverseParAlg`: reverses all path queries in a `ParQueryAlg (V × V) α`.
- `liftEdges`: lifts edges of a digraph on a subset `D ⊆ V` into `List (V × V)`.
- `learnMultitreeAlg`: randomized parallel multitree learner (`main.tex:588-594`).

## Main results

- `eq_of_le_arborescence`: any spanning arborescence of an arborescence equals it.
- `thm_multitree`: **Theorem `thm:multitree` (`main.tex:599-605`)**.
-/

public section

namespace Papers.arxiv_2208_04216

open scoped ENNReal

/-! ## Shared Helpers: Reversing Oracles and Arborescence Equality -/

section SharedHelpers

variable {V : Type}

/-- Reverse every path query `(u, v) ↦ (v, u)` in a parallel-round query algorithm. -/
def reverseParAlg {α : Type*} : ParQueryAlg (V × V) α → ParQueryAlg (V × V) α
  | .ret a => .ret a
  | .round batch cont =>
      .round (batch.map fun p => (p.2, p.1)) fun ans => reverseParAlg (cont ans)

theorem pathQuery_reverse (G : Digraph V) (u v : V) :
    pathQuery (reverseDigraph G) u v = pathQuery G v u := by
  rw [pathQuery_eq_iff]
  exact Relation.reflTransGen_swap

theorem eval_reverseParAlg (G : Digraph V) {α : Type*} (p : ParQueryAlg (V × V) α) :
    ParQueryAlg.eval (pairPathOracle G) (reverseParAlg p) =
      ParQueryAlg.eval (pairPathOracle (reverseDigraph G)) p := by
  induction p with
  | ret a => simp [reverseParAlg]
  | round batch cont ih =>
    simp only [reverseParAlg, ParQueryAlg.eval_round, List.map_map]
    have hmap : batch.map ((pairPathOracle G) ∘ fun p : V × V => (p.2, p.1)) =
        batch.map (pairPathOracle (reverseDigraph G)) := by
      refine List.map_congr_left fun e _ => ?_
      exact (pathQuery_reverse G e.1 e.2).symm
    rw [hmap]
    exact ih _

theorem numQueries_reverseParAlg {α : Type*} (oracle : V × V → Bool)
    (p : ParQueryAlg (V × V) α) :
    ParQueryAlg.numQueries oracle (reverseParAlg p) =
      ParQueryAlg.numQueries (fun e => oracle (e.2, e.1)) p := by
  induction p with
  | ret a => simp [reverseParAlg]
  | round batch cont ih =>
    simp only [reverseParAlg, ParQueryAlg.numQueries_round, List.length_map, List.map_map]
    exact congrArg (batch.length + ·) (ih _)

theorem numRounds_reverseParAlg {α : Type*} (oracle : V × V → Bool)
    (p : ParQueryAlg (V × V) α) :
    ParQueryAlg.numRounds oracle (reverseParAlg p) =
      ParQueryAlg.numRounds (fun e => oracle (e.2, e.1)) p := by
  induction p with
  | ret a => simp [reverseParAlg]
  | round batch cont ih =>
    simp only [reverseParAlg, ParQueryAlg.numRounds_round, List.map_map]
    exact congrArg (1 + ·) (ih _)

/-- Any spanning arborescence `T₁ ≤ T₂` of an arborescence `T₂` with the same root equals `T₂`. -/
theorem eq_of_le_arborescence [Finite V] {T₁ T₂ : Digraph V} {r : V}
    (hle : T₁ ≤ T₂) (h₁ : IsArborescence T₁ r) (h₂ : IsArborescence T₂ r) :
    T₁ = T₂ := by
  ext u v
  constructor
  · exact fun h => hle h
  · intro huv
    have hvr : v ≠ r := fun h => (h₂.root_unique r).mpr rfl u (h ▸ huv)
    obtain ⟨u₁, hu₁, -⟩ := h₁.existsUnique_parent hvr
    have hu₁₂ : T₂.Adj u₁ v := hle hu₁
    have hEq : u₁ = u := (h₂.existsUnique_parent hvr).unique hu₁₂ huv
    exact hEq ▸ hu₁

/-- Maximum degree is unchanged by reversing all edges. -/
theorem MaxDegreeLe.reverse [Fintype V] {G : Digraph V} {d : ℕ} (hdeg : MaxDegreeLe G d) :
    MaxDegreeLe (reverseDigraph G) d := by
  intro v
  classical
  have hin : inDegree (reverseDigraph G) v = outDegree G v := by
    rw [inDegree_eq_card_parents, outDegree_eq_card_children]
    congr 1; ext u; simp [mem_parents, mem_children, reverseDigraph_adj]
  have hout : outDegree (reverseDigraph G) v = inDegree G v := by
    rw [outDegree_eq_card_children, inDegree_eq_card_parents]
    congr 1; ext u; simp [mem_parents, mem_children, reverseDigraph_adj]
  rw [hin, hout, Nat.add_comm]
  exact hdeg v

/-- In a finite DAG, `ancestors G v` equals `descendants (reverseDigraph G) v`. -/
theorem ancestors_eq_descendants_reverse [Fintype V] (G : Digraph V) (v : V) :
    ancestors G v = descendants (reverseDigraph G) v := by
  ext u
  simp only [mem_ancestors, mem_descendants]
  exact Relation.reflTransGen_swap

/-- Every `descendants G w` is path-faithful in `G`. -/
theorem isPathFaithful_descendants [Fintype V] (G : Digraph V) (w : V) :
    IsPathFaithful G (descendants G w) := fun x y =>
  split_descendants_pathQuery_eq x y

/-- Every `ancestors G v` is path-faithful in `reverseDigraph G`. -/
theorem isPathFaithful_ancestors_reverse [Fintype V] (G : Digraph V) (v : V) :
    IsPathFaithful (reverseDigraph G) (ancestors G v) := by
  rw [ancestors_eq_descendants_reverse]
  exact isPathFaithful_descendants (reverseDigraph G) v

end SharedHelpers

/-! ## Section 4.1: Parallel Learning of Multitrees (`thm:multitree`) -/

section MultitreeLearning

variable {V : Type}

/-- One iteration tape for Algorithm 4.1 (`main.tex:588-594`): an independent `SyncIterTape` for
every nonempty subset `U ⊆ V` for the reverse tree (`A(v)`) and one for the forward tree (`D(r)`).
-/
abbrev MultiStepTape (V : Type) (d T : ℕ) :=
  (∀ U : {S : Finset V // S.Nonempty}, SyncIterTape U.1 d T) ×
  (∀ U : {S : Finset V // S.Nonempty}, SyncIterTape U.1 d T)

/-- `k`-iteration tape for multitree learning with explicit inductive constructors. -/
inductive MultiIterTape (V : Type) (d T : ℕ) : ℕ → Type
  | nil : MultiIterTape V d T 0
  | cons {k : ℕ} : MultiStepTape V d T → MultiIterTape V d T k → MultiIterTape V d T (k + 1)

private theorem finite_shrinkTape_local {W : Type} [Finite W] {m : ℕ} :
    ∀ T : ℕ, Finite (ShrinkTape W m T)
  | 0 => inferInstanceAs (Finite PUnit)
  | T + 1 =>
      let _ := finite_shrinkTape_local (W := W) (m := m) T
      inferInstanceAs (Finite (StepTape W m × ShrinkTape W m T))

private theorem finite_syncIterTape {W : Type} [Finite W] {d : ℕ} :
    ∀ T : ℕ, Finite (SyncIterTape W d T)
  | 0 => inferInstanceAs (Finite PUnit)
  | T + 1 =>
      let _ : ∀ U : {S : Finset W // S.Nonempty}, Finite (CompStepTape W d U) := fun U =>
        let _ := finite_shrinkTape_local (W := U.1) (m := spanM U.1.card) 5
        inferInstance
      let _ := finite_syncIterTape (W := W) (d := d) T
      inferInstanceAs (Finite (SyncStepTape W d × SyncIterTape W d T))

/-- Distribution of one multitree-iteration tape. -/
noncomputable def multiStepTapePMF (V : Type) [Fintype V] (d T : ℕ) :
    PMF (MultiStepTape V d T) :=
  let _ : ∀ U : {S : Finset V // S.Nonempty}, Finite (SyncIterTape U.1 d T) := fun _U =>
    finite_syncIterTape T
  let μAll : PMF (∀ U : {S : Finset V // S.Nonempty}, SyncIterTape U.1 d T) :=
    Cslib.Probability.PMF.pi fun U => syncIterTapePMF U.1 d T
  μAll.bind fun ωRev => μAll.map fun ωFwd => (ωRev, ωFwd)

/-- Distribution of a `k`-iteration multitree tape. -/
noncomputable def multiIterTapePMF (V : Type) [Fintype V] (d T : ℕ) :
    (k : ℕ) → PMF (MultiIterTape V d T k)
  | 0 => PMF.pure .nil
  | k + 1 =>
      (multiStepTapePMF V d T).bind fun ω₀ =>
        (multiIterTapePMF V d T k).map fun ωs => .cons ω₀ ωs

/-- Extract a sink (leaf) of a digraph `H` on a finite subset `A ⊆ V`, or return `fallback`. -/
private noncomputable def pickSink (A : Finset V) (H : Digraph A) (fallback : V) :
    V := by
  classical
  exact match A.attach.toList.find? fun x => decide (∀ y : A, ¬H.Adj x y) with
    | some x => x.1
    | none => fallback

/-- Collect all directed edges of `H : Digraph D` lifted back into `V × V`. -/
noncomputable def liftEdges (D : Finset V) (H : Digraph D) :
    List (V × V) := by
  classical
  exact (D.attach.toList.flatMap fun u =>
    D.attach.toList.filterMap fun v => if H.Adj u v then some (u.1, v.1) else none)

theorem mem_liftEdges_iff (D : Finset V) (H : Digraph D) (u v : V) :
    (u, v) ∈ liftEdges D H ↔ ∃ (hu : u ∈ D) (hv : v ∈ D), H.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  unfold liftEdges
  simp only [List.mem_flatMap, List.mem_filterMap, Finset.mem_toList, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨a, b, hb⟩
    split_ifs at hb with hadj
    rcases Prod.mk.inj (Option.some.inj hb) with ⟨rfl, rfl⟩
    exact ⟨a.2, b.2, hadj⟩
  · rintro ⟨hu, hv, hadj⟩
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, by simp [hadj]⟩

private theorem mem_nonempty {S : Finset V} {x : V} (hx : x ∈ S) : S.Nonempty := ⟨x, hx⟩

/-- Deterministic `fuel`-iteration body of the multitree learning algorithm (`main.tex:588-594`),
maintaining candidate root set `R` and accumulated edges `acc`. -/
noncomputable def learnMultitreeLoop [Fintype V] [DecidableEq V] (d g T : ℕ) :
    (fuel : ℕ) → MultiIterTape V d T fuel → Finset V → List (V × V) →
      ParQueryAlg (V × V) (List (V × V))
  | 0, _, _, acc => .ret acc
  | fuel + 1, .cons ω₀ ωs, R, acc =>
      match R.toList with
      | [] => .ret acc
      | v :: _ =>
          (queryAncestorsIn Finset.univ v).bind fun A =>
            if hvA : v ∈ A then
              (reverseParAlg (liftSubtype (U := A)
                (learnSpanningTreeDet d 1 g T ⟨v, hvA⟩ (ω₀.1 ⟨A, mem_nonempty hvA⟩)))).bind
                fun Trev =>
                let r := pickSink A Trev v
                (queryDescendantsIn Finset.univ r).bind fun D =>
                  if hrD : r ∈ D then
                    (liftSubtype (U := D)
                      (learnSpanningTreeDet d 1 g T ⟨r, hrD⟩ (ω₀.2 ⟨D, mem_nonempty hrD⟩))).bind
                      fun Tfwd =>
                      learnMultitreeLoop d g T fuel ωs (R \ D) (acc ++ liftEdges D Tfwd)
                  else
                    learnMultitreeLoop d g T fuel ωs (R.erase v) acc
            else
              learnMultitreeLoop d g T fuel ωs (R.erase v) acc

/-- Full deterministic body of the multitree learner on a pre-sampled `|V|`-step tape. -/
noncomputable def learnMultitreeDet [Fintype V] [DecidableEq V] (d : ℕ)
    (ω : MultiIterTape V d (spanNumSteps d 3 (Fintype.card V)) (Fintype.card V)) :
    ParQueryAlg (V × V) (Digraph V) :=
  let g := spanBaseThreshold 1 d
  let T := spanNumSteps d 3 (Fintype.card V)
  (learnMultitreeLoop d g T (Fintype.card V) ω Finset.univ []).map edgeListDigraph

/-- Randomized parallel multitree learning algorithm (`main.tex:588-594`, **Theorem
`thm:multitree`**). -/
noncomputable def learnMultitreeAlg [Fintype V] [DecidableEq V] (d : ℕ) :
    RandParAlg (V × V) (Digraph V) :=
  let T := spanNumSteps d 3 (Fintype.card V)
  (multiIterTapePMF V d T (Fintype.card V)).map (learnMultitreeDet d)

/-- Upward-closed set with no remaining roots is empty. -/
private theorem eq_empty_of_upward_closed_no_roots [Fintype V] [DecidableEq V] {G : Digraph V}
    (hDAG : IsDAG G) {R : Finset V} (hclosed : ∀ x ∈ R, ∀ u : V, G.Adj u x → u ∈ R)
    (hno : (R ∩ rootSet G).card = 0) : R = ∅ := by
  by_contra hne
  obtain ⟨v, hvR⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨r, hr, hreach⟩ := hDAG.exists_root_ancestor v
  have hrR : r ∈ R := by
    have haux : ∀ {a b : V}, Relation.ReflTransGen G.Adj a b → b ∈ R → a ∈ R := by
      intro a b hab
      induction hab with
      | refl => intro h; exact h
      | tail _ hbc ih => intro hc; exact ih (hclosed _ hc _ hbc)
    exact haux hreach hvR
  have hmem : r ∈ R ∩ rootSet G :=
    Finset.mem_inter.mpr ⟨hrR, mem_rootSet.mpr hr⟩
  have hpos : 0 < (R ∩ rootSet G).card := Finset.card_pos.mpr ⟨r, hmem⟩
  omega

/-- Induced subgraph on `ancestors G v` in `reverseDigraph G` is an arborescence rooted at `v`. -/
private theorem induced_ancestors_reverse_isArborescence [Fintype V] {G : Digraph V}
    (hMT : IsMultitree G) (v : V) :
    IsArborescence (inducedDigraph (reverseDigraph G) (ancestors G v))
      ⟨v, mem_ancestors.mpr .refl⟩ := by
  have hgen : ∀ (S : Finset V) (hv : v ∈ S), S = descendants (reverseDigraph G) v →
      IsArborescence (inducedDigraph (reverseDigraph G) S) ⟨v, hv⟩ := by
    rintro _ hv rfl
    exact hMT.reverse.induced_descendants_isArborescence v
  exact hgen (ancestors G v) (mem_ancestors.mpr .refl) (ancestors_eq_descendants_reverse G v)

/-- On a 1-vertex rooted DAG, `learnSpanningTreeDet` with `1 ≤ m` and `1 ≤ g` outputs `H`. -/
private theorem learnSpanningTreeDet_card_one_eq {W : Type} [Fintype W] [DecidableEq W]
    {H : Digraph W} {r : W} {d g : ℕ} (hcard : Fintype.card W = 1) (hg : 1 ≤ g)
    (hH : IsRootedDAG H r) {m : ℕ} (hm : 1 ≤ m) (ω : SyncIterTape W d m) :
    ParQueryAlg.eval (pairPathOracle H) (learnSpanningTreeDet d 1 g m r ω) = H := by
  have haux : ∀ (k : ℕ) (ω' : SyncIterTape W d k),
      (ParQueryAlg.eval (pairPathOracle H) (iterSyncDet d 1 g k ω' ([], []))).2 = [] := by
    intro k
    induction k with
    | zero => intro _; rw [eval_iterSyncDet_zero]
    | succ k ihk =>
      rintro ⟨w0, ws⟩
      rw [eval_iterSyncDet_succ, eval_stepAllDet]
      simp only [List.map_nil, List.flatMap_nil, List.append_nil]
      exact ihk ws
  have hnil : (ParQueryAlg.eval (pairPathOracle H)
      (iterSyncDet d 1 g m ω ([(Finset.univ, r)], []))).2 = [] := by
    cases m with
    | zero => omega
    | succ m' =>
      rcases ω with ⟨w0, ws⟩
      rw [eval_iterSyncDet_succ]
      have h1st : ParQueryAlg.eval (pairPathOracle H)
          (stepAllDet d 1 g w0 ([(Finset.univ, r)], [])) = ([], []) := by
        rw [eval_stepAllDet]
        have hle : (Finset.univ : Finset W).card ≤ g := by rw [Finset.card_univ]; omega
        simp only [List.map_cons, List.map_nil,
          eval_stepCompDet_of_le (d := d) (c := 1) (g := g) _ w0 (Finset.univ, r) hle,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
        congr 1
        have hdag_univ : IsDAG (inducedDigraph H Finset.univ) := by
          have htr : ∀ {a b : (Finset.univ : Finset W)},
              Relation.TransGen (inducedDigraph H Finset.univ).Adj a b →
              Relation.TransGen H.Adj a.1 b.1 := by
            intro a b hab
            induction hab with
            | single h => exact .single h
            | tail _ h ih => exact ih.tail h
          exact ⟨fun x hx => hH.isDAG.irrefl x.1 (htr hx)⟩
        have hroot_univ : IsRootedDAG (inducedDigraph H Finset.univ) ⟨r, Finset.mem_univ r⟩ :=
          ⟨hdag_univ, fun x => by
            have hx : x = ⟨r, Finset.mem_univ r⟩ :=
              Subtype.ext (Fintype.card_le_one_iff.mp (by omega) _ _)
            subst hx
            exact ⟨fun _ => rfl, fun _ y hy => hH.isDAG.not_adj_self r
              ((Fintype.card_le_one_iff.mp (by omega) y.1 r) ▸ hy)⟩⟩
        have hbf := (eval_bruteForceArborescence_spec (Finset.mem_univ r)
          (isPathFaithful_univ _) hroot_univ).1
        cases hres : ParQueryAlg.eval (pairPathOracle H)
            (bruteForceArborescence Finset.univ r) with
        | nil => rfl
        | cons e es =>
          exfalso
          have := (hbf e (hres ▸ List.mem_cons_self)).2.2
          exact this (Fintype.card_le_one_iff.mp (by omega) _ _)
      rw [h1st]
      exact haux m' ws
  ext x y
  have hxy : x = y := Fintype.card_le_one_iff.mp (by omega) x y
  subst hxy
  constructor
  · intro hadj
    rw [eval_learnSpanningTreeDet, hnil] at hadj
    simp [edgeListDigraph_adj] at hadj
  · intro hadj
    exact absurd hadj (hH.isDAG.not_adj_self x)

/-- Inductive failure bound for `learnMultitreeLoop`: starting from any upward-closed `R ⊆ V`
with `|(R ∩ rootSet G)| ≤ k ≤ fuel` and accumulated edges `acc` covering every edge reachable from
`rootSet G \ R`, the loop fails to return all edges of `G` within `k` steps' query/round budget
with probability at most `2 k / n^3` (and `0` when `n = 1`). -/
private theorem learnMultitreeLoop_fail_le [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} {d : ℕ} (hd : 2 ≤ d) (hMT : IsMultitree G) (hdeg : MaxDegreeLe G d) :
    let n := Fintype.card V
    let g := spanBaseThreshold 1 d
    let T := spanNumSteps d 3 n
    let stepQ := 2 * n + 2 * (max g 198 * T * n)
    let stepR := 2 + 2 * (18 * T)
    ∀ (fuel k : ℕ), k ≤ fuel →
      ∀ (R : Finset V) (acc : List (V × V)),
        (∀ x ∈ R, ∀ u : V, G.Adj u x → u ∈ R) →
        (R ∩ rootSet G).card ≤ k →
        (∀ e ∈ acc, G.Adj e.1 e.2) →
        (∀ r' ∈ rootSet G, r' ∉ R →
          ∀ u v : V, u ∈ descendants G r' → G.Adj u v → (u, v) ∈ acc) →
        (multiIterTapePMF V d T fuel).toOuterMeasure {ω |
          let alg := learnMultitreeLoop d g T fuel ω R acc
          ¬(edgeListDigraph (ParQueryAlg.eval (pairPathOracle G) alg) = G ∧
            ParQueryAlg.numQueries (pairPathOracle G) alg ≤ k * stepQ ∧
            ParQueryAlg.numRounds (pairPathOracle G) alg ≤ k * stepR)} ≤
          ENNReal.ofReal (if n = 1 then 0 else (2 * (k : ℝ)) / ((n : ℝ) ^ 3)) := by
  classical
  intro n g T stepQ stepR fuel
  have hn_pos : 1 ≤ n := Fintype.card_pos
  have h198 : max g (2 * 1 + 196) = max g 198 := rfl
  induction fuel with
  | zero =>
    intro k hk R acc hclosed hcard hsub hcov
    have hk0 : k = 0 := by omega
    subst hk0
    have hR0 : R = ∅ := eq_empty_of_upward_closed_no_roots hMT.isDAG hclosed (by omega)
    have hEqG : edgeListDigraph acc = G := by
      ext u v
      constructor
      · exact fun h => hsub (u, v) h
      · intro huv
        obtain ⟨r', hr', hreach⟩ := hMT.isDAG.exists_root_ancestor u
        exact hcov r' (mem_rootSet.mpr hr') (by simp [hR0]) u v (mem_descendants.mpr hreach) huv
    rw [multiIterTapePMF, PMF.toOuterMeasure_pure_apply]
    have hgood : MultiIterTape.nil ∉ {ω : MultiIterTape V d T 0 |
        let alg := learnMultitreeLoop d g T 0 ω R acc
        ¬(edgeListDigraph (ParQueryAlg.eval (pairPathOracle G) alg) = G ∧
          ParQueryAlg.numQueries (pairPathOracle G) alg ≤ 0 * stepQ ∧
          ParQueryAlg.numRounds (pairPathOracle G) alg ≤ 0 * stepR)} := by
      intro hbad
      apply hbad
      simp [learnMultitreeLoop, hEqG]
    simp only [hgood, ↓reduceIte]
    exact bot_le
  | succ fuel ih =>
    intro k hk R acc hclosed hcard hsub hcov
    cases hlist : R.toList with
    | nil =>
      have hR0 : R = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have := Finset.mem_toList.mpr hx
        rw [hlist] at this
        simp at this
      have hEqG : edgeListDigraph acc = G := by
        ext u v
        constructor
        · exact fun h => hsub (u, v) h
        · intro huv
          obtain ⟨r', hr', hreach⟩ := hMT.isDAG.exists_root_ancestor u
          exact hcov r' (mem_rootSet.mpr hr') (by simp [hR0]) u v
            (mem_descendants.mpr hreach) huv
      have hbad_empty : ∀ ω : MultiIterTape V d T (fuel + 1),
          ¬(¬(edgeListDigraph (ParQueryAlg.eval (pairPathOracle G)
                (learnMultitreeLoop d g T (fuel + 1) ω R acc)) = G ∧
              ParQueryAlg.numQueries (pairPathOracle G)
                (learnMultitreeLoop d g T (fuel + 1) ω R acc) ≤ k * stepQ ∧
              ParQueryAlg.numRounds (pairPathOracle G)
                (learnMultitreeLoop d g T (fuel + 1) ω R acc) ≤ k * stepR)) := by
        rintro ⟨ω₀, ωs⟩ hbad
        apply hbad
        simp [learnMultitreeLoop, hlist, hEqG]
      let badE : Set (MultiIterTape V d T (fuel + 1)) := {ω |
        let alg := learnMultitreeLoop d g T (fuel + 1) ω R acc
        ¬(edgeListDigraph (ParQueryAlg.eval (pairPathOracle G) alg) = G ∧
          ParQueryAlg.numQueries (pairPathOracle G) alg ≤ k * stepQ ∧
          ParQueryAlg.numRounds (pairPathOracle G) alg ≤ k * stepR)}
      rw [PMF.toOuterMeasure_apply]
      have hzero : (∑' ω, Set.indicator badE (multiIterTapePMF V d T (fuel + 1)) ω) = 0 := by
        rw [tsum_eq_zero_iff]
        intro ω
        exact Set.indicator_of_notMem (s := badE) (f := (multiIterTapePMF V d T (fuel + 1)))
          (hbad_empty ω)
      rw [hzero]
      exact bot_le
    | cons v vs =>
      have hvR : v ∈ R := Finset.mem_toList.mp (hlist ▸ List.mem_cons_self)
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hR0 := eq_empty_of_upward_closed_no_roots hMT.isDAG hclosed (by omega)
        rw [hR0] at hvR
        exact Finset.notMem_empty v hvR
      have hk1 : k - 1 ≤ fuel := by omega
      -- Step 1: `A = ancestors G v`
      set A := ancestors G v
      have hvA : v ∈ A := mem_ancestors.mpr .refl
      have hAne : A.Nonempty := ⟨v, hvA⟩
      have hA_eval : ParQueryAlg.eval (pairPathOracle G) (queryAncestorsIn Finset.univ v) = A := by
        rw [eval_queryAncestorsIn]
        ext u; simp [A]
      have hpf_rev : IsPathFaithful (reverseDigraph G) A := isPathFaithful_ancestors_reverse G v
      have harb_rev : IsArborescence (inducedDigraph (reverseDigraph G) A) ⟨v, hvA⟩ :=
        induced_ancestors_reverse_isArborescence hMT v
      have hdeg_rev : MaxDegreeLe (inducedDigraph (reverseDigraph G) A) d :=
        hdeg.reverse.induced A
      have hA_le_n : Fintype.card A ≤ n := by
        rw [Fintype.card_coe]; exact Finset.card_le_univ A
      have : Nonempty A := ⟨⟨v, hvA⟩⟩
      have hrev_spec := learnSpanningTreeWithN_spec (V := A)
        (G := inducedDigraph (reverseDigraph G) A)
        (r := ⟨v, hvA⟩) (d := d) (c := 1) (α := 3) (N := n)
        hd hA_le_n harb_rev.toIsRootedDAG hdeg_rev harb_rev.hasBoundedPathsFromRoot_one
      -- Define good first-stage event on `ωRev` yielding `Trev`.
      let _ : ∀ U : {S : Finset V // S.Nonempty}, Finite (SyncIterTape U.1 d T) := fun _U =>
        finite_syncIterTape T
      let μAll : PMF (∀ U : {S : Finset V // S.Nonempty}, SyncIterTape U.1 d T) :=
        Cslib.Probability.PMF.pi fun U => syncIterTapePMF U.1 d T
      let goodRevAlg : Set (ParQueryAlg (A × A) (Digraph A)) :=
        {a | let E := ParQueryAlg.eval (pairPathOracle (inducedDigraph (reverseDigraph G) A)) a
             E ≤ inducedDigraph (reverseDigraph G) A ∧ IsArborescence E ⟨v, hvA⟩}
      let badRev : Set (∀ U : {S : Finset V // S.Nonempty}, SyncIterTape U.1 d T) :=
        {ωRev | learnSpanningTreeDet d 1 g T ⟨v, hvA⟩ (ωRev ⟨A, hAne⟩) ∉ goodRevAlg ∨
          learnSpanningTreeDet d 1 g T ⟨v, hvA⟩ (ωRev ⟨A, hAne⟩) ∉
            (learnSpanningTreeWithN (V := A) d 1 3 n ⟨v, hvA⟩).support}
      -- Measure of `badRev` is `≤ (if n = 1 then 0 else 1 / n^3)`
      have hbadRev_le : μAll.toOuterMeasure badRev ≤
          ENNReal.ofReal (if n = 1 then 0 else 1 / ((n : ℝ) ^ 3)) := by
        have hsub_rev : badRev ∩ μAll.support ⊆
            (fun ωRev => learnSpanningTreeDet d 1 g T ⟨v, hvA⟩ (ωRev ⟨A, hAne⟩)) ⁻¹'
              goodRevAlgᶜ := by
          rintro ωRev ⟨hbad, hsup⟩
          rcases hbad with hng | hns
          · exact hng
          · exfalso
            apply hns
            rw [learnSpanningTreeWithN_eq, PMF.mem_support_map_iff]
            exact ⟨ωRev ⟨A, hAne⟩,
              ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hsup) ⟨A, hAne⟩, rfl⟩
        have hmeas_eq : μAll.toOuterMeasure badRev =
            μAll.toOuterMeasure (badRev ∩ μAll.support) := by
          rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
          refine tsum_congr fun ω => ?_
          by_cases hm : ω ∈ μAll.support
          · by_cases hb : ω ∈ badRev
            · rw [Set.indicator_of_mem hb,
                Set.indicator_of_mem (s := badRev ∩ μAll.support) ⟨hb, hm⟩]
            · rw [Set.indicator_of_notMem hb,
                Set.indicator_of_notMem (s := badRev ∩ μAll.support) (fun h => hb h.1)]
          · have h0 : μAll ω = 0 := by simpa [PMF.mem_support_iff] using hm
            rw [Set.indicator_apply, Set.indicator_apply, h0]; split_ifs <;> rfl
        rw [hmeas_eq]
        have h1 : μAll.toOuterMeasure (badRev ∩ μAll.support) ≤
            (learnSpanningTreeWithN (V := A) d 1 3 n ⟨v, hvA⟩).toOuterMeasure goodRevAlgᶜ := by
          have hm := MeasureTheory.measure_mono (μ := μAll.toOuterMeasure) hsub_rev
          have hmap : μAll.toOuterMeasure
              ((fun ωRev => learnSpanningTreeDet d 1 g T ⟨v, hvA⟩ (ωRev ⟨A, hAne⟩)) ⁻¹'
                goodRevAlgᶜ) =
              (learnSpanningTreeWithN (V := A) d 1 3 n ⟨v, hvA⟩).toOuterMeasure goodRevAlgᶜ := by
            rw [learnSpanningTreeWithN_eq, PMF.toOuterMeasure_map_apply,
              ← Cslib.Probability.PMF.pi_map_eval (fun U : {S : Finset V // S.Nonempty} =>
                syncIterTapePMF U.1 d T) ⟨A, hAne⟩,
              PMF.toOuterMeasure_map_apply]
            rfl
          exact hm.trans (le_of_eq hmap)
        refine h1.trans ?_
        by_cases hn1 : n = 1
        · rw [show (if n = 1 then (0 : ℝ) else 1 / ((n : ℝ) ^ 3)) = 0 by simp [hn1],
            ENNReal.ofReal_zero]
          have hcardA1 : Fintype.card A = 1 := by
            have hposA : 1 ≤ Fintype.card A := by
              rw [Fintype.card_coe]; exact Finset.card_pos.mpr hAne
            omega
          have hcompl0 : (learnSpanningTreeWithN (V := A) d 1 3 n ⟨v, hvA⟩).toOuterMeasure
              goodRevAlgᶜ = 0 := by
            rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
            intro a
            by_cases ha : a ∈ (learnSpanningTreeWithN (V := A) d 1 3 n ⟨v, hvA⟩).support
            · rw [learnSpanningTreeWithN_eq, PMF.mem_support_map_iff] at ha
              obtain ⟨ωa, -, rfl⟩ := ha
              have hgood_a : learnSpanningTreeDet d 1 g T ⟨v, hvA⟩ ωa ∈ goodRevAlg := by
                have hT1 : 1 ≤ T := by
                  rw [show T = spanNumSteps d 3 n from rfl, spanNumSteps_eq]
                  exact le_max_left _ _
                have hg1 : 1 ≤ g := by have := spanBaseThreshold_ge_64 1 d; omega
                have hEq := learnSpanningTreeDet_card_one_eq hcardA1 hg1
                  harb_rev.toIsRootedDAG hT1 ωa
                refine ⟨le_of_eq hEq, ?_⟩
                rw [hEq]
                exact harb_rev
              rw [Set.indicator_of_notMem (s := goodRevAlgᶜ) (fun hc => hc hgood_a)]
            · have h0 : learnSpanningTreeWithN (V := A) d 1 3 n ⟨v, hvA⟩ a = 0 := by
                simpa [PMF.mem_support_iff] using ha
              rw [Set.indicator_apply, h0]; split_ifs <;> rfl
          exact le_of_eq hcompl0
        · rw [show (if n = 1 then (0 : ℝ) else 1 / ((n : ℝ) ^ 3)) = 1 / ((n : ℝ) ^ 3) by
            simp [hn1]]
          have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
            (learnSpanningTreeWithN (V := A) d 1 3 n ⟨v, hvA⟩) goodRevAlg
          have hreal : ((learnSpanningTreeWithN (V := A) d 1 3 n ⟨v, hvA⟩).toOuterMeasure
              goodRevAlgᶜ).toReal ≤ 1 / ((n : ℝ) ^ 3) := by
            linarith [hrev_spec.1]
          rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal hreal
      -- Now apply `toOuterMeasure_bind_le_add` over `ω₀ = (ωRev, ωFwd)` and `ωs`!
      rw [multiIterTapePMF]
      -- Step 0 good event on `ω₀ = (ωRev, ωFwd)`: both `Trev` and `Tfwd` succeed
      let bad0 : Set (MultiStepTape V d T) := {ω₀ |
        ω₀.1 ∈ badRev ∨
        let Trev := ParQueryAlg.eval (pairPathOracle (inducedDigraph (reverseDigraph G) A))
          (learnSpanningTreeDet d 1 g T ⟨v, hvA⟩ (ω₀.1 ⟨A, hAne⟩))
        let r := pickSink A Trev v
        let D := descendants G r
        let hrD : r ∈ D := mem_descendants.mpr .refl
        let hDne : D.Nonempty := ⟨r, hrD⟩
        let aFwd := learnSpanningTreeDet d 1 g T ⟨r, hrD⟩ (ω₀.2 ⟨D, hDne⟩)
        let Tfwd := ParQueryAlg.eval (pairPathOracle (inducedDigraph G D)) aFwd
        ¬(Tfwd ≤ inducedDigraph G D ∧ IsArborescence Tfwd ⟨r, hrD⟩) ∨
        aFwd ∉ (learnSpanningTreeWithN (V := D) d 1 3 n ⟨r, hrD⟩).support}
      have hbad0_le : (multiStepTapePMF V d T).toOuterMeasure bad0 ≤
          ENNReal.ofReal (if n = 1 then 0 else 2 / ((n : ℝ) ^ 3)) := by
        unfold multiStepTapePMF
        have hstep_fwd : ∀ ωRev ∉ badRev,
            (μAll.map fun ωFwd => (ωRev, ωFwd)).toOuterMeasure bad0 ≤
              ENNReal.ofReal (if n = 1 then 0 else 1 / ((n : ℝ) ^ 3)) := by
          intro ωRev hgoodRev
          rw [PMF.toOuterMeasure_map_apply]
          set Trev := ParQueryAlg.eval (pairPathOracle (inducedDigraph (reverseDigraph G) A))
            (learnSpanningTreeDet d 1 g T ⟨v, hvA⟩ (ωRev ⟨A, hAne⟩))
          set r := pickSink A Trev v
          set D := descendants G r
          have hrD : r ∈ D := mem_descendants.mpr .refl
          have hDne : D.Nonempty := ⟨r, hrD⟩
          have harb_fwd : IsArborescence (inducedDigraph G D) ⟨r, hrD⟩ :=
            hMT.induced_descendants_isArborescence r
          have hdeg_fwd : MaxDegreeLe (inducedDigraph G D) d := hdeg.induced D
          have hD_le_n : Fintype.card D ≤ n := by
            rw [Fintype.card_coe]; exact Finset.card_le_univ D
          have : Nonempty D := ⟨⟨r, hrD⟩⟩
          have hfwd_spec := learnSpanningTreeWithN_spec (V := D) (G := inducedDigraph G D)
            (r := ⟨r, hrD⟩) (d := d) (c := 1) (α := 3) (N := n)
            hd hD_le_n harb_fwd.toIsRootedDAG hdeg_fwd harb_fwd.hasBoundedPathsFromRoot_one
          let goodFwdAlg : Set (ParQueryAlg (D × D) (Digraph D)) :=
            {a | let E := ParQueryAlg.eval (pairPathOracle (inducedDigraph G D)) a
                 E ≤ inducedDigraph G D ∧ IsArborescence E ⟨r, hrD⟩}
          have hsub_fwd : ((fun ωFwd => (ωRev, ωFwd)) ⁻¹' bad0) ∩ μAll.support ⊆
              (fun ωFwd => learnSpanningTreeDet d 1 g T ⟨r, hrD⟩ (ωFwd ⟨D, hDne⟩)) ⁻¹'
                goodFwdAlgᶜ := by
            rintro ωFwd ⟨hbad, hsup⟩
            rcases hbad with hbr | hnf | hns
            · exact absurd hbr hgoodRev
            · exact hnf
            · exfalso
              apply hns
              rw [learnSpanningTreeWithN_eq, PMF.mem_support_map_iff]
              exact ⟨ωFwd ⟨D, hDne⟩,
                ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hsup) ⟨D, hDne⟩, rfl⟩
          have hmeas_eq : μAll.toOuterMeasure ((fun ωFwd => (ωRev, ωFwd)) ⁻¹' bad0) =
              μAll.toOuterMeasure (((fun ωFwd => (ωRev, ωFwd)) ⁻¹' bad0) ∩ μAll.support) := by
            rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
            refine tsum_congr fun ω => ?_
            by_cases hm : ω ∈ μAll.support
            · by_cases hb : ω ∈ (fun ωFwd => (ωRev, ωFwd)) ⁻¹' bad0
              · rw [Set.indicator_of_mem hb,
                  Set.indicator_of_mem (s := ((fun ωFwd => (ωRev, ωFwd)) ⁻¹' bad0) ∩ μAll.support)
                    ⟨hb, hm⟩]
              · rw [Set.indicator_of_notMem hb,
                  Set.indicator_of_notMem
                    (s := ((fun ωFwd => (ωRev, ωFwd)) ⁻¹' bad0) ∩ μAll.support) (fun h => hb h.1)]
            · have h0 : μAll ω = 0 := by simpa [PMF.mem_support_iff] using hm
              rw [Set.indicator_apply, Set.indicator_apply, h0]; split_ifs <;> rfl
          rw [hmeas_eq]
          have h1 : μAll.toOuterMeasure (((fun ωFwd => (ωRev, ωFwd)) ⁻¹' bad0) ∩ μAll.support) ≤
              (learnSpanningTreeWithN (V := D) d 1 3 n ⟨r, hrD⟩).toOuterMeasure goodFwdAlgᶜ := by
            have hm := MeasureTheory.measure_mono (μ := μAll.toOuterMeasure) hsub_fwd
            have hmap : μAll.toOuterMeasure
                ((fun ωFwd => learnSpanningTreeDet d 1 g T ⟨r, hrD⟩ (ωFwd ⟨D, hDne⟩)) ⁻¹'
                  goodFwdAlgᶜ) =
                (learnSpanningTreeWithN (V := D) d 1 3 n ⟨r, hrD⟩).toOuterMeasure goodFwdAlgᶜ := by
              rw [learnSpanningTreeWithN_eq, PMF.toOuterMeasure_map_apply,
                ← Cslib.Probability.PMF.pi_map_eval (fun U : {S : Finset V // S.Nonempty} =>
                  syncIterTapePMF U.1 d T) ⟨D, hDne⟩,
                PMF.toOuterMeasure_map_apply]
              rfl
            exact hm.trans (le_of_eq hmap)
          refine h1.trans ?_
          by_cases hn1 : n = 1
          · rw [show (if n = 1 then (0 : ℝ) else 1 / ((n : ℝ) ^ 3)) = 0 by simp [hn1],
              ENNReal.ofReal_zero]
            have hcardD1 : Fintype.card D = 1 := by
              have hposD : 1 ≤ Fintype.card D := by
                rw [Fintype.card_coe]; exact Finset.card_pos.mpr hDne
              omega
            have hcompl0 : (learnSpanningTreeWithN (V := D) d 1 3 n ⟨r, hrD⟩).toOuterMeasure
                goodFwdAlgᶜ = 0 := by
              rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
              intro a
              by_cases ha : a ∈ (learnSpanningTreeWithN (V := D) d 1 3 n ⟨r, hrD⟩).support
              · rw [learnSpanningTreeWithN_eq, PMF.mem_support_map_iff] at ha
                obtain ⟨ωa, -, rfl⟩ := ha
                have hgood_a : learnSpanningTreeDet d 1 g T ⟨r, hrD⟩ ωa ∈ goodFwdAlg := by
                  have hT1 : 1 ≤ T := by
                    rw [show T = spanNumSteps d 3 n from rfl, spanNumSteps_eq]
                    exact le_max_left _ _
                  have hg1 : 1 ≤ g := by have := spanBaseThreshold_ge_64 1 d; omega
                  have hEq := learnSpanningTreeDet_card_one_eq hcardD1 hg1
                    harb_fwd.toIsRootedDAG hT1 ωa
                  refine ⟨le_of_eq hEq, ?_⟩
                  rw [hEq]
                  exact harb_fwd
                rw [Set.indicator_of_notMem (s := goodFwdAlgᶜ) (fun hc => hc hgood_a)]
              · have h0 : learnSpanningTreeWithN (V := D) d 1 3 n ⟨r, hrD⟩ a = 0 := by
                  simpa [PMF.mem_support_iff] using ha
                rw [Set.indicator_apply, h0]; split_ifs <;> rfl
            exact le_of_eq hcompl0
          · rw [show (if n = 1 then (0 : ℝ) else 1 / ((n : ℝ) ^ 3)) = 1 / ((n : ℝ) ^ 3) by
              simp [hn1]]
            have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
              (learnSpanningTreeWithN (V := D) d 1 3 n ⟨r, hrD⟩) goodFwdAlg
            have hreal : ((learnSpanningTreeWithN (V := D) d 1 3 n ⟨r, hrD⟩).toOuterMeasure
                goodFwdAlgᶜ).toReal ≤ 1 / ((n : ℝ) ^ 3) := by
              linarith [hfwd_spec.1]
            rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal hreal
        have hb := Cslib.Probability.PMF.toOuterMeasure_bind_le_add μAll
          (fun ωRev => μAll.map fun ωFwd => (ωRev, ωFwd)) badRev bad0
          (ENNReal.ofReal (if n = 1 then 0 else 1 / ((n : ℝ) ^ 3)))
          (fun ωRev _ h => hstep_fwd ωRev h)
        refine hb.trans ?_
        by_cases hn1 : n = 1
        · simp only [hn1, ↓reduceIte, ENNReal.ofReal_zero, add_zero]
          simpa [hn1] using hbadRev_le
        · simp only [hn1, ↓reduceIte]
          calc μAll.toOuterMeasure badRev + ENNReal.ofReal (1 / ((n : ℝ) ^ 3))
              ≤ ENNReal.ofReal (1 / ((n : ℝ) ^ 3)) + ENNReal.ofReal (1 / ((n : ℝ) ^ 3)) := by
                gcongr; simpa [hn1] using hbadRev_le
            _ = ENNReal.ofReal (2 / ((n : ℝ) ^ 3)) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 1; ring
      -- Conditioned on `ω₀ ∉ bad0`, apply IH to `ωs`!
      let badLoop : Set (MultiIterTape V d T (fuel + 1)) := {ω |
        let alg := learnMultitreeLoop d g T (fuel + 1) ω R acc
        ¬(edgeListDigraph (ParQueryAlg.eval (pairPathOracle G) alg) = G ∧
          ParQueryAlg.numQueries (pairPathOracle G) alg ≤ k * stepQ ∧
          ParQueryAlg.numRounds (pairPathOracle G) alg ≤ k * stepR)}
      have hstep_tail : ∀ ω₀ ∉ bad0,
          ((multiIterTapePMF V d T fuel).map fun ωs => MultiIterTape.cons ω₀ ωs).toOuterMeasure
            badLoop ≤
            ENNReal.ofReal (if n = 1 then 0 else (2 * ((k - 1 : ℕ) : ℝ)) / ((n : ℝ) ^ 3)) := by
        intro ω₀ hgood0
        rw [PMF.toOuterMeasure_map_apply]
        have hnotRev : ω₀.1 ∉ badRev := fun h => hgood0 (Or.inl h)
        have hrev_ok : (let a := learnSpanningTreeDet d 1 g T ⟨v, hvA⟩ (ω₀.1 ⟨A, hAne⟩)
            let E := ParQueryAlg.eval (pairPathOracle (inducedDigraph (reverseDigraph G) A)) a
            E ≤ inducedDigraph (reverseDigraph G) A ∧ IsArborescence E ⟨v, hvA⟩ ∧
            a ∈ (learnSpanningTreeWithN (V := A) d 1 3 n ⟨v, hvA⟩).support) := by
          simp only [badRev, Set.mem_ofPred_eq, not_or, not_not] at hnotRev
          exact ⟨hnotRev.1.1, hnotRev.1.2, hnotRev.2⟩
        set aRev := learnSpanningTreeDet d 1 g T ⟨v, hvA⟩ (ω₀.1 ⟨A, hAne⟩)
        set Trev := ParQueryAlg.eval (pairPathOracle (inducedDigraph (reverseDigraph G) A)) aRev
        have hTrev_eq : Trev = inducedDigraph (reverseDigraph G) A :=
          eq_of_le_arborescence hrev_ok.1 hrev_ok.2.1 harb_rev
        set r := pickSink A Trev v
        -- `r` is a root of `G` and `r ∈ R`!
        have hr_in_A_root : r ∈ A ∧ IsRoot G r := by
          unfold r pickSink
          cases hfind : A.attach.toList.find? (fun x => decide (∀ y : A, ¬Trev.Adj x y)) with
          | some x =>
            have hsink : ∀ y : A, ¬Trev.Adj x y :=
              of_decide_eq_true (List.find?_some
                (p := fun x : A => decide (∀ y : A, ¬Trev.Adj x y)) hfind)
            refine ⟨x.2, fun u hux => ?_⟩
            have huA : u ∈ A := mem_ancestors.mpr (.head hux (mem_ancestors.mp x.2))
            exact hsink ⟨u, huA⟩ (hTrev_eq ▸ hux)
          | none =>
            exfalso
            obtain ⟨x, -, xmax⟩ := harb_rev.isDAG.exists_maximal_in_finset
              (Finset.univ_nonempty_iff.mpr ⟨⟨v, hvA⟩⟩)
            have hsink : ∀ y : A, ¬Trev.Adj x y := by
              intro y hxy
              have hxy' : (inducedDigraph (reverseDigraph G) A).Adj x y := hTrev_eq ▸ hxy
              have hne : y ≠ x := fun h => harb_rev.isDAG.not_adj_self x (h ▸ hxy')
              exact xmax y (Finset.mem_univ y) hne (.single hxy')
            have hmem_l : x ∈ A.attach.toList := Finset.mem_toList.mpr (Finset.mem_attach A x)
            exact absurd (decide_eq_true hsink) (List.find?_eq_none.mp hfind x hmem_l)
        have hrR : r ∈ R := by
          have haux : ∀ {a b : V}, Relation.ReflTransGen G.Adj a b → b ∈ R → a ∈ R := by
            intro a b hab
            induction hab with
            | refl => intro h; exact h
            | tail _ hbc ih => intro hc; exact ih (hclosed _ hc _ hbc)
          exact haux (mem_ancestors.mp hr_in_A_root.1) hvR
        set D := descendants G r
        have hrD : r ∈ D := mem_descendants.mpr .refl
        have hDne : D.Nonempty := ⟨r, hrD⟩
        have hD_eval : ParQueryAlg.eval (pairPathOracle G)
            (queryDescendantsIn Finset.univ r) = D := by
          rw [eval_queryDescendantsIn]
          ext u; simp [D]
        have hpf_fwd : IsPathFaithful G D := isPathFaithful_descendants G r
        have harb_fwd : IsArborescence (inducedDigraph G D) ⟨r, hrD⟩ :=
          hMT.induced_descendants_isArborescence r
        have hfwd_ok : (let a := learnSpanningTreeDet d 1 g T ⟨r, hrD⟩ (ω₀.2 ⟨D, hDne⟩)
            let E := ParQueryAlg.eval (pairPathOracle (inducedDigraph G D)) a
            E ≤ inducedDigraph G D ∧ IsArborescence E ⟨r, hrD⟩ ∧
            a ∈ (learnSpanningTreeWithN (V := D) d 1 3 n ⟨r, hrD⟩).support) := by
          simp only [bad0, Set.mem_ofPred_eq, not_or, not_not] at hgood0
          exact ⟨hgood0.2.1.1, hgood0.2.1.2, hgood0.2.2⟩
        set aFwd := learnSpanningTreeDet d 1 g T ⟨r, hrD⟩ (ω₀.2 ⟨D, hDne⟩)
        set Tfwd := ParQueryAlg.eval (pairPathOracle (inducedDigraph G D)) aFwd
        have hTfwd_eq : Tfwd = inducedDigraph G D :=
          eq_of_le_arborescence hfwd_ok.1 hfwd_ok.2.1 harb_fwd
        have hD_le_n : Fintype.card D ≤ n := by
          rw [Fintype.card_coe]; exact Finset.card_le_univ D
        have : Nonempty D := ⟨⟨r, hrD⟩⟩
        have hfwd_spec := learnSpanningTreeWithN_spec (V := D) (G := inducedDigraph G D)
          (r := ⟨r, hrD⟩) (d := d) (c := 1) (α := 3) (N := n)
          hd hD_le_n harb_fwd.toIsRootedDAG (hdeg.induced D) harb_fwd.hasBoundedPathsFromRoot_one
        -- Per-step query and round bounds on `ω₀`
        have hqRev : ParQueryAlg.numQueries (pairPathOracle G)
            (reverseParAlg (liftSubtype (U := A) aRev)) ≤ max g 198 * T * n := by
          rw [numQueries_reverseParAlg, numQueries_liftSubtype]
          have hfn : (fun e : A × A => pairPathOracle G (e.1.1, e.2.1) |> fun _ =>
              pairPathOracle G (e.2.1, e.1.1)) =
              pairPathOracle (inducedDigraph (reverseDigraph G) A) := by
            funext e
            exact (hpf_rev e.1 e.2).trans (pathQuery_reverse G e.1.1 e.2.1) |>.symm
          have hfn' : (fun e : A × A => pairPathOracle G (e.2.1, e.1.1)) =
              pairPathOracle (inducedDigraph (reverseDigraph G) A) := hfn
          rw [hfn']
          have hq := (hrev_spec.2 aRev hrev_ok.2.2).1
          rw [h198] at hq
          exact hq.trans (Nat.mul_le_mul_left _ hA_le_n)
        have hrRev : ParQueryAlg.numRounds (pairPathOracle G)
            (reverseParAlg (liftSubtype (U := A) aRev)) ≤ 18 * T := by
          rw [numRounds_reverseParAlg, numRounds_liftSubtype]
          have hfn' : (fun e : A × A => pairPathOracle G (e.2.1, e.1.1)) =
              pairPathOracle (inducedDigraph (reverseDigraph G) A) := by
            funext e
            exact (hpf_rev e.1 e.2).trans (pathQuery_reverse G e.1.1 e.2.1) |>.symm
          rw [hfn']
          exact (hrev_spec.2 aRev hrev_ok.2.2).2
        have hqFwd : ParQueryAlg.numQueries (pairPathOracle G) (liftSubtype (U := D) aFwd) ≤
            max g 198 * T * n := by
          rw [numQueries_liftSubtype]
          have hfn : (fun e : D × D => pairPathOracle G (e.1.1, e.2.1)) =
              pairPathOracle (inducedDigraph G D) := by
            funext e; exact (hpf_fwd e.1 e.2).symm
          rw [hfn]
          have hq := (hfwd_spec.2 aFwd hfwd_ok.2.2).1
          rw [h198] at hq
          exact hq.trans (Nat.mul_le_mul_left _ hD_le_n)
        have hrFwd : ParQueryAlg.numRounds (pairPathOracle G) (liftSubtype (U := D) aFwd) ≤
            18 * T := by
          rw [numRounds_liftSubtype]
          have hfn : (fun e : D × D => pairPathOracle G (e.1.1, e.2.1)) =
              pairPathOracle (inducedDigraph G D) := by
            funext e; exact (hpf_fwd e.1 e.2).symm
          rw [hfn]
          exact (hfwd_spec.2 aFwd hfwd_ok.2.2).2
        -- New state `(R \ D, acc ++ liftEdges D Tfwd)` satisfies all IH hypotheses for `k - 1`
        have hclosed' := upward_closed_sdiff_descendants hclosed r
        have hcard' : ((R \ D) ∩ rootSet G).card ≤ k - 1 := by
          have hr_in : r ∈ R ∩ rootSet G :=
            Finset.mem_inter.mpr ⟨hrR, mem_rootSet.mpr hr_in_A_root.2⟩
          have hsub_er : (R \ D) ∩ rootSet G ⊆ (R ∩ rootSet G).erase r := by
            intro x hx
            rcases Finset.mem_inter.mp hx with ⟨hxRD, hxr⟩
            rcases Finset.mem_sdiff.mp hxRD with ⟨hxR, hxD⟩
            exact Finset.mem_erase.mpr ⟨fun hEq => hxD (hEq ▸ hrD), Finset.mem_inter.mpr ⟨hxR, hxr⟩⟩
          have hle := Finset.card_le_card hsub_er
          rw [Finset.card_erase_of_mem hr_in] at hle
          omega
        have hsub' : ∀ e ∈ acc ++ liftEdges D Tfwd, G.Adj e.1 e.2 := by
          intro e he
          rcases List.mem_append.mp he with h1 | h2
          · exact hsub e h1
          · obtain ⟨hu, hv, hadj⟩ := (mem_liftEdges_iff D Tfwd e.1 e.2).mp h2
            rw [hTfwd_eq] at hadj
            exact hadj
        have hcov' : ∀ r' ∈ rootSet G, r' ∉ R \ D →
            ∀ u w : V, u ∈ descendants G r' → G.Adj u w → (u, w) ∈ acc ++ liftEdges D Tfwd := by
          intro r' hr' hr'not u w huD huw
          by_cases hr'R : r' ∈ R
          · have hr'D : r' ∈ D := by
              by_contra hnot
              exact hr'not (Finset.mem_sdiff.mpr ⟨hr'R, hnot⟩)
            have hr'_eq : r' = r := by
              have hrr' : Relation.ReflTransGen G.Adj r r' := mem_descendants.mp hr'D
              rcases Relation.ReflTransGen.cases_tail hrr' with hEq | ⟨y, -, hyr'⟩
              · exact hEq
              · exact absurd hyr' ((mem_rootSet.mp hr') y)
            subst hr'_eq
            have hwD : w ∈ D := mem_descendants.mpr ((mem_descendants.mp huD).tail huw)
            exact List.mem_append_right _
              ((mem_liftEdges_iff D Tfwd u w).mpr ⟨huD, hwD, hTfwd_eq.symm ▸ huw⟩)
          · exact List.mem_append_left _ (hcov r' hr' hr'R u w huD huw)
        have hsub_ev : ((fun ωs => MultiIterTape.cons ω₀ ωs) ⁻¹' badLoop) ⊆
            {ωs |
              let alg := learnMultitreeLoop d g T fuel ωs (R \ D) (acc ++ liftEdges D Tfwd)
              ¬(edgeListDigraph (ParQueryAlg.eval (pairPathOracle G) alg) = G ∧
                ParQueryAlg.numQueries (pairPathOracle G) alg ≤ (k - 1) * stepQ ∧
                ParQueryAlg.numRounds (pairPathOracle G) alg ≤ (k - 1) * stepR)} := by
          intro ωs hbad hgood
          apply hbad
          have heval_step : ParQueryAlg.eval (pairPathOracle G)
              (learnMultitreeLoop d g T (fuel + 1) (.cons ω₀ ωs) R acc) =
              ParQueryAlg.eval (pairPathOracle G)
                (learnMultitreeLoop d g T fuel ωs (R \ D) (acc ++ liftEdges D Tfwd)) := by
            rw [learnMultitreeLoop, hlist, ParQueryAlg.eval_bind, hA_eval]
            rw [dite_eq_left hvA, ParQueryAlg.eval_bind, eval_reverseParAlg,
              eval_liftSubtype hpf_rev]
            dsimp only
            rw [ParQueryAlg.eval_bind, hD_eval]
            rw [dite_eq_left hrD, ParQueryAlg.eval_bind, eval_liftSubtype hpf_fwd]
          have hq_step : ParQueryAlg.numQueries (pairPathOracle G)
              (learnMultitreeLoop d g T (fuel + 1) (.cons ω₀ ωs) R acc) =
              n + (ParQueryAlg.numQueries (pairPathOracle G)
                (reverseParAlg (liftSubtype (U := A) aRev)) +
                (n + (ParQueryAlg.numQueries (pairPathOracle G) (liftSubtype (U := D) aFwd) +
                  ParQueryAlg.numQueries (pairPathOracle G)
                    (learnMultitreeLoop d g T fuel ωs (R \ D) (acc ++ liftEdges D Tfwd))))) := by
            rw [learnMultitreeLoop, hlist, ParQueryAlg.numQueries_bind,
              numQueries_queryAncestorsIn, Finset.card_univ, hA_eval]
            rw [dite_eq_left hvA, ParQueryAlg.numQueries_bind, eval_reverseParAlg,
              eval_liftSubtype hpf_rev]
            dsimp only
            rw [ParQueryAlg.numQueries_bind, numQueries_queryDescendantsIn,
              Finset.card_univ, hD_eval]
            rw [dite_eq_left hrD, ParQueryAlg.numQueries_bind, eval_liftSubtype hpf_fwd]
          have hr_step : ParQueryAlg.numRounds (pairPathOracle G)
              (learnMultitreeLoop d g T (fuel + 1) (.cons ω₀ ωs) R acc) =
              1 + (ParQueryAlg.numRounds (pairPathOracle G)
                (reverseParAlg (liftSubtype (U := A) aRev)) +
                (1 + (ParQueryAlg.numRounds (pairPathOracle G) (liftSubtype (U := D) aFwd) +
                  ParQueryAlg.numRounds (pairPathOracle G)
                    (learnMultitreeLoop d g T fuel ωs (R \ D) (acc ++ liftEdges D Tfwd))))) := by
            rw [learnMultitreeLoop, hlist, ParQueryAlg.numRounds_bind,
              numRounds_queryAncestorsIn, hA_eval]
            rw [dite_eq_left hvA, ParQueryAlg.numRounds_bind, eval_reverseParAlg,
              eval_liftSubtype hpf_rev]
            dsimp only
            rw [ParQueryAlg.numRounds_bind, numRounds_queryDescendantsIn, hD_eval]
            rw [dite_eq_left hrD, ParQueryAlg.numRounds_bind, eval_liftSubtype hpf_fwd]
          have hk_mul_q : stepQ + (k - 1) * stepQ = k * stepQ := by
            have : 1 + (k - 1) = k := by omega
            calc stepQ + (k - 1) * stepQ = (1 + (k - 1)) * stepQ := by ring
              _ = k * stepQ := by rw [this]
          have hk_mul_r : stepR + (k - 1) * stepR = k * stepR := by
            have : 1 + (k - 1) = k := by omega
            calc stepR + (k - 1) * stepR = (1 + (k - 1)) * stepR := by ring
              _ = k * stepR := by rw [this]
          refine ⟨heval_step ▸ hgood.1, ?_, ?_⟩
          · rw [hq_step]; omega
          · rw [hr_step]; omega
        exact (MeasureTheory.measure_mono (μ := (multiIterTapePMF V d T fuel).toOuterMeasure)
          hsub_ev).trans (ih (k - 1) hk1 (R \ D) (acc ++ liftEdges D Tfwd) hclosed' hcard' hsub'
          hcov')
      have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_le_add (multiStepTapePMF V d T)
        (fun ω₀ => (multiIterTapePMF V d T fuel).map fun ωs => .cons ω₀ ωs) bad0 badLoop
        (ENNReal.ofReal (if n = 1 then 0 else (2 * ((k - 1 : ℕ) : ℝ)) / ((n : ℝ) ^ 3)))
        (fun ω₀ _ h => hstep_tail ω₀ h)
      refine hbind.trans ?_
      by_cases hn1 : n = 1
      · simp only [hn1, ↓reduceIte, ENNReal.ofReal_zero, add_zero]
        simpa [hn1] using hbad0_le
      · simp only [hn1, ↓reduceIte]
        calc (multiStepTapePMF V d T).toOuterMeasure bad0 +
              ENNReal.ofReal (2 * ((k - 1 : ℕ) : ℝ) / ((n : ℝ) ^ 3))
            ≤ ENNReal.ofReal (2 / ((n : ℝ) ^ 3)) +
                ENNReal.ofReal (2 * ((k - 1 : ℕ) : ℝ) / ((n : ℝ) ^ 3)) := by
              gcongr; simpa [hn1] using hbad0_le
          _ = ENNReal.ofReal (2 * (k : ℝ) / ((n : ℝ) ^ 3)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              rw [Nat.cast_sub hk_pos, Nat.cast_one]
              ring

/-- **Theorem `thm:multitree` (`main.tex:599-605`)**:
for any constant maximum degree `d ≥ 2`, there exist explicit constants `Q_const, R_const` such
that `learnMultitreeAlg d` learns every finite degree-`d` multitree `G = (V, E)` with
`a = (rootSet G).card` roots with probability at least `1 - 1 / |V|`, simultaneously outputting
`G` exactly and using at most `Q_const * a * |V| * max 1 ⌈log |V|⌉₊` (`O(a n log n)`) path
queries in at most `R_const * a * max 1 ⌈log |V|⌉₊` (`O(a log n)`) parallel rounds. -/
theorem thm_multitree (d : ℕ) (hd : 2 ≤ d) :
    ∃ (Q_const R_const : ℕ),
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : Digraph V},
        IsMultitree G →
        MaxDegreeLe G d →
        let a := (rootSet G).card
        1 - 1 / (Fintype.card V : ℝ) ≤
          ((learnMultitreeAlg d).toOuterMeasure {alg |
            ParQueryAlg.eval (pairPathOracle G) alg = G ∧
            ParQueryAlg.numQueries (pairPathOracle G) alg ≤
              Q_const * a * Fintype.card V * max 1 ⌈Real.log (Fintype.card V : ℝ)⌉₊ ∧
            ParQueryAlg.numRounds (pairPathOracle G) alg ≤
              R_const * a * max 1 ⌈Real.log (Fintype.card V : ℝ)⌉₊}).toReal := by
  let g := spanBaseThreshold 1 d
  let Kstep := 8 * d * (d + 3 + 5) + 1
  refine ⟨2 + 2 * max g 198 * Kstep, 2 + 36 * Kstep, ?_⟩
  intro V _ _ _ G hMT hdeg a
  set n := Fintype.card V
  set T := spanNumSteps d 3 n
  set M := max 1 ⌈Real.log (n : ℝ)⌉₊
  have hn_pos : 1 ≤ n := Fintype.card_pos
  have ha_le : a ≤ n := Finset.card_le_univ _
  have hT_le : T ≤ Kstep * M := by
    rw [show T = spanNumSteps d 3 n from rfl, spanNumSteps_eq]
    refine max_le ?_ ?_
    · exact Nat.le_mul_of_pos_left _ (by omega) |> le_trans (le_max_left 1 _)
    · have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn_pos)
      have hceil_R : (⌈8 * (d : ℝ) * (((d : ℝ) + 2) + (3 : ℝ) + 3) * Real.log (n : ℝ)⌉₊ : ℝ) ≤
          ((Kstep * M : ℕ) : ℝ) := by
        have hlt := Nat.ceil_lt_add_one
          (show (0 : ℝ) ≤ 8 * (d : ℝ) * (((d : ℝ) + 2) + (3 : ℝ) + 3) * Real.log (n : ℝ) by
            positivity)
        have hlog_le : Real.log (n : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
        have h1_le : (1 : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast le_max_left 1 ⌈Real.log (n : ℝ)⌉₊
        rw [Nat.cast_mul]
        have hK : (Kstep : ℝ) = 8 * (d : ℝ) * ((d : ℝ) + 3 + 5) + 1 := by
          push_cast [Kstep]; ring
        rw [hK]
        have hmul := mul_le_mul_of_nonneg_left hlog_le
          (show (0 : ℝ) ≤ 8 * (d : ℝ) * ((d : ℝ) + 3 + 5) by positivity)
        linarith
      exact_mod_cast hceil_R
  have hM1 : 1 ≤ M := le_max_left _ _
  have hQ_le : a * (2 * n + 2 * (max g 198 * T * n)) ≤
      (2 + 2 * max g 198 * Kstep) * a * n * M := by
    have h1 : 2 * n + 2 * (max g 198 * T * n) ≤ (2 + 2 * max g 198 * Kstep) * n * M := by
      calc 2 * n + 2 * (max g 198 * T * n)
          ≤ 2 * n * M + 2 * (max g 198 * (Kstep * M) * n) :=
            Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hT_le)))
        _ = (2 + 2 * max g 198 * Kstep) * n * M := by ring
    calc a * (2 * n + 2 * (max g 198 * T * n))
        ≤ a * ((2 + 2 * max g 198 * Kstep) * n * M) := Nat.mul_le_mul_left a h1
      _ = (2 + 2 * max g 198 * Kstep) * a * n * M := by ring
  have hR_le : a * (2 + 2 * (18 * T)) ≤ (2 + 36 * Kstep) * a * M := by
    have h1 : 2 + 2 * (18 * T) ≤ (2 + 36 * Kstep) * M := by
      calc 2 + 2 * (18 * T)
          ≤ 2 * M + 2 * (18 * (Kstep * M)) :=
            Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hT_le))
        _ = (2 + 36 * Kstep) * M := by ring
    calc a * (2 + 2 * (18 * T))
        ≤ a * ((2 + 36 * Kstep) * M) := Nat.mul_le_mul_left a h1
      _ = (2 + 36 * Kstep) * a * M := by ring
  let goodAlg : Set (ParQueryAlg (V × V) (Digraph V)) := {alg |
    ParQueryAlg.eval (pairPathOracle G) alg = G ∧
    ParQueryAlg.numQueries (pairPathOracle G) alg ≤
      (2 + 2 * max g 198 * Kstep) * a * n * M ∧
    ParQueryAlg.numRounds (pairPathOracle G) alg ≤ (2 + 36 * Kstep) * a * M}
  have hfail := learnMultitreeLoop_fail_le hd hMT hdeg n a ha_le Finset.univ []
    (fun _ _ _ _ => Finset.mem_univ _)
    (by simp [a]) (fun _ h => by simp at h) (fun _ _ h => absurd (Finset.mem_univ _) h)
  have hcompl_le : ((learnMultitreeAlg d).toOuterMeasure goodAlgᶜ).toReal ≤ 1 / (n : ℝ) := by
    rw [learnMultitreeAlg, PMF.toOuterMeasure_map_apply]
    have hsub_bad : (learnMultitreeDet d) ⁻¹' goodAlgᶜ ⊆ {ω |
        let alg := learnMultitreeLoop d g T n ω Finset.univ []
        ¬(edgeListDigraph (ParQueryAlg.eval (pairPathOracle G) alg) = G ∧
          ParQueryAlg.numQueries (pairPathOracle G) alg ≤
            a * (2 * n + 2 * (max g 198 * T * n)) ∧
          ParQueryAlg.numRounds (pairPathOracle G) alg ≤ a * (2 + 2 * (18 * T)))} := by
      intro ω hbad hgood
      apply hbad
      refine ⟨?_, ?_, ?_⟩
      · simpa [learnMultitreeDet] using hgood.1
      · exact (show ParQueryAlg.numQueries (pairPathOracle G) (learnMultitreeDet d ω) ≤
          a * (2 * n + 2 * (max g 198 * T * n)) by simpa [learnMultitreeDet] using hgood.2.1).trans
          hQ_le
      · exact (show ParQueryAlg.numRounds (pairPathOracle G) (learnMultitreeDet d ω) ≤
          a * (2 + 2 * (18 * T)) by simpa [learnMultitreeDet] using hgood.2.2).trans hR_le
    have h1 := (MeasureTheory.measure_mono
      (μ := (multiIterTapePMF V d T n).toOuterMeasure) hsub_bad).trans hfail
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (by split_ifs <;> positivity)] at h2
    refine h2.trans ?_
    by_cases hn1 : n = 1
    · rw [show (if n = 1 then (0 : ℝ) else 2 * (a : ℝ) / ((n : ℝ) ^ 3)) = 0 by simp [hn1]]
      positivity
    · rw [show (if n = 1 then (0 : ℝ) else 2 * (a : ℝ) / ((n : ℝ) ^ 3)) =
        2 * (a : ℝ) / ((n : ℝ) ^ 3) by simp [hn1]]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      have ha_leR : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha_le
      have hnum : 2 * (a : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 2 * (a : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = 1 * (n : ℝ) ^ 3 := by ring
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (learnMultitreeAlg d) goodAlg
  linarith

end MultitreeLearning

end Papers.arxiv_2208_04216
