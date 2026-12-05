/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Adriaens, Aristides Gionis,
   "Diameter Minimization by Shortcutting with Degree Constraints", arXiv:2209.00370,
   https://arxiv.org/abs/2209.00370, DOI: https://doi.org/10.1109/ICDM54844.2022.00095. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Complexity.Problems.SetCover
import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction
import Papers.arxiv_2209_00370.Defs
import Papers.arxiv_2209_00370.PathBounds
import Papers.arxiv_2209_00370.Reduction
import Papers.arxiv_2209_00370.SegmentApprox
import Papers.arxiv_2209_00370.SmallKAndVariants
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PCP.Approximation.SetCover.LundYannakakis
import Mathlib.Data.List.Enum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Polynomial-Time Inapproximability of `BCMD-M` / `BCMD-δ` and Non-Vacuity (`arXiv:2209.00370`)

This module formalizes Lemma 5 (`lem:inapprox`, `main.tex:1005–1028`) of Florian Adriaens and
Aristides Gionis, *"Diameter Minimization by Shortcutting with Degree Constraints"*
(`arXiv:2209.00370`), together with joint non-vacuity witnesses:

* **Optimization problems**: `bcmdMProblem` (`BCMD-M`) and `bcmdDProblem` (`BCMD-δ`) as instances
  of `Cslib.Complexity.MinOptProblem`.
* **Polynomial-time reduction & diameter-`≤ 3` oracle**: `reductionGraph`,
  `reductionGraph_induced_iso`, `computableInPolyTime_reductionGraph`, `diamLe3Bool`,
  `diamLe3Bool_eq_true_iff`, and `computableInPolyTime_diamLe3Bool`.
* **Lemma 5 (`lem:inapprox`)**: `no_polyTime_four_thirds_approx_bcmdM` and
  `no_polyTime_four_thirds_approx_bcmdD` proving that, assuming `P ≠ NP`, no polynomial-time
  `(4/3 - ε)`-approximation algorithm (`ε > 0`) exists for `BCMD-M` or `BCMD-δ` (via
  `Cslib.Complexity.GapSetCover_notMem_PromiseP`).
* **Non-vacuity witnesses**: `nonvacuity_path_and_approx` and `nonvacuity_reduction_and_bcmd`.
-/

namespace Papers.arxiv_2209_00370

section

section ComplexityInapprox

open Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

/-- Helper extracting an explicit finite edge list representing any `SimpleGraph` on the declared
vertices of a `Cslib.Complexity.Graph`. -/
private theorem exists_edgeList_induced_eq (G : Cslib.Complexity.Graph)
    (M : SimpleGraph {v // v ∈ G.vertices}) :
    ∃ E : List (ℕ × ℕ), (Cslib.Complexity.Graph.mk G.vertices E).induced = M := by
  classical
  let E : List (ℕ × ℕ) :=
    G.vertices.attach.flatMap fun u =>
      G.vertices.attach.flatMap fun v =>
        if M.Adj u v then [(u.1, v.1)] else []
  refine ⟨E, ?_⟩
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj, E,
    List.mem_flatMap, List.mem_attach, true_and, List.mem_ite_nil_right, List.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨⟨u', hu'⟩, ⟨v', hv'⟩, hAdj, rfl, rfl⟩ | ⟨⟨u', hu'⟩, ⟨v', hv'⟩, hAdj, rfl, rfl⟩⟩
    · exact hAdj
    · exact hAdj.symm
  · intro hAdj
    exact ⟨fun h => M.ne_of_adj hAdj (Subtype.ext h),
      Or.inl ⟨⟨u, hu⟩, ⟨v, hv⟩, hAdj, rfl, rfl⟩⟩

/-- Minimization problem formulation of `BCMD-M` (`δ = 1`, `Problem 1` / `Section 6`) in
`Cslib.Complexity.MinOptProblem`: instances are pairs `(G, k)` with `1 ≤ k` and `G.induced`
connected; feasible solutions are shortcut edge lists `E : List (ℕ × ℕ)` whose induced graph is a
valid matching shortcut of size `≤ k`; cost is the diameter of `G.induced ⊔ M.induced`. -/
noncomputable def bcmdMProblem :
    MinOptProblem (Cslib.Complexity.Graph × ℕ) (List (ℕ × ℕ)) where
  IsValid p := 1 ≤ p.2 ∧ p.1.induced.Connected
  Feasible p E := IsValidMatchingShortcut p.1.induced p.2
    (Cslib.Complexity.Graph.mk p.1.vertices E).induced
  cost p E := ((p.1.induced ⊔ (Cslib.Complexity.Graph.mk p.1.vertices E).induced).diam : ℝ)
  opt p := (optDiamDeg p.1.induced p.2 1 : ℝ)
  opt_le p E hval hfeas := by
    exact_mod_cast optDiamDeg_le_of_connected hval.2 hfeas
  exists_opt p _ := by
    obtain ⟨M, hM, hMeq⟩ := exists_isValidShortcut_diam_eq p.1.induced p.2 1
    obtain ⟨E, hE⟩ := exists_edgeList_induced_eq p.1 M
    refine ⟨E, ?_, ?_⟩
    · simpa [hE] using hM
    · simp [hE, hMeq]

/-- Minimization problem formulation of `BCMD-δ` (`Problem 1`) in `Cslib.Complexity.MinOptProblem`:
instances are `((G, k), δ)` with `1 ≤ k`, `1 ≤ δ`, and `G.induced` connected. -/
noncomputable def bcmdDProblem :
    MinOptProblem ((Cslib.Complexity.Graph × ℕ) × ℕ) (List (ℕ × ℕ)) where
  IsValid p := 1 ≤ p.1.2 ∧ 1 ≤ p.2 ∧ p.1.1.induced.Connected
  Feasible p E := IsValidShortcut p.1.1.induced p.1.2 p.2
    (Cslib.Complexity.Graph.mk p.1.1.vertices E).induced
  cost p E := ((p.1.1.induced ⊔ (Cslib.Complexity.Graph.mk p.1.1.vertices E).induced).diam : ℝ)
  opt p := (optDiamDeg p.1.1.induced p.1.2 p.2 : ℝ)
  opt_le p E hval hfeas := by
    exact_mod_cast optDiamDeg_le_of_connected hval.2.2 hfeas
  exists_opt p _ := by
    obtain ⟨M, hM, hMeq⟩ := exists_isValidShortcut_diam_eq p.1.1.induced p.1.2 p.2
    obtain ⟨E, hE⟩ := exists_edgeList_induced_eq p.1.1 M
    refine ⟨E, ?_, ?_⟩
    · simpa [hE] using hM
    · simp [hE, hMeq]

/-- Executable Boolean test for whether two declared vertices `u, v` of `G` are at distance `≤ 2`
in `G.induced`. -/
def distLe2Bool (G : Cslib.Complexity.Graph) (u v : ℕ) : Bool :=
  decide (u = v) || G.adjBool u v ||
    G.vertices.any fun w => G.adjBool u w && G.adjBool w v

/-- Executable Boolean test for whether `G.induced` has extended diameter at most `3`. -/
def diamLe3Bool (G : Cslib.Complexity.Graph) : Bool :=
  G.vertices.all fun u =>
    G.vertices.all fun v =>
      distLe2Bool G u v ||
        G.vertices.any fun w => G.adjBool u w && distLe2Bool G w v

private theorem distLe2Bool_eq_true_iff (G : Cslib.Complexity.Graph)
    {u v : ℕ} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) :
    distLe2Bool G u v = true ↔ G.induced.edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ 2 := by
  simp only [distLe2Bool, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true, Cslib.Complexity.Graph.adjBool_eq_true_iff]
  constructor
  · rintro ((rfl | hadj) | ⟨w, hw, h1, h2⟩)
    · simp
    · have hadj' : G.induced.Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
      exact ((SimpleGraph.Walk.cons hadj' .nil).edist_le).trans (by norm_num)
    · have hw1 : G.induced.Adj ⟨u, hu⟩ ⟨w, hw⟩ := h1
      have hw2 : G.induced.Adj ⟨w, hw⟩ ⟨v, hv⟩ := h2
      simpa using (SimpleGraph.Walk.cons hw1 (SimpleGraph.Walk.cons hw2 .nil)).edist_le
  · intro hed
    have hne : G.induced.edist ⟨u, hu⟩ ⟨v, hv⟩ ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed
    obtain ⟨q, hqeq⟩ := (SimpleGraph.edist_ne_top_iff_reachable.mp hne).exists_walk_length_eq_edist
    have hqlen : q.length ≤ 2 := ENat.natCast_le_natCast.mp (hqeq.symm ▸ hed)
    cases q with
    | nil => exact Or.inl (Or.inl rfl)
    | @cons _ w _ h1 q1 =>
      cases q1 with
      | nil => exact Or.inl (Or.inr h1)
      | @cons _ z _ h2 q2 =>
        cases q2 with
        | nil => exact Or.inr ⟨w.1, w.2, h1, h2⟩
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons] at hqlen
          omega

/-- Correctness of `diamLe3Bool`: `diamLe3Bool G = true ↔ G.induced.ediam ≤ 3`. -/
theorem diamLe3Bool_eq_true_iff (G : Cslib.Complexity.Graph) :
    diamLe3Bool G = true ↔ G.induced.ediam ≤ 3 := by
  simp only [diamLe3Bool, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, Cslib.Complexity.Graph.adjBool_eq_true_iff, SimpleGraph.ediam_le_iff]
  constructor
  · intro h ⟨u, hu⟩ ⟨v, hv⟩
    rcases h u hu v hv with h2 | ⟨w, hw, h1, h2⟩
    · exact ((distLe2Bool_eq_true_iff G hu hv).mp h2).trans (by norm_num)
    · have hw1 : G.induced.Adj ⟨u, hu⟩ ⟨w, hw⟩ := h1
      have hstep : G.induced.edist ⟨u, hu⟩ ⟨w, hw⟩ ≤ 1 := by
        simpa using (SimpleGraph.Walk.cons hw1 .nil).edist_le
      have hrest : G.induced.edist ⟨w, hw⟩ ⟨v, hv⟩ ≤ 2 :=
        (distLe2Bool_eq_true_iff G hw hv).mp h2
      calc G.induced.edist ⟨u, hu⟩ ⟨v, hv⟩
          ≤ G.induced.edist ⟨u, hu⟩ ⟨w, hw⟩ + G.induced.edist ⟨w, hw⟩ ⟨v, hv⟩ :=
            SimpleGraph.edist_triangle
        _ ≤ 1 + 2 := add_le_add hstep hrest
        _ = 3 := by norm_num
  · intro h u hu v hv
    have hed : G.induced.edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ 3 := h ⟨u, hu⟩ ⟨v, hv⟩
    have hne : G.induced.edist ⟨u, hu⟩ ⟨v, hv⟩ ≠ ⊤ := ne_top_of_le_ne_top (by simp) hed
    obtain ⟨q, hqeq⟩ := (SimpleGraph.edist_ne_top_iff_reachable.mp hne).exists_walk_length_eq_edist
    have hqlen : q.length ≤ 3 := ENat.natCast_le_natCast.mp (hqeq.symm ▸ hed)
    cases q with
    | nil =>
      exact Or.inl ((distLe2Bool_eq_true_iff G hu hv).mpr (by simp))
    | @cons _ w _ h1 q1 =>
      have hq1 : G.induced.edist w ⟨v, hv⟩ ≤ 2 := by
        have hlen : q1.length ≤ 2 := by simp only [SimpleGraph.Walk.length_cons] at hqlen; omega
        exact q1.edist_le.trans (by exact_mod_cast hlen)
      exact Or.inr ⟨w.1, w.2, h1, (distLe2Bool_eq_true_iff G w.2 hv).mpr hq1⟩

/-- Polynomial-time computability of `distLe2Bool`. -/
private theorem computableInPolyTime_distLe2Bool :
    ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => distLe2Bool q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
  have hG : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1)
      (encPair (encPair encGraph encNat) encNat) encGraph :=
    (fst _ _).comp (fst _ _)
  have hu : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.2)
      (encPair (encPair encGraph encNat) encNat) encNat :=
    (snd _ _).comp (fst _ _)
  have hv : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.2)
      (encPair (encPair encGraph encNat) encNat) encNat :=
    snd _ _
  have heq : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => decide (q.1.2 = q.2))
      (encPair (encPair encGraph encNat) encNat) encBool := by
    have hfn : (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => decide (q.1.2 = q.2)) =
        not ∘ fun q => decide (q.1.2 ≠ q.2) := by
      funext q; simp
    rw [hfn]
    exact bool_not.comp (decide_ne hu hv)
  have hadj : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.adjBool q.1.2 q.2)
      (encPair (encPair encGraph encNat) encNat) encBool :=
    Cslib.Complexity.Graph.computableInPolyTime_adjBool
  have hverts : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.vertices)
      (encPair (encPair encGraph encNat) encNat) (encList encNat) :=
    encGraph_vertices_polyTime hG
  have hpath2 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        q.1.1.vertices.any fun w => q.1.1.adjBool q.1.2 w && q.1.1.adjBool w q.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
    refine anyWithInput hverts ?_
    let encQ := encPair (encPair encGraph encNat) encNat
    have hG' := hG.comp (fst encQ encNat)
    have hu' := hu.comp (fst encQ encNat)
    have hv' := hv.comp (fst encQ encNat)
    have hw' := snd encQ encNat
    exact bool_and.comp
      ((Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hG' hu' hw').prod
       (Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hG' hw' hv'))
  exact bool_or' (bool_or' heq hadj) hpath2

/-- Polynomial-time computability of `diamLe3Bool`. -/
theorem computableInPolyTime_diamLe3Bool :
    ComputableInPolyTime diamLe3Bool encGraph encBool := by
  have hdist_comp : ∀ {γ : Type} {enc : γ ↪ List Bool}
      {G : γ → Cslib.Complexity.Graph} {u v : γ → ℕ},
      ComputableInPolyTime G enc encGraph →
      ComputableInPolyTime u enc encNat →
      ComputableInPolyTime v enc encNat →
      ComputableInPolyTime (fun x => distLe2Bool (G x) (u x) (v x)) enc encBool :=
    fun hG hu hv => computableInPolyTime_distLe2Bool.comp ((hG.prod hu).prod hv)
  refine allWithInput (encGraph_vertices_polyTime (id' (encIn := encGraph))) ?_
  refine allWithInput (encGraph_vertices_polyTime (fst encGraph encNat)) ?_
  have hG : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1)
      (encPair (encPair encGraph encNat) encNat) encGraph :=
    (fst _ _).comp (fst _ _)
  have hu : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.2)
      (encPair (encPair encGraph encNat) encNat) encNat :=
    (snd _ _).comp (fst _ _)
  have hv : ComputableInPolyTime (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.2)
      (encPair (encPair encGraph encNat) encNat) encNat :=
    snd _ _
  have hpath3 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        q.1.1.vertices.any fun w => q.1.1.adjBool q.1.2 w && distLe2Bool q.1.1 w q.2)
      (encPair (encPair encGraph encNat) encNat) encBool := by
    refine anyWithInput (encGraph_vertices_polyTime hG) ?_
    let encQ := encPair (encPair encGraph encNat) encNat
    have hG' := hG.comp (fst encQ encNat)
    have hu' := hu.comp (fst encQ encNat)
    have hv' := hv.comp (fst encQ encNat)
    have hw' := snd encQ encNat
    exact bool_and.comp
      ((Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hG' hu' hw').prod
       (hdist_comp hG' hw' hv'))
  exact bool_or' (hdist_comp hG hu hv) hpath3

/-- Local executable membership check on `List ℕ` to avoid unexported `List.elem`
specializations. -/
private def natMemList (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => (a == x) || natMemList a xs

private theorem natMemList_eq_decide (a : ℕ) (l : List ℕ) :
    natMemList a l = decide (a ∈ l) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [natMemList, ih, List.mem_cons]
    by_cases hax : a = x <;> by_cases hmem : a ∈ xs <;> simp [hax, hmem]

/-- Polynomial-time construction of the reduction graph `H(S, min |S.sets| k)` as a
`Cslib.Complexity.Graph`. Vertex numbering:
- `0` represents `a`; `1` represents `b`;
- `2 + r` (`0 ≤ r < m + 1`) represents `x r` where `m = min S.sets.length k`;
- `2 + (m + 1) + i` (`0 ≤ i < S.sets.length`) represents `s i`;
- `2 + (m + 1) + S.sets.length + j` (`0 ≤ j < S.ground.length`) represents `u j`. -/
def reductionGraph (p : SetSystem × ℕ) : Cslib.Complexity.Graph :=
  let m := min p.1.sets.length p.2
  let nS := p.1.sets.length
  let nU := p.1.ground.length
  let verts := List.range (2 + (m + 1) + nS + nU)
  let eAB : List (ℕ × ℕ) := [(0, 1)]
  let eBX : List (ℕ × ℕ) := (List.range (m + 1)).map fun r => (1, 2 + r)
  let eXX : List (ℕ × ℕ) := (List.range (m + 1)).flatMap fun r₁ =>
    (List.range (m + 1)).map fun r₂ => (2 + r₁, 2 + r₂)
  let eAS : List (ℕ × ℕ) := (List.range nS).map fun i => (0, 2 + (m + 1) + i)
  let eSS : List (ℕ × ℕ) := (List.range nS).flatMap fun i₁ =>
    (List.range nS).map fun i₂ => (2 + (m + 1) + i₁, 2 + (m + 1) + i₂)
  let eSU : List (ℕ × ℕ) :=
    p.1.sets.zipIdx.flatMap fun si =>
      p.1.ground.zipIdx.flatMap fun gj =>
        if natMemList gj.1 si.1 then
          [(2 + (m + 1) + si.2, 2 + (m + 1) + nS + gj.2)]
        else []
  ⟨verts, eAB ++ eBX ++ eXX ++ eAS ++ eSS ++ eSU⟩

/-- Graph isomorphism between `(reductionGraph (S, k)).induced` and `reductionSimpleGraph`
for `m = min S.sets.length k` and `mem i j := S.ground[j] ∈ S.sets[i]`. -/
theorem reductionGraph_induced_iso (S : SetSystem) (k : ℕ) :
    Nonempty ((reductionGraph (S, k)).induced ≃g
      reductionSimpleGraph (p := S.sets.length) (l := S.ground.length)
        (min S.sets.length k) (fun i j => S.ground[j] ∈ S.sets[i])) := by
  let m := min S.sets.length k
  let nS := S.sets.length
  let nU := S.ground.length
  let N := 2 + (m + 1) + nS + nU
  let H := reductionGraph (S, k)
  let H' := reductionSimpleGraph (p := nS) (l := nU) m (fun i j => S.ground[j] ∈ S.sets[i])
  have hmem_v : ∀ v : ℕ, v ∈ H.vertices ↔ v < N := fun v => by
    simp [H, reductionGraph, N, m, nS, nU]
  let toV : ReductionVert nS nU m → {v : ℕ // v ∈ H.vertices}
    | .a => ⟨0, (hmem_v 0).mpr (by omega)⟩
    | .b => ⟨1, (hmem_v 1).mpr (by omega)⟩
    | .x r => ⟨2 + r.val, (hmem_v _).mpr (by omega)⟩
    | .s i => ⟨2 + (m + 1) + i.val, (hmem_v _).mpr (by omega)⟩
    | .u j => ⟨2 + (m + 1) + nS + j.val, (hmem_v _).mpr (by omega)⟩
  let ofV : {v : ℕ // v ∈ H.vertices} → ReductionVert nS nU m := fun ⟨v, hv⟩ =>
    have hvN : v < N := (hmem_v v).mp hv
    if h0 : v = 0 then .a
    else if h1 : v = 1 then .b
    else if h2 : v < 2 + (m + 1) then .x ⟨v - 2, by omega⟩
    else if h3 : v < 2 + (m + 1) + nS then .s ⟨v - (2 + (m + 1)), by omega⟩
    else .u ⟨v - (2 + (m + 1) + nS), by omega⟩
  have hleft : Function.LeftInverse ofV toV := by
    intro w
    cases w with
    | a => simp [ofV, toV]
    | b => simp [ofV, toV]
    | x r =>
      have hr := r.isLt
      simp only [ofV, toV]
      split_ifs <;> try omega
      exact congrArg ReductionVert.x (Fin.ext (by dsimp; omega))
    | s i =>
      have hi := i.isLt
      simp only [ofV, toV]
      split_ifs <;> try omega
      exact congrArg ReductionVert.s (Fin.ext (by dsimp; omega))
    | u j =>
      have hj := j.isLt
      simp only [ofV, toV]
      split_ifs <;> try omega
      exact congrArg ReductionVert.u (Fin.ext (by dsimp; omega))
  have hright : Function.RightInverse ofV toV := by
    rintro ⟨v, hv⟩
    have hvN : v < N := (hmem_v v).mp hv
    simp only [ofV]
    split_ifs <;> apply Subtype.ext <;> dsimp [toV] <;> omega
  have hmem_eSU : ∀ a b : ℕ,
      (a, b) ∈ (S.sets.zipIdx.flatMap fun si =>
        S.ground.zipIdx.flatMap fun gj =>
          if natMemList gj.1 si.1 then
            [(2 + (m + 1) + si.2, 2 + (m + 1) + nS + gj.2)]
          else []) ↔
      ∃ (i : Fin nS) (j : Fin nU),
        S.ground[j] ∈ S.sets[i] ∧
        a = 2 + (m + 1) + i.val ∧ b = 2 + (m + 1) + nS + j.val := by
    intro a b
    simp only [List.mem_flatMap, List.exists_mem_zipIdx', List.mem_ite_nil_right,
      natMemList_eq_decide, decide_eq_true_eq, List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, j, hj, hgA, ha, hb⟩
      exact ⟨⟨i, hi⟩, ⟨j, hj⟩, hgA, ha, hb⟩
    · rintro ⟨i, j, hgA, ha, hb⟩
      exact ⟨i.val, i.isLt, j.val, j.isLt, hgA, ha, hb⟩
  have hedge_dir : ∀ a b : ℕ, (a, b) ∈ H.edges ↔
      (a = 0 ∧ b = 1) ∨
      (∃ r < m + 1, a = 1 ∧ b = 2 + r) ∨
      (∃ r₁ < m + 1, ∃ r₂ < m + 1, a = 2 + r₁ ∧ b = 2 + r₂) ∨
      (∃ i < nS, a = 0 ∧ b = 2 + (m + 1) + i) ∨
      (∃ i₁ < nS, ∃ i₂ < nS, a = 2 + (m + 1) + i₁ ∧ b = 2 + (m + 1) + i₂) ∨
      (∃ (i : Fin nS) (j : Fin nU), S.ground[j] ∈ S.sets[i] ∧
        a = 2 + (m + 1) + i.val ∧ b = 2 + (m + 1) + nS + j.val) := by
    intro a b
    simp only [H, reductionGraph, List.mem_append, List.mem_singleton, Prod.mk.injEq,
      List.mem_map, List.mem_range, List.mem_flatMap, hmem_eSU, m, nS, nU]
    constructor
    · rintro (((((h | ⟨r, hr, ha, hb⟩) | ⟨r₁, hr₁, r₂, hr₂, ha, hb⟩) |
          ⟨i, hi, ha, hb⟩) | ⟨i₁, hi₁, i₂, hi₂, ha, hb⟩) | hsu)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨r, hr, ha.symm, hb.symm⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨r₁, hr₁, r₂, hr₂, ha.symm, hb.symm⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, ha.symm, hb.symm⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i₁, hi₁, i₂, hi₂, ha.symm, hb.symm⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hsu))))
    · rintro (h | ⟨r, hr, ha, hb⟩ | ⟨r₁, hr₁, r₂, hr₂, ha, hb⟩ |
          ⟨i, hi, ha, hb⟩ | ⟨i₁, hi₁, i₂, hi₂, ha, hb⟩ | hsu)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨r, hr, ha.symm, hb.symm⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨r₁, hr₁, r₂, hr₂, ha.symm, hb.symm⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨i, hi, ha.symm, hb.symm⟩))
      · exact Or.inl (Or.inr ⟨i₁, hi₁, i₂, hi₂, ha.symm, hb.symm⟩)
      · exact Or.inr hsu
  have htoV_inj : ∀ {x y : ReductionVert nS nU m}, (toV x).1 = (toV y).1 → x = y := by
    intro x y h
    have hsub : toV x = toV y := Subtype.ext h
    calc x = ofV (toV x) := (hleft x).symm
      _ = ofV (toV y) := congrArg ofV hsub
      _ = y := hleft y
  have hedge_iff : ∀ v w : ReductionVert nS nU m,
      H.induced.Adj (toV v) (toV w) ↔ H'.Adj v w := by
    intro v w
    rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj,
      hedge_dir, hedge_dir, reductionSimpleGraph_adj_iff]
    constructor
    · rintro ⟨hne, h | h⟩
      · rcases h with ⟨h1, h2⟩ | ⟨r, hr, h1, h2⟩ | ⟨r₁, hr₁, r₂, hr₂, h1, h2⟩ |
            ⟨i, hi, h1, h2⟩ | ⟨i₁, hi₁, i₂, hi₂, h1, h2⟩ | ⟨i, j, hmem, h1, h2⟩
        · exact Or.inl ⟨htoV_inj h1, htoV_inj h2⟩
        · exact Or.inr (Or.inr (Or.inl ⟨⟨r, hr⟩, htoV_inj h1, htoV_inj h2⟩))
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, fun heq => hne (by
                have hval : r₁ = r₂ := congrArg Fin.val heq; rw [h1, h2, hval]),
              htoV_inj h1, htoV_inj h2⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨⟨i, hi⟩, htoV_inj h1, htoV_inj h2⟩)))))
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩, fun heq => hne (by
                have hval : i₁ = i₂ := congrArg Fin.val heq; rw [h1, h2, hval]),
              htoV_inj h1, htoV_inj h2⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨i, j, hmem, htoV_inj h1, htoV_inj h2⟩))))))))
      · rcases h with ⟨h1, h2⟩ | ⟨r, hr, h1, h2⟩ | ⟨r₁, hr₁, r₂, hr₂, h1, h2⟩ |
            ⟨i, hi, h1, h2⟩ | ⟨i₁, hi₁, i₂, hi₂, h1, h2⟩ | ⟨i, j, hmem, h1, h2⟩
        · exact Or.inr (Or.inl ⟨htoV_inj h2, htoV_inj h1⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨r, hr⟩, htoV_inj h2, htoV_inj h1⟩)))
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨⟨r₂, hr₂⟩, ⟨r₁, hr₁⟩, fun heq => hne (by
                have hval : r₂ = r₁ := congrArg Fin.val heq; rw [h2, h1, hval]),
              htoV_inj h2, htoV_inj h1⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨⟨i, hi⟩, htoV_inj h2, htoV_inj h1⟩))))))
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨⟨i₂, hi₂⟩, ⟨i₁, hi₁⟩, fun heq => hne (by
                have hval : i₂ = i₁ := congrArg Fin.val heq; rw [h2, h1, hval]),
              htoV_inj h2, htoV_inj h1⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨i, j, hmem, htoV_inj h2, htoV_inj h1⟩))))))))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨r, rfl, rfl⟩ | ⟨r, rfl, rfl⟩ |
          ⟨r₁, r₂, hne, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ |
          ⟨i₁, i₂, hne, rfl, rfl⟩ | ⟨i, j, hmem, rfl, rfl⟩ | ⟨i, j, hmem, rfl, rfl⟩)
      · exact ⟨by dsimp [toV]; omega, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨by dsimp [toV]; omega, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨by dsimp [toV]; omega, Or.inl (Or.inr (Or.inl ⟨r.val, r.isLt, rfl, rfl⟩))⟩
      · exact ⟨by dsimp [toV]; omega, Or.inr (Or.inr (Or.inl ⟨r.val, r.isLt, rfl, rfl⟩))⟩
      · exact ⟨fun h => hne (Fin.ext (by dsimp [toV] at h; omega)),
          Or.inl (Or.inr (Or.inr (Or.inl ⟨r₁.val, r₁.isLt, r₂.val, r₂.isLt, rfl, rfl⟩)))⟩
      · exact ⟨by dsimp [toV]; omega,
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨i.val, i.isLt, rfl, rfl⟩))))⟩
      · exact ⟨by dsimp [toV]; omega,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i.val, i.isLt, rfl, rfl⟩))))⟩
      · exact ⟨fun h => hne (Fin.ext (by dsimp [toV] at h; omega)),
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨i₁.val, i₁.isLt, i₂.val, i₂.isLt, rfl, rfl⟩)))))⟩
      · exact ⟨by dsimp [toV]; omega,
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hmem, rfl, rfl⟩)))))⟩
      · exact ⟨by dsimp [toV]; omega,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hmem, rfl, rfl⟩)))))⟩
  exact ⟨{ toEquiv := ⟨ofV, toV, hright, hleft⟩
           map_rel_iff' := by
             intro x y
             have hx : toV (ofV x) = x := hright x
             have hy : toV (ofV y) = y := hright y
             conv_rhs => rw [← hx, ← hy]
             exact (hedge_iff (ofV x) (ofV y)).symm }⟩

/-- Helper transferring optimal diameter `optEdiamDeg` across a graph isomorphism on finite graphs.
-/
private theorem optEdiamDeg_le_of_iso {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (k δ : ℕ) :
    optEdiamDeg H k δ ≤ optEdiamDeg G k δ := by
  obtain ⟨M, hM, hMeq⟩ := exists_isValidShortcut_ediam_eq G k δ
  rw [← hMeq]
  let M' : SimpleGraph W :=
    { Adj := fun x y => M.Adj (φ.symm x) (φ.symm y)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => M.loopless.irrefl _ h⟩ }
  have hM' : IsValidShortcut H k δ M' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [disjoint_iff_inf_le]
      intro x y ⟨hH, hM2⟩
      have hG : G.Adj (φ.symm x) (φ.symm y) := φ.symm.map_rel_iff.mpr hH
      exact (disjoint_iff_inf_le.mp hM.disjoint) ⟨hG, hM2⟩
    · have heq : M'.edgeSet = (Sym2.map φ) '' M.edgeSet := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [SimpleGraph.mem_edgeSet, Set.mem_image, M']
          constructor
          · intro h
            refine ⟨s(φ.symm x, φ.symm y), h, ?_⟩
            change s(φ (φ.symm x), φ (φ.symm y)) = s(x, y)
            simp
          · rintro ⟨e', he', heq⟩
            induction e' using Sym2.ind with
            | _ a b =>
              change s(φ a, φ b) = s(x, y) at heq
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simpa using he'
              · simpa using he'.symm
      have hinj : Function.Injective (Sym2.map φ) := Sym2.map.injective φ.injective
      rw [heq, hinj.injOn.ncard_image]
      exact hM.card_le
    · intro x
      have heq : M'.neighborSet x = φ '' M.neighborSet (φ.symm x) := by
        ext y
        simp only [SimpleGraph.mem_neighborSet, Set.mem_image, M']
        constructor
        · intro h; exact ⟨φ.symm y, h, by simp⟩
        · rintro ⟨a, ha, rfl⟩; simpa using ha
      rw [heq, φ.injective.injOn.ncard_image]
      exact hM.degree_le (φ.symm x)
  have hiso : (G ⊔ M) ≃g (H ⊔ M') :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := by
        intro a b
        simp only [SimpleGraph.sup_adj, M', RelIso.coe_fn_toEquiv]
        have hMiff : M.Adj (φ.symm (φ a)) (φ.symm (φ b)) ↔ M.Adj a b := by
          simp
        exact or_congr φ.map_rel_iff hMiff }
  have hed : (H ⊔ M').ediam = (G ⊔ M).ediam := by
    have h1 : ∀ a b : V, (H ⊔ M').edist (hiso a) (hiso b) = (G ⊔ M).edist a b := fun a b =>
      hiso.edist_eq a b
    apply le_antisymm
    · rw [SimpleGraph.ediam_le_iff]
      intro x y
      have := h1 (hiso.symm x) (hiso.symm y)
      simp only [RelIso.apply_symm_apply] at this
      rw [this]
      exact SimpleGraph.edist_le_ediam
    · rw [SimpleGraph.ediam_le_iff]
      intro a b
      rw [← h1 a b]
      exact SimpleGraph.edist_le_ediam
  exact (optEdiamDeg_le hM').trans (le_of_eq hed)

private theorem optEdiamDeg_congr {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k δ : ℕ) :
    optEdiamDeg G k δ = optEdiamDeg H k δ :=
  le_antisymm (optEdiamDeg_le_of_iso e.symm k δ) (optEdiamDeg_le_of_iso e k δ)

/-- Helper lifting `f` to `fun a => [f a]` in polynomial time without unfolding encodings. -/
private theorem computableInPolyTime_singleton {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encA encB) :
    ComputableInPolyTime (fun a => [f a]) encA (encList encB) :=
  (cons encB).comp (hf.prod (const (encOut := encList encB) []))

/-- Polynomial-time computability of `reductionGraph`. -/
theorem computableInPolyTime_reductionGraph :
    ComputableInPolyTime reductionGraph encSetCover encGraph := by
  have hsets : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.sets)
      encSetCover encNatSetList :=
    computableInPolyTime_setSystemSets.comp (fst _ _)
  have hground : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.ground)
      encSetCover (encList encNat) :=
    computableInPolyTime_setSystemGround.comp (fst _ _)
  have hnS : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.sets.length)
      encSetCover encUnary :=
    (length_list (encList encNat)).comp hsets
  have hnU : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.ground.length)
      encSetCover encUnary :=
    (length_list encNat).comp hground
  have hm : ComputableInPolyTime (fun p : SetSystem × ℕ => min p.1.sets.length p.2)
      encSetCover encUnary :=
    binary_min_unary' hnS (snd _ _)
  have hm1 : ComputableInPolyTime (fun p : SetSystem × ℕ => min p.1.sets.length p.2 + 1)
      encSetCover encUnary :=
    unary_add' hm (const 1)
  have h2m1 : ComputableInPolyTime (fun p : SetSystem × ℕ => 2 + (min p.1.sets.length p.2 + 1))
      encSetCover encUnary :=
    unary_add' (const 2) hm1
  have h2m1S : ComputableInPolyTime
      (fun p : SetSystem × ℕ => 2 + (min p.1.sets.length p.2 + 1) + p.1.sets.length)
      encSetCover encUnary :=
    unary_add' h2m1 hnS
  have hN : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        2 + (min p.1.sets.length p.2 + 1) + p.1.sets.length + p.1.ground.length)
      encSetCover encUnary :=
    unary_add' h2m1S hnU
  have hverts : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        List.range (2 + (min p.1.sets.length p.2 + 1) + p.1.sets.length + p.1.ground.length))
      encSetCover (encList encNat) := by
    have h1 := mapWith (unary_to_binary.comp (snd encSetCover encUnary))
      (id' (encIn := encSetCover)) (unary_range' hN)
    simpa using h1
  have hrange_m1 : ComputableInPolyTime
      (fun p : SetSystem × ℕ => List.range (min p.1.sets.length p.2 + 1))
      encSetCover (encList encUnary) :=
    unary_range' hm1
  have hrange_nS : ComputableInPolyTime
      (fun p : SetSystem × ℕ => List.range p.1.sets.length)
      encSetCover (encList encUnary) :=
    unary_range' hnS
  have heAB : ComputableInPolyTime (fun _ : SetSystem × ℕ => ([(0, 1)] : List (ℕ × ℕ)))
      encSetCover (encList (encPair encNat encNat)) :=
    const [(0, 1)]
  have heBX : ComputableInPolyTime
      (fun p : SetSystem × ℕ => (List.range (min p.1.sets.length p.2 + 1)).map fun r => (1, 2 + r))
      encSetCover (encList (encPair encNat encNat)) := by
    refine mapWith (f := fun q : (SetSystem × ℕ) × ℕ => (1, 2 + q.2)) ?_
      (id' (encIn := encSetCover)) hrange_m1
    exact (const 1).prod (unary_to_binary.comp (unary_add' (const 2) (snd _ _)))
  have heXX : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        (List.range (min p.1.sets.length p.2 + 1)).flatMap fun r₁ =>
          (List.range (min p.1.sets.length p.2 + 1)).map fun r₂ => (2 + r₁, 2 + r₂))
      encSetCover (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hrange_m1 ?_
    refine mapWith (f := fun q : ((SetSystem × ℕ) × ℕ) × ℕ => (2 + q.1.2, 2 + q.2)) ?_
      (id' (encIn := encPair encSetCover encUnary))
      (hrange_m1.comp (fst encSetCover encUnary))
    have hr1 := (snd encSetCover encUnary).comp (fst (encPair encSetCover encUnary) encUnary)
    have hr2 := snd (encPair encSetCover encUnary) encUnary
    exact (unary_to_binary.comp (unary_add' (const 2) hr1)).prod
      (unary_to_binary.comp (unary_add' (const 2) hr2))
  have heAS : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        (List.range p.1.sets.length).map fun i => (0, 2 + (min p.1.sets.length p.2 + 1) + i))
      encSetCover (encList (encPair encNat encNat)) := by
    refine mapWith
      (f := fun q : (SetSystem × ℕ) × ℕ => (0, 2 + (min q.1.1.sets.length q.1.2 + 1) + q.2)) ?_
      (id' (encIn := encSetCover)) hrange_nS
    exact (const 0).prod
      (unary_to_binary.comp (unary_add' (h2m1.comp (fst _ _)) (snd _ _)))
  have heSS : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        (List.range p.1.sets.length).flatMap fun i₁ =>
          (List.range p.1.sets.length).map fun i₂ =>
            (2 + (min p.1.sets.length p.2 + 1) + i₁, 2 + (min p.1.sets.length p.2 + 1) + i₂))
      encSetCover (encList (encPair encNat encNat)) := by
    refine flatMapWithInput hrange_nS ?_
    refine mapWith
      (f := fun q : ((SetSystem × ℕ) × ℕ) × ℕ =>
        (2 + (min q.1.1.1.sets.length q.1.1.2 + 1) + q.1.2,
         2 + (min q.1.1.1.sets.length q.1.1.2 + 1) + q.2)) ?_
      (id' (encIn := encPair encSetCover encUnary))
      (hrange_nS.comp (fst encSetCover encUnary))
    have hbase := (h2m1.comp (fst encSetCover encUnary)).comp
      (fst (encPair encSetCover encUnary) encUnary)
    have hi1 := (snd encSetCover encUnary).comp (fst (encPair encSetCover encUnary) encUnary)
    have hi2 := snd (encPair encSetCover encUnary) encUnary
    exact (unary_to_binary.comp (unary_add' hbase hi1)).prod
      (unary_to_binary.comp (unary_add' hbase hi2))
  have heSU : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        p.1.sets.zipIdx.flatMap fun si =>
          p.1.ground.zipIdx.flatMap fun gj =>
            if natMemList gj.1 si.1 then
              [(2 + (min p.1.sets.length p.2 + 1) + si.2,
                2 + (min p.1.sets.length p.2 + 1) + p.1.sets.length + gj.2)]
            else [])
      encSetCover (encList (encPair encNat encNat)) := by
    have hsets_z := (zipIdx (encList encNat)).comp hsets
    refine flatMapWithInput hsets_z ?_
    have hground_z := ((zipIdx encNat).comp hground).comp
      (fst encSetCover (encPair (encList encNat) encUnary))
    refine flatMapWithInput hground_z ?_
    let encQ :=
      encPair (encPair encSetCover (encPair (encList encNat) encUnary)) (encPair encNat encUnary)
    have hp : ComputableInPolyTime
        (fun q : ((SetSystem × ℕ) × (List ℕ × ℕ)) × (ℕ × ℕ) => q.1.1) encQ encSetCover :=
      (fst _ _).comp (fst _ _)
    have hsi : ComputableInPolyTime
        (fun q : ((SetSystem × ℕ) × (List ℕ × ℕ)) × (ℕ × ℕ) => q.1.2)
        encQ (encPair (encList encNat) encUnary) :=
      (snd _ _).comp (fst _ _)
    have hgj : ComputableInPolyTime
        (fun q : ((SetSystem × ℕ) × (List ℕ × ℕ)) × (ℕ × ℕ) => q.2)
        encQ (encPair encNat encUnary) :=
      snd _ _
    have hcond : ComputableInPolyTime
        (fun q : ((SetSystem × ℕ) × (List ℕ × ℕ)) × (ℕ × ℕ) => natMemList q.2.1 q.1.2.1)
        encQ encBool := by
      have hmem_fn : (fun q : ((SetSystem × ℕ) × (List ℕ × ℕ)) × (ℕ × ℕ) =>
          natMemList q.2.1 q.1.2.1) =
          fun q => q.1.2.1.any fun y => decide (y = q.2.1) := by
        funext q
        rw [natMemList_eq_decide]
        by_cases h : q.2.1 ∈ q.1.2.1
        · rw [decide_eq_true h, eq_comm, List.any_eq_true]
          exact ⟨q.2.1, h, by simp⟩
        · rw [decide_eq_false h, eq_comm, List.any_eq_false]
          intro y hy
          rw [decide_eq_true_eq]
          intro heq
          exact h (heq ▸ hy)
      rw [hmem_fn]
      refine anyWithInput ((fst (encList encNat) encUnary).comp hsi) ?_
      have hfn : (fun r : (((SetSystem × ℕ) × (List ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
          decide (r.2 = r.1.2.1)) =
          not ∘ fun r => decide (r.2 ≠ r.1.2.1) := by
        funext r; simp
      rw [hfn]
      exact bool_not.comp (decide_ne (snd encQ encNat)
        (((fst encNat encUnary).comp hgj).comp (fst encQ encNat)))
    have hsId : ComputableInPolyTime
        (fun q : ((SetSystem × ℕ) × (List ℕ × ℕ)) × (ℕ × ℕ) =>
          2 + (min q.1.1.1.sets.length q.1.1.2 + 1) + q.1.2.2) encQ encNat :=
      unary_to_binary.comp (unary_add' (h2m1.comp hp) ((snd (encList encNat) encUnary).comp hsi))
    have huId : ComputableInPolyTime
        (fun q : ((SetSystem × ℕ) × (List ℕ × ℕ)) × (ℕ × ℕ) =>
          2 + (min q.1.1.1.sets.length q.1.1.2 + 1) + q.1.1.1.sets.length + q.2.2) encQ encNat :=
      unary_to_binary.comp (unary_add' (h2m1S.comp hp) ((snd encNat encUnary).comp hgj))
    exact ite' hcond (computableInPolyTime_singleton (hsId.prod huId))
      (const (encOut := encList (encPair encNat encNat)) [])
  have hedges := listAppend' (listAppend' (listAppend' (listAppend' (listAppend'
    heAB heBX) heXX) heAS) heSS) heSU
  exact encGraph_mk_polyTime hverts hedges

/-- Decision procedure for `GapSetCover 2` induced by a candidate approximation algorithm `A` for
`BCMD-M` (`main.tex:1013–1028`). -/
def decideGapSetCoverFromBcmdM (A : Cslib.Complexity.Graph × ℕ → List (ℕ × ℕ))
    (p : SetSystem × ℕ) : Bool :=
  if !p.1.coverableBool then false
  else if p.1.ground.isEmpty then true
  else if decide (p.2 = 0) then false
  else if decide (p.1.sets.length ≤ p.2) then true
  else
    let H := reductionGraph p
    let E := A (H, p.2)
    diamLe3Bool ⟨H.vertices, H.edges ++ E⟩

/-- **Lemma 5 (`lem:inapprox`, `main.tex:1005–1028`)**:
Assuming `P ≠ NP`, there exists no polynomial-time `(4/3 - ε)`-approximation algorithm (`ε > 0`)
for `BCMD-M`. -/
theorem no_polyTime_four_thirds_approx_bcmdM
    {α : Type} {enc : α ↪ List Bool} (hpne : P enc ≠ NP enc)
    {ε : ℝ} (hε : 0 < ε)
    {A : Cslib.Complexity.Graph × ℕ → List (ℕ × ℕ)}
    (hA : ComputableInPolyTime A
      (encPair encGraph encNat) (encList (encPair encNat encNat))) :
    ¬ bcmdMProblem.IsApprox (fun _ => 4 / 3 - ε) A := by
  intro happrox
  have hpoly : ComputableInPolyTime (decideGapSetCoverFromBcmdM A) encSetCover encBool := by
    have hcov : ComputableInPolyTime (fun p : SetSystem × ℕ => !p.1.coverableBool)
        encSetCover encBool :=
      bool_not.comp (SetSystem.computableInPolyTime_coverableBool.comp (fst _ _))
    have hemp : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.ground.isEmpty)
        encSetCover encBool :=
      (listIsEmpty' encNat).comp (computableInPolyTime_setSystemGround.comp (fst _ _))
    have hk0 : ComputableInPolyTime (fun p : SetSystem × ℕ => decide (p.2 = 0))
        encSetCover encBool := by
      have hfn : (fun p : SetSystem × ℕ => decide (p.2 = 0)) =
          not ∘ fun p => decide (p.2 ≠ 0) := by
        funext p; simp
      rw [hfn]
      exact bool_not.comp (decide_ne (snd encSetSystem encNat) (const 0))
    have hlen_le : ComputableInPolyTime (fun p : SetSystem × ℕ => decide (p.1.sets.length ≤ p.2))
        encSetCover encBool := by
      have hnS_bin : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.sets.length)
          encSetCover encNat :=
        unary_to_binary.comp ((length_list (encList encNat)).comp
          (computableInPolyTime_setSystemSets.comp (fst _ _)))
      have hfn : (fun p : SetSystem × ℕ => decide (p.1.sets.length ≤ p.2)) =
          not ∘ fun p => decide (p.2 < p.1.sets.length) := by
        funext p
        by_cases h : p.1.sets.length ≤ p.2
        · simp [h, not_lt.mpr h]
        · have hlt : p.2 < p.1.sets.length := by omega
          simp [h, hlt]
      rw [hfn]
      exact bool_not.comp (binary_lt' (snd encSetSystem encNat) hnS_bin)
    have hrun : ComputableInPolyTime
        (fun p : SetSystem × ℕ =>
          diamLe3Bool ⟨(reductionGraph p).vertices,
            (reductionGraph p).edges ++ A (reductionGraph p, p.2)⟩)
        encSetCover encBool := by
      have hH := computableInPolyTime_reductionGraph
      have hE := hA.comp (hH.prod (snd _ _))
      have hU := encGraph_mk_polyTime (encGraph_vertices_polyTime hH)
        (listAppend' (encGraph_edges_polyTime hH) hE)
      exact computableInPolyTime_diamLe3Bool.comp hU
    exact ite' hcov (const false)
      (ite' hemp (const true) (ite' hk0 (const false) (ite' hlen_le (const true) hrun)))
  have hsolved : (GapSetCover 2).SolvedBy (decideGapSetCoverFromBcmdM A) := by
    have hcov_item : ∀ S : SetSystem, S.Coverable →
        ∀ j : Fin S.ground.length, ∃ i : Fin S.sets.length, S.ground[j] ∈ S.sets[i] := by
      intro S ⟨C, hC⟩ j
      obtain ⟨i, -, hij⟩ := hC S.ground[j] (List.getElem_mem j.isLt)
      exact ⟨i, hij⟩
    have hunion : ∀ (H : Cslib.Complexity.Graph) (E : List (ℕ × ℕ)),
        (Cslib.Complexity.Graph.mk H.vertices (H.edges ++ E)).induced =
        H.induced ⊔ (Cslib.Complexity.Graph.mk H.vertices E).induced := by
      intro H E
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj,
        SimpleGraph.sup_adj, List.mem_append]
      tauto
    constructor
    · intro ⟨S, k⟩ hyes
      rw [GapSetCover, mem_yes_GapSetCoverFn] at hyes
      rcases hyes with ⟨hScov, hopt_le⟩
      have hcovB : S.coverableBool = true := (SetSystem.coverableBool_eq_true_iff S).mpr hScov
      simp only [decideGapSetCoverFromBcmdM, hcovB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hemp : S.ground.isEmpty
      · simp [hemp]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        have hl : 0 < S.ground.length := by
          cases hg : S.ground with
          | nil => simp [hg] at hemp
          | cons _ _ => simp
        have hkpos : 1 ≤ k := by
          obtain ⟨C, hC, hCcard⟩ := (SetSystem.optCoverSize_le_iff hScov).mp hopt_le
          obtain ⟨i, hiC, _⟩ := hC S.ground[0] (List.getElem_mem hl)
          have : 0 < C.card := Finset.card_pos.mpr ⟨i, hiC⟩
          omega
        have hk0 : decide (k = 0) = false := by simp; omega
        simp only [hk0, Bool.false_eq_true, ↓reduceIte]
        by_cases hlen : S.sets.length ≤ k
        · simp [hlen]
        · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨iso⟩ := reductionGraph_induced_iso S k
          have hconn' := reductionSimpleGraph_connected (min S.sets.length k) (hcov_item S hScov)
          have hconn : (reductionGraph (S, k)).induced.Connected := by
            have : Nonempty {v // v ∈ (reductionGraph (S, k)).vertices} := ⟨iso.symm .a⟩
            refine ⟨fun u v => ?_⟩
            obtain ⟨q⟩ := hconn' (iso u) (iso v)
            simpa using (q.map iso.symm.toHom).reachable
          have hval : bcmdMProblem.IsValid (reductionGraph (S, k), k) := ⟨hkpos, hconn⟩
          have ⟨hfeas, hcost⟩ := happrox (reductionGraph (S, k), k) hval
          obtain ⟨C, hC, hCcard⟩ := (SetSystem.optCoverSize_le_iff hScov).mp hopt_le
          have hcov_fin : ∀ j : Fin S.ground.length, ∃ i ∈ C, S.ground[j] ∈ S.sets[i] :=
            fun j => hC S.ground[j] (List.getElem_mem j.isLt)
          obtain ⟨M', hM', hM'diam⟩ := (exists_matching_shortcut_ediam_le_three_iff_setCover
            (min S.sets.length k) (hcov_item S hScov)).mpr ⟨C, by omega, hcov_fin⟩
          have hopt_ediam : optEdiamDeg (reductionGraph (S, k)).induced k 1 ≤ 3 := by
            rw [optEdiamDeg_congr iso k 1]
            exact (optEdiamDeg_le (hM'.mono (Nat.min_le_right _ _) le_rfl)).trans hM'diam
          have hopt_le3 : optDiamDeg (reductionGraph (S, k)).induced k 1 ≤ 3 := by
            rw [optDiamDeg_eq_toNat]
            exact ENat.toNat_le_of_le_natCast hopt_ediam
          have hopt_pos : 1 ≤ optDiamDeg (reductionGraph (S, k)).induced k 1 := by
            have : Nontrivial {v // v ∈ (reductionGraph (S, k)).vertices} :=
              ⟨⟨iso.symm .a, iso.symm .b, fun h => by
                have := iso.symm.injective h; cases this⟩⟩
            exact one_le_optDiamDeg (optEdiamDeg_ne_top_of_connected hconn k 1)
          have hdiam_lt4 :
              (((reductionGraph (S, k)).induced ⊔
                (Cslib.Complexity.Graph.mk (reductionGraph (S, k)).vertices
                  (A (reductionGraph (S, k), k))).induced).diam : ℝ) < 4 := by
            have hopt_r3 : (optDiamDeg (reductionGraph (S, k)).induced k 1 : ℝ) ≤ 3 := by
              exact_mod_cast hopt_le3
            have hopt_r1 : (1 : ℝ) ≤ (optDiamDeg (reductionGraph (S, k)).induced k 1 : ℝ) := by
              exact_mod_cast hopt_pos
            have hcost' : (((reductionGraph (S, k)).induced ⊔
                (Cslib.Complexity.Graph.mk (reductionGraph (S, k)).vertices
                  (A (reductionGraph (S, k), k))).induced).diam : ℝ) ≤
                (4 / 3 - ε) * (optDiamDeg (reductionGraph (S, k)).induced k 1 : ℝ) := hcost
            by_cases hneg : 4 / 3 - ε ≤ 0
            · have : (4 / 3 - ε) * (optDiamDeg (reductionGraph (S, k)).induced k 1 : ℝ) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg hneg (by linarith)
              linarith
            · push Not at hneg
              nlinarith
          have hdiam_nat :
              ((reductionGraph (S, k)).induced ⊔
                (Cslib.Complexity.Graph.mk (reductionGraph (S, k)).vertices
                  (A (reductionGraph (S, k), k))).induced).diam ≤ 3 := by
            have hlt : ((reductionGraph (S, k)).induced ⊔
                (Cslib.Complexity.Graph.mk (reductionGraph (S, k)).vertices
                  (A (reductionGraph (S, k), k))).induced).diam < 4 := by
              exact_mod_cast hdiam_lt4
            omega
          have hconnU : ((reductionGraph (S, k)).induced ⊔
              (Cslib.Complexity.Graph.mk (reductionGraph (S, k)).vertices
                (A (reductionGraph (S, k), k))).induced).Connected :=
            hconn.mono le_sup_left
          have : Nonempty {v // v ∈ (reductionGraph (S, k)).vertices} := hconn.nonempty
          have hed3 : ((reductionGraph (S, k)).induced ⊔
              (Cslib.Complexity.Graph.mk (reductionGraph (S, k)).vertices
                (A (reductionGraph (S, k), k))).induced).ediam ≤ 3 := by
            have hne := SimpleGraph.connected_iff_ediam_ne_top.mp hconnU
            rw [← ENat.natCast_toNat hne]
            exact_mod_cast hdiam_nat
          rw [diamLe3Bool_eq_true_iff, hunion]
          exact hed3
    · intro ⟨S, k⟩ hno
      rw [GapSetCover, mem_no_GapSetCoverFn] at hno
      rcases hno with ⟨hScov, h2k, hlt2k⟩
      have hkpos : 1 ≤ k := by
        by_contra h0
        have : k = 0 := by omega
        subst this; norm_num at hlt2k
      have hopt_gt : k < S.optCoverSize := by
        have h2k' : 2 * k ≤ S.optCoverSize := by exact_mod_cast h2k
        omega
      have hcovB : S.coverableBool = true := (SetSystem.coverableBool_eq_true_iff S).mpr hScov
      have hemp : S.ground.isEmpty = false := by
        cases hg : S.ground with
        | nil =>
          have h0 : S.optCoverSize ≤ 0 := by
            have hcov0 : S.IsCover ∅ := fun u hu => by simp [hg] at hu
            simpa using SetSystem.optCoverSize_le hcov0
          omega
        | cons _ _ => rfl
      have hk0 : decide (k = 0) = false := by simp; omega
      have hk_lt_nS : k < S.sets.length := by
        have hle : S.optCoverSize ≤ S.sets.length := by
          have hall : S.IsCover Finset.univ := fun u hu => by
            obtain ⟨C, hC⟩ := hScov
            obtain ⟨i, -, hui⟩ := hC u hu
            exact ⟨i, Finset.mem_univ i, hui⟩
          simpa using SetSystem.optCoverSize_le hall
        omega
      have hlen : decide (S.sets.length ≤ k) = false := by simp; omega
      simp only [decideGapSetCoverFromBcmdM, hcovB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hemp, hk0, hlen]
      obtain ⟨iso⟩ := reductionGraph_induced_iso S k
      have hconn' := reductionSimpleGraph_connected (min S.sets.length k) (hcov_item S hScov)
      have hconn : (reductionGraph (S, k)).induced.Connected := by
        have : Nonempty {v // v ∈ (reductionGraph (S, k)).vertices} := ⟨iso.symm .a⟩
        refine ⟨fun u v => ?_⟩
        obtain ⟨q⟩ := hconn' (iso u) (iso v)
        simpa using (q.map iso.symm.toHom).reachable
      have hval : bcmdMProblem.IsValid (reductionGraph (S, k), k) := ⟨hkpos, hconn⟩
      have hfeas : IsValidMatchingShortcut (reductionGraph (S, k)).induced k
          (Cslib.Complexity.Graph.mk (reductionGraph (S, k)).vertices
            (A (reductionGraph (S, k), k))).induced :=
        (happrox (reductionGraph (S, k), k) hval).1
      cases hd : diamLe3Bool ⟨(reductionGraph (S, k)).vertices,
          (reductionGraph (S, k)).edges ++ A (reductionGraph (S, k), k)⟩ with
      | false => rfl
      | true =>
        exfalso
        have hed3 := (diamLe3Bool_eq_true_iff _).mp hd
        rw [hunion] at hed3
        have hopt3 : optEdiamDeg (reductionGraph (S, k)).induced k 1 ≤ 3 :=
          (optEdiamDeg_le hfeas).trans hed3
        rw [optEdiamDeg_congr iso k 1] at hopt3
        have hopt3' : optEdiamDeg
            (reductionSimpleGraph (min S.sets.length k) (fun i j => S.ground[j] ∈ S.sets[i]))
            (min S.sets.length k) 1 ≤ 3 :=
          (optEdiamDeg_anti _ (by omega) le_rfl).trans hopt3
        obtain ⟨M', hM', hMeq⟩ := exists_isValidShortcut_ediam_eq
          (reductionSimpleGraph (min S.sets.length k) (fun i j => S.ground[j] ∈ S.sets[i]))
          (min S.sets.length k) 1
        have hM'diam : (reductionSimpleGraph (min S.sets.length k)
            (fun i j => S.ground[j] ∈ S.sets[i]) ⊔ M').ediam ≤ 3 :=
          hMeq ▸ hopt3'
        obtain ⟨C, hCk, hCcov⟩ := (exists_matching_shortcut_ediam_le_three_iff_setCover
          (min S.sets.length k) (hcov_item S hScov)).mp ⟨M', hM', hM'diam⟩
        have hIsCov : S.IsCover C := fun u hu => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
          exact hCcov ⟨j, hj⟩
        have hoptC : S.optCoverSize ≤ k := (SetSystem.optCoverSize_le hIsCov).trans (by omega)
        omega
  have hmem : GapSetCover 2 ∈ PromiseP encSetCover :=
    mem_PromiseP_iff.mpr ⟨decideGapSetCoverFromBcmdM A, hpoly, hsolved⟩
  exact GapSetCover_notMem_PromiseP (c := 2) (by norm_num) hpne hmem

/-- **Lemma 5 (`lem:inapprox`, `main.tex:1003, 1005–1010`)**, general `BCMD-δ` form:
Assuming `P ≠ NP`, there exists no polynomial-time `(4/3 - ε)`-approximation algorithm (`ε > 0`)
for `BCMD-δ` (since `BCMD-M` is the `δ = 1` specialization). -/
theorem no_polyTime_four_thirds_approx_bcmdD
    {α : Type} {enc : α ↪ List Bool} (hpne : P enc ≠ NP enc)
    {ε : ℝ} (hε : 0 < ε)
    {A : (Cslib.Complexity.Graph × ℕ) × ℕ → List (ℕ × ℕ)}
    (hA : ComputableInPolyTime A
      (encPair (encPair encGraph encNat) encNat) (encList (encPair encNat encNat))) :
    ¬ bcmdDProblem.IsApprox (fun _ => 4 / 3 - ε) A := by
  intro happrox
  let A₁ : Cslib.Complexity.Graph × ℕ → List (ℕ × ℕ) := fun p => A (p, 1)
  have hA₁ : ComputableInPolyTime A₁
      (encPair encGraph encNat) (encList (encPair encNat encNat)) :=
    hA.comp (id'.prod (const 1))
  have happrox₁ : bcmdMProblem.IsApprox (fun _ => 4 / 3 - ε) A₁ := fun p ⟨hk, hconn⟩ =>
    happrox (p, 1) ⟨hk, le_rfl, hconn⟩
  exact no_polyTime_four_thirds_approx_bcmdM hpne hε hA₁ happrox₁

end ComplexityInapprox

/-! ## Joint non-vacuity witnesses for main definitions and theorems -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness for Theorems 1–2 (`pathMatchingOpt`), Algorithm 1 / repaired
Corollary 1 / repaired Theorem 3 / Corollary 2, Algorithm 2 / Lemma 2, and Lemmas 3–4 on the
6-vertex path `pathGraph 6`. -/
theorem nonvacuity_path_and_approx :
    (SimpleGraph.pathGraph 6).Connected ∧
    2 * 1 ≤ 6 ∧
    (1 + 1) ^ 2 ≤ 1 * Fintype.card (Fin 6) ∧
    (∃ (𝒞 : Finset (Finset (Fin 6))) (r : ℕ) (seq : Fin r → Finset (Fin 6))
      (M : SimpleGraph (Fin 6)),
      IsMaximalSegmentFamily (SimpleGraph.pathGraph 6) 3 𝒞 ∧
      IsGreedySegmentCenter (SimpleGraph.pathGraph 6) 𝒞 1 seq ∧
      IsSegmentTreeShortcut (SimpleGraph.pathGraph 6) 3 1 1 seq M) ∧
    (∃ M : SimpleGraph (Fin 6), IsValidShortcut (SimpleGraph.pathGraph 6) 1 1 M ∧
      ((SimpleGraph.pathGraph 6 ⊔ M).ediam ≤
        4 * optEdiamDeg (SimpleGraph.pathGraph 6) 1 1 + 2)) := by
  have hconn : (SimpleGraph.pathGraph 6).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by decide)
  obtain ⟨𝒞, hmax⟩ := exists_isMaximalSegmentFamily (SimpleGraph.pathGraph 6) 3
  obtain ⟨seq, hgr⟩ := exists_isGreedySegmentCenter (SimpleGraph.pathGraph 6) 𝒞 1
  have hdisj : Pairwise fun i j : Fin (min 2 𝒞.card) => Disjoint (seq i) (seq j) := fun i j hij =>
    hmax.isDisjoint.pairwise_disjoint (hgr.mem_family i) (hgr.mem_family j)
      (fun heq => hij (hgr.injective heq))
  obtain ⟨M₁, htree⟩ := exists_segmentTreeShortcut (SimpleGraph.pathGraph 6) le_rfl le_rfl
    (min_le_left _ _) (fun i => hmax.isDisjoint.mem_segment _ (hgr.mem_family i)) hdisj
  obtain ⟨c, hc⟩ := exists_isKCenterSelection (SimpleGraph.pathGraph 6) 1
  obtain ⟨assign, hassign⟩ := exists_isClusterAssignment (SimpleGraph.pathGraph 6) c
  have hsmall : (1 + 1) ^ 2 ≤ 1 * Fintype.card (Fin 6) := by simp
  obtain ⟨iMax, M₂, halgo2⟩ := exists_algo2_shortcut le_rfl hsmall hassign
  exact ⟨hconn, by omega, hsmall, ⟨𝒞, min 2 𝒞.card, seq, M₁, hmax, hgr, htree⟩,
    ⟨M₂, halgo2.valid, algo2_ediam_le hc hassign halgo2⟩⟩

/-- Joint non-vacuity witness for Proposition 3 and `bcmdMProblem` / `bcmdDProblem` on a non-trivial
2-item, 2-set coverable instance with budget `k = 1`, showing `H` is connected of diameter `4` and
both `IsValid` and `Feasible` are jointly inhabited. -/
theorem nonvacuity_reduction_and_bcmd :
    let S : Cslib.Complexity.SetSystem := ⟨[0, 1], [[0, 1], [0]]⟩
    let H := reductionGraph (S, 1)
    bcmdMProblem.IsValid (H, 1) ∧
    bcmdDProblem.IsValid ((H, 1), 1) ∧
    H.induced.ediam = 4 ∧
    ∃ E : List (ℕ × ℕ), bcmdMProblem.Feasible (H, 1) E ∧
      ((H.induced ⊔ (Cslib.Complexity.Graph.mk H.vertices E).induced).ediam ≤ 3) := by
  intro S H
  have hcov : ∀ j : Fin S.ground.length, ∃ i : Fin S.sets.length, S.ground[j] ∈ S.sets[i] := by
    intro j
    fin_cases j
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨iso⟩ := reductionGraph_induced_iso S 1
  have hconn' := reductionSimpleGraph_connected (min S.sets.length 1) hcov
  have hconn : H.induced.Connected := by
    have : Nonempty {v // v ∈ H.vertices} := ⟨iso.symm .a⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨q⟩ := hconn' (iso u) (iso v)
    simpa using (q.map iso.symm.toHom).reachable
  have hed4 : H.induced.ediam = 4 := by
    have h4 := reductionSimpleGraph_ediam_eq_four (min S.sets.length 1) (by decide) hcov
    apply le_antisymm
    · rw [SimpleGraph.ediam_le_iff]
      intro u v
      rw [← iso.edist_eq u v]
      exact SimpleGraph.edist_le_ediam.trans (le_of_eq h4)
    · rw [← h4, SimpleGraph.ediam_le_iff]
      intro u v
      have h1 := iso.edist_eq (iso.symm u) (iso.symm v)
      simp only [RelIso.apply_symm_apply] at h1
      rw [h1]
      exact SimpleGraph.edist_le_ediam
  obtain ⟨M', hM', hM'3⟩ := (exists_matching_shortcut_ediam_le_three_iff_setCover
    (min S.sets.length 1) hcov).mpr ⟨{0}, by decide, fun j => by
      fin_cases j
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩⟩
  have hopt3 : optEdiamDeg H.induced 1 1 ≤ 3 := by
    rw [optEdiamDeg_congr iso 1 1]
    exact (optEdiamDeg_le (hM'.mono (Nat.min_le_right _ _) le_rfl)).trans hM'3
  obtain ⟨M, hM, hMeq⟩ := exists_isValidShortcut_ediam_eq H.induced 1 1
  obtain ⟨E, hE⟩ := exists_edgeList_induced_eq H M
  refine ⟨⟨le_rfl, hconn⟩, ⟨le_rfl, le_rfl, hconn⟩, hed4, E, ?_, ?_⟩
  · dsimp only [bcmdMProblem]
    rw [hE]
    exact hM
  · rw [hE, hMeq]
    exact hopt3

end NonVacuityWitnesses

end

end Papers.arxiv_2209_00370
