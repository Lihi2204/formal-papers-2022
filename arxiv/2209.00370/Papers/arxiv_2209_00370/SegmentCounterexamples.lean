module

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

public import Papers.arxiv_2209_00370.SegmentApprox
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Counterexamples to the Literal Bounds of Corollary 1 and Theorem 3 (`arXiv:2209.00370`)

This module provides compiling counterexamples under standard Lean axioms showing why the sharp
repaired bounds in `Papers.arxiv_2209_00370.SegmentApprox` (`edistToSet_selected_le` and
`algo1_diam_le`) are necessary:

* **Corollary 1 (`cor:dtotal`, `main.tex:602–605`)**: `cor_dtotal_literal_false` constructs a
  12-vertex connected graph `cor1CounterGraph` (`β = 3, k = 1, δ = 1`) with a maximal disjoint
  family of `3`-segments `𝒞` and valid greedy Algorithm 1 selection `seq` (`𝒳 = range seq`) such
  that `d_G(tail 1, 𝒳) = 6 > 5 ≥ (β - 1) + D*_{1, 1}` (the paper's proof omits the internal
  segment diameter `≤ β - 1` of an unselected segment `C ∈ 𝒞 \ 𝒳`).
* **Theorem 3 (`thm:appratio`, `main.tex:639–643`)**: `thm_appratio_literal_false` constructs a
  40-vertex connected graph `thm3CounterGraph` (`β = 3, k = 8, δ = 500`) with a valid Algorithm 1
  execution `(𝒞, seq, M)` whose augmented graph has diameter `≥ 10`, strictly exceeding the
  literal bound `2 * (β - 1 + D*_{8, 500} + β log_{βδ - 1}(k + 1)) < 10`.
-/

public section

namespace Papers.arxiv_2209_00370

open SimpleGraph

/-! ## Counterexample to the literal bound of Corollary 1 (`cor:dtotal`) -/

section Cor1Counterexample

/-- Vertex type for the 12-vertex counterexample to the literal statement of Corollary 1
(`cor:dtotal`, `main.tex:602–605`): hub `hub`, two `K₃` cliques `a 0..2` and `b 0..2` attached to
`hub`, and a path `hub - c 0 - c 1 - c 2 - tail 0 - tail 1`. -/
inductive Cor1Vert where
  /-- Central hub vertex `r`. -/
  | hub
  /-- Vertices of the first `K₃` segment `C₁` adjacent to `hub`. -/
  | a (j : Fin 3)
  /-- Vertices of the second `K₃` segment `C₂` adjacent to `hub`. -/
  | b (j : Fin 3)
  /-- Vertices of the path segment `C₃ = {c 0, c 1, c 2}` attached to `hub`. -/
  | c (j : Fin 3)
  /-- Two tail vertices attached to `c 2`. -/
  | tail (j : Fin 2)
  deriving DecidableEq

instance : Fintype Cor1Vert :=
  Fintype.ofEquiv
    (Unit ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 3 ⊕ Fin 2)
    { toFun
        | .inl () => .hub
        | .inr (.inl j) => .a j
        | .inr (.inr (.inl j)) => .b j
        | .inr (.inr (.inr (.inl j))) => .c j
        | .inr (.inr (.inr (.inr j))) => .tail j
      invFun
        | .hub => .inl ()
        | .a j => .inr (.inl j)
        | .b j => .inr (.inr (.inl j))
        | .c j => .inr (.inr (.inr (.inl j)))
        | .tail j => .inr (.inr (.inr (.inr j)))
      left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
      right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl }

/-- Symmetric adjacency relation for the 12-vertex Corollary 1 counterexample graph. -/
private def cor1Adj : Cor1Vert → Cor1Vert → Prop
  | .hub, .a _ => True
  | .a _, .hub => True
  | .a i, .a j => i ≠ j
  | .hub, .b _ => True
  | .b _, .hub => True
  | .b i, .b j => i ≠ j
  | .hub, .c j => j = 0
  | .c j, .hub => j = 0
  | .c i, .c j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .c i, .tail j => i = 2 ∧ j = 0
  | .tail j, .c i => i = 2 ∧ j = 0
  | .tail i, .tail j => i ≠ j
  | _, _ => False

/-- The 12-vertex connected graph refuting the literal bound of Corollary 1 (`cor:dtotal`). -/
def cor1CounterGraph : SimpleGraph Cor1Vert where
  Adj := cor1Adj
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp only [cor1Adj] at h ⊢
    all_goals first | exact h | exact h.symm⟩
  loopless := ⟨fun u h => by
    cases u <;> simp only [cor1Adj] at h
    all_goals first | exact h rfl | omega⟩

/-- Potential coordinate on `Cor1Vert` measuring signed distance along the `C₃ + tail` leg:
`a _, b _ ↦ 0`, `hub ↦ 1`, `c 0 ↦ 2`, `c 1 ↦ 3`, `c 2 ↦ 4`, `tail 0 ↦ 5`, `tail 1 ↦ 6`. -/
private def cor1Coord : Cor1Vert → ℕ
  | .a _ => 0
  | .b _ => 0
  | .hub => 1
  | .c j => j.val + 2
  | .tail j => j.val + 5

private theorem cor1Coord_step {u v : Cor1Vert} (h : cor1CounterGraph.Adj u v) :
    cor1Coord v ≤ cor1Coord u + 1 := by
  cases u <;> cases v <;> simp only [cor1CounterGraph, cor1Adj] at h
  all_goals simp only [cor1Coord]
  all_goals try (subst h; simp)
  all_goals try (rcases h with ⟨rfl, rfl⟩; simp)
  all_goals omega

private theorem cor1Coord_walk {u v : Cor1Vert} (w : cor1CounterGraph.Walk u v) :
    cor1Coord v ≤ cor1Coord u + w.length := by
  induction w with
  | nil => simp
  | cons hab _ ih =>
    have := cor1Coord_step hab
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- **Disproof of the literal Corollary 1 bound (`cor:dtotal`, `main.tex:602–605`)**:
On the 12-vertex connected graph `cor1CounterGraph` with `β = 3`, `k = 1`, `δ = 1`, there exists
a maximal family `𝒞` of disjoint `3`-segments and a valid greedy Algorithm 1 selection `seq`
(`𝒳 = range seq`) such that `d_G(tail 1, 𝒳) = 6 > 5 ≥ (β - 1) + D*_{1, 1}`. -/
theorem cor_dtotal_literal_false :
    cor1CounterGraph.Connected ∧
    ∃ (𝒞 : Finset (Finset Cor1Vert)) (r : ℕ) (seq : Fin r → Finset Cor1Vert),
      IsMaximalSegmentFamily cor1CounterGraph 3 𝒞 ∧
      IsGreedySegmentCenter cor1CounterGraph 𝒞 1 seq ∧
      optEdiamDeg cor1CounterGraph 1 1 ≤ 3 ∧
      ¬ (edistToSet cor1CounterGraph (.tail 1)
          (familyUnion (Finset.univ.image seq) : Set Cor1Vert)
          ≤ ((3 - 1 : ℕ) : ℕ∞) + optEdiamDeg cor1CounterGraph 1 1) := by
  classical
  have hconn : cor1CounterGraph.Connected := by
    have : Nonempty Cor1Vert := ⟨.hub⟩
    have hreach : ∀ v : Cor1Vert, cor1CounterGraph.Reachable v .hub := fun v => by
      cases v with
      | hub => exact .refl _
      | a _ => exact SimpleGraph.Adj.reachable (by simp [cor1CounterGraph, cor1Adj])
      | b _ => exact SimpleGraph.Adj.reachable (by simp [cor1CounterGraph, cor1Adj])
      | c j =>
        fin_cases j
        · exact SimpleGraph.Adj.reachable (by simp [cor1CounterGraph, cor1Adj])
        · exact (SimpleGraph.Adj.reachable (by simp [cor1CounterGraph, cor1Adj] :
            cor1CounterGraph.Adj (.c 1) (.c 0))).trans
            (SimpleGraph.Adj.reachable (by simp [cor1CounterGraph, cor1Adj]))
        · exact (SimpleGraph.Adj.reachable (by simp [cor1CounterGraph, cor1Adj] :
            cor1CounterGraph.Adj (.c 2) (.c 1))).trans
            ((SimpleGraph.Adj.reachable (by simp [cor1CounterGraph, cor1Adj] :
              cor1CounterGraph.Adj (.c 1) (.c 0))).trans
              (SimpleGraph.Adj.reachable (by simp [cor1CounterGraph, cor1Adj])))
      | tail j =>
        have hc2 : cor1CounterGraph.Reachable (.c 2) .hub :=
          (SimpleGraph.Adj.reachable (by simp [cor1CounterGraph, cor1Adj] :
            cor1CounterGraph.Adj (.c 2) (.c 1))).trans
            ((SimpleGraph.Adj.reachable (by simp [cor1CounterGraph, cor1Adj] :
              cor1CounterGraph.Adj (.c 1) (.c 0))).trans
              (SimpleGraph.Adj.reachable (by simp [cor1CounterGraph, cor1Adj])))
        fin_cases j
        · exact (SimpleGraph.Adj.reachable (by simp [cor1CounterGraph, cor1Adj] :
            cor1CounterGraph.Adj (.tail 0) (.c 2))).trans hc2
        · exact (SimpleGraph.Adj.reachable (by simp [cor1CounterGraph, cor1Adj] :
            cor1CounterGraph.Adj (.tail 1) (.tail 0))).trans
            ((SimpleGraph.Adj.reachable (by simp [cor1CounterGraph, cor1Adj] :
              cor1CounterGraph.Adj (.tail 0) (.c 2))).trans hc2)
    exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩
  let C₁ : Finset Cor1Vert := {.a 0, .a 1, .a 2}
  let C₂ : Finset Cor1Vert := {.b 0, .b 1, .b 2}
  let C₃ : Finset Cor1Vert := {.c 0, .c 1, .c 2}
  let 𝒞 : Finset (Finset Cor1Vert) := {C₁, C₂, C₃}
  have h𝒞card : 𝒞.card = 3 := by decide
  let seq : Fin 2 → Finset Cor1Vert := fun i => if i.val = 0 then C₁ else C₂
  have hseg1 : IsBetaSegment cor1CounterGraph 3 C₁ := by
    refine ⟨by decide, ?_⟩
    have : Nonempty ({x : Cor1Vert // x ∈ (C₁ : Set Cor1Vert)}) :=
      ⟨⟨.a 0, by simp [C₁]⟩⟩
    refine ⟨fun x y => ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact .refl _
    · exact SimpleGraph.Adj.reachable (by
        have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
        have hx := x.2; have hy := y.2
        simp only [C₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
          simp [cor1CounterGraph, cor1Adj, hx, hy] at hxy' ⊢)
  have hseg2 : IsBetaSegment cor1CounterGraph 3 C₂ := by
    refine ⟨by decide, ?_⟩
    have : Nonempty ({x : Cor1Vert // x ∈ (C₂ : Set Cor1Vert)}) :=
      ⟨⟨.b 0, by simp [C₂]⟩⟩
    refine ⟨fun x y => ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact .refl _
    · exact SimpleGraph.Adj.reachable (by
        have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
        have hx := x.2; have hy := y.2
        simp only [C₂, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
          simp [cor1CounterGraph, cor1Adj, hx, hy] at hxy' ⊢)
  have hseg3 : IsBetaSegment cor1CounterGraph 3 C₃ := by
    refine ⟨by decide, ?_⟩
    have : Nonempty ({x : Cor1Vert // x ∈ (C₃ : Set Cor1Vert)}) :=
      ⟨⟨.c 0, by simp [C₃]⟩⟩
    have hr1 : (cor1CounterGraph.induce (C₃ : Set Cor1Vert)).Reachable
        ⟨.c 0, by simp [C₃]⟩ ⟨.c 1, by simp [C₃]⟩ :=
      SimpleGraph.Adj.reachable (by simp [cor1CounterGraph, cor1Adj])
    have hr2 : (cor1CounterGraph.induce (C₃ : Set Cor1Vert)).Reachable
        ⟨.c 1, by simp [C₃]⟩ ⟨.c 2, by simp [C₃]⟩ :=
      SimpleGraph.Adj.reachable (by simp [cor1CounterGraph, cor1Adj])
    have hr : ∀ x : {x : Cor1Vert // x ∈ (C₃ : Set Cor1Vert)},
        (cor1CounterGraph.induce (C₃ : Set Cor1Vert)).Reachable x ⟨.c 1, by simp [C₃]⟩ := by
      intro x
      have hx := x.2
      simp only [C₃, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with h | h | h
      · exact (Subtype.ext h : x = ⟨.c 0, _⟩) ▸ hr1
      · exact (Subtype.ext h : x = ⟨.c 1, _⟩) ▸ .refl _
      · exact (Subtype.ext h : x = ⟨.c 2, _⟩) ▸ hr2.symm
    exact ⟨fun x y => (hr x).trans (hr y).symm⟩
  have hmax : IsMaximalSegmentFamily cor1CounterGraph 3 𝒞 := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro C hC
      simp only [𝒞, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      · exact hseg1
      · exact hseg2
      · exact hseg3
    · intro X hX Y hY hXY
      simp only [𝒞, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      all_goals first | exact absurd rfl hXY | decide
    · intro C hC hdisj
      have hsub : C ⊆ {.hub, .tail 0, .tail 1} := by
        intro v hv
        have hd1 := Finset.disjoint_left.mp (hdisj C₁ (by simp [𝒞])) hv
        have hd2 := Finset.disjoint_left.mp (hdisj C₂ (by simp [𝒞])) hv
        have hd3 := Finset.disjoint_left.mp (hdisj C₃ (by simp [𝒞])) hv
        cases v with
        | hub => simp
        | tail j => fin_cases j <;> simp
        | a j => fin_cases j <;> exact absurd (by simp [C₁]) hd1
        | b j => fin_cases j <;> exact absurd (by simp [C₂]) hd2
        | c j => fin_cases j <;> exact absurd (by simp [C₃]) hd3
      have hcard3 : ({.hub, .tail 0, .tail 1} : Finset Cor1Vert).card = 3 := by decide
      have hCeq : C = {.hub, .tail 0, .tail 1} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hC.card_eq, hcard3])
      have hhub : Cor1Vert.hub ∈ C := by rw [hCeq]; simp
      have ht0 : Cor1Vert.tail 0 ∈ C := by rw [hCeq]; simp
      obtain ⟨w⟩ := hC.connected ⟨.hub, hhub⟩ ⟨.tail 0, ht0⟩
      cases w with
      | @cons _ y _ hadj _ =>
        have hy : y.1 ∈ ({.hub, .tail 0, .tail 1} : Finset Cor1Vert) := hCeq ▸ y.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with hy | hy | hy <;> simp [cor1CounterGraph, cor1Adj, hy] at hadj
  have hd_C1_C2 :
      edistBetweenSets cor1CounterGraph (C₁ : Set Cor1Vert) (C₂ : Set Cor1Vert) = 2 := by
    apply le_antisymm
    · refine (edistBetweenSets_le (u := .a 0) (v := .b 0) (by simp [C₁]) (by simp [C₂])).trans ?_
      have h1 : cor1CounterGraph.Adj (.a 0) .hub := by simp [cor1CounterGraph, cor1Adj]
      have h2 : cor1CounterGraph.Adj .hub (.b 0) := by simp [cor1CounterGraph, cor1Adj]
      simpa using (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil)).edist_le
    · obtain ⟨u, hu, v, hv, heq⟩ := exists_mem_edist_eq_edistBetweenSets
        (G := cor1CounterGraph) (A := C₁) (B := C₂) (by simp [C₁]) (by simp [C₂])
      rw [← heq, SimpleGraph.edist_eq_sInf]
      refine le_sInf ?_
      rintro _ ⟨w, rfl⟩
      cases w with
      | nil =>
        have := Finset.disjoint_left.mp (by decide : Disjoint C₁ C₂) hu hv
        exact this.elim
      | @cons _ y _ h1 q =>
        cases q with
        | nil =>
          simp only [C₁, C₂, Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
            simp [cor1CounterGraph, cor1Adj] at h1
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons]
          exact_mod_cast (show 2 ≤ _ + 1 + 1 by omega)
  have hd_C3_C1 :
      edistBetweenSets cor1CounterGraph (C₃ : Set Cor1Vert) (C₁ : Set Cor1Vert) ≤ 2 := by
    refine (edistBetweenSets_le (u := .c 0) (v := .a 0) (by simp [C₃]) (by simp [C₁])).trans ?_
    have h1 : cor1CounterGraph.Adj (.c 0) .hub := by simp [cor1CounterGraph, cor1Adj]
    have h2 : cor1CounterGraph.Adj .hub (.a 0) := by simp [cor1CounterGraph, cor1Adj]
    simpa using (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil)).edist_le
  have hgr : IsGreedySegmentCenter cor1CounterGraph 𝒞 1 seq := by
    refine ⟨by rw [h𝒞card]; decide, ?_, ?_, ?_⟩
    · intro i; simp only [seq]; split <;> simp [𝒞]
    · intro i j heq
      fin_cases i <;> fin_cases j
      · rfl
      · have hne : C₁ ≠ C₂ := by decide
        exact absurd (by simpa [seq] using heq) hne
      · have hne : C₂ ≠ C₁ := by decide
        exact absurd (by simpa [seq] using heq) hne
      · rfl
    · intro i hi C hC hnot
      have hi1 : i = 1 := Fin.ext (by omega)
      have hseqi : seq i = C₂ := by rw [hi1]; simp [seq]
      have hpref : familyUnion ((Finset.univ.filter fun j : Fin 2 =>
          j.val < i.val).image seq) = C₁ := by
        ext x
        simp only [mem_familyUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨X, ⟨j, hj, rfl⟩, hx⟩
          have hj0 : j = 0 := Fin.ext (by omega)
          rw [hj0] at hx
          simpa [seq] using hx
        · intro hx
          exact ⟨C₁, ⟨0, by omega, by simp [seq]⟩, hx⟩
      rw [hseqi, hpref, edistBetweenSets_comm cor1CounterGraph C₂ C₁, hd_C1_C2]
      have hCnot1 : C ≠ C₁ := by
        have := hnot ⟨0, by omega⟩ (by omega)
        simpa [seq] using this
      simp only [𝒞, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      · exact absurd rfl hCnot1
      · rw [edistBetweenSets_comm, hd_C1_C2]
      · exact hd_C3_C1
  let Mopt : SimpleGraph Cor1Vert := SimpleGraph.fromEdgeSet {s(.hub, .tail 0)}
  have hMopt_valid : IsValidShortcut cor1CounterGraph 1 1 Mopt := by
    refine ⟨?_, ?_, ?_⟩
    · rw [disjoint_iff_inf_le]
      intro u v ⟨hG, hM⟩
      simp only [Mopt, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hM
      rcases hM.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [cor1CounterGraph, cor1Adj] at hG
    · have hsub : Mopt.edgeSet ⊆ {s(Cor1Vert.hub, Cor1Vert.tail 0)} := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Mopt, SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj,
            Set.mem_singleton_iff] at he
          exact he.1
      calc Mopt.edgeSet.ncard ≤ ({s(Cor1Vert.hub, Cor1Vert.tail 0)} : Set _).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ = 1 := Set.ncard_singleton _
    · intro v
      have hsub : Set.Subsingleton (Mopt.neighborSet v) := by
        intro w₁ hw₁ w₂ hw₂
        simp only [SimpleGraph.mem_neighborSet, Mopt, SimpleGraph.fromEdgeSet_adj,
          Set.mem_singleton_iff, Sym2.eq_iff] at hw₁ hw₂
        rcases hw₁.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw₂.1 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · rfl
        · exact absurd h1 (by decide)
        · exact absurd h1 (by decide)
        · rfl
      rcases (Mopt.neighborSet v).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
      · simp [hemp]
      · have heq : Mopt.neighborSet v = {w} :=
          Set.Subset.antisymm (fun x hx => hsub hx hw) (Set.singleton_subset_iff.mpr hw)
        simp [heq]
  let Gstar := cor1CounterGraph ⊔ Mopt
  have hopt_le : optEdiamDeg cor1CounterGraph 1 1 ≤ 3 := by
    refine (optEdiamDeg_le hMopt_valid).trans ?_
    rw [SimpleGraph.ediam_le_iff]
    have hto_hub : ∀ v : Cor1Vert, Gstar.edist v .hub ≤
        (if v ∈ ({.c 1, .c 2, .tail 1} : Finset Cor1Vert) then 2 else 1) := fun v => by
      have ht0_hub : Gstar.Adj .hub (.tail 0) := Or.inr (by
        simp [Mopt, SimpleGraph.fromEdgeSet_adj])
      cases v with
      | hub => simp
      | a j =>
        have h : Gstar.Adj (.a j) .hub := Or.inl (by simp [cor1CounterGraph, cor1Adj])
        simpa using (SimpleGraph.Walk.cons h .nil).edist_le
      | b j =>
        have h : Gstar.Adj (.b j) .hub := Or.inl (by simp [cor1CounterGraph, cor1Adj])
        simpa using (SimpleGraph.Walk.cons h .nil).edist_le
      | c j =>
        fin_cases j
        · have h : Gstar.Adj (.c 0) .hub := Or.inl (by simp [cor1CounterGraph, cor1Adj])
          simpa using (SimpleGraph.Walk.cons h .nil).edist_le
        · have h1 : Gstar.Adj (.c 1) (.c 0) := Or.inl (by simp [cor1CounterGraph, cor1Adj])
          have h2 : Gstar.Adj (.c 0) .hub := Or.inl (by simp [cor1CounterGraph, cor1Adj])
          simpa using (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil)).edist_le
        · have h1 : Gstar.Adj (.c 2) (.tail 0) := Or.inl (by simp [cor1CounterGraph, cor1Adj])
          simpa using (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons ht0_hub.symm .nil)).edist_le
      | tail j =>
        fin_cases j
        · simpa using (SimpleGraph.Walk.cons ht0_hub.symm .nil).edist_le
        · have h1 : Gstar.Adj (.tail 1) (.tail 0) := Or.inl (by simp [cor1CounterGraph, cor1Adj])
          simpa using (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons ht0_hub.symm .nil)).edist_le
    have hfar_pair : ∀ u v : Cor1Vert,
        u ∈ ({.c 1, .c 2, .tail 1} : Finset Cor1Vert) →
        v ∈ ({.c 1, .c 2, .tail 1} : Finset Cor1Vert) → Gstar.edist u v ≤ 3 := by
      intro u v hu hv
      have hc12 : Gstar.Adj (.c 1) (.c 2) := Or.inl (by simp [cor1CounterGraph, cor1Adj])
      have hc2t0 : Gstar.Adj (.c 2) (.tail 0) := Or.inl (by simp [cor1CounterGraph, cor1Adj])
      have ht01 : Gstar.Adj (.tail 0) (.tail 1) := Or.inl (by simp [cor1CounterGraph, cor1Adj])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · simp
      · exact (SimpleGraph.Walk.cons hc12 .nil).edist_le.trans (by norm_num)
      · exact (SimpleGraph.Walk.cons hc12 (SimpleGraph.Walk.cons hc2t0
          (SimpleGraph.Walk.cons ht01 .nil))).edist_le
      · exact (SimpleGraph.Walk.cons hc12.symm .nil).edist_le.trans (by norm_num)
      · simp
      · exact (SimpleGraph.Walk.cons hc2t0 (SimpleGraph.Walk.cons ht01 .nil)).edist_le.trans
          (by norm_num)
      · exact (SimpleGraph.Walk.cons ht01.symm (SimpleGraph.Walk.cons hc2t0.symm
          (SimpleGraph.Walk.cons hc12.symm .nil))).edist_le
      · exact (SimpleGraph.Walk.cons ht01.symm
          (SimpleGraph.Walk.cons hc2t0.symm .nil)).edist_le.trans (by norm_num)
      · simp
    intro u v
    by_cases hu : u ∈ ({.c 1, .c 2, .tail 1} : Finset Cor1Vert) <;>
    by_cases hv : v ∈ ({.c 1, .c 2, .tail 1} : Finset Cor1Vert)
    · exact hfar_pair u v hu hv
    · have h1 := hto_hub u; simp only [hu, ↓reduceIte] at h1
      have h2 := hto_hub v; simp only [hv, ↓reduceIte] at h2
      rw [SimpleGraph.edist_comm] at h2
      calc Gstar.edist u v ≤ Gstar.edist u .hub + Gstar.edist .hub v := SimpleGraph.edist_triangle
        _ ≤ 2 + 1 := add_le_add h1 h2
        _ = 3 := by norm_num
    · have h1 := hto_hub u; simp only [hu, ↓reduceIte] at h1
      have h2 := hto_hub v; simp only [hv, ↓reduceIte] at h2
      rw [SimpleGraph.edist_comm] at h2
      calc Gstar.edist u v ≤ Gstar.edist u .hub + Gstar.edist .hub v := SimpleGraph.edist_triangle
        _ ≤ 1 + 2 := add_le_add h1 h2
        _ = 3 := by norm_num
    · have h1 := hto_hub u; simp only [hu, ↓reduceIte] at h1
      have h2 := hto_hub v; simp only [hv, ↓reduceIte] at h2
      rw [SimpleGraph.edist_comm] at h2
      calc Gstar.edist u v ≤ Gstar.edist u .hub + Gstar.edist .hub v := SimpleGraph.edist_triangle
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ ≤ 3 := by norm_num
  have hdist_ge6 : (6 : ℕ∞) ≤ edistToSet cor1CounterGraph (.tail 1)
      (familyUnion (Finset.univ.image seq) : Set Cor1Vert) := by
    have hne : (familyUnion (Finset.univ.image seq)).Nonempty :=
      ⟨.a 0, mem_familyUnion.mpr
        ⟨C₁, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [seq]⟩, by simp [C₁]⟩⟩
    obtain ⟨x, hx, heq⟩ := exists_mem_edist_eq_edistToSet
      (G := cor1CounterGraph) (v := .tail 1) hne
    rw [← heq]
    have hcoord0 : cor1Coord x = 0 := by
      obtain ⟨C, hCimg, hxC⟩ := mem_familyUnion.mp hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hCimg
      simp only [seq] at hxC
      split at hxC
      · simp only [C₁, Finset.mem_insert, Finset.mem_singleton] at hxC
        rcases hxC with rfl | rfl | rfl <;> rfl
      · simp only [C₂, Finset.mem_insert, Finset.mem_singleton] at hxC
        rcases hxC with rfl | rfl | rfl <;> rfl
    rw [SimpleGraph.edist_comm, SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    have hle := cor1Coord_walk w
    rw [hcoord0] at hle
    simp only [cor1Coord, zero_add] at hle
    exact ENat.natCast_le_natCast.mpr hle
  refine ⟨hconn, 𝒞, 2, seq, hmax, hgr, hopt_le, ?_⟩
  intro hle
  have hcontra : (6 : ℕ∞) ≤ (5 : ℕ∞) := by
    calc (6 : ℕ∞)
        ≤ edistToSet cor1CounterGraph (.tail 1)
            (familyUnion (Finset.univ.image seq) : Set Cor1Vert) := hdist_ge6
      _ ≤ ((3 - 1 : ℕ) : ℕ∞) + optEdiamDeg cor1CounterGraph 1 1 := hle
      _ ≤ 2 + 3 := add_le_add le_rfl hopt_le
      _ = 5 := by norm_num
  have : (6 : ℕ) ≤ 5 := by exact_mod_cast hcontra
  omega

end Cor1Counterexample

/-! ## Counterexample to the literal bound of Theorem 3 (`thm:appratio`) -/

section Thm3Counterexample

/-- Vertex type for the 40-vertex counterexample to the literal statement of Theorem 3
(`thm:appratio`, `main.tex:639–643`): central `K₃` (`center 0..2`, with hub `center 0`), nine `K₃`
cliques `clique i j` attached to `center 0`, and two 5-vertex path branches `branch b t`
(`b : Bool`, `t : Fin 5`) attached to `center 0`. -/
inductive Thm3Vert where
  /-- Central `K₃` segment `C₀`, with hub `center 0`. -/
  | center (j : Fin 3)
  /-- Nine `K₃` segments `C₁, …, C₉`, all adjacent to `center 0`. -/
  | clique (i : Fin 9) (j : Fin 3)
  /-- Two 5-vertex branches (`b = false, true`), each with a 3-segment `t ∈ {0, 1, 2}` and tail
  `t ∈ {3, 4}`. -/
  | branch (b : Bool) (t : Fin 5)
  deriving DecidableEq

instance : Fintype Thm3Vert :=
  Fintype.ofEquiv (Fin 3 ⊕ (Fin 9 × Fin 3) ⊕ (Bool × Fin 5))
    { toFun
        | .inl j => .center j
        | .inr (.inl p) => .clique p.1 p.2
        | .inr (.inr p) => .branch p.1 p.2
      invFun
        | .center j => .inl j
        | .clique i j => .inr (.inl (i, j))
        | .branch b t => .inr (.inr (b, t))
      left_inv := by rintro (_ | ⟨_, _⟩ | ⟨_, _⟩) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }

/-- Symmetric adjacency relation for the 40-vertex Theorem 3 counterexample graph. -/
private def thm3Adj : Thm3Vert → Thm3Vert → Prop
  | .center i, .center j => i ≠ j
  | .center i, .clique _ _ => i = 0
  | .clique _ _, .center i => i = 0
  | .clique i₁ j₁, .clique i₂ j₂ => i₁ = i₂ ∧ j₁ ≠ j₂
  | .center i, .branch _ t => i = 0 ∧ t = 0
  | .branch _ t, .center i => i = 0 ∧ t = 0
  | .branch b₁ t₁, .branch b₂ t₂ => b₁ = b₂ ∧ (t₁.val + 1 = t₂.val ∨ t₂.val + 1 = t₁.val)
  | _, _ => False

/-- The 40-vertex connected graph refuting the literal bound of Theorem 3 (`thm:appratio`). -/
def thm3CounterGraph : SimpleGraph Thm3Vert where
  Adj := thm3Adj
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp only [thm3Adj] at h ⊢
    all_goals
      first
      | exact h
      | exact h.symm
      | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h => by
    cases u <;> simp only [thm3Adj] at h
    · exact h rfl
    · exact h.2 rfl
    · omega⟩

/-- Signed coordinate on `Thm3Vert` taking value `-5` at `branch false 4`, `+5` at
`branch true 4`, and `0` on `center` and all `clique` vertices. -/
private def thm3Coord : Thm3Vert → ℤ
  | .center _ => 0
  | .clique _ _ => 0
  | .branch false t => -((t.val : ℤ) + 1)
  | .branch true t => (t.val : ℤ) + 1

private theorem thm3Coord_step_G {u v : Thm3Vert} (h : thm3CounterGraph.Adj u v) :
    thm3Coord v - thm3Coord u ≤ 1 := by
  cases u with
  | center i => cases v with
    | center _ | clique _ _ => simp [thm3Coord]
    | branch b t =>
      simp only [thm3CounterGraph, thm3Adj] at h
      rcases h with ⟨_, rfl⟩
      cases b <;> simp [thm3Coord]
  | clique _ _ => cases v with
    | center _ | clique _ _ => simp [thm3Coord]
    | branch _ _ => simp [thm3CounterGraph, thm3Adj] at h
  | branch b₁ t₁ => cases v with
    | center i =>
      simp only [thm3CounterGraph, thm3Adj] at h
      rcases h with ⟨_, rfl⟩
      cases b₁ <;> simp [thm3Coord]
    | clique _ _ => simp [thm3CounterGraph, thm3Adj] at h
    | branch b₂ t₂ =>
      simp only [thm3CounterGraph, thm3Adj] at h
      rcases h with ⟨rfl, hdiff⟩
      cases b₁ <;> simp only [thm3Coord] <;> omega

/-- **Disproof of the literal Theorem 3 bound (`thm:appratio`, `main.tex:639–643`)**:
On the 40-vertex connected graph `thm3CounterGraph` with `β = 3`, `k = 8`, `δ = 500`, there exists
a valid Algorithm 1 execution `(𝒞, seq, M)` whose augmented graph has diameter at least `10`,
strictly exceeding the paper's literal bound `2 * (β - 1 + D*_{8, 500} + β log_{βδ - 1}(k + 1))`.
-/
theorem thm_appratio_literal_false :
    thm3CounterGraph.Connected ∧
    ∃ (𝒞 : Finset (Finset Thm3Vert)) (r : ℕ) (seq : Fin r → Finset Thm3Vert)
      (M : SimpleGraph Thm3Vert),
      IsMaximalSegmentFamily thm3CounterGraph 3 𝒞 ∧
      IsGreedySegmentCenter thm3CounterGraph 𝒞 8 seq ∧
      IsSegmentTreeShortcut thm3CounterGraph 3 8 500 seq M ∧
      optDiamDeg thm3CounterGraph 8 500 ≤ 2 ∧
      ¬ (((thm3CounterGraph ⊔ M).diam : ℝ) ≤
        2 * (((3 : ℝ) - 1) + (optDiamDeg thm3CounterGraph 8 500 : ℝ) +
          (3 : ℝ) * Real.logb ((3 : ℝ) * 500 - 1) ((8 : ℝ) + 1))) := by
  classical
  have hconn : thm3CounterGraph.Connected := by
    have : Nonempty Thm3Vert := ⟨.center 0⟩
    have hreach : ∀ v : Thm3Vert, thm3CounterGraph.Reachable v (.center 0) := fun v => by
      cases v with
      | center j =>
        fin_cases j
        · exact .refl _
        · exact SimpleGraph.Adj.reachable (by simp [thm3CounterGraph, thm3Adj])
        · exact SimpleGraph.Adj.reachable (by simp [thm3CounterGraph, thm3Adj])
      | clique i j =>
        exact SimpleGraph.Adj.reachable (by simp [thm3CounterGraph, thm3Adj])
      | branch b t =>
        suffices ∀ (m : ℕ) (hm : m < 5),
            thm3CounterGraph.Reachable (.branch b ⟨m, hm⟩) (.center 0) from this t.val t.isLt
        intro m
        induction m with
        | zero => intro _; exact SimpleGraph.Adj.reachable (by simp [thm3CounterGraph, thm3Adj])
        | succ m ih =>
          intro hm
          have hadj : thm3CounterGraph.Adj (.branch b ⟨m + 1, hm⟩) (.branch b ⟨m, by omega⟩) := by
            simp [thm3CounterGraph, thm3Adj]
          exact (SimpleGraph.Adj.reachable hadj).trans (ih (by omega))
    exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩
  let C₀ : Finset Thm3Vert := {.center 0, .center 1, .center 2}
  let Cq : Fin 9 → Finset Thm3Vert := fun i => {.clique i 0, .clique i 1, .clique i 2}
  let Sb : Bool → Finset Thm3Vert := fun b => {.branch b 0, .branch b 1, .branch b 2}
  let 𝒞 : Finset (Finset Thm3Vert) :=
    insert C₀ (insert (Sb false) (insert (Sb true) (Finset.univ.image Cq)))
  have hCq_inj : Function.Injective Cq := by
    intro i₁ i₂ heq
    have : Thm3Vert.clique i₁ 0 ∈ Cq i₂ := heq ▸ by simp [Cq]
    simp only [Cq, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h <;> exact (Thm3Vert.clique.inj h).1
  have h𝒞card : 𝒞.card = 12 := by
    have hqcard : (Finset.univ.image Cq).card = 9 := by
      rw [Finset.card_image_of_injective _ hCq_inj, Finset.card_univ, Fintype.card_fin]
    have hnot1 : Sb true ∉ Finset.univ.image Cq := by
      rintro h; obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      have : Thm3Vert.branch true 0 ∈ Cq i := hi ▸ by simp [Sb]
      simp [Cq] at this
    have hnot2 : Sb false ∉ insert (Sb true) (Finset.univ.image Cq) := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨?_, ?_⟩
      · intro h
        have hmem : Thm3Vert.branch false 0 ∈ Sb true := h ▸ by simp [Sb]
        simp [Sb] at hmem
      · rintro h; obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
        have hmem : Thm3Vert.branch false 0 ∈ Cq i := hi ▸ by simp [Sb]
        simp [Cq] at hmem
    have hnot3 : C₀ ∉ insert (Sb false) (insert (Sb true) (Finset.univ.image Cq)) := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have hmem : Thm3Vert.center 0 ∈ Sb false := h ▸ by simp [C₀]
        simp [Sb] at hmem
      · intro h
        have hmem : Thm3Vert.center 0 ∈ Sb true := h ▸ by simp [C₀]
        simp [Sb] at hmem
      · rintro h; obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
        have hmem : Thm3Vert.center 0 ∈ Cq i := hi ▸ by simp [C₀]
        simp [Cq] at hmem
    simp only [𝒞, Finset.card_insert_of_notMem hnot3, Finset.card_insert_of_notMem hnot2,
      Finset.card_insert_of_notMem hnot1, hqcard]
  let seq : Fin 9 → Finset Thm3Vert := Cq
  have hsegC₀ : IsBetaSegment thm3CounterGraph 3 C₀ := by
    refine ⟨by decide, ?_⟩
    have : Nonempty ({x : Thm3Vert // x ∈ (C₀ : Set Thm3Vert)}) := ⟨⟨.center 0, by simp [C₀]⟩⟩
    refine ⟨fun x y => ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact .refl _
    · exact SimpleGraph.Adj.reachable (by
        have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
        have hx := x.2; have hy := y.2
        simp only [C₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
          simp [thm3CounterGraph, thm3Adj, hx, hy] at hxy' ⊢)
  have hsegCq : ∀ i : Fin 9, IsBetaSegment thm3CounterGraph 3 (Cq i) := fun i => by
    refine ⟨?_, ?_⟩
    · have h1 : Thm3Vert.clique i 0 ≠ .clique i 1 := by simp
      have h2 : Thm3Vert.clique i 0 ≠ .clique i 2 := by simp
      have h3 : Thm3Vert.clique i 1 ≠ .clique i 2 := by simp
      simp [Cq, h1, h2, h3]
    · have : Nonempty ({x : Thm3Vert // x ∈ (Cq i : Set Thm3Vert)}) :=
        ⟨⟨.clique i 0, by simp [Cq]⟩⟩
      refine ⟨fun x y => ?_⟩
      by_cases hxy : x = y
      · subst hxy; exact .refl _
      · exact SimpleGraph.Adj.reachable (by
          have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
          have hx := x.2; have hy := y.2
          simp only [Cq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
            simp [thm3CounterGraph, thm3Adj, hx, hy] at hxy' ⊢)
  have hsegSb : ∀ b : Bool, IsBetaSegment thm3CounterGraph 3 (Sb b) := fun b => by
    refine ⟨by cases b <;> decide, ?_⟩
    have : Nonempty ({x : Thm3Vert // x ∈ (Sb b : Set Thm3Vert)}) :=
      ⟨⟨.branch b 0, by simp [Sb]⟩⟩
    have h01 : (thm3CounterGraph.induce (Sb b : Set Thm3Vert)).Reachable
        ⟨.branch b 0, by simp [Sb]⟩ ⟨.branch b 1, by simp [Sb]⟩ :=
      SimpleGraph.Adj.reachable (by simp [thm3CounterGraph, thm3Adj])
    have h12 : (thm3CounterGraph.induce (Sb b : Set Thm3Vert)).Reachable
        ⟨.branch b 1, by simp [Sb]⟩ ⟨.branch b 2, by simp [Sb]⟩ :=
      SimpleGraph.Adj.reachable (by simp [thm3CounterGraph, thm3Adj])
    have hr : ∀ x : {x : Thm3Vert // x ∈ (Sb b : Set Thm3Vert)},
        (thm3CounterGraph.induce (Sb b : Set Thm3Vert)).Reachable x
          ⟨.branch b 1, by simp [Sb]⟩ := by
      intro x
      have hx := x.2
      simp only [Sb, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with h | h | h
      · exact (Subtype.ext h : x = ⟨.branch b 0, _⟩) ▸ h01
      · exact (Subtype.ext h : x = ⟨.branch b 1, _⟩) ▸ .refl _
      · exact (Subtype.ext h : x = ⟨.branch b 2, _⟩) ▸ h12.symm
    exact ⟨fun x y => (hr x).trans (hr y).symm⟩
  have hmax : IsMaximalSegmentFamily thm3CounterGraph 3 𝒞 := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro C hC
      simp only [𝒞, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hC
      rcases hC with rfl | rfl | rfl | ⟨i, rfl⟩
      · exact hsegC₀
      · exact hsegSb false
      · exact hsegSb true
      · exact hsegCq i
    · intro X hX Y hY hXY
      simp only [𝒞, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hX hY
      rw [Finset.disjoint_left]
      intro v hvX hvY
      rcases hX with rfl | rfl | rfl | ⟨i, rfl⟩ <;> rcases hY with rfl | rfl | rfl | ⟨j, rfl⟩
      · exact hXY rfl
      · simp only [C₀, Sb, Finset.mem_insert, Finset.mem_singleton] at hvX hvY
        rcases hvX with rfl | rfl | rfl <;> rcases hvY with h | h | h <;> cases h
      · simp only [C₀, Sb, Finset.mem_insert, Finset.mem_singleton] at hvX hvY
        rcases hvX with rfl | rfl | rfl <;> rcases hvY with h | h | h <;> cases h
      · simp only [C₀, Cq, Finset.mem_insert, Finset.mem_singleton] at hvX hvY
        rcases hvX with rfl | rfl | rfl <;> rcases hvY with h | h | h <;> cases h
      · simp only [Sb, C₀, Finset.mem_insert, Finset.mem_singleton] at hvX hvY
        rcases hvX with rfl | rfl | rfl <;> rcases hvY with h | h | h <;> cases h
      · exact hXY rfl
      · simp only [Sb, Finset.mem_insert, Finset.mem_singleton] at hvX hvY
        rcases hvX with rfl | rfl | rfl <;> rcases hvY with h | h | h <;> cases h
      · simp only [Sb, Cq, Finset.mem_insert, Finset.mem_singleton] at hvX hvY
        rcases hvX with rfl | rfl | rfl <;> rcases hvY with h | h | h <;> cases h
      · simp only [Sb, C₀, Finset.mem_insert, Finset.mem_singleton] at hvX hvY
        rcases hvX with rfl | rfl | rfl <;> rcases hvY with h | h | h <;> cases h
      · simp only [Sb, Finset.mem_insert, Finset.mem_singleton] at hvX hvY
        rcases hvX with rfl | rfl | rfl <;> rcases hvY with h | h | h <;> cases h
      · exact hXY rfl
      · simp only [Sb, Cq, Finset.mem_insert, Finset.mem_singleton] at hvX hvY
        rcases hvX with rfl | rfl | rfl <;> rcases hvY with h | h | h <;> cases h
      · simp only [Cq, C₀, Finset.mem_insert, Finset.mem_singleton] at hvX hvY
        rcases hvX with rfl | rfl | rfl <;> rcases hvY with h | h | h <;> cases h
      · simp only [Cq, Sb, Finset.mem_insert, Finset.mem_singleton] at hvX hvY
        rcases hvX with rfl | rfl | rfl <;> rcases hvY with h | h | h <;> cases h
      · simp only [Cq, Sb, Finset.mem_insert, Finset.mem_singleton] at hvX hvY
        rcases hvX with rfl | rfl | rfl <;> rcases hvY with h | h | h <;> cases h
      · simp only [Cq, Finset.mem_insert, Finset.mem_singleton] at hvX hvY
        rcases hvX with rfl | rfl | rfl <;> rcases hvY with h | h | h
        all_goals exact hXY (congrArg Cq (Thm3Vert.clique.inj h).1)
    · intro C hC hdisj
      have hsub : ∀ v ∈ C, ∃ b : Bool, v = .branch b 3 ∨ v = .branch b 4 := by
        intro v hv
        have hd0 := Finset.disjoint_left.mp (hdisj C₀ (by simp [𝒞])) hv
        have hdf := Finset.disjoint_left.mp (hdisj (Sb false) (by simp [𝒞])) hv
        have hdt := Finset.disjoint_left.mp (hdisj (Sb true) (by simp [𝒞])) hv
        cases v with
        | center j => fin_cases j <;> exact absurd (by simp [C₀]) hd0
        | clique i j =>
          have hdi := Finset.disjoint_left.mp (hdisj (Cq i) (by simp [𝒞])) hv
          fin_cases j <;> exact absurd (by simp [Cq]) hdi
        | branch b t =>
          cases b <;> fin_cases t
          · exact absurd (by simp [Sb]) hdf
          · exact absurd (by simp [Sb]) hdf
          · exact absurd (by simp [Sb]) hdf
          · exact ⟨false, Or.inl rfl⟩
          · exact ⟨false, Or.inr rfl⟩
          · exact absurd (by simp [Sb]) hdt
          · exact absurd (by simp [Sb]) hdt
          · exact absurd (by simp [Sb]) hdt
          · exact ⟨true, Or.inl rfl⟩
          · exact ⟨true, Or.inr rfl⟩
      have hboth : (∃ u ∈ C, ∃ t, u = .branch false t) ∧ (∃ v ∈ C, ∃ t, v = .branch true t) := by
        constructor
        · by_contra hno
          push Not at hno
          have hsubT : C ⊆ {.branch true 3, .branch true 4} := by
            intro v hv
            rcases hsub v hv with ⟨b, rfl | rfl⟩
            · cases b
              · exact absurd rfl (hno _ hv 3)
              · simp
            · cases b
              · exact absurd rfl (hno _ hv 4)
              · simp
          have := Finset.card_le_card hsubT
          have h2 : ({Thm3Vert.branch true 3, .branch true 4} : Finset Thm3Vert).card ≤ 2 :=
            Finset.card_le_two
          have := hC.card_eq
          omega
        · by_contra hno
          push Not at hno
          have hsubF : C ⊆ {.branch false 3, .branch false 4} := by
            intro v hv
            rcases hsub v hv with ⟨b, rfl | rfl⟩
            · cases b
              · simp
              · exact absurd rfl (hno _ hv 3)
            · cases b
              · simp
              · exact absurd rfl (hno _ hv 4)
          have := Finset.card_le_card hsubF
          have h2 : ({Thm3Vert.branch false 3, .branch false 4} : Finset Thm3Vert).card ≤ 2 :=
            Finset.card_le_two
          have := hC.card_eq
          omega
      obtain ⟨⟨u, huC, tu, rfl⟩, ⟨v, hvC, tv, rfl⟩⟩ := hboth
      obtain ⟨w⟩ := hC.connected ⟨.branch false tu, huC⟩ ⟨.branch true tv, hvC⟩
      have hconst : ∀ {a b : {x : Thm3Vert // x ∈ (C : Set Thm3Vert)}}
          (q : (thm3CounterGraph.induce (C : Set Thm3Vert)).Walk a b),
          (∃ t, a.1 = .branch false t) → (∃ t, b.1 = .branch false t) := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons x y z hxy _ ih =>
          rintro ⟨tx, htx⟩
          apply ih
          change thm3CounterGraph.Adj x.1 y.1 at hxy
          rcases hsub y.1 y.2 with ⟨by_, hy | hy⟩
          · cases by_
            · exact ⟨3, hy⟩
            · rw [htx, hy] at hxy; simp [thm3CounterGraph, thm3Adj] at hxy
          · cases by_
            · exact ⟨4, hy⟩
            · rw [htx, hy] at hxy; simp [thm3CounterGraph, thm3Adj] at hxy
      obtain ⟨t', ht'⟩ := hconst w ⟨tu, rfl⟩
      cases ht'
  have hgr : IsGreedySegmentCenter thm3CounterGraph 𝒞 8 seq := by
    refine ⟨by rw [h𝒞card]; decide, ?_, hCq_inj, ?_⟩
    · intro i
      simp [𝒞, seq]
    · intro i hi C hC _
      let pref := familyUnion ((Finset.univ.filter fun j : Fin 9 =>
        j.val < i.val).image seq)
      have h0_mem : Thm3Vert.clique 0 0 ∈ pref := by
        refine mem_familyUnion.mpr ⟨Cq 0, ?_, by simp [Cq]⟩
        exact Finset.mem_image.mpr
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      have hle2 :
          edistBetweenSets thm3CounterGraph (C : Set Thm3Vert) (pref : Set Thm3Vert) ≤ 2 := by
        have hex : ∃ u ∈ C, thm3CounterGraph.edist u (.center 0) ≤ 1 := by
          simp only [𝒞, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hC
          rcases hC with rfl | rfl | rfl | ⟨j, rfl⟩
          · exact ⟨.center 0, by simp [C₀], by simp⟩
          · exact ⟨.branch false 0, by simp [Sb], by
              simpa using (SimpleGraph.Walk.cons
                (show thm3CounterGraph.Adj (.branch false 0) (.center 0) by
                  simp [thm3CounterGraph, thm3Adj]) .nil).edist_le⟩
          · exact ⟨.branch true 0, by simp [Sb], by
              simpa using (SimpleGraph.Walk.cons
                (show thm3CounterGraph.Adj (.branch true 0) (.center 0) by
                  simp [thm3CounterGraph, thm3Adj]) .nil).edist_le⟩
          · exact ⟨.clique j 0, by simp [Cq], by
              simpa using (SimpleGraph.Walk.cons
                (show thm3CounterGraph.Adj (.clique j 0) (.center 0) by
                  simp [thm3CounterGraph, thm3Adj]) .nil).edist_le⟩
        obtain ⟨u, huC, hu1⟩ := hex
        have h10 : thm3CounterGraph.edist (.center 0) (.clique 0 0) ≤ 1 := by
          simpa using (SimpleGraph.Walk.cons
            (show thm3CounterGraph.Adj (.center 0) (.clique 0 0) by
              simp [thm3CounterGraph, thm3Adj]) .nil).edist_le
        calc edistBetweenSets thm3CounterGraph (C : Set Thm3Vert) (pref : Set Thm3Vert)
            ≤ thm3CounterGraph.edist u (.clique 0 0) :=
              edistBetweenSets_le (Finset.mem_coe.mpr huC) (Finset.mem_coe.mpr h0_mem)
          _ ≤ thm3CounterGraph.edist u (.center 0) +
              thm3CounterGraph.edist (.center 0) (.clique 0 0) := SimpleGraph.edist_triangle
          _ ≤ 1 + 1 := add_le_add hu1 h10
          _ = 2 := by norm_num
      have hge2 : (2 : ℕ∞) ≤
          edistBetweenSets thm3CounterGraph (seq i : Set Thm3Vert) (pref : Set Thm3Vert) := by
        have hAi : (seq i).Nonempty := ⟨.clique i 0, by simp [seq, Cq]⟩
        have hBp : pref.Nonempty := ⟨.clique 0 0, h0_mem⟩
        obtain ⟨u, hu, v, hv, heq⟩ := exists_mem_edist_eq_edistBetweenSets
          (G := thm3CounterGraph) hAi hBp
        rw [← heq]
        obtain ⟨D, hDimg, hvD⟩ := mem_familyUnion.mp hv
        obtain ⟨j, hjf, rfl⟩ := Finset.mem_image.mp hDimg
        have hjlt : j.val < i.val := (Finset.mem_filter.mp hjf).2
        have hu' : ∃ a, u = .clique i a := by
          simp only [seq, Cq, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        have hv' : ∃ b, v = .clique j b := by
          simp only [seq, Cq, Finset.mem_insert, Finset.mem_singleton] at hvD
          rcases hvD with rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        obtain ⟨a, rfl⟩ := hu'
        obtain ⟨b, rfl⟩ := hv'
        rw [SimpleGraph.edist_eq_sInf]
        refine le_sInf ?_
        rintro _ ⟨w, rfl⟩
        cases w with
        | nil => omega
        | @cons _ y _ h1 q =>
          cases q with
          | nil =>
            simp only [thm3CounterGraph, thm3Adj] at h1
            have := congrArg Fin.val h1.1
            omega
          | cons _ _ =>
            simp only [SimpleGraph.Walk.length_cons]
            exact_mod_cast (show 2 ≤ _ + 1 + 1 by omega)
      exact hle2.trans hge2
  let M : SimpleGraph Thm3Vert :=
    { Adj := fun u v =>
        ∃ j : Fin 8,
          (u = .clique 0 0 ∧ v = .clique ⟨j.val + 1, by omega⟩ 0) ∨
          (u = .clique ⟨j.val + 1, by omega⟩ 0 ∧ v = .clique 0 0)
      symm := ⟨fun _ _ ⟨j, hj⟩ => by
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨j, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨j, Or.inl ⟨rfl, rfl⟩⟩⟩
      loopless := ⟨fun u ⟨j, hj⟩ => by
        rcases hj with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · have hv := congrArg Fin.val (Thm3Vert.clique.inj h).1
          simp only [Fin.val_zero] at hv; omega
        · have hv := congrArg Fin.val (Thm3Vert.clique.inj h).1
          simp only [Fin.val_zero] at hv; omega⟩ }
  have hcard40 : Fintype.card Thm3Vert = 40 := by
    have h := Fintype.card_congr
      (show Thm3Vert ≃ Fin 3 ⊕ (Fin 9 × Fin 3) ⊕ (Bool × Fin 5) from
        { toFun
            | .center j => .inl j
            | .clique i j => .inr (.inl (i, j))
            | .branch b t => .inr (.inr (b, t))
          invFun
            | .inl j => .center j
            | .inr (.inl p) => .clique p.1 p.2
            | .inr (.inr p) => .branch p.1 p.2
          left_inv := by rintro (_ | _ | _) <;> rfl
          right_inv := by rintro (_ | ⟨_, _⟩ | ⟨_, _⟩) <;> rfl })
    simpa using h
  have htree : IsSegmentTreeShortcut thm3CounterGraph 3 8 500 seq M := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [disjoint_iff_inf_le]
      intro u v ⟨hG, j, hj⟩
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [thm3CounterGraph, thm3Adj] at hG
      · have := congrArg Fin.val hG.1; omega
      · have := congrArg Fin.val hG.1; omega
    · let ef : Fin 8 → Sym2 Thm3Vert := fun j => s(.clique 0 0, .clique ⟨j.val + 1, by omega⟩ 0)
      have hsub : M.edgeSet ⊆ Set.range ef := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rcases he with ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨j, rfl⟩
          · exact ⟨j, Sym2.eq_swap⟩
      have hrange : (Set.range ef).ncard ≤ 8 := by
        rw [← Set.image_univ]
        calc (ef '' Set.univ).ncard
            ≤ (Set.univ : Set (Fin 8)).ncard := Set.ncard_image_le (Set.toFinite _)
          _ = 8 := by simp [Set.ncard_univ]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hrange
    · intro v
      have hle : (M.neighborSet v).ncard ≤ Fintype.card Thm3Vert := by
        calc (M.neighborSet v).ncard ≤ (Set.univ : Set Thm3Vert).ncard :=
              Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
          _ = Fintype.card Thm3Vert := by simp [Set.ncard_univ]
      omega
    · intro i hi
      have hp0 : mooreParent (3 * 500) i.val = 0 := by
        rw [mooreParent_eq_zero_iff (by omega)]; omega
      have hidx : (⟨mooreParent (3 * 500) i.val,
          lt_trans (mooreParent_lt hi) i.isLt⟩ : Fin 9) = 0 := Fin.ext hp0
      have hi_eq : (⟨(⟨i.val - 1, by omega⟩ : Fin 8).val + 1, by omega⟩ : Fin 9) = i :=
        Fin.ext (by dsimp; omega)
      refine ⟨.clique 0 0, ?_, .clique i 0, by simp [seq, Cq], Or.inr ?_⟩
      · rw [hidx]; simp [seq, Cq]
      · refine ⟨⟨i.val - 1, by omega⟩, Or.inl ⟨rfl, ?_⟩⟩
        rw [hi_eq]
  let Mopt : SimpleGraph Thm3Vert :=
    { Adj := fun u v =>
        ∃ (b : Bool) (t : Fin 4),
          (u = .center 0 ∧ v = .branch b ⟨t.val + 1, by omega⟩) ∨
          (u = .branch b ⟨t.val + 1, by omega⟩ ∧ v = .center 0)
      symm := ⟨fun _ _ ⟨b, t, h⟩ => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨b, t, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨b, t, Or.inl ⟨rfl, rfl⟩⟩⟩
      loopless := ⟨fun u ⟨b, t, h⟩ => by
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩ }
  have hMopt_valid : IsValidShortcut thm3CounterGraph 8 500 Mopt := by
    refine ⟨?_, ?_, ?_⟩
    · rw [disjoint_iff_inf_le]
      intro u v ⟨hG, b, t, h⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [thm3CounterGraph, thm3Adj] at hG
    · let ef : Bool × Fin 4 → Sym2 Thm3Vert := fun p =>
        s(.center 0, .branch p.1 ⟨p.2.val + 1, by omega⟩)
      have hsub : Mopt.edgeSet ⊆ Set.range ef := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rcases he with ⟨b, t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨(b, t), rfl⟩
          · exact ⟨(b, t), Sym2.eq_swap⟩
      have hrange : (Set.range ef).ncard ≤ 8 := by
        rw [← Set.image_univ]
        calc (ef '' Set.univ).ncard
            ≤ (Set.univ : Set (Bool × Fin 4)).ncard := Set.ncard_image_le (Set.toFinite _)
          _ = 8 := by simp [Set.ncard_univ]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hrange
    · intro v
      have hle : (Mopt.neighborSet v).ncard ≤ Fintype.card Thm3Vert := by
        calc (Mopt.neighborSet v).ncard ≤ (Set.univ : Set Thm3Vert).ncard :=
              Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
          _ = Fintype.card Thm3Vert := by simp [Set.ncard_univ]
      omega
  have hopt_le2 : optDiamDeg thm3CounterGraph 8 500 ≤ 2 := by
    have hdiam2 : (thm3CounterGraph ⊔ Mopt).ediam ≤ 2 := by
      rw [SimpleGraph.ediam_le_iff]
      have h1 : ∀ v : Thm3Vert, (thm3CounterGraph ⊔ Mopt).edist v (.center 0) ≤ 1 := fun v => by
        let G' := thm3CounterGraph ⊔ Mopt
        have step : ∀ {x : Thm3Vert}, G'.Adj x (.center 0) → G'.edist x (.center 0) ≤ 1 :=
          fun h => by simpa using (SimpleGraph.Walk.cons h .nil).edist_le
        cases v with
        | center j =>
          fin_cases j
          · simp
          · exact step (Or.inl (by simp [thm3CounterGraph, thm3Adj]))
          · exact step (Or.inl (by simp [thm3CounterGraph, thm3Adj]))
        | clique i j =>
          exact step (Or.inl (by simp [thm3CounterGraph, thm3Adj]))
        | branch b t =>
          fin_cases t
          · exact step (Or.inl (by simp [thm3CounterGraph, thm3Adj]))
          · exact step (Or.inr ⟨b, 0, Or.inr ⟨rfl, rfl⟩⟩)
          · exact step (Or.inr ⟨b, 1, Or.inr ⟨rfl, rfl⟩⟩)
          · exact step (Or.inr ⟨b, 2, Or.inr ⟨rfl, rfl⟩⟩)
          · exact step (Or.inr ⟨b, 3, Or.inr ⟨rfl, rfl⟩⟩)
      intro u v
      have hu := h1 u
      have hv := h1 v
      rw [SimpleGraph.edist_comm] at hv
      calc (thm3CounterGraph ⊔ Mopt).edist u v
          ≤ (thm3CounterGraph ⊔ Mopt).edist u (.center 0) +
            (thm3CounterGraph ⊔ Mopt).edist (.center 0) v := SimpleGraph.edist_triangle
        _ ≤ 1 + 1 := add_le_add hu hv
        _ = 2 := by norm_num
    have he := (optEdiamDeg_le hMopt_valid).trans hdiam2
    rw [optDiamDeg_eq_toNat]
    exact ENat.toNat_le_of_le_natCast he
  have hdiam_ge10 : 10 ≤ (thm3CounterGraph ⊔ M).diam := by
    have hstep : ∀ {u v : Thm3Vert}, (thm3CounterGraph ⊔ M).Adj u v →
        thm3Coord v - thm3Coord u ≤ 1 := by
      intro u v h
      rcases h with hG | ⟨j, hj⟩
      · exact thm3Coord_step_G hG
      · rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [thm3Coord]
    have hwalk : ∀ {u v : Thm3Vert} (w : (thm3CounterGraph ⊔ M).Walk u v),
        thm3Coord v - thm3Coord u ≤ (w.length : ℤ) := by
      intro u v w
      induction w with
      | nil => simp
      | cons hab _ ih =>
        have := hstep hab
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        omega
    have hed : (10 : ℕ∞) ≤ (thm3CounterGraph ⊔ M).edist (.branch false 4) (.branch true 4) := by
      rw [SimpleGraph.edist_eq_sInf]
      refine le_sInf ?_
      rintro _ ⟨w, rfl⟩
      have := hwalk w
      simp only [thm3Coord] at this
      have hwlen : 10 ≤ w.length := by omega
      simpa using ENat.natCast_le_natCast.mpr hwlen
    have hconnM : (thm3CounterGraph ⊔ M).Connected := hconn.mono le_sup_left
    have : Nonempty Thm3Vert := ⟨.center 0⟩
    have hne : (thm3CounterGraph ⊔ M).ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconnM
    have h10 : (10 : ℕ∞) ≤ (thm3CounterGraph ⊔ M).ediam := hed.trans SimpleGraph.edist_le_ediam
    have hcast : ((thm3CounterGraph ⊔ M).diam : ℕ∞) = (thm3CounterGraph ⊔ M).ediam :=
      ENat.natCast_toNat hne
    rw [← hcast] at h10
    exact ENat.natCast_le_natCast.mp h10
  refine ⟨hconn, 𝒞, 9, seq, M, hmax, hgr, htree, hopt_le2, ?_⟩
  intro hle
  have hlog : Real.logb ((3 : ℝ) * 500 - 1) ((8 : ℝ) + 1) < 1 / 3 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    have hcube : (((3 : ℝ) * 500 - 1) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (3 : ℝ) * 500 - 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hge
    push Not at hge
    have hpow := pow_le_pow_left₀ (by positivity) hge 3
    rw [hcube] at hpow
    norm_num at hpow
  have h3log : (3 : ℝ) * Real.logb ((3 : ℝ) * 500 - 1) ((8 : ℝ) + 1) < 1 := by
    have hmul := mul_lt_mul_of_pos_left hlog (by norm_num : (0 : ℝ) < 3)
    have h3eq : (3 : ℝ) * (1 / 3) = 1 := by norm_num
    rwa [h3eq] at hmul
  have hopt_real : (optDiamDeg thm3CounterGraph 8 500 : ℝ) ≤ 2 := by exact_mod_cast hopt_le2
  have hdiam_real : (10 : ℝ) ≤ ((thm3CounterGraph ⊔ M).diam : ℝ) := by exact_mod_cast hdiam_ge10
  linarith

end Thm3Counterexample

end Papers.arxiv_2209_00370
