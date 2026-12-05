module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Barber, Neil I. Gillespie, J. M.
   Taylor, "Post-selection-free preparation of high-quality physical qubits", arXiv:2209.05391v2,
   https://arxiv.org/abs/2209.05391v2, DOI: https://doi.org/10.22331/q-2023-05-04-994. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05391.CycleFaultTolerance
public import Mathlib.Data.Finset.Powerset

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Extended Fault-Tolerant Purification Circuits on Cycles and Paths (Theorem 3)

This module formalizes the extended `(detect')` Toffoli stage, its intra-stage commutativity and
6-round even-cycle schedule (`fig:tolerant-graph`), and Theorem 3 (`thm:tolerant`, `app:tolerant`)
proving full combinatorial fault-tolerance on `cycleGraph k` and `pathGraph k` for all `k : ℕ`.

Together with the companion modules:
- `CycleSchedules.lean`: canonical edge indexing (`cycleEdge`, `pathEdge`) and constant-depth
  4- and 5-round schedules for unextended cycle circuits.
- `CycleFaultTolerance.lean`: 3-error tolerance and 4-error non-fault-tolerance counterexamples on
  unextended cycles and paths.
- `TolerantCycles.lean` (this file): extended `(detect')` graph purification circuit, 6-round
  even-cycle schedule, and Theorem 3 on cycles and paths.
- `LightCones.lean`: causal backward light cones and the four `yquant` light-cone circuits.

## Main declarations

- `Papers.«arxiv-2209.05391».extendedGraphCircuit`,
  `Papers.«arxiv-2209.05391».graphDetect_detectPrime_commute`,
  `Papers.«arxiv-2209.05391».circuitPerm_graphDetectPrimeGates_apply_inl_of_deg_two`: extended
  `(detect) ++ (detect') ++ (correct)` graph purification circuit and its exact evaluation.
- `Papers.«arxiv-2209.05391».extendedCycleCircuit`,
  `Papers.«arxiv-2209.05391».extendedPathCircuit`,
  `Papers.«arxiv-2209.05391».extendedCycleEvenSchedule`,
  `Papers.«arxiv-2209.05391».circuitPerm_extendedCycleEvenSchedule`: extended cycle and path
  circuits and the 6-round depth-6 even-cycle schedule.
- `Papers.«arxiv-2209.05391».extendedCycleCircuit_isCombinatoriallyFaultTolerant`,
  `Papers.«arxiv-2209.05391».extendedPathCircuit_isCombinatoriallyFaultTolerant`: Theorem 3
  (`thm:tolerant`, `app:tolerant`) establishing combinatorial fault-tolerance for all `k : ℕ`.

## Source correspondence

- `purification.tex` (`arXiv:2209.05391`):
  - Section 3.3 (`sec:graphs`, lines 582–662, `fig:tolerant-graph`, `thm:tolerant`): extended
    `(detect')` stage, 6-round even-cycle schedule, and Theorem 3.
  - Appendix C (`app:tolerant`, lines 1005–1030): clockwise injection proof of Theorem 3.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2209_05391

/-! ### Extended graph circuit with `(detect')` Toffoli stage -/

section ExtendedGraphCircuit

variable {V : Type*} (G : SimpleGraph V)

/-- Given a 2-element subset `{e₁, e₂}` of edges incident to `v`, build the `(detect')` Toffoli
gate controlled on `(Sum.inr e₁, Sum.inr e₂)` targeting `Sum.inl v`. -/
noncomputable def pairDetectPrimeGate [Fintype G.edgeSet] [DecidableEq V] (v : V)
    (p : Finset G.edgeSet) (hp : p ∈ (incEdges G v).powersetCard 2) : Gate (V ⊕ G.edgeSet) :=
  have hlen : p.toList.length = 2 := by
    rw [Finset.length_toList, (Finset.mem_powersetCard.1 hp).2]
  have hne : p.toList[0] ≠ p.toList[1] := fun h ↦ by
    have hinj := List.nodup_iff_injective_getElem.1 (Finset.nodup_toList p)
    have hfin := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) h
    simp at hfin
  Gate.toffoli (Sum.inr p.toList[0]) (Sum.inr p.toList[1]) (Sum.inl v)
    (fun h ↦ hne (Sum.inr.inj h)) (by simp) (by simp)

/-- All `(detect')` Toffoli gates targeting vertex `v`, one per unordered pair of incident
edges. -/
noncomputable def vertexDetectPrimeGates [Fintype G.edgeSet] [DecidableEq V] (v : V) :
    List (Gate (V ⊕ G.edgeSet)) :=
  ((incEdges G v).powersetCard 2).toList.pmap (fun p hp ↦ pairDetectPrimeGate G v p hp)
    (fun _ hp ↦ Finset.mem_toList.1 hp)

/-- Full `(detect')` Toffoli stage of the extended graph circuit. -/
noncomputable def graphDetectPrimeGates [Fintype V] [Fintype G.edgeSet] [DecidableEq V] :
    List (Gate (V ⊕ G.edgeSet)) :=
  (Finset.univ : Finset V).toList.flatMap (vertexDetectPrimeGates G)

/-- Extended graph purification circuit: `(detect) ++ (detect') ++ (correct)`. -/
@[expose] noncomputable def extendedGraphCircuit [Fintype V] [Fintype G.Dart] [Fintype G.edgeSet]
    [DecidableEq V] : List (Gate (V ⊕ G.edgeSet)) :=
  graphDetectGates G ++ graphDetectPrimeGates G ++ graphCorrectGates G

theorem extendedGraphCircuit_def [Fintype V] [Fintype G.Dart] [Fintype G.edgeSet]
    [DecidableEq V] :
    extendedGraphCircuit G =
      graphDetectGates G ++ graphDetectPrimeGates G ++ graphCorrectGates G := rfl

private lemma mem_vertexDetectPrimeGates [Fintype G.edgeSet] [DecidableEq V] {v : V}
    {g : Gate (V ⊕ G.edgeSet)} (hg : g ∈ vertexDetectPrimeGates G v) :
    ∃ p, ∃ hp : p ∈ (incEdges G v).powersetCard 2, g = pairDetectPrimeGate G v p hp := by
  rw [vertexDetectPrimeGates, List.mem_pmap] at hg
  rcases hg with ⟨p, hp, rfl⟩
  exact ⟨p, Finset.mem_toList.1 hp, rfl⟩

private lemma pairDetectPrimeGate_target [Fintype G.edgeSet] [DecidableEq V] (v : V)
    (p : Finset G.edgeSet) (hp : p ∈ (incEdges G v).powersetCard 2) :
    (pairDetectPrimeGate G v p hp).target = Sum.inl v := by
  simp [pairDetectPrimeGate]

private lemma pairDetectPrimeGate_mem_support_edge [Fintype G.edgeSet] [DecidableEq V] (v : V)
    (p : Finset G.edgeSet) (hp : p ∈ (incEdges G v).powersetCard 2) (q : V ⊕ G.edgeSet) :
    q ∈ (pairDetectPrimeGate G v p hp).support ↔
      q = Sum.inl v ∨ ∃ e ∈ p, q = Sum.inr e := by
  have hlen : p.toList.length = 2 := by
    rw [Finset.length_toList, (Finset.mem_powersetCard.1 hp).2]
  dsimp only [pairDetectPrimeGate]
  rw [Gate.support_toffoli]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hp0 : p.toList[0] ∈ p := Finset.mem_toList.1 (List.getElem_mem _)
  have hp1 : p.toList[1] ∈ p := Finset.mem_toList.1 (List.getElem_mem _)
  constructor
  · rintro (rfl | rfl | rfl)
    · exact Or.inr ⟨_, hp0, rfl⟩
    · exact Or.inr ⟨_, hp1, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨e, he, rfl⟩)
    · exact Or.inr (Or.inr rfl)
    · obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 he)
      have hi2 : i < 2 := by omega
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · left; exact congrArg Sum.inr hi_eq.symm
      · right; left; exact congrArg Sum.inr hi_eq.symm

/-- Every pair of gates across both `detect` (`graphDetectGates`) and `detect'`
(`graphDetectPrimeGates`) commutes with every other gate in `detect ++ detect'`. -/
theorem graphDetect_detectPrime_commute [Fintype V] [Fintype G.Dart] [Fintype G.edgeSet]
    [DecidableEq V] :
    ∀ g₁ ∈ graphDetectGates G ++ graphDetectPrimeGates G,
      ∀ g₂ ∈ graphDetectGates G ++ graphDetectPrimeGates G,
        Commute (gatePerm g₁) (gatePerm g₂) := by
  have htarget_inl : ∀ g ∈ graphDetectGates G ++ graphDetectPrimeGates G, ∃ v : V,
      g.target = Sum.inl v := by
    intro g hg
    rw [List.mem_append] at hg
    rcases hg with hg | hg
    · rw [graphDetectGates_def, List.mem_map] at hg
      rcases hg with ⟨d, _, rfl⟩
      exact ⟨d.fst, dartDetectGate_target G d⟩
    · rw [graphDetectPrimeGates, List.mem_flatMap] at hg
      rcases hg with ⟨v, _, hgv⟩
      obtain ⟨p, hp, rfl⟩ := mem_vertexDetectPrimeGates G hgv
      exact ⟨v, pairDetectPrimeGate_target G v p hp⟩
  have hsup_inl : ∀ g ∈ graphDetectGates G ++ graphDetectPrimeGates G, ∀ w : V,
      Sum.inl w ∈ g.support → g.target = Sum.inl w := by
    intro g hg w hw
    rw [List.mem_append] at hg
    rcases hg with hg | hg
    · rw [graphDetectGates_def, List.mem_map] at hg
      rcases hg with ⟨d, _, rfl⟩
      rw [dartDetectGate_support] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw | hw
      · exact False.elim (Sum.inr_ne_inl hw.symm)
      · rw [hw, dartDetectGate_target]
    · rw [graphDetectPrimeGates, List.mem_flatMap] at hg
      rcases hg with ⟨v, _, hgv⟩
      obtain ⟨p, hp, rfl⟩ := mem_vertexDetectPrimeGates G hgv
      rw [pairDetectPrimeGate_mem_support_edge] at hw
      rcases hw with hw | ⟨_, _, hw⟩
      · rw [pairDetectPrimeGate_target, hw]
      · exact False.elim (Sum.inl_ne_inr hw)
  intro g₁ hg₁ g₂ hg₂
  obtain ⟨v₁, hv₁⟩ := htarget_inl g₁ hg₁
  obtain ⟨v₂, hv₂⟩ := htarget_inl g₂ hg₂
  refine gatePerm_commute_of_targets_disjoint ?_ ?_
  · by_cases h : v₁ = v₂
    · exact Or.inr (hv₁.trans (congrArg Sum.inl h) |>.trans hv₂.symm)
    · exact Or.inl fun hmem ↦ by
        have h' : g₂.target = Sum.inl v₁ := hsup_inl g₂ hg₂ v₁ (hv₁ ▸ hmem)
        exact h (Sum.inl.inj (h'.symm.trans hv₂))
  · by_cases h : v₂ = v₁
    · exact Or.inr (hv₂.trans (congrArg Sum.inl h) |>.trans hv₁.symm)
    · exact Or.inl fun hmem ↦ by
        have h' : g₁.target = Sum.inl v₂ := hsup_inl g₁ hg₁ v₂ (hv₂ ▸ hmem)
        exact h (Sum.inl.inj (h'.symm.trans hv₁))

@[simp] theorem circuitPerm_graphDetectPrimeGates_apply_inr [Fintype V] [Fintype G.edgeSet]
    [DecidableEq V] (y : (V ⊕ G.edgeSet) → ZMod 2) (e : G.edgeSet) :
    circuitPerm (graphDetectPrimeGates G) y (Sum.inr e) = y (Sum.inr e) := by
  have aux : ∀ l : List (Gate (V ⊕ G.edgeSet)),
      (∀ g ∈ l, ∃ v : V, g.target = Sum.inl v) →
      circuitPerm l y (Sum.inr e) = y (Sum.inr e) := by
    intro l hl
    induction l generalizing y with
    | nil => simp
    | cons g gs ih =>
      obtain ⟨v, hv⟩ := hl g (by simp)
      rw [circuitPerm_cons_apply, ih _ (fun g' hg' ↦ hl g' (by simp [hg']))]
      exact gatePerm_apply_of_ne_target g y (by simp [hv])
  refine aux _ fun g hg ↦ ?_
  rw [graphDetectPrimeGates, List.mem_flatMap] at hg
  rcases hg with ⟨v, _, hgv⟩
  obtain ⟨p, hp, rfl⟩ := mem_vertexDetectPrimeGates G hgv
  exact ⟨v, pairDetectPrimeGate_target G v p hp⟩

/-- When vertex `v` has degree `2` with distinct incident edges `e₁ ≠ e₂`, `graphDetectPrimeGates`
adds `y (Sum.inr e₁) * y (Sum.inr e₂)` to `y (Sum.inl v)` while preserving all other qubits. -/
theorem circuitPerm_graphDetectPrimeGates_apply_inl_of_deg_two [Fintype V] [Fintype G.edgeSet]
    [DecidableEq V] (y : (V ⊕ G.edgeSet) → ZMod 2) (v : V) {e₁ e₂ : G.edgeSet}
    (hne : e₁ ≠ e₂) (hinc : incEdges G v = {e₁, e₂}) :
    circuitPerm (graphDetectPrimeGates G) y (Sum.inl v) =
      y (Sum.inl v) + y (Sum.inr e₁) * y (Sum.inr e₂) := by
  have hsingle : (incEdges G v).powersetCard 2 = {{e₁, e₂}} := by
    rw [hinc]; ext p; simp only [Finset.mem_powersetCard, Finset.mem_singleton]
    refine ⟨fun ⟨hsub, hcard⟩ ↦
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne]),
      fun h ↦ ?_⟩
    subst h; exact ⟨Finset.Subset.rfl, Finset.card_pair hne⟩
  have hv_eval : ∀ (w : V) (z : (V ⊕ G.edgeSet) → ZMod 2),
      w ≠ v → circuitPerm (vertexDetectPrimeGates G w) z (Sum.inl v) = z (Sum.inl v) := by
    intro w z hw
    have aux : ∀ l : List (Gate (V ⊕ G.edgeSet)),
        (∀ g ∈ l, g.target = Sum.inl w) → circuitPerm l z (Sum.inl v) = z (Sum.inl v) := by
      intro l hl
      induction l generalizing z with
      | nil => simp
      | cons g gs ih =>
        rw [circuitPerm_cons_apply, ih _ (fun g' hg' ↦ hl g' (by simp [hg']))]
        exact gatePerm_apply_of_ne_target g z (by
          rw [hl g (by simp)]; exact Ne.symm fun h ↦ hw (Sum.inl.inj h))
    refine aux _ fun g hg ↦ ?_
    obtain ⟨p, hp, rfl⟩ := mem_vertexDetectPrimeGates G hg
    exact pairDetectPrimeGate_target G w p hp
  have hv_inr : ∀ (w : V) (z : (V ⊕ G.edgeSet) → ZMod 2) (e : G.edgeSet),
      circuitPerm (vertexDetectPrimeGates G w) z (Sum.inr e) = z (Sum.inr e) := by
    intro w z e
    have aux : ∀ l : List (Gate (V ⊕ G.edgeSet)),
        (∀ g ∈ l, g.target = Sum.inl w) → circuitPerm l z (Sum.inr e) = z (Sum.inr e) := by
      intro l hl
      induction l generalizing z with
      | nil => simp
      | cons g gs ih =>
        rw [circuitPerm_cons_apply, ih _ (fun g' hg' ↦ hl g' (by simp [hg']))]
        exact gatePerm_apply_of_ne_target g z (by rw [hl g (by simp)]; simp)
    refine aux _ fun g hg ↦ ?_
    obtain ⟨p, hp, rfl⟩ := mem_vertexDetectPrimeGates G hg
    exact pairDetectPrimeGate_target G w p hp
  have hlist_eval : ∀ (vs : List V) (hnd : vs.Nodup) (z : (V ⊕ G.edgeSet) → ZMod 2),
      circuitPerm (vs.flatMap (vertexDetectPrimeGates G)) z (Sum.inl v) =
        z (Sum.inl v) + if v ∈ vs then z (Sum.inr e₁) * z (Sum.inr e₂) else 0 := by
    intro vs hnd z
    induction vs generalizing z with
    | nil => simp
    | cons w ws ih =>
      have hnd' := List.nodup_cons.1 hnd
      rw [List.flatMap_cons, circuitPerm_append, Equiv.Perm.mul_apply, ih hnd'.2,
        hv_inr, hv_inr]
      by_cases hwv : w = v
      · subst hwv
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnd'.1 h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by simp))), add_zero]
        have hlist1 : ((incEdges G w).powersetCard 2).toList = [{e₁, e₂}] := by
          rw [hsingle, Finset.toList_singleton]
        have hgate : vertexDetectPrimeGates G w =
            [pairDetectPrimeGate G w {e₁, e₂}
              (by rw [hsingle]; exact Finset.mem_singleton_self _)] := by
          simp [vertexDetectPrimeGates, hlist1]
        rw [hgate, circuitPerm_singleton]
        dsimp only [pairDetectPrimeGate]
        rw [gatePerm_toffoli_apply_target]
        have hp : ({e₁, e₂} : Finset G.edgeSet).toList.Nodup := Finset.nodup_toList _
        have hcard : ({e₁, e₂} : Finset G.edgeSet).toList.length = 2 := by
          rw [Finset.length_toList, Finset.card_pair hne]
        have h0mem : ({e₁, e₂} : Finset G.edgeSet).toList[0] ∈ ({e₁, e₂} : Finset G.edgeSet) :=
          Finset.mem_toList.1 (List.getElem_mem _)
        have h1mem : ({e₁, e₂} : Finset G.edgeSet).toList[1] ∈ ({e₁, e₂} : Finset G.edgeSet) :=
          Finset.mem_toList.1 (List.getElem_mem _)
        have h01 : ({e₁, e₂} : Finset G.edgeSet).toList[0] ≠
            ({e₁, e₂} : Finset G.edgeSet).toList[1] := fun h ↦ by
          have hinj := List.nodup_iff_injective_getElem.1 hp
          have hfin := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) h
          simp at hfin
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0mem h1mem
        rcases h0mem with h0 | h0 <;> rcases h1mem with h1 | h1
        · exact False.elim (h01 (h0.trans h1.symm))
        · rw [h0, h1]
        · rw [h0, h1, mul_comm]
        · exact False.elim (h01 (h0.trans h1.symm))
      · have hmem : (v ∈ w :: ws) ↔ (v ∈ ws) := by simp [Ne.symm hwv]
        simp only [hmem, hv_eval w z hwv]
  rw [graphDetectPrimeGates, hlist_eval _ (Finset.nodup_toList _) y,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_toList.2 (Finset.mem_univ v))))]

/-- When vertex `v` has at most `1` incident edge, `graphDetectPrimeGates` leaves `Sum.inl v`
unchanged. -/
theorem circuitPerm_graphDetectPrimeGates_apply_inl_of_deg_le_one [Fintype V] [Fintype G.edgeSet]
    [DecidableEq V] (y : (V ⊕ G.edgeSet) → ZMod 2) (v : V) (hv : (incEdges G v).card ≤ 1) :
    circuitPerm (graphDetectPrimeGates G) y (Sum.inl v) = y (Sum.inl v) := by
  have hempty : ∀ p, p ∉ (incEdges G v).powersetCard 2 := fun p hp ↦ by
    rw [Finset.mem_powersetCard] at hp
    have := Finset.card_le_card hp.1
    omega
  have aux : ∀ l : List (Gate (V ⊕ G.edgeSet)),
      (∀ g ∈ l, g.target ≠ Sum.inl v) → circuitPerm l y (Sum.inl v) = y (Sum.inl v) := by
    intro l hl
    induction l generalizing y with
    | nil => simp
    | cons g gs ih =>
      rw [circuitPerm_cons_apply, ih _ (fun g' hg' ↦ hl g' (by simp [hg'])),
        gatePerm_apply_of_ne_target g y (Ne.symm (hl g (by simp)))]
  refine aux _ fun g hg ↦ ?_
  rw [graphDetectPrimeGates, List.mem_flatMap] at hg
  rcases hg with ⟨u, _, hgu⟩
  obtain ⟨p, hp, rfl⟩ := mem_vertexDetectPrimeGates G hgu
  rw [pairDetectPrimeGate_target]
  intro heq
  obtain rfl := Sum.inl.inj heq
  exact hempty p hp

/-- For a degree-2 vertex `v` with distinct incident edges `e₁ ≠ e₂`, running
`(detect) ++ (detect')` produces
`x (Sum.inl v) + x (Sum.inr e₁) + x (Sum.inr e₂) + x (Sum.inr e₁) * x (Sum.inr e₂)`,
i.e. `x_v + (x_{e₁} ∨ x_{e₂})` in `ZMod 2`. -/
theorem circuitPerm_detect_detectPrime_apply_inl_of_deg_two [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (x : (V ⊕ G.edgeSet) → ZMod 2) (v : V) {e₁ e₂ : G.edgeSet}
    (hne : e₁ ≠ e₂) (hinc : incEdges G v = {e₁, e₂}) :
    circuitPerm (graphDetectGates G ++ graphDetectPrimeGates G) x (Sum.inl v) =
      x (Sum.inl v) +
        (x (Sum.inr e₁) + x (Sum.inr e₂) + x (Sum.inr e₁) * x (Sum.inr e₂)) := by
  rw [circuitPerm_append, Equiv.Perm.mul_apply,
    circuitPerm_graphDetectPrimeGates_apply_inl_of_deg_two G _ v hne hinc,
    circuitPerm_graphDetectGates_apply_inl, circuitPerm_graphDetectGates_apply_inr,
    circuitPerm_graphDetectGates_apply_inr, hinc, Finset.sum_pair hne]
  ring

end ExtendedGraphCircuit

/-! ### Extended tolerant cycle and path circuits, 6-round schedule, and Theorem 3 -/

section ExtendedCyclesAndTheorem1

open scoped Fin.CommRing

/-- Extended fault-tolerant purification circuit on `cycleGraph k`. -/
noncomputable def extendedCycleCircuit (k : ℕ) :
    List (Gate (Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet)) :=
  extendedGraphCircuit (SimpleGraph.cycleGraph k)

/-- Extended fault-tolerant purification circuit on `pathGraph k`. -/
noncomputable def extendedPathCircuit (k : ℕ) :
    List (Gate (Fin k ⊕ (SimpleGraph.pathGraph k).edgeSet)) :=
  extendedGraphCircuit (SimpleGraph.pathGraph k)

/-- The `(detect')` Toffoli gate at vertex `v` of `cycleGraph k` (`k ≥ 3`). -/
noncomputable def cycleDetectPrimeGate (k : ℕ) (hk : 3 ≤ k) (v : Fin k) :
    Gate (Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet) :=
  have : NeZero k := ⟨by omega⟩
  Gate.toffoli (Sum.inr (cycleEdge k hk (v - 1))) (Sum.inr (cycleEdge k hk v)) (Sum.inl v)
    (fun h ↦ cycleEdge_ne_sub_one k hk v (Sum.inr.inj h)) (by simp) (by simp)

/-- Explicit 6-round schedule for the extended fault-tolerant circuit on an even cycle
`cycleGraph (2 * m + 4)` (`fig:tolerant-graph`). -/
noncomputable def extendedCycleEvenSchedule (m : ℕ) :
    ParallelSchedule (Fin (2 * m + 4) ⊕ (SimpleGraph.cycleGraph (2 * m + 4)).edgeSet) where
  rounds :=
    [ cycleDetectRound1 (2 * m + 4) (by omega),
      cycleDetectRound2 (2 * m + 4) (by omega),
      (List.finRange (m + 2)).map fun j ↦
        cycleDetectPrimeGate (2 * m + 4) (by omega) ⟨2 * j.1 + 1, by omega⟩,
      (List.finRange (m + 2)).map fun j ↦
        cycleDetectPrimeGate (2 * m + 4) (by omega) ⟨2 * j.1, by omega⟩,
      (List.finRange (m + 2)).map fun j ↦
        cycleCorrectGate (2 * m + 4) (by omega) ⟨2 * j.1, by omega⟩,
      (List.finRange (m + 2)).map fun j ↦
        cycleCorrectGate (2 * m + 4) (by omega) ⟨2 * j.1 + 1, by omega⟩ ]
  disjoint_rounds := by
    intro r hr
    have hdr := cycle_detect_rounds_disjoint (2 * m + 4) (by omega)
    have hp_disj : ∀ (l : List (Fin (2 * m + 4))),
        (l.Pairwise fun v₁ v₂ ↦ v₁ ≠ v₂ ∧ v₁ - 1 ≠ v₂ ∧ v₁ ≠ v₂ - 1) →
        (l.map (cycleDetectPrimeGate (2 * m + 4) (by omega))).Pairwise
          (fun g₁ g₂ ↦ Disjoint g₁.support g₂.support) := by
      intro l hl
      refine List.pairwise_map.2 (hl.imp fun {v₁ v₂} ⟨hne, hm1, hm2⟩ ↦ ?_)
      have h1 : cycleEdge (2 * m + 4) (by omega) (v₁ - 1) ≠
          cycleEdge (2 * m + 4) (by omega) (v₂ - 1) := fun h ↦
        hne (by have := cycleEdge_injective _ _ h; linear_combination this)
      have h2 : cycleEdge (2 * m + 4) (by omega) (v₁ - 1) ≠
          cycleEdge (2 * m + 4) (by omega) v₂ := fun h ↦ hm1 (cycleEdge_injective _ _ h)
      have h3 : cycleEdge (2 * m + 4) (by omega) v₁ ≠
          cycleEdge (2 * m + 4) (by omega) (v₂ - 1) := fun h ↦ hm2 (cycleEdge_injective _ _ h)
      have h4 : cycleEdge (2 * m + 4) (by omega) v₁ ≠
          cycleEdge (2 * m + 4) (by omega) v₂ := fun h ↦ hne (cycleEdge_injective _ _ h)
      simp [cycleDetectPrimeGate, hne.symm, h1.symm, h2.symm, h3.symm, h4.symm]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hdr.1
    · exact hdr.2
    · rw [show ((List.finRange (m + 2)).map fun j ↦
          cycleDetectPrimeGate (2 * m + 4) (by omega) ⟨2 * j.1 + 1, by omega⟩) =
          ((List.finRange (m + 2)).map fun j : Fin (m + 2) ↦
            (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m + 4))).map
            (cycleDetectPrimeGate (2 * m + 4) (by omega)) from by simp [Function.comp_def]]
      refine hp_disj _ ?_; rw [List.pairwise_map]
      refine (List.nodup_finRange (m + 2)).imp fun {a b} hab ↦ ?_
      have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      have hsub : ∀ u : Fin (m + 2),
          ((⟨2 * u.1 + 1, by omega⟩ - 1 : Fin (2 * m + 4)) : ℕ) = 2 * u.1 := fun u ↦ by
        rw [Fin.coe_sub_iff_le.2 (Fin.le_iff_val_le_val.2 (by
          simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 4)]))]
        simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 4)]
      refine ⟨Fin.ne_of_val_ne (by dsimp; omega),
        Fin.ne_of_val_ne (by rw [hsub a]; dsimp; omega),
        Fin.ne_of_val_ne (by rw [hsub b]; dsimp; omega)⟩
    · rw [show ((List.finRange (m + 2)).map fun j ↦
          cycleDetectPrimeGate (2 * m + 4) (by omega) ⟨2 * j.1, by omega⟩) =
          ((List.finRange (m + 2)).map fun j : Fin (m + 2) ↦
            (⟨2 * j.1, by omega⟩ : Fin (2 * m + 4))).map
            (cycleDetectPrimeGate (2 * m + 4) (by omega)) from by simp [Function.comp_def]]
      refine hp_disj _ ?_; rw [List.pairwise_map]
      refine (List.nodup_finRange (m + 2)).imp fun {a b} hab ↦ ?_
      have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      have hsub_odd : ∀ u : Fin (m + 2),
          ((⟨2 * u.1, by omega⟩ - 1 : Fin (2 * m + 4)) : ℕ) % 2 = 1 := fun u ↦ by
        rcases Nat.eq_zero_or_pos u.1 with hu0 | hupos
        · simp [hu0]
        · rw [Fin.coe_sub_iff_le.2 (Fin.le_iff_val_le_val.2 (by
            simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 4)]; omega))]
          simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * m + 4)]; omega
      exact ⟨Fin.ne_of_val_ne (by dsimp; omega),
        fun h ↦ by have h1 := hsub_odd a; have h2 : (2 * b.1) % 2 = 0 := by omega
                   have := congrArg Fin.val h; dsimp at this; omega,
        fun h ↦ by have h1 := hsub_odd b; have h2 : (2 * a.1) % 2 = 0 := by omega
                   have := congrArg Fin.val h; dsimp at this; omega⟩
    · rw [show ((List.finRange (m + 2)).map fun j ↦
          cycleCorrectGate (2 * m + 4) (by omega) ⟨2 * j.1, by omega⟩) =
          ((List.finRange (m + 2)).map fun j : Fin (m + 2) ↦
            (⟨2 * j.1, by omega⟩ : Fin (2 * m + 4))).map
            (cycleCorrectGate (2 * m + 4) (by omega)) from by simp [Function.comp_def]]
      refine pairwise_cycleCorrectGate_of_nodup_sep _ (by omega) _ ?_
      rw [List.pairwise_map]
      refine (List.nodup_finRange (m + 2)).imp fun {a b} hab ↦ ?_
      have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      refine ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_⟩
      · simp only [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega : 2 * a.1 + 1 < 2 * m + 4)]
        dsimp; omega
      · simp only [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega : 2 * b.1 + 1 < 2 * m + 4)]
        dsimp; omega
    · rw [show ((List.finRange (m + 2)).map fun j ↦
          cycleCorrectGate (2 * m + 4) (by omega) ⟨2 * j.1 + 1, by omega⟩) =
          ((List.finRange (m + 2)).map fun j : Fin (m + 2) ↦
            (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m + 4))).map
            (cycleCorrectGate (2 * m + 4) (by omega)) from by simp [Function.comp_def]]
      refine pairwise_cycleCorrectGate_of_nodup_sep _ (by omega) _ ?_
      rw [List.pairwise_map]
      refine (List.nodup_finRange (m + 2)).imp fun {a b} hab ↦ ?_
      have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      refine ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_⟩
      · simp only [Fin.val_add, Fin.val_one]
        rcases lt_or_ge (2 * a.1 + 1 + 1) (2 * m + 4) with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt]; dsimp; omega
        · rw [show 2 * a.1 + 1 + 1 = 2 * m + 4 by omega, Nat.mod_self]; dsimp; omega
      · simp only [Fin.val_add, Fin.val_one]
        rcases lt_or_ge (2 * b.1 + 1 + 1) (2 * m + 4) with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt]; dsimp; omega
        · rw [show 2 * b.1 + 1 + 1 = 2 * m + 4 by omega, Nat.mod_self]; dsimp; omega

@[simp] theorem extendedCycleEvenSchedule_depth (m : ℕ) :
    (extendedCycleEvenSchedule m).depth = 6 := by
  rw [ParallelSchedule.depth_def, extendedCycleEvenSchedule]; rfl

theorem circuitPerm_extendedCycleEvenSchedule (m : ℕ) :
    circuitPerm (extendedCycleEvenSchedule m).toCircuit =
      circuitPerm (extendedCycleCircuit (2 * m + 4)) := by
  let lp : List (Fin (2 * m + 4)) :=
    ((List.finRange (m + 2)).map fun j ↦ (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m + 4))) ++
    ((List.finRange (m + 2)).map fun j ↦ (⟨2 * j.1, by omega⟩ : Fin (2 * m + 4)))
  let lc : List (Fin (2 * m + 4)) :=
    ((List.finRange (m + 2)).map fun j ↦ (⟨2 * j.1, by omega⟩ : Fin (2 * m + 4))) ++
    ((List.finRange (m + 2)).map fun j ↦ (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m + 4)))
  have hnodup_even : ((List.finRange (m + 2)).map fun j : Fin (m + 2) ↦
      (⟨2 * j.1, by omega⟩ : Fin (2 * m + 4))).Nodup :=
    (List.nodup_finRange _).map fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)
  have hnodup_odd : ((List.finRange (m + 2)).map fun j : Fin (m + 2) ↦
      (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m + 4))).Nodup :=
    (List.nodup_finRange _).map fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)
  have hlp_nodup : lp.Nodup := by
    refine List.nodup_append.2 ⟨hnodup_odd, hnodup_even, fun i hi j hj heq ↦ ?_⟩
    rw [List.mem_map] at hi hj
    rcases hi with ⟨a, _, rfl⟩; rcases hj with ⟨b, _, rfl⟩
    have := congrArg Fin.val heq; dsimp at this; omega
  have hlc_nodup : lc.Nodup := by
    refine List.nodup_append.2 ⟨hnodup_even, hnodup_odd, fun i hi j hj heq ↦ ?_⟩
    rw [List.mem_map] at hi hj
    rcases hi with ⟨a, _, rfl⟩; rcases hj with ⟨b, _, rfl⟩
    have := congrArg Fin.val heq; dsimp at this; omega
  have hmem_all : ∀ i : Fin (2 * m + 4), i ∈ lp ∧ i ∈ lc := fun i ↦ by
    rcases Nat.even_or_odd i.1 with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨List.mem_append_right _ (List.mem_map.2 ⟨⟨r, by omega⟩, List.mem_finRange _,
          Fin.ext (by dsimp; omega)⟩),
        List.mem_append_left _ (List.mem_map.2 ⟨⟨r, by omega⟩, List.mem_finRange _,
          Fin.ext (by dsimp; omega)⟩)⟩
    · exact ⟨List.mem_append_left _ (List.mem_map.2 ⟨⟨r, by omega⟩, List.mem_finRange _,
          Fin.ext (by dsimp; omega)⟩),
        List.mem_append_right _ (List.mem_map.2 ⟨⟨r, by omega⟩, List.mem_finRange _,
          Fin.ext (by dsimp; omega)⟩)⟩
  have hdp_perm : ∀ y,
      circuitPerm (lp.map (cycleDetectPrimeGate (2 * m + 4) (by omega))) y =
        circuitPerm (graphDetectPrimeGates (SimpleGraph.cycleGraph (2 * m + 4))) y := by
    intro y
    have aux_inr : ∀ (l : List (Fin (2 * m + 4))) (z : _ → ZMod 2) e,
        circuitPerm (l.map (cycleDetectPrimeGate (2 * m + 4) (by omega))) z (Sum.inr e) =
          z (Sum.inr e) := by
      intro l z e; induction l generalizing z with
      | nil => simp
      | cons v vs ih =>
        rw [List.map_cons, circuitPerm_cons_apply, ih]
        exact gatePerm_apply_of_ne_target _ z (by simp [cycleDetectPrimeGate])
    have aux_inl : ∀ (l : List (Fin (2 * m + 4))) (hl : l.Nodup) (z : _ → ZMod 2) v,
        circuitPerm (l.map (cycleDetectPrimeGate (2 * m + 4) (by omega))) z (Sum.inl v) =
          z (Sum.inl v) + if v ∈ l then
            z (Sum.inr (cycleEdge (2 * m + 4) (by omega) (v - 1))) *
              z (Sum.inr (cycleEdge (2 * m + 4) (by omega) v)) else 0 := by
      intro l hl z v
      induction l generalizing z with
      | nil => simp
      | cons w ws ih =>
        have hnd := List.nodup_cons.1 hl
        simp only [List.map_cons, circuitPerm_cons_apply, ih hnd.2]
        have hze : ∀ e, (gatePerm (cycleDetectPrimeGate (2 * m + 4) (by omega) w) z) (Sum.inr e) =
            z (Sum.inr e) :=
          fun e ↦ gatePerm_apply_of_ne_target _ z (by simp [cycleDetectPrimeGate])
        rw [hze, hze]
        by_cases hwv : w = v
        · subst hwv; simp [cycleDetectPrimeGate, hnd.1]
        · have hmem : (v ∈ w :: ws) ↔ (v ∈ ws) := by simp [Ne.symm hwv]
          rw [gatePerm_apply_of_ne_target (cycleDetectPrimeGate (2 * m + 4) (by omega) w) z
            (by simp [cycleDetectPrimeGate, Ne.symm hwv])]
          simp only [hmem]
    ext q
    cases q with
    | inr e => rw [aux_inr, circuitPerm_graphDetectPrimeGates_apply_inr]
    | inl v =>
      rw [aux_inl lp hlp_nodup y v,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hmem_all v).1)),
        circuitPerm_graphDetectPrimeGates_apply_inl_of_deg_two _ y v
          (cycleEdge_ne_sub_one (2 * m + 4) (by omega) v)
          (incEdges_cycleGraph (2 * m + 4) (by omega) v)]
  have hsched : (extendedCycleEvenSchedule m).toCircuit =
      ((cycleDetectRound1 (2 * m + 4) (by omega) ++ cycleDetectRound2 (2 * m + 4) (by omega)) ++
        lp.map (cycleDetectPrimeGate (2 * m + 4) (by omega))) ++
        lc.map (cycleCorrectGate (2 * m + 4) (by omega)) := by
    rw [ParallelSchedule.toCircuit_def]
    simp [extendedCycleEvenSchedule, lp, lc, List.map_append, List.map_map, Function.comp_def,
      List.append_assoc]
  rw [hsched]
  ext x q
  rw [circuitPerm_append, Equiv.Perm.mul_apply, circuitPerm_append, Equiv.Perm.mul_apply,
    cycleDetectRound12_perm, hdp_perm,
    cycleCorrect_list_perm _ _ lc hlc_nodup (fun i ↦ (hmem_all i).2),
    extendedCycleCircuit, extendedGraphCircuit_def, circuitPerm_append, Equiv.Perm.mul_apply,
    circuitPerm_append, Equiv.Perm.mul_apply]

/-- Theorem 3 (`thm:tolerant`, `app:tolerant`) for cycles: for all `k : ℕ`, `extendedCycleCircuit k`
is combinatorially fault-tolerant for any number of preparation errors. -/
theorem extendedCycleCircuit_isCombinatoriallyFaultTolerant (k : ℕ) :
    IsCombinatoriallyFaultTolerant (edgeOutputs (SimpleGraph.cycleGraph k))
      (circuitPerm (extendedCycleCircuit k)) := by
  rw [isCombinatoriallyFaultTolerant_def]
  intro x
  rcases lt_or_ge k 3 with hk3 | hk3
  · have hle : (edgeOutputs (SimpleGraph.cycleGraph k)).card ≤ 1 := by
      rw [card_edgeOutputs]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · rw [Fintype.card_eq_zero_iff.2 ⟨fun ⟨e, _⟩ ↦ by
          induction e using Sym2.ind with | _ a _ => exact a.elim0⟩]; omega
      · rw [Fintype.card_eq_zero_iff.2 ⟨fun ⟨e, he⟩ ↦ by
          induction e using Sym2.ind with | _ a b =>
          exact SimpleGraph.cycleGraph_one_adj ((SimpleGraph.mem_edgeSet _).1 he)⟩]; omega
      · rw [Fintype.card_congr
          (Equiv.subtypeEquivRight fun e ↦ by rw [SimpleGraph.cycleGraph_two_eq_top]),
          card_edgeSet_top]; decide
    by_cases hx0 : hammingNorm x = 0
    · have hz : x = 0 := hammingNorm_eq_zero.1 hx0
      subst hz; rw [circuitPerm_zero]
      have hout0 : outputErrorWeight (edgeOutputs (SimpleGraph.cycleGraph k)) 0 = 0 := by
        simp [outputErrorWeight_def]
      omega
    · exact le_trans (outputErrorWeight_le_card _ _) (le_trans hle (Nat.pos_of_ne_zero hx0))
  · have : NeZero k := ⟨by omega⟩
    set V_err : Finset (Fin k) := Finset.univ.filter fun v ↦ x (Sum.inl v) ≠ 0
    set E : Finset (Fin k) :=
      Finset.univ.filter fun i ↦ x (Sum.inr (cycleEdge k hk3 i)) ≠ 0
    set y := circuitPerm (extendedCycleCircuit k) x
    set F : Finset (Fin k) :=
      Finset.univ.filter fun i ↦ y (Sum.inr (cycleEdge k hk3 i)) ≠ 0
    have hnorm : hammingNorm x = V_err.card + E.card := hammingNorm_cycle_eq k hk3 x
    have hout : outputErrorWeight (edgeOutputs (SimpleGraph.cycleGraph k)) y = F.card :=
      outputErrorWeight_cycle_eq k hk3 y
    rw [hnorm, hout]
    suffices hdiff : (F \ E).card ≤ V_err.card + (E \ F).card by
      have h1 := Finset.card_sdiff_add_card_inter F E
      have h2 := Finset.card_sdiff_add_card_inter E F
      rw [Finset.inter_comm] at h2
      omega
    have hv_mem : ∀ v : Fin k, v ∈ V_err ↔ x (Sum.inl v) = 1 := fun v ↦ by
      simp [V_err, zmod2_ne_zero_iff_eq_one]
    have he_mem : ∀ i : Fin k, i ∈ E ↔ x (Sum.inr (cycleEdge k hk3 i)) = 1 := fun i ↦ by
      simp [E, zmod2_ne_zero_iff_eq_one]
    have hf_mem : ∀ i : Fin k, i ∈ F ↔ y (Sum.inr (cycleEdge k hk3 i)) = 1 := fun i ↦ by
      simp [F, zmod2_ne_zero_iff_eq_one]
    have hv_nmem : ∀ v : Fin k, v ∉ V_err ↔ x (Sum.inl v) = 0 := fun v ↦ by simp [V_err]
    have he_nmem : ∀ i : Fin k, i ∉ E ↔ x (Sum.inr (cycleEdge k hk3 i)) = 0 := fun i ↦ by
      simp [E]
    have hdet'_or : ∀ v : Fin k,
        circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k) ++
            graphDetectPrimeGates (SimpleGraph.cycleGraph k)) x (Sum.inl v) =
          (if v ∈ V_err then 1 else 0) + if v - 1 ∈ E ∨ v ∈ E then 1 else 0 := by
      intro v
      rw [circuitPerm_detect_detectPrime_apply_inl_of_deg_two (SimpleGraph.cycleGraph k) x v
        (cycleEdge_ne_sub_one k hk3 v) (incEdges_cycleGraph k hk3 v)]
      have hxV : x (Sum.inl v) = if v ∈ V_err then 1 else 0 := by
        by_cases h : v ∈ V_err
        · simp [h, (hv_mem v).1 h]
        · simp [h, (hv_nmem v).1 h]
      have hxM : x (Sum.inr (cycleEdge k hk3 (v - 1))) = if v - 1 ∈ E then 1 else 0 := by
        by_cases h : v - 1 ∈ E
        · simp [h, (he_mem (v - 1)).1 h]
        · simp [h, (he_nmem (v - 1)).1 h]
      have hxE : x (Sum.inr (cycleEdge k hk3 v)) = if v ∈ E then 1 else 0 := by
        by_cases h : v ∈ E
        · simp [h, (he_mem v).1 h]
        · simp [h, (he_nmem v).1 h]
      rw [hxV, hxM, hxE]
      by_cases hv : v ∈ V_err <;> by_cases hm : v - 1 ∈ E <;> by_cases he : v ∈ E <;>
        simp only [hv, hm, he]
      all_goals decide
    have hy_i : ∀ i : Fin k,
        y (Sum.inr (cycleEdge k hk3 i)) =
          x (Sum.inr (cycleEdge k hk3 i)) +
            circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k) ++
                graphDetectPrimeGates (SimpleGraph.cycleGraph k)) x (Sum.inl i) *
              circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k) ++
                graphDetectPrimeGates (SimpleGraph.cycleGraph k)) x (Sum.inl (i + 1)) := by
      intro i
      dsimp only [y, extendedCycleCircuit]
      rw [extendedGraphCircuit_def, circuitPerm_append, Equiv.Perm.mul_apply,
        circuitPerm_graphCorrectGates_apply_inr_of_mk _ _ _ (cycleEdge_val k hk3 i).symm,
        circuitPerm_append, Equiv.Perm.mul_apply,
        circuitPerm_graphDetectPrimeGates_apply_inr, circuitPerm_graphDetectGates_apply_inr,
        ← Equiv.Perm.mul_apply, ← circuitPerm_append]
    have hdet'_val_1 : ∀ v : Fin k,
        circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k) ++
            graphDetectPrimeGates (SimpleGraph.cycleGraph k)) x (Sum.inl v) = 1 ↔
          ((v ∈ V_err ∧ v - 1 ∉ E ∧ v ∉ E) ∨ (v ∉ V_err ∧ (v - 1 ∈ E ∨ v ∈ E))) := by
      intro v
      rw [hdet'_or v]
      by_cases hv : v ∈ V_err <;> by_cases hm : v - 1 ∈ E <;> by_cases he : v ∈ E <;>
        simp only [hv, hm, he]
      all_goals decide
    classical
    let φ : Fin k → Fin k ⊕ Fin k := fun i ↦
      if i + 1 ∈ V_err then Sum.inl (i + 1)
      else if i + 1 ∈ F then Sum.inl (i + 2)
      else Sum.inr (i + 1)
    have hφ_step : ∀ i ∈ F \ E,
        (i + 1 ∈ V_err) ∨ (i + 1 ∈ E ∧ i + 1 ∉ F) ∨ (i + 1 ∈ E ∧ i + 2 ∈ V_err) := by
      intro i hi
      rcases Finset.mem_sdiff.1 hi with ⟨hiF, hiE⟩
      have hy1 : y (Sum.inr (cycleEdge k hk3 i)) = 1 := (hf_mem i).1 hiF
      have hx0 : x (Sum.inr (cycleEdge k hk3 i)) = 0 := (he_nmem i).1 hiE
      rw [hy_i i, hx0, zero_add, zmod2_mul_eq_one_iff] at hy1
      by_cases h1V : i + 1 ∈ V_err
      · exact Or.inl h1V
      · right
        have h1E : i + 1 ∈ E := by
          rcases (hdet'_val_1 (i + 1)).1 hy1.2 with ⟨h, _⟩ | ⟨_, h | h⟩
          · exact False.elim (h1V h)
          · exact False.elim (hiE (by rwa [show i + 1 - 1 = i by ring] at h))
          · exact h
        by_cases h1F : i + 1 ∈ F
        · right; refine ⟨h1E, ?_⟩
          have hy_next : y (Sum.inr (cycleEdge k hk3 (i + 1))) = 1 := (hf_mem (i + 1)).1 h1F
          have hx_next : x (Sum.inr (cycleEdge k hk3 (i + 1))) = 1 := (he_mem (i + 1)).1 h1E
          rw [hy_i (i + 1), hx_next, hy1.2, one_mul, show i + 1 + 1 = i + 2 by ring] at hy_next
          have hdet2_0 :
              circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k) ++
                  graphDetectPrimeGates (SimpleGraph.cycleGraph k)) x (Sum.inl (i + 2)) = 0 := by
            by_contra hnz
            rw [zmod2_ne_zero_iff_eq_one.1 hnz] at hy_next; revert hy_next; decide
          rw [hdet'_or (i + 2),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Or.inl (by
              rwa [show i + 2 - 1 = i + 1 by ring]))))] at hdet2_0
          by_contra h2V
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h2V h)), zero_add] at hdet2_0
          revert hdet2_0; decide
        · left; exact ⟨h1E, h1F⟩
    have h1E_of : ∀ i ∈ F \ E, i + 1 ∉ V_err → i + 1 ∈ E := fun i hi h1V ↦ by
      rcases hφ_step i hi with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact False.elim (h1V h)
      · exact h
      · exact h
    have hφ_mem : ∀ i ∈ F \ E, φ i ∈ (V_err.disjSum (E \ F)) := by
      intro i hi
      dsimp only [φ]
      rcases hφ_step i hi with h1V | ⟨h1E, h1F⟩ | ⟨_, h2V⟩
      · simp [h1V]
      · by_cases h1V : i + 1 ∈ V_err <;> simp [h1V, h1E, h1F]
      · by_cases h1V : i + 1 ∈ V_err
        · simp [h1V]
        · by_cases h1F : i + 1 ∈ F
          · simp [h1V, h1F, h2V]
          · simp [h1V, h1F, h1E_of i hi h1V]
    have hφ_inj : Set.InjOn φ ↑(F \ E) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have hi₁_mem : i₁ ∈ F \ E := hi₁
      have hi₂_mem : i₂ ∈ F \ E := hi₂
      dsimp only [φ] at heq
      by_cases h1V₁ : i₁ + 1 ∈ V_err <;> by_cases h1V₂ : i₂ + 1 ∈ V_err
      · simp only [h1V₁, h1V₂, ↓reduceIte, Sum.inl.injEq] at heq
        exact add_right_cancel heq
      · simp only [h1V₁, h1V₂, ↓reduceIte] at heq
        by_cases h1F₂ : i₂ + 1 ∈ F
        · simp only [h1F₂, ↓reduceIte, Sum.inl.injEq] at heq
          exact False.elim ((Finset.mem_sdiff.1 hi₁_mem).2
            ((show i₁ = i₂ + 1 by linear_combination heq) ▸ h1E_of i₂ hi₂_mem h1V₂))
        · simp only [h1F₂, ↓reduceIte] at heq; exact False.elim (Sum.inl_ne_inr heq)
      · simp only [h1V₁, h1V₂, ↓reduceIte] at heq
        by_cases h1F₁ : i₁ + 1 ∈ F
        · simp only [h1F₁, ↓reduceIte, Sum.inl.injEq] at heq
          exact False.elim ((Finset.mem_sdiff.1 hi₂_mem).2
            ((show i₂ = i₁ + 1 by linear_combination -heq) ▸ h1E_of i₁ hi₁_mem h1V₁))
        · simp only [h1F₁, ↓reduceIte] at heq; exact False.elim (Sum.inr_ne_inl heq)
      · simp only [h1V₁, h1V₂, ↓reduceIte] at heq
        by_cases h1F₁ : i₁ + 1 ∈ F <;> by_cases h1F₂ : i₂ + 1 ∈ F
        · simp only [h1F₁, h1F₂, ↓reduceIte, Sum.inl.injEq] at heq
          exact add_right_cancel heq
        · simp only [h1F₁, h1F₂, ↓reduceIte] at heq; exact False.elim (Sum.inl_ne_inr heq)
        · simp only [h1F₁, h1F₂, ↓reduceIte] at heq; exact False.elim (Sum.inr_ne_inl heq)
        · simp only [h1F₁, h1F₂, ↓reduceIte, Sum.inr.injEq] at heq
          exact add_right_cancel heq
    simpa [Finset.card_disjSum] using Finset.card_le_card_of_injOn φ hφ_mem hφ_inj

/-- Theorem 3 (`thm:tolerant`, `app:tolerant`) for paths: for all `k : ℕ`, `extendedPathCircuit k`
is combinatorially fault-tolerant for any number of preparation errors. -/
theorem extendedPathCircuit_isCombinatoriallyFaultTolerant (k : ℕ) :
    IsCombinatoriallyFaultTolerant (edgeOutputs (SimpleGraph.pathGraph k))
      (circuitPerm (extendedPathCircuit k)) := by
  rw [isCombinatoriallyFaultTolerant_def]
  intro x
  rcases lt_or_ge k 3 with hk3 | hk3
  · have hle : (edgeOutputs (SimpleGraph.pathGraph k)).card ≤ 1 := by
      rw [card_edgeOutputs, card_edgeSet_pathGraph]; omega
    by_cases hx0 : hammingNorm x = 0
    · have hz : x = 0 := hammingNorm_eq_zero.1 hx0
      subst hz; rw [circuitPerm_zero]
      have hout0 : outputErrorWeight (edgeOutputs (SimpleGraph.pathGraph k)) 0 = 0 := by
        simp [outputErrorWeight_def]
      omega
    · exact le_trans (outputErrorWeight_le_card _ _) (le_trans hle (Nat.pos_of_ne_zero hx0))
  · have : NeZero k := ⟨by omega⟩
    let liftE : (SimpleGraph.pathGraph k).edgeSet ↪ (SimpleGraph.cycleGraph k).edgeSet :=
      ⟨fun e ↦ ⟨e.1, by
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at he ⊢
          exact SimpleGraph.pathGraph_le_cycleGraph he⟩,
        fun e₁ e₂ h ↦ Subtype.ext
          (congrArg (fun x : (SimpleGraph.cycleGraph k).edgeSet ↦ x.1) h)⟩
    let liftQ : (Fin k ⊕ (SimpleGraph.pathGraph k).edgeSet) ↪
        (Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet) :=
      Function.Embedding.sumMap (Function.Embedding.refl _) liftE
    classical
    let xC : (Fin k ⊕ (SimpleGraph.cycleGraph k).edgeSet) → ZMod 2 := fun q ↦
      match q with
      | .inl v => x (Sum.inl v)
      | .inr e =>
        if h : e ∈ Finset.univ.image liftE then
          x (Sum.inr (Classical.choose (Finset.mem_image.1 h)))
        else 0
    have hxC_liftQ : ∀ q, xC (liftQ q) = x q := fun q ↦ by
      cases q with
      | inl v => rfl
      | inr e =>
        have him : liftE e ∈ Finset.univ.image liftE :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        simp only [xC, liftQ, Function.Embedding.coe_sumMap, Sum.map_inr, him, ↓reduceDIte]
        exact congrArg (fun u ↦ x (Sum.inr u))
          (liftE.injective (Classical.choose_spec (Finset.mem_image.1 him)).2)
    have hxC_off : ∀ q, q ∉ Set.range liftQ → xC q = 0 := fun q hq ↦ by
      cases q with
      | inl v => exact False.elim (hq ⟨Sum.inl v, rfl⟩)
      | inr e =>
        have he : e ∉ Finset.univ.image liftE := fun him ↦ by
          rcases Finset.mem_image.1 him with ⟨e₀, _, rfl⟩
          exact hq ⟨Sum.inr e₀, rfl⟩
        dsimp only [xC]; exact dite_eq_right_iff.mpr (fun h ↦ False.elim (he h))
    have hnormC : hammingNorm xC = hammingNorm x := by
      simp only [hammingNorm]
      symm
      refine Finset.card_bij (fun q _ ↦ liftQ q)
        (fun q hq ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; rwa [hxC_liftQ])
        (fun _ _ _ _ h ↦ liftQ.injective h) ?_
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      by_cases hr : q ∈ Set.range liftQ
      · rcases hr with ⟨q₀, rfl⟩
        exact ⟨q₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [← hxC_liftQ]⟩, rfl⟩
      · exact False.elim (hq (hxC_off q hr))
    have hdet'_v : ∀ v : Fin k,
        circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k) ++
            graphDetectPrimeGates (SimpleGraph.cycleGraph k)) xC (Sum.inl v) =
          circuitPerm (graphDetectGates (SimpleGraph.pathGraph k) ++
            graphDetectPrimeGates (SimpleGraph.pathGraph k)) x (Sum.inl v) := by
      intro v
      have hinc_sub : (incEdges (SimpleGraph.pathGraph k) v).map liftE ⊆
          incEdges (SimpleGraph.cycleGraph k) v := fun eC heC ↦ by
        rw [Finset.mem_map] at heC; rcases heC with ⟨eP, heP, rfl⟩
        rw [mem_incEdges_iff] at heP ⊢
        exact heP
      have hinc_off : ∀ eC ∈ incEdges (SimpleGraph.cycleGraph k) v \
          (incEdges (SimpleGraph.pathGraph k) v).map liftE, xC (Sum.inr eC) = 0 :=
        fun eC heC ↦ by
          rw [Finset.mem_sdiff, mem_incEdges_iff, Finset.mem_map] at heC
          apply hxC_off (Sum.inr eC); rintro ⟨q₀, hq₀⟩
          cases q₀ with
          | inl _ => exact Sum.inl_ne_inr hq₀
          | inr eP =>
            have heq : liftE eP = eC := Sum.inr.inj hq₀
            exact heC.2 ⟨eP, (mem_incEdges_iff _).2 (by rw [← heq] at heC; exact heC.1), heq⟩
      have hdet_eq :
          circuitPerm (graphDetectGates (SimpleGraph.cycleGraph k)) xC (Sum.inl v) =
            circuitPerm (graphDetectGates (SimpleGraph.pathGraph k)) x (Sum.inl v) := by
        rw [circuitPerm_graphDetectGates_apply_inl, circuitPerm_graphDetectGates_apply_inl,
          show xC (Sum.inl v) = x (Sum.inl v) from hxC_liftQ (Sum.inl v),
          ← Finset.sum_sdiff hinc_sub, Finset.sum_eq_zero hinc_off, zero_add, Finset.sum_map]
        congr 1; exact Finset.sum_congr rfl fun eP _ ↦ hxC_liftQ (Sum.inr eP)
      have hclose_not_path :
          cycleEdge k hk3 ⟨k - 1, by omega⟩ ∉ Finset.univ.image liftE := by
        intro him
        rcases Finset.mem_image.1 him with ⟨⟨eP_sym, heP_mem⟩, _, heq⟩
        induction eP_sym using Sym2.ind with | _ a b =>
        have hsym : s(a, b) =
            s((⟨k - 1, by omega⟩ : Fin k), (⟨k - 1, by omega⟩ : Fin k) + 1) :=
          (congrArg Subtype.val heq).trans (cycleEdge_val k hk3 ⟨k - 1, by omega⟩)
        rw [Sym2.eq_iff] at hsym
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at heP_mem
        have hval0 : ((⟨k - 1, by omega⟩ + 1 : Fin k) : ℕ) = 0 := by
          rw [← fin_one_mk (by omega : 2 ≤ k), Fin.val_add]
          dsimp; rw [show k - 1 + 1 = k by omega, Nat.mod_self]
        rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have h1 := congrArg Fin.val ha; have h2 := congrArg Fin.val hb
          rw [hval0] at h2; dsimp at h1 h2; omega
        · have h1 := congrArg Fin.val ha; have h2 := congrArg Fin.val hb
          rw [hval0] at h1; dsimp at h1 h2; omega
      have hxC_close : xC (Sum.inr (cycleEdge k hk3 ⟨k - 1, by omega⟩)) = 0 := by
        dsimp only [xC]; exact dite_eq_right_iff.mpr (fun h ↦ False.elim (hclose_not_path h))
      have hdegP_le2 : (incEdges (SimpleGraph.pathGraph k) v).card ≤ 2 := by
        rw [← Finset.card_map liftE]
        calc ((incEdges (SimpleGraph.pathGraph k) v).map liftE).card
            ≤ (incEdges (SimpleGraph.cycleGraph k) v).card := Finset.card_le_card hinc_sub
          _ = 2 := by
              rw [incEdges_cycleGraph k hk3 v, Finset.card_pair (cycleEdge_ne_sub_one k hk3 v)]
      by_cases hv0 : v.1 = 0
      · have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
        have hvm1 : (⟨0, by omega⟩ - 1 : Fin k) = ⟨k - 1, by omega⟩ :=
          sub_eq_iff_eq_add.2 (Fin.ext (by
            rw [← fin_one_mk (by omega : 2 ≤ k), Fin.val_add]
            dsimp; rw [show k - 1 + 1 = k by omega, Nat.mod_self]))
        have hinc1 : (incEdges (SimpleGraph.pathGraph k) v).card ≤ 1 := by
          have hsub : (incEdges (SimpleGraph.pathGraph k) v).map liftE ⊆
              {cycleEdge k hk3 ⟨0, by omega⟩} := by
            intro eC heC
            have heC1 := hinc_sub heC
            rw [incEdges_cycleGraph k hk3 v, hv_eq, hvm1, Finset.mem_insert,
              Finset.mem_singleton] at heC1
            rcases heC1 with rfl | rfl
            · rw [hv_eq, Finset.mem_map] at heC; rcases heC with ⟨eP, _, heq⟩
              exact False.elim (hclose_not_path (Finset.mem_image.2 ⟨eP, Finset.mem_univ _, heq⟩))
            · exact Finset.mem_singleton_self _
          rw [← Finset.card_map liftE]; exact le_trans (Finset.card_le_card hsub) (by simp)
        rw [circuitPerm_append, Equiv.Perm.mul_apply, circuitPerm_append, Equiv.Perm.mul_apply,
          circuitPerm_graphDetectPrimeGates_apply_inl_of_deg_le_one _ _ _ hinc1, ← hdet_eq,
          circuitPerm_graphDetectPrimeGates_apply_inl_of_deg_two _ _ _
            (cycleEdge_ne_sub_one k hk3 _) (incEdges_cycleGraph k hk3 _),
          circuitPerm_graphDetectGates_apply_inr, circuitPerm_graphDetectGates_apply_inr,
          hv_eq, hvm1, hxC_close, zero_mul, add_zero]
      · by_cases hvk : v.1 = k - 1
        · have hv_eq : v = ⟨k - 1, by omega⟩ := Fin.ext hvk
          have hinc1 : (incEdges (SimpleGraph.pathGraph k) v).card ≤ 1 := by
            have hsub : (incEdges (SimpleGraph.pathGraph k) v).map liftE ⊆
                {cycleEdge k hk3 (v - 1)} := by
              intro eC heC
              have heC1 := hinc_sub heC
              rw [incEdges_cycleGraph k hk3 v, Finset.mem_insert, Finset.mem_singleton] at heC1
              rcases heC1 with rfl | rfl
              · exact Finset.mem_singleton_self _
              · rw [Finset.mem_map] at heC; rcases heC with ⟨eP, _, heq⟩
                rw [hv_eq] at heq
                exact False.elim
                  (hclose_not_path (Finset.mem_image.2 ⟨eP, Finset.mem_univ _, heq⟩))
            rw [← Finset.card_map liftE]; exact le_trans (Finset.card_le_card hsub) (by simp)
          rw [circuitPerm_append, Equiv.Perm.mul_apply, circuitPerm_append, Equiv.Perm.mul_apply,
            circuitPerm_graphDetectPrimeGates_apply_inl_of_deg_le_one _ _ _ hinc1, ← hdet_eq,
            circuitPerm_graphDetectPrimeGates_apply_inl_of_deg_two _ _ _
              (cycleEdge_ne_sub_one k hk3 _) (incEdges_cycleGraph k hk3 _),
            circuitPerm_graphDetectGates_apply_inr, circuitPerm_graphDetectGates_apply_inr,
            hv_eq, hxC_close, mul_zero, add_zero]
        · have hpos : 0 < v.1 ∧ v.1 + 1 < k := by omega
          let p1 : (SimpleGraph.pathGraph k).edgeSet := pathEdge (v.1 - 1) (by omega)
          let p2 : (SimpleGraph.pathGraph k).edgeSet := pathEdge v.1 hpos.2
          have hp1_lift : liftE p1 = cycleEdge k hk3 (v - 1) := Subtype.ext (by
            have hm1 : (v - 1 : Fin k) = ⟨v.1 - 1, by omega⟩ := Fin.ext (by
              rw [← fin_one_mk (by omega : 2 ≤ k),
                Fin.coe_sub_iff_le.2 (Fin.le_iff_val_le_val.2 (by dsimp; omega))])
            have hstep : (⟨v.1 - 1, by omega⟩ : Fin k) + 1 = v := Fin.ext (by
              rw [← fin_one_mk (by omega : 2 ≤ k), Fin.val_add]
              dsimp; rw [Nat.mod_eq_of_lt (by omega : v.1 - 1 + 1 < k)]; omega)
            change p1.1 = (cycleEdge k hk3 (v - 1)).1
            rw [pathEdge_val, cycleEdge_val, hm1, hstep]
            congr 1; exact Fin.ext (by dsimp; omega))
          have hp2_lift : liftE p2 = cycleEdge k hk3 v := Subtype.ext (by
            have hadd : v + 1 = ⟨v.1 + 1, hpos.2⟩ := Fin.ext (by
              rw [← fin_one_mk (by omega : 2 ≤ k), Fin.val_add]
              dsimp; exact Nat.mod_eq_of_lt hpos.2)
            change p2.1 = (cycleEdge k hk3 v).1
            rw [pathEdge_val, cycleEdge_val, hadd, Fin.eta])
          have hp12_ne : p1 ≠ p2 := fun h ↦
            cycleEdge_ne_sub_one k hk3 v (by rw [← hp1_lift, ← hp2_lift, h])
          have hinc_pair : incEdges (SimpleGraph.pathGraph k) v = {p1, p2} := by
            have hsub : ({p1, p2} : Finset (SimpleGraph.pathGraph k).edgeSet) ⊆
                incEdges (SimpleGraph.pathGraph k) v := by
              rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_incEdges_iff,
                mem_incEdges_iff]
              refine ⟨?_, ?_⟩
              · rw [pathEdge_val, Sym2.mem_iff]; right; exact Fin.ext (by dsimp; omega)
              · rw [pathEdge_val, Sym2.mem_iff]; left; rfl
            exact (Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_pair hp12_ne]; exact hdegP_le2)).symm
          rw [circuitPerm_detect_detectPrime_apply_inl_of_deg_two _ _ _
              (cycleEdge_ne_sub_one k hk3 v) (incEdges_cycleGraph k hk3 v),
            circuitPerm_detect_detectPrime_apply_inl_of_deg_two _ _ _ hp12_ne hinc_pair,
            show xC (Sum.inl v) = x (Sum.inl v) from hxC_liftQ (Sum.inl v),
            ← hp1_lift, ← hp2_lift,
            show xC (Sum.inr (liftE p1)) = x (Sum.inr p1) from hxC_liftQ (Sum.inr p1),
            show xC (Sum.inr (liftE p2)) = x (Sum.inr p2) from hxC_liftQ (Sum.inr p2)]
    have houtC : ∀ eP : (SimpleGraph.pathGraph k).edgeSet,
        circuitPerm (extendedCycleCircuit k) xC (Sum.inr (liftE eP)) =
          circuitPerm (extendedPathCircuit k) x (Sum.inr eP) := by
      have h_ext : ∀ {W : Type} (H : SimpleGraph W) [Fintype W] [Fintype H.Dart] [Fintype H.edgeSet]
          [DecidableEq W] (z : (W ⊕ H.edgeSet) → ZMod 2) (u w : W)
          (e : H.edgeSet) (he : s(u, w) = e.1),
          circuitPerm (extendedGraphCircuit H) z (Sum.inr e) =
            z (Sum.inr e) +
              circuitPerm (graphDetectGates H ++ graphDetectPrimeGates H) z (Sum.inl u) *
                circuitPerm (graphDetectGates H ++ graphDetectPrimeGates H) z (Sum.inl w) := by
        intro W H _ _ _ _ z u w e he
        rw [extendedGraphCircuit_def, circuitPerm_append, Equiv.Perm.mul_apply,
          circuitPerm_graphCorrectGates_apply_inr_of_mk _ _ e he,
          circuitPerm_append, Equiv.Perm.mul_apply,
          circuitPerm_graphDetectPrimeGates_apply_inr, circuitPerm_graphDetectGates_apply_inr,
          ← Equiv.Perm.mul_apply, ← circuitPerm_append]
      intro eP
      rcases eP with ⟨eP_sym, heP_mem⟩
      induction eP_sym using Sym2.ind with | _ a b =>
      dsimp only [extendedCycleCircuit, extendedPathCircuit]
      rw [h_ext _ xC a b (liftE ⟨s(a, b), heP_mem⟩) rfl,
        h_ext _ x a b ⟨s(a, b), heP_mem⟩ rfl,
        show xC (Sum.inr (liftE ⟨s(a, b), heP_mem⟩)) = x (Sum.inr ⟨s(a, b), heP_mem⟩) from
          hxC_liftQ (Sum.inr ⟨s(a, b), heP_mem⟩),
        hdet'_v a, hdet'_v b]
    have hle_out :
        outputErrorWeight (edgeOutputs (SimpleGraph.pathGraph k))
            (circuitPerm (extendedPathCircuit k) x) ≤
          outputErrorWeight (edgeOutputs (SimpleGraph.cycleGraph k))
            (circuitPerm (extendedCycleCircuit k) xC) := by
      simp only [outputErrorWeight_def]
      refine Finset.card_le_card_of_injOn liftQ (fun q hq ↦ ?_)
        (fun _ _ _ _ h ↦ liftQ.injective h)
      rw [Finset.mem_coe, Finset.mem_filter, mem_edgeOutputs_iff] at hq
      rcases hq with ⟨⟨eP, rfl⟩, hnz⟩
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨by simp [liftQ], ?_⟩)
      simpa [liftQ, houtC eP] using hnz
    have hcyc := (isCombinatoriallyFaultTolerant_def _ _).1
      (extendedCycleCircuit_isCombinatoriallyFaultTolerant k) xC
    omega

end ExtendedCyclesAndTheorem1

end Papers.arxiv_2209_05391
