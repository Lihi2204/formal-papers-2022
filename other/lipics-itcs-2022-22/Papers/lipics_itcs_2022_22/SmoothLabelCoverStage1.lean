module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Euiwoong Lee, and Madhur
   Tulsiani, "Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck
   Problem", lipics-itcs-2022-22, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.22. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.Encoded.GapTheorem
public import CslibFrontier.Computability.PCP.Encoded.Preprocess
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.Incidence
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.Repetition
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
public import Mathlib.Logic.Relation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.PCP.Encoded.Count
import CslibFrontier.Foundations.Combinatorics.Expander.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Label Cover Reduction Pipeline — Stages 1–4 (Section 2.4)

This module implements the first four executable, polynomial-time stages of the reduction from SAT
(`Cslib.Logic.PL.CNF ℕ`) to the Smooth Label Cover instances of Theorem 2.7:

1. `guardGraph`: guards empty edge lists and empty constraints from `Cslib.PCP.Encoded.gapGraph`.
2. `regularConnectedGraph`: applies `Graph.preprocess` with the arithmetic expander family to make
   the binary CSP regular and connected while retaining a constant soundness gap.
3. `doubleEq`: doubles vertices into a loopless, regular, connected binary CSP losing at most a
   factor of `4` in `unsatVal`.
4. `biregIncidence` and `radixPow`: builds the bi-regular parallel-edge-free incidence Label Cover
   and its gapless mixed-radix `k`-fold parallel repetition `B_0`, inheriting Holenstein's parallel
   repetition bound `≤ (1 - ε³ / 6000)^{k / 21}` via `LabelCoverRepetition.one_sub_unsatVal_pow_le`.

## Main definitions

* `Papers.lipics_itcs_2022_22.SLCStage.guardGraph`
* `Papers.lipics_itcs_2022_22.SLCStage.regularConnectedGraph`
* `Papers.lipics_itcs_2022_22.SLCStage.doubleEq`
* `Papers.lipics_itcs_2022_22.SLCStage.biregIncidence`
* `Papers.lipics_itcs_2022_22.SLCStage.radixPow`
* `Papers.lipics_itcs_2022_22.SLCStage.baseBipartite`

## Main results

* `Papers.lipics_itcs_2022_22.SLCStage.isPolyTime_baseBipartite`: polynomial-time certificate.
* `Papers.lipics_itcs_2022_22.SLCStage.baseBipartite_spec`: bi-regularity, no parallel edges,
  2-step connectedness, completeness, and Holenstein soundness with gap-free vertex numbering.
-/

public section

namespace Papers.lipics_itcs_2022_22

namespace SLCStage

open Finset Cslib Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Cslib.Complexity
open Turing.MultiTapeTM
open scoped BigOperators

/-- The 128-symbol PCP alphabet `SelectedAlphabet = Bool × (Fin 6 → Bool)`. -/
abbrev Alp : Type := Bool × (Fin 6 → Bool)

/-- Encoding of `Alp`. -/
noncomputable abbrev encAlp : Alp ↪ List Bool := encPair encBool (encPi encBool)

/-- Encoding of binary constraint tables on `Alp`. -/
noncomputable abbrev encAlpTable : (Alp → Alp → Bool) ↪ List Bool := encPi (encPi encBool)

/-- Two distinct symbols in `Alp`. -/
def a0 : Alp := (false, fun _ => false)

/-- Second distinct symbol in `Alp`. -/
def a1 : Alp := (true, fun _ => false)

/-- `a0` and `a1` are distinct. -/
theorem a0_ne_a1 : a0 ≠ a1 := by decide

/-- Cardinality of the 128-symbol PCP alphabet `Alp`. -/
theorem card_Alp : Fintype.card Alp = 128 := by
  simp only [Alp, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
  norm_num

private noncomputable def univList (α : Type*) [Fintype α] : List α := Finset.univ.toList

private lemma mem_univList {α : Type*} [Fintype α] (x : α) : x ∈ univList α :=
  Finset.mem_toList.mpr (Finset.mem_univ x)

private lemma nodup_univList (α : Type*) [Fintype α] : (univList α).Nodup :=
  Finset.nodup_toList _

private lemma length_univList (α : Type*) [Fintype α] : (univList α).length = Fintype.card α :=
  Finset.length_toList _

private lemma card_filter_equiv_fst_eq {ι α β : Type*} [Fintype ι] [Fintype β]
    (e : ι ≃ α × β) (v' : α) (P : ι → Prop) [DecidablePred P]
    (hP : ∀ i, P i ↔ (e i).1 = v') :
    #{i : ι | P i} = Fintype.card β := by
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun i _ => (e i).2) (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ h2
    simp only [mem_filter, mem_univ, true_and] at hi₁ hi₂
    exact e.injective (Prod.ext (((hP i₁).mp hi₁).trans ((hP i₂).mp hi₂).symm) h2)
  · intro d _
    refine ⟨e.symm (v', d), ?_, by simp⟩
    simp [hP]

/-- Exhaustive duplicate-free list of all pairs in `Alp × Alp`. -/
noncomputable def allAlpPairs : List (Alp × Alp) := univList (Alp × Alp)

/-- Every pair in `Alp × Alp` appears in `allAlpPairs`. -/
theorem mem_allAlpPairs (p : Alp × Alp) : p ∈ allAlpPairs := mem_univList p

/-- Label type of the arithmetic expander family. -/
abbrev ExpLabel : Type := RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257

/-- Exhaustive duplicate-free list of expander labels. -/
noncomputable def expLabels : List ExpLabel := univList ExpLabel

/-- `expLabels` has no duplicates. -/
theorem nodup_expLabels : expLabels.Nodup := nodup_univList ExpLabel

/-- Every expander label belongs to `expLabels`. -/
theorem mem_expLabels (d : ExpLabel) : d ∈ expLabels := mem_univList d

/-- Constant degree `d₀ = 2 + 2 |ExpLabel|` of `regularConnectedGraph`. -/
noncomputable def d0 : ℕ := 2 + 2 * expLabels.length

/-- `d0` is positive. -/
theorem d0_pos : 0 < d0 := by unfold d0; exact Nat.add_pos_left (by norm_num) _

/-! ### Helper: spectral expansion < 1 implies connectedness -/

/-- A regular multigraph presented by a `RotationMap` with spectral expansion `< 1` is
connected. -/
theorem rotationMap_connected_of_spectralExpansion_lt_one {V D : Type*}
    [Fintype V] [Fintype D] [Nonempty D]
    (G : RotationMap V D) (hspec : G.spectralExpansion < 1) :
    ∀ x y : V, Relation.ReflTransGen (fun u v => ∃ d : D, G.neighbor u d = v) x y := by
  classical
  intro x y
  let R : V → V → Prop := fun u v => ∃ d : D, G.neighbor u d = v
  let S : Finset V := Finset.univ.filter (fun z => Relation.ReflTransGen R x z)
  suffices hS : y ∈ S by
    simpa only [S, mem_filter, mem_univ, true_and] using hS
  by_contra hy
  have hx : x ∈ S := mem_filter.mpr ⟨mem_univ _, .refl⟩
  have hS_pos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
  have hSc_pos : (0 : ℝ) < (#Sᶜ : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨y, Finset.mem_compl.mpr hy⟩
  have hclosed : ∀ u d, G.neighbor u d ∈ S ↔ u ∈ S := by
    intro u d
    simp only [S, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      refine h.tail ⟨(G.rot (u, d)).2, ?_⟩
      exact G.neighbor_neighbor_rot u d
    · intro h
      exact h.tail ⟨d, rfl⟩
  let f : V → ℝ := fun v => if v ∈ S then (#Sᶜ : ℝ) else -(#S : ℝ)
  have hmean : 𝔼 v : V, f v = 0 := by
    rw [Fintype.expect_eq_sum_div_card]
    have hsum : ∑ v : V, f v = 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ S)]
      have h1 : ∑ v ∈ Finset.univ.filter (fun v => v ∈ S), f v = (#S : ℝ) * (#Sᶜ : ℝ) := by
        have hfilt : Finset.univ.filter (fun v => v ∈ S) = S := by ext v; simp
        rw [hfilt]
        calc ∑ v ∈ S, f v = ∑ _v ∈ S, (#Sᶜ : ℝ) :=
              Finset.sum_congr rfl fun v hv => by simp only [f, hv, ↓reduceIte]
          _ = (#S : ℝ) * (#Sᶜ : ℝ) := by simp
      have h2 : ∑ v ∈ Finset.univ.filter (fun v => v ∉ S), f v = -((#Sᶜ : ℝ) * (#S : ℝ)) := by
        have hfilt : Finset.univ.filter (fun v => v ∉ S) = Sᶜ := by ext v; simp
        rw [hfilt]
        calc ∑ v ∈ Sᶜ, f v = ∑ _v ∈ Sᶜ, -(#S : ℝ) :=
              Finset.sum_congr rfl fun v hv => by
                have hnv : v ∉ S := Finset.mem_compl.mp hv
                simp only [f, hnv, ↓reduceIte]
          _ = -((#Sᶜ : ℝ) * (#S : ℝ)) := by simp
      rw [h1, h2]; ring
    rw [hsum, zero_div]
  have hwalk : ∀ v : V, G.walk f v = f v := by
    intro v
    change 𝔼 d : D, f (G.neighbor v d) = f v
    have hcongr : (fun d : D => f (G.neighbor v d)) = fun _ => f v := by
      funext d
      by_cases hv : v ∈ S
      · have hnd : G.neighbor v d ∈ S := (hclosed v d).mpr hv
        simp only [f, hv, hnd, ↓reduceIte]
      · have hnd : G.neighbor v d ∉ S := fun h => hv ((hclosed v d).mp h)
        simp only [f, hv, hnd, ↓reduceIte]
    rw [hcongr]
    exact Finset.expect_const Finset.univ_nonempty (f v)
  have hsq_pos : 0 < 𝔼 v : V, f v ^ 2 := by
    rw [Fintype.expect_eq_sum_div_card]
    have hcardV : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
    refine div_pos ?_ hcardV
    have hx_le : f x ^ 2 ≤ ∑ v : V, f v ^ 2 :=
      Finset.single_le_sum (fun v _ => sq_nonneg (f v)) (Finset.mem_univ x)
    have hfx : 0 < f x ^ 2 := by
      have : f x = (#Sᶜ : ℝ) := by simp [f, hx]
      rw [this]; positivity
    linarith
  have hbound := (G.spectralExpansion_le_iff (c := G.spectralExpansion)
    (RotationMap.spectralExpansion_nonneg G)).mp le_rfl f hmean
  simp_rw [hwalk] at hbound
  have hspec_nn : 0 ≤ G.spectralExpansion := RotationMap.spectralExpansion_nonneg G
  have hsq_lt : G.spectralExpansion ^ 2 < 1 := by nlinarith
  nlinarith

/-! ### Stage 1: Guard empty edges and empty constraints -/

/-- Trivial satisfiable 2-vertex, 1-edge graph. -/
def trivialSatGraph : Graph (Alp → Alp → Bool) :=
  ⟨2, [⟨0, 1, fun _ _ => true⟩]⟩

/-- Unsatisfiable 3-cycle 2-coloring graph whose every edge constraint is nonempty. -/
def k3UnsatGraph : Graph (Alp → Alp → Bool) :=
  let c : Alp → Alp → Bool := fun x y => decide ((x = a0 ∧ y = a1) ∨ (x = a1 ∧ y = a0))
  ⟨3, [⟨0, 1, c⟩, ⟨1, 2, c⟩, ⟨2, 0, c⟩]⟩

/-- Predicate testing whether an edge carries an empty (unsatisfiable) constraint. -/
noncomputable def hasEmptyConstraint (d : Edge (Alp → Alp → Bool)) : Bool :=
  !(allAlpPairs.any fun p => d.constraint p.1 p.2)

/-- Stage 1: replace empty edge lists by `trivialSatGraph` and instances containing an empty
constraint by `k3UnsatGraph`. -/
noncomputable def guardGraph (g : Graph (Alp → Alp → Bool)) : Graph (Alp → Alp → Bool) :=
  if g.edges.isEmpty then trivialSatGraph
  else if g.edges.any hasEmptyConstraint then k3UnsatGraph
  else g

/-- Stage 1 is polynomial-time. -/
@[fun_prop]
theorem isPolyTime_guardGraph :
    ComputableInPolyTime guardGraph (Graph.encoding encAlpTable) (Graph.encoding encAlpTable) := by
  have hpred : ComputableInPolyTime hasEmptyConstraint (Edge.encoding encAlpTable) encBool := by
    have hc : ComputableInPolyTime
        (fun c : Alp → Alp → Bool => !(allAlpPairs.any fun p => c p.1 p.2))
        encAlpTable encBool := .of_finite _
    exact hc.comp (Edge.isPolyTime_constraint .id')
  have hcond1 : ComputableInPolyTime (fun g : Graph (Alp → Alp → Bool) => g.edges.isEmpty)
      (Graph.encoding encAlpTable) encBool :=
    (ComputableInPolyTime.listIsEmpty' (Edge.encoding encAlpTable)).comp
      (Graph.isPolyTime_edges .id')
  have hcond2 : ComputableInPolyTime
      (fun g : Graph (Alp → Alp → Bool) => g.edges.any hasEmptyConstraint)
      (Graph.encoding encAlpTable) encBool :=
    ComputableInPolyTime.anyWithInput (Graph.isPolyTime_edges .id')
      (hpred.comp (.snd _ _))
  unfold guardGraph
  exact hcond1.ite (.const _) (hcond2.ite (.const _) .id')

/-- `guardGraph` is well-formed whenever its input is well-formed. -/
theorem wellFormed_guardGraph {g : Graph (Alp → Alp → Bool)} (hg : g.WellFormed) :
    (guardGraph g).WellFormed := by
  unfold guardGraph
  by_cases h1 : g.edges.isEmpty = true
  · rw [ite_eq_left h1]
    intro d hd
    dsimp only [trivialSatGraph] at hd ⊢
    simp only [List.mem_singleton] at hd
    subst hd; dsimp only; omega
  · rw [ite_eq_right h1]
    by_cases h2 : g.edges.any hasEmptyConstraint = true
    · rw [ite_eq_left h2]
      intro d hd
      dsimp only [k3UnsatGraph] at hd ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> (dsimp only; omega)
    · rw [ite_eq_right h2]; exact hg

/-- `guardGraph` always has at least one edge. -/
theorem edges_pos_guardGraph (g : Graph (Alp → Alp → Bool)) : 0 < (guardGraph g).edges.length := by
  unfold guardGraph
  by_cases h1 : g.edges.isEmpty = true
  · rw [ite_eq_left h1]; simp [trivialSatGraph]
  · rw [ite_eq_right h1]
    by_cases h2 : g.edges.any hasEmptyConstraint = true
    · rw [ite_eq_left h2]; simp [k3UnsatGraph]
    · rw [ite_eq_right h2]
      exact List.length_pos_iff_ne_nil.mpr (by simpa [List.isEmpty_iff] using h1)

/-- Every edge of `guardGraph` has a nonempty constraint. -/
theorem nonempty_constraint_guardGraph (g : Graph (Alp → Alp → Bool)) :
    ∀ d ∈ (guardGraph g).edges, ∃ a b : Alp, d.constraint a b = true := by
  unfold guardGraph
  by_cases h1 : g.edges.isEmpty = true
  · rw [ite_eq_left h1]
    intro d hd
    dsimp only [trivialSatGraph] at hd
    simp only [List.mem_singleton] at hd
    subst hd; exact ⟨a0, a0, rfl⟩
  · rw [ite_eq_right h1]
    by_cases h2 : g.edges.any hasEmptyConstraint = true
    · rw [ite_eq_left h2]
      intro d hd
      dsimp only [k3UnsatGraph] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> exact ⟨a0, a1, by decide⟩
    · rw [ite_eq_right h2]
      intro d hd
      have hnot : hasEmptyConstraint d = false :=
        Bool.eq_false_iff.mpr (List.any_eq_false.mp (Bool.eq_false_iff.mpr h2) d hd)
      have hany : (allAlpPairs.any fun p => d.constraint p.1 p.2) = true := by
        unfold hasEmptyConstraint at hnot; simpa using hnot
      obtain ⟨p, -, hp⟩ := List.any_eq_true.mp hany
      exact ⟨p.1, p.2, hp⟩

/-- `k3UnsatGraph` is unsatisfiable with `unsatVal ≥ 1 / 3`. -/
theorem one_third_le_unsatVal_k3UnsatGraph :
    (1 / 3 : ℝ) ≤ (k3UnsatGraph.toGraph id).unsatVal := by
  rw [ConstraintGraph.le_unsatVal_iff]
  intro σ
  rw [Graph.unsatFrac_toGraph]
  have hlen : (k3UnsatGraph.edges.length : ℝ) = 3 := by simp [k3UnsatGraph]
  rw [hlen]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have hcnt : 1 ≤ k3UnsatGraph.edges.countP (fun d => !d.constraint (σ d.src) (σ d.dst)) := by
    by_contra h0
    have hzero : k3UnsatGraph.edges.countP (fun d => !d.constraint (σ d.src) (σ d.dst)) = 0 := by
      omega
    rw [List.countP_eq_zero] at hzero
    let c : Alp → Alp → Bool := fun x y => decide ((x = a0 ∧ y = a1) ∨ (x = a1 ∧ y = a0))
    have h01 := hzero ⟨0, 1, c⟩ (by simp [k3UnsatGraph, c])
    have h12 := hzero ⟨1, 2, c⟩ (by simp [k3UnsatGraph, c])
    have h20 := hzero ⟨2, 0, c⟩ (by simp [k3UnsatGraph, c])
    simp only [c, Bool.not_eq_true', Bool.eq_false_iff, not_not, decide_eq_true_eq] at h01 h12 h20
    rcases h01 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases h12 with ⟨hb', hc⟩ | ⟨hb', hc⟩
      · exact a0_ne_a1 (hb'.symm.trans hb)
      · rcases h20 with ⟨hc', ha'⟩ | ⟨hc', ha'⟩
        · exact a0_ne_a1 (ha.symm.trans ha')
        · exact a0_ne_a1 (hc.symm.trans hc')
    · rcases h12 with ⟨hb', hc⟩ | ⟨hb', hc⟩
      · rcases h20 with ⟨hc', ha'⟩ | ⟨hc', ha'⟩
        · exact a0_ne_a1 (hc'.symm.trans hc)
        · exact a0_ne_a1 (ha'.symm.trans ha)
      · exact a0_ne_a1 (hb.symm.trans hb')
  exact_mod_cast hcnt

/-- `guardGraph` preserves satisfiability. -/
theorem satisfiable_guardGraph_iff (g : Graph (Alp → Alp → Bool)) :
    ((guardGraph g).toGraph id).Satisfiable ↔ (g.toGraph id).Satisfiable := by
  unfold guardGraph
  by_cases h1 : g.edges.isEmpty = true
  · rw [ite_eq_left h1]
    have hemp : g.edges = [] := List.isEmpty_iff.mp h1
    constructor
    · intro _; refine ⟨fun _ => a0, fun i => absurd i.2 (by simp [hemp])⟩
    · intro _; refine ⟨fun _ => a0, fun i => ?_⟩
      simp [ConstraintGraph.Satisfies, Graph.toGraph, trivialSatGraph]
  · rw [ite_eq_right h1]
    by_cases h2 : g.edges.any hasEmptyConstraint = true
    · rw [ite_eq_left h2]
      constructor
      · intro hsat
        have h0 := (ConstraintGraph.unsatVal_eq_zero_iff _).mpr hsat
        have h13 := one_third_le_unsatVal_k3UnsatGraph
        linarith
      · intro ⟨σ, hσ⟩
        obtain ⟨d, hd, hbad⟩ := List.any_eq_true.mp h2
        obtain ⟨i, rfl⟩ := List.get_of_mem hd
        have hsat_i := hσ i
        simp only [ConstraintGraph.Satisfies, Graph.toGraph, id_eq] at hsat_i
        unfold hasEmptyConstraint at hbad
        have hfalse : (allAlpPairs.any fun p => (g.edges.get i).constraint p.1 p.2) = false := by
          simpa using hbad
        have hmem := List.any_eq_false.mp hfalse (σ (g.edges.get i).src, σ (g.edges.get i).dst)
          (mem_allAlpPairs _)
        exact False.elim (hmem hsat_i)
    · rw [ite_eq_right h2]

/-- On unsatisfiable inputs with `unsatVal ≥ gap`, `guardGraph` retains `unsatVal ≥ gap`. -/
theorem gap_le_unsatVal_guardGraph {g : Graph (Alp → Alp → Bool)}
    (hunsat : ¬ (g.toGraph id).Satisfiable)
    (hgap : ConstraintGraph.Amplification.Arithmetic.gap ≤ (g.toGraph id).unsatVal) :
    ConstraintGraph.Amplification.Arithmetic.gap ≤ ((guardGraph g).toGraph id).unsatVal := by
  unfold guardGraph
  by_cases h1 : g.edges.isEmpty = true
  · exfalso
    have hemp : g.edges = [] := List.isEmpty_iff.mp h1
    exact hunsat ⟨fun _ => a0, fun i => absurd i.2 (by simp [hemp])⟩
  · rw [ite_eq_right h1]
    by_cases h2 : g.edges.any hasEmptyConstraint = true
    · rw [ite_eq_left h2]
      have hle : ConstraintGraph.Amplification.Arithmetic.gap ≤ (1 / 3 : ℝ) := by
        unfold ConstraintGraph.Amplification.Arithmetic.gap; norm_num
      exact hle.trans one_third_le_unsatVal_k3UnsatGraph
    · rw [ite_eq_right h2]; exact hgap

/-! ### Stage 2: Regular & connected preprocessing via arithmetic expanders -/

/-- Map edge constraints of a graph without changing vertex count or endpoints. -/
def mapConstraints {C C' : Type} (f : C → C') (p : Graph C) : Graph C' :=
  ⟨p.vertices, p.edges.map fun d => ⟨d.src, d.dst, f d.constraint⟩⟩

/-- Mapping edge constraints preserves the number of edges. -/
theorem length_edges_mapConstraints {C C' : Type} (f : C → C') (p : Graph C) :
    (mapConstraints f p).edges.length = p.edges.length :=
  List.length_map _

/-- Mapping edge constraints corresponds to composing the evaluator in `toGraph`. -/
theorem toGraph_mapConstraints {C C' α : Type} (f : C → C') (eval' : C' → α → α → Bool)
    (p : Graph C) :
    (mapConstraints f p).toGraph eval' =
      (p.toGraph (fun c => eval' (f c))).comap (finCongr (length_edges_mapConstraints f p)) := by
  ext i <;> (simp [mapConstraints, Graph.toGraph, ConstraintGraph.comap]; rfl)

private lemma src_eq_of_toGraph_eq {C α V D : Type} {eval : C → α → α → Bool}
    {p : Graph C} {R : RegularConstraintGraph V D α} {number : V → ℕ}
    {e : Fin p.edges.length ≃ V × D}
    (he : p.toGraph eval = (R.toConstraintGraph.map number).comap e) (i : Fin p.edges.length) :
    (p.edges.get i).src = number (e i).1 := by
  have := congrArg (fun cg => cg.src i) he
  simpa [Graph.toGraph, ConstraintGraph.comap, ConstraintGraph.map,
    RegularConstraintGraph.toConstraintGraph] using this

private lemma dst_eq_of_toGraph_eq {C α V D : Type} {eval : C → α → α → Bool}
    {p : Graph C} {R : RegularConstraintGraph V D α} {number : V → ℕ}
    {e : Fin p.edges.length ≃ V × D}
    (he : p.toGraph eval = (R.toConstraintGraph.map number).comap e) (i : Fin p.edges.length) :
    (p.edges.get i).dst = number (R.graph.neighbor (e i).1 (e i).2) := by
  have := congrArg (fun cg => cg.dst i) he
  simpa [Graph.toGraph, ConstraintGraph.comap, ConstraintGraph.map,
    RegularConstraintGraph.toConstraintGraph] using this

/-- Stage 2: apply `Graph.preprocess` with the concrete arithmetic expander family and evaluate
edge descriptors back into `Alp → Alp → Bool`. -/
noncomputable def regularConnectedGraph (g : Graph (Alp → Alp → Bool)) :
    Graph (Alp → Alp → Bool) :=
  mapConstraints (Graph.degreeReduceEval id)
    (g.preprocess (fun _ _ => true) (fun _ _ => true)
      RotationMap.arithmeticExpanderRotate expLabels)

/-- Stage 2 is polynomial-time. -/
@[fun_prop]
theorem isPolyTime_regularConnectedGraph :
    ComputableInPolyTime regularConnectedGraph
      (Graph.encoding encAlpTable) (Graph.encoding encAlpTable) := by
  let : FinEnum (ZMod 257) := FinEnum.ofEquiv (Fin 257) (ZMod.finEquiv 257).toEquiv.symm
  have hrot := RotationMap.polytime_arithmeticExpanderRotate (encFinEnum ExpLabel)
  have hpre : ComputableInPolyTime
      (Graph.preprocess (fun _ _ : Alp => true) (fun _ _ : Alp => true)
        RotationMap.arithmeticExpanderRotate expLabels)
      (Graph.encoding encAlpTable) (Graph.encoding (Graph.encDegreeReduceConstraint encAlpTable)) :=
    Graph.isPolyTime_preprocess _ _ _ _ hrot
  have hmapEdge : ComputableInPolyTime
      (fun d : Edge (Option (Bool × (Alp → Alp → Bool))) =>
        Edge.mk d.src d.dst (Graph.degreeReduceEval id d.constraint))
      (Edge.encoding (Graph.encDegreeReduceConstraint encAlpTable))
      (Edge.encoding encAlpTable) := by
    have heval : ComputableInPolyTime
        (fun c : Option (Bool × (Alp → Alp → Bool)) => Graph.degreeReduceEval id c)
        (Graph.encDegreeReduceConstraint encAlpTable) encAlpTable := .of_finite _
    exact Edge.isPolyTime_mk (Edge.isPolyTime_src .id') (Edge.isPolyTime_dst .id')
      (heval.comp (Edge.isPolyTime_constraint .id'))
  have hmap : ComputableInPolyTime
      (mapConstraints (Graph.degreeReduceEval id))
      (Graph.encoding (Graph.encDegreeReduceConstraint encAlpTable))
      (Graph.encoding encAlpTable) :=
    Graph.isPolyTime_mk (Graph.isPolyTime_vertices .id')
      (ComputableInPolyTime.mapWithInput (Graph.isPolyTime_edges .id')
        (hmapEdge.comp (.snd _ _)))
  exact hmap.comp hpre

/-- Edge count of `regularConnectedGraph g` equals that of `g.preprocess`. -/
theorem length_edges_regularConnectedGraph (g : Graph (Alp → Alp → Bool)) :
    (regularConnectedGraph g).edges.length =
      (g.preprocess (fun _ _ => true) (fun _ _ => true)
        RotationMap.arithmeticExpanderRotate expLabels).edges.length :=
  length_edges_mapConstraints _ _

/-- The interpreted constraint graph of `regularConnectedGraph g` equals that of `g.preprocess`. -/
theorem toGraph_regularConnectedGraph (g : Graph (Alp → Alp → Bool)) :
    (regularConnectedGraph g).toGraph id =
      ((g.preprocess (fun _ _ => true) (fun _ _ => true)
          RotationMap.arithmeticExpanderRotate expLabels).toGraph
        (Graph.degreeReduceEval id)).comap
        (finCongr (length_edges_regularConnectedGraph g)) :=
  toGraph_mapConstraints (Graph.degreeReduceEval id) id _

/-- Vertex count of `regularConnectedGraph g`. -/
theorem vertices_regularConnectedGraph (g : Graph (Alp → Alp → Bool)) :
    (regularConnectedGraph g).vertices = 2 * g.edges.length := by
  simp [regularConnectedGraph, mapConstraints]

/-- `regularConnectedGraph g` is well-formed. -/
theorem wellFormed_regularConnectedGraph (g : Graph (Alp → Alp → Bool)) :
    (regularConnectedGraph g).WellFormed := by
  have hwf := g.wellFormed_preprocess (fun _ _ => true) (fun _ _ => true)
    RotationMap.arithmeticExpander RotationMap.arithmeticExpanderRotate
    RotationMap.arithmeticExpanderRotate_eq expLabels
  intro d hd
  simp only [regularConnectedGraph, mapConstraints, List.mem_map] at hd
  obtain ⟨e, he, rfl⟩ := hd
  exact hwf e he

/-- Every constraint in `regularConnectedGraph g` is nonempty when every constraint in `g` is. -/
theorem nonempty_constraint_regularConnectedGraph {g : Graph (Alp → Alp → Bool)}
    (hne : ∀ d ∈ g.edges, ∃ a b : Alp, d.constraint a b = true) :
    ∀ d ∈ (regularConnectedGraph g).edges, ∃ a b : Alp, d.constraint a b = true := by
  intro d hd
  simp only [regularConnectedGraph, mapConstraints, List.mem_map] at hd
  obtain ⟨e, he, rfl⟩ := hd
  cases hc : e.constraint with
  | none => exact ⟨a0, a0, by simp [Graph.degreeReduceEval]⟩
  | some p =>
    rcases p with ⟨rev, c⟩
    have hc_ne : ∃ a b : Alp, c a b = true := by
      have hmem : e ∈ (g.preprocess (fun _ _ => true) (fun _ _ => true)
          RotationMap.arithmeticExpanderRotate expLabels).edges := he
      simp only [Graph.preprocess, Graph.addLoops, Graph.addTrivial, List.mem_append,
        List.mem_map] at hmem
      rcases hmem with (hdeg | htriv) | hloop
      · simp only [Graph.degreeReduce, List.mem_map] at hdeg
        obtain ⟨dart, -, heq⟩ := hdeg
        rw [← heq] at hc
        cases h2 : dart.2 with
        | none =>
          simp only [Graph.degreeReduceEdge, h2, Option.elim_none] at hc
          have hceq : c = (g.edgeAt (fun _ _ => true) dart.1.1).constraint := by
            simpa using congrArg Prod.snd (Option.some.inj hc.symm)
          rw [hceq]
          unfold Graph.edgeAt
          by_cases hlt : dart.1.1 < g.edges.length
          · rw [List.getD_eq_getElem _ _ hlt]
            exact hne _ (List.getElem_mem hlt)
          · rw [List.getD_eq_default _ _ (not_lt.mp hlt)]
            exact ⟨a0, a0, rfl⟩
        | some l =>
          simp [Graph.degreeReduceEdge, h2] at hc
      · obtain ⟨_, _, h_eq⟩ := htriv
        rw [← h_eq] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        rw [← hc.2]; exact ⟨a0, a0, rfl⟩
      · obtain ⟨_, _, h_eq⟩ := hloop
        rw [← h_eq] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        rw [← hc.2]; exact ⟨a0, a0, rfl⟩
    obtain ⟨a, b, hab⟩ := hc_ne
    cases rev
    · exact ⟨a, b, by simp [Graph.degreeReduceEval, hab]⟩
    · exact ⟨b, a, by simp [Graph.degreeReduceEval, hab]⟩

private lemma card_pre_labels (α : Type*) [Fintype α] :
    Fintype.card (((Unit ⊕ α) ⊕ α) ⊕ Unit) = 2 + 2 * Fintype.card α := by
  simp only [Fintype.card_sum, Fintype.card_unit]; omega

/-- Regularity (`d0`-in and `d0`-out) and connectedness of `regularConnectedGraph g`. -/
theorem regular_and_connected_regularConnectedGraph (g : Graph (Alp → Alp → Bool)) :
    (∀ v : Fin (regularConnectedGraph g).vertices,
      (regularConnectedGraph g).edges.countP (fun d => decide (d.src = v.val)) = d0 ∧
      (regularConnectedGraph g).edges.countP (fun d => decide (d.dst = v.val)) = d0) ∧
    (∀ x y : Fin (regularConnectedGraph g).vertices,
      Relation.ReflTransGen (fun u v : Fin (regularConnectedGraph g).vertices =>
        ∃ d ∈ (regularConnectedGraph g).edges, d.src = u.val ∧ d.dst = v.val) x y) := by
  classical
  let p := g.preprocess (fun _ _ => true) (fun _ _ => true)
    RotationMap.arithmeticExpanderRotate expLabels
  let R := g.regularPreprocess id (fun _ _ => true) RotationMap.arithmeticExpander
  obtain ⟨e, he⟩ := g.toGraph_preprocess id (fun _ _ => true) (fun _ _ => true)
    RotationMap.arithmeticExpander RotationMap.arithmeticExpanderRotate
    RotationMap.arithmeticExpanderRotate_eq (fun _ _ => rfl) expLabels
    nodup_expLabels mem_expLabels
  have hsrc_eq (i : Fin p.edges.length) :
      (p.edges.get i).src = Graph.halfEdgeNumber ((e i).1.1.val, (e i).1.2) :=
    src_eq_of_toGraph_eq he i
  have hdst_eq (i : Fin p.edges.length) :
      (p.edges.get i).dst = Graph.halfEdgeNumber
        ((R.graph.neighbor (e i).1 (e i).2).1.val, (R.graph.neighbor (e i).1 (e i).2).2) :=
    dst_eq_of_toGraph_eq he i
  have hcardD : Fintype.card (((Unit ⊕ ExpLabel) ⊕ ExpLabel) ⊕ Unit) = d0 := by
    rw [card_pre_labels ExpLabel, d0, expLabels, length_univList ExpLabel]
  have hhe_eq (q : Fin g.edges.length × Bool) (v : Fin (2 * g.edges.length)) :
      Graph.halfEdgeNumber (q.1.val, q.2) = v.val ↔
        q = (Graph.halfEdgeEquiv g.edges.length).symm v := by
    rw [← Graph.halfEdgeEquiv_val, ← Fin.ext_iff, Equiv.eq_symm_apply]
  have hcount_map (pred : Edge (Alp → Alp → Bool) → Bool)
      (q : Edge (Option (Bool × (Alp → Alp → Bool))) → Bool)
      (hpq : ∀ d, pred ⟨d.src, d.dst, Graph.degreeReduceEval id d.constraint⟩ = q d) :
      (regularConnectedGraph g).edges.countP pred =
        #{i : Fin p.edges.length | q (p.edges.get i) = true} := by
    change (p.edges.map fun d =>
        Edge.mk d.src d.dst (Graph.degreeReduceEval id d.constraint)).countP pred = _
    rw [List.countP_map]
    have hfn : (pred ∘ fun d => Edge.mk d.src d.dst (Graph.degreeReduceEval id d.constraint)) = q :=
      funext hpq
    rw [hfn]
    have hcf : ∀ (l : List (Edge (Option (Bool × (Alp → Alp → Bool))))),
        l.countP q = #{i : Fin l.length | q (l.get i) = true} := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.countP_cons, Finset.card_filter]
        have hsum : (∑ i : Fin (as.length + 1), if q ((a :: as).get i) = true then 1 else 0) =
            (if q a = true then 1 else 0) +
              ∑ i : Fin as.length, if q (as.get i) = true then 1 else 0 :=
          Fin.sum_univ_succ (f := fun i : Fin (as.length + 1) =>
            if q ((a :: as).get i) = true then 1 else 0)
        change List.countP q as + (if q a = true then 1 else 0) =
          ∑ i : Fin (as.length + 1), if q ((a :: as).get i) = true then 1 else 0
        rw [hsum, ← Finset.card_filter, ← ih]
        cases q a <;> simp [Nat.add_comm]
    exact hcf p.edges
  constructor
  · intro v
    let v' : Fin g.edges.length × Bool := (Graph.halfEdgeEquiv g.edges.length).symm v
    constructor
    · rw [hcount_map _ (fun d => decide (d.src = v.val)) (fun _ => rfl)]
      have hcard := card_filter_equiv_fst_eq e v'
        (fun i : Fin p.edges.length => decide ((p.edges.get i).src = v.val) = true)
        (fun i => by rw [decide_eq_true_eq, hsrc_eq]; exact hhe_eq _ v)
      exact hcard.trans hcardD
    · rw [hcount_map _ (fun d => decide (d.dst = v.val)) (fun _ => rfl)]
      let eRot := e.trans (Equiv.ofBijective R.graph.rot R.graph.rot_involutive.bijective)
      have hcard := card_filter_equiv_fst_eq eRot v'
        (fun i : Fin p.edges.length => decide ((p.edges.get i).dst = v.val) = true)
        (fun i => by
          rw [decide_eq_true_eq, hdst_eq]
          exact hhe_eq (R.graph.neighbor (e i).1 (e i).2) v)
      exact hcard.trans hcardD
  · have hspec_le : R.graph.spectralExpansion ≤
        1 - (1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * (Fintype.card ExpLabel : ℝ) /
          (2 * (Fintype.card ExpLabel : ℝ) + 2) :=
      g.spectralExpansion_regularPreprocess_le id (fun _ _ => true)
        RotationMap.arithmeticExpander (1 - 9 / (400 * (257 : ℝ) ^ 16))
        RotationMap.spectralExpansion_arithmeticExpander_le
    have hcard_pos : (0 : ℝ) < (Fintype.card ExpLabel : ℝ) := by
      have : Fintype.card ExpLabel = 2 * 257 ^ 12 :=
        RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm
      rw [this]; positivity
    have hspec_lt : R.graph.spectralExpansion < 1 := by
      have hfrac_pos : 0 < (1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * (Fintype.card ExpLabel : ℝ) /
          (2 * (Fintype.card ExpLabel : ℝ) + 2) := by positivity
      linarith
    have hconn := rotationMap_connected_of_spectralExpansion_lt_one R.graph hspec_lt
    intro x y
    have hpath := hconn ((Graph.halfEdgeEquiv g.edges.length).symm x)
      ((Graph.halfEdgeEquiv g.edges.length).symm y)
    have hlift : ∀ a b : Fin g.edges.length × Bool,
        Relation.ReflTransGen (fun u v => ∃ d, R.graph.neighbor u d = v) a b →
        Relation.ReflTransGen (fun u v : Fin (regularConnectedGraph g).vertices =>
          ∃ d ∈ (regularConnectedGraph g).edges, d.src = u.val ∧ d.dst = v.val)
          (Graph.halfEdgeEquiv g.edges.length a) (Graph.halfEdgeEquiv g.edges.length b) := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | @tail b₁ _ _ hstep ih =>
        obtain ⟨l, rfl⟩ := hstep
        refine ih.tail ?_
        let i := e.symm (b₁, l)
        refine ⟨⟨(p.edges.get i).src, (p.edges.get i).dst,
          Graph.degreeReduceEval id (p.edges.get i).constraint⟩, ?_, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨p.edges.get i, List.get_mem _ _, rfl⟩
        · simp only [hsrc_eq, i, Equiv.apply_symm_apply, Graph.halfEdgeEquiv_val]
        · simp only [hdst_eq, i, Equiv.apply_symm_apply, Graph.halfEdgeEquiv_val]
    have hx' : (Graph.halfEdgeEquiv g.edges.length) ((Graph.halfEdgeEquiv g.edges.length).symm x) =
        x := Equiv.apply_symm_apply _ x
    have hy' : (Graph.halfEdgeEquiv g.edges.length) ((Graph.halfEdgeEquiv g.edges.length).symm y) =
        y := Equiv.apply_symm_apply _ y
    have hres := hlift _ _ hpath
    rw [hx', hy'] at hres
    exact hres

/-- `regularConnectedGraph` preserves satisfiability. -/
theorem satisfiable_regularConnectedGraph_iff (g : Graph (Alp → Alp → Bool)) :
    ((regularConnectedGraph g).toGraph id).Satisfiable ↔ (g.toGraph id).Satisfiable := by
  rw [toGraph_regularConnectedGraph,
    ConstraintGraph.satisfiable_comap_iff _ (finCongr _).surjective]
  have hne : Nonempty ExpLabel := by
    have : 0 < Fintype.card ExpLabel := by
      rw [RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm]
      positivity
    exact Fintype.card_pos_iff.mp this
  exact g.satisfiable_preprocess_iff id (fun _ _ => true) (fun _ _ => true)
    RotationMap.arithmeticExpander RotationMap.arithmeticExpanderRotate
    RotationMap.arithmeticExpanderRotate_eq (fun _ _ => rfl) expLabels
    nodup_expLabels mem_expLabels (1 - 9 / (400 * (257 : ℝ) ^ 16))
    RotationMap.spectralExpansion_arithmeticExpander_le
    (by norm_num)

/-- Positive retention constant of `regularConnectedGraph`. -/
noncomputable def cPre : ℝ :=
  min 1 ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * (Fintype.card ExpLabel : ℝ)) /
    (4 * (1 + (Fintype.card ExpLabel : ℝ)))

/-- `cPre` is strictly positive. -/
theorem cPre_pos : 0 < cPre := by
  unfold cPre
  have hcard : Fintype.card ExpLabel = 2 * 257 ^ 12 :=
    RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm
  rw [hcard]
  have hnum : 0 < min (1 : ℝ) ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) *
      ((2 * 257 ^ 12 : ℕ) : ℝ)) := lt_min (by norm_num) (by positivity)
  positivity

/-- `cPre` is at most `1`. -/
theorem cPre_le_one : cPre ≤ 1 := by
  unfold cPre
  have h1 : min (1 : ℝ) ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) *
      (Fintype.card ExpLabel : ℝ)) ≤ 1 := min_le_left _ _
  have h2 : (4 : ℝ) ≤ 4 * (1 + (Fintype.card ExpLabel : ℝ)) := by
    have : (0 : ℝ) ≤ Fintype.card ExpLabel := Nat.cast_nonneg _
    linarith
  rw [div_le_one (by positivity)]
  linarith

/-- Soundness retention of `regularConnectedGraph`. -/
theorem cPre_mul_unsatVal_le_regularConnectedGraph (g : Graph (Alp → Alp → Bool)) :
    cPre * (g.toGraph id).unsatVal ≤ ((regularConnectedGraph g).toGraph id).unsatVal := by
  rw [toGraph_regularConnectedGraph, ConstraintGraph.unsatVal_comap_equiv]
  exact g.le_unsatVal_preprocess id (fun _ _ => true) (fun _ _ => true)
    RotationMap.arithmeticExpander RotationMap.arithmeticExpanderRotate
    RotationMap.arithmeticExpanderRotate_eq (fun _ _ => rfl) expLabels
    nodup_expLabels mem_expLabels (1 - 9 / (400 * (257 : ℝ) ^ 16))
    RotationMap.spectralExpansion_arithmeticExpander_le

/-! ### Stage 3: Loopless regular connected vertex-doubling `doubleEq` -/

/-- The 4 edges emitted by `doubleEq` for one edge `d`. -/
def doubleEqBlock (d : Edge (Alp → Alp → Bool)) : List (Edge (Alp → Alp → Bool)) :=
  let eqC : Alp → Alp → Bool := fun a b => decide (a = b)
  [⟨2 * d.src, 2 * d.dst + 1, d.constraint⟩,
   ⟨2 * d.src + 1, 2 * d.dst, d.constraint⟩,
   ⟨2 * d.dst, 2 * d.dst + 1, eqC⟩,
   ⟨2 * d.dst + 1, 2 * d.dst, eqC⟩]

/-- Stage 3: double every vertex `u` into `(2u, 2u + 1)` with cross-edges and equality edges. -/
def doubleEq (g : Graph (Alp → Alp → Bool)) : Graph (Alp → Alp → Bool) :=
  ⟨2 * g.vertices, g.edges.flatMap doubleEqBlock⟩

/-- Stage 3 is polynomial-time. -/
@[fun_prop]
theorem isPolyTime_doubleEq :
    ComputableInPolyTime doubleEq (Graph.encoding encAlpTable) (Graph.encoding encAlpTable) := by
  have h2 (f : Edge (Alp → Alp → Bool) → ℕ)
      (hf : ComputableInPolyTime f (Edge.encoding encAlpTable) encUnary) :
      ComputableInPolyTime (fun d => 2 * f d) (Edge.encoding encAlpTable) encUnary := by
    have : (fun d => 2 * f d) = fun d => f d + f d := funext fun d => by omega
    rw [this]; exact ComputableInPolyTime.unary_add' hf hf
  have hs := Edge.isPolyTime_src (enc := encAlpTable) .id'
  have hd := Edge.isPolyTime_dst (enc := encAlpTable) .id'
  have hc := Edge.isPolyTime_constraint (enc := encAlpTable) .id'
  have h2s := h2 _ hs
  have h2d := h2 _ hd
  have h2s1 := ComputableInPolyTime.unary_add' h2s (.const 1)
  have h2d1 := ComputableInPolyTime.unary_add' h2d (.const 1)
  have heq : ComputableInPolyTime (fun _ : Edge (Alp → Alp → Bool) =>
      fun a b : Alp => decide (a = b)) (Edge.encoding encAlpTable) encAlpTable := .const _
  have he1 := Edge.isPolyTime_mk h2s h2d1 hc
  have he2 := Edge.isPolyTime_mk h2s1 h2d hc
  have he3 := Edge.isPolyTime_mk h2d h2d1 heq
  have he4 := Edge.isPolyTime_mk h2d1 h2d heq
  have hblk : ComputableInPolyTime doubleEqBlock (Edge.encoding encAlpTable)
      (encList (Edge.encoding encAlpTable)) := by
    unfold doubleEqBlock
    exact ComputableInPolyTime.cons' he1
      (ComputableInPolyTime.cons' he2
        (ComputableInPolyTime.cons' he3
          (ComputableInPolyTime.cons' he4 (.const []))))
  have hv : ComputableInPolyTime (fun g : Graph (Alp → Alp → Bool) => 2 * g.vertices)
      (Graph.encoding encAlpTable) encUnary := by
    have : (fun g : Graph (Alp → Alp → Bool) => 2 * g.vertices) =
        fun g => g.vertices + g.vertices := funext fun g => by omega
    rw [this]
    exact ComputableInPolyTime.unary_add' (Graph.isPolyTime_vertices .id')
      (Graph.isPolyTime_vertices .id')
  exact Graph.isPolyTime_mk hv
    (ComputableInPolyTime.flatMapWithInput (Graph.isPolyTime_edges .id')
      (hblk.comp (.snd _ _)))

/-- Vertex count of `doubleEq g` is `2 * g.vertices`. -/
theorem vertices_doubleEq (g : Graph (Alp → Alp → Bool)) :
    (doubleEq g).vertices = 2 * g.vertices := by rfl

/-- Edge count of `doubleEq g` is `4 * g.edges.length`. -/
theorem length_edges_doubleEq (g : Graph (Alp → Alp → Bool)) :
    (doubleEq g).edges.length = 4 * g.edges.length := by
  simp [doubleEq, doubleEqBlock, List.length_flatMap, List.map_const', List.sum_replicate,
    Nat.mul_comm]

/-- `doubleEq g` is well-formed when `g` is well-formed. -/
theorem wellFormed_doubleEq {g : Graph (Alp → Alp → Bool)} (hg : g.WellFormed) :
    (doubleEq g).WellFormed := by
  intro d hd
  simp only [doubleEq, List.mem_flatMap, doubleEqBlock, List.mem_cons, List.not_mem_nil,
    or_false] at hd
  obtain ⟨e, he, hmem⟩ := hd
  obtain ⟨hs, ht⟩ := hg e he
  rcases hmem with rfl | rfl | rfl | rfl <;> (dsimp only [doubleEq]; omega)

/-- `doubleEq g` is always loopless. -/
theorem isLoopless_doubleEq (g : Graph (Alp → Alp → Bool)) : (doubleEq g).IsLoopless := by
  intro d hd
  simp only [doubleEq, List.mem_flatMap, doubleEqBlock, List.mem_cons, List.not_mem_nil,
    or_false] at hd
  obtain ⟨e, -, hmem⟩ := hd
  rcases hmem with rfl | rfl | rfl | rfl <;> (dsimp only; omega)

/-- Every edge of `doubleEq g` has a nonempty constraint when `g` does. -/
theorem nonempty_constraint_doubleEq {g : Graph (Alp → Alp → Bool)}
    (hne : ∀ d ∈ g.edges, ∃ a b : Alp, d.constraint a b = true) :
    ∀ d ∈ (doubleEq g).edges, ∃ a b : Alp, d.constraint a b = true := by
  intro d hd
  simp only [doubleEq, List.mem_flatMap, doubleEqBlock, List.mem_cons, List.not_mem_nil,
    or_false] at hd
  obtain ⟨e, he, hmem⟩ := hd
  rcases hmem with rfl | rfl | rfl | rfl
  · exact hne e he
  · exact hne e he
  · exact ⟨a0, a0, by simp⟩
  · exact ⟨a0, a0, by simp⟩

private lemma list_map_add_sum {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- `doubleEq g` is `2 * deg`-regular (both in and out) when `g` is `deg`-regular. -/
theorem regular_doubleEq {g : Graph (Alp → Alp → Bool)} {deg : ℕ}
    (hreg : ∀ v : Fin g.vertices,
      g.edges.countP (fun d => decide (d.src = v.val)) = deg ∧
      g.edges.countP (fun d => decide (d.dst = v.val)) = deg) :
    ∀ v : Fin (doubleEq g).vertices,
      (doubleEq g).edges.countP (fun d => decide (d.src = v.val)) = 2 * deg ∧
      (doubleEq g).edges.countP (fun d => decide (d.dst = v.val)) = 2 * deg := by
  intro v
  have hv_half : v.val / 2 < g.vertices := by
    have := v.2; change v.val < 2 * g.vertices at this; omega
  let u : Fin g.vertices := ⟨v.val / 2, hv_half⟩
  obtain ⟨hout, hin⟩ := hreg u
  have hmod : v.val = 2 * u.val ∨ v.val = 2 * u.val + 1 := by
    have : v.val % 2 = 0 ∨ v.val % 2 = 1 := by omega
    rcases this with h0 | h1
    · left; change v.val = 2 * (v.val / 2); omega
    · right; change v.val = 2 * (v.val / 2) + 1; omega
  have hcount_flat (p : Edge (Alp → Alp → Bool) → Bool) :
      (doubleEq g).edges.countP p = (g.edges.map fun d => (doubleEqBlock d).countP p).sum := by
    simp [doubleEq, List.countP_flatMap, Function.comp_def]
  have hsum_ind (q : Edge (Alp → Alp → Bool) → Bool) :
      (g.edges.map fun d => if q d then 1 else 0).sum = g.edges.countP q := by
    induction g.edges with
    | nil => simp
    | cons a as ih => cases q a <;> simp [List.countP_cons, ih, Nat.add_comm]
  constructor
  · rw [hcount_flat]
    rcases hmod with hev | hod
    · have hpt (d : Edge (Alp → Alp → Bool)) :
          (doubleEqBlock d).countP (fun e => decide (e.src = v.val)) =
            (if decide (d.src = u.val) then 1 else 0) +
              (if decide (d.dst = u.val) then 1 else 0) := by
        simp only [doubleEqBlock, List.countP_cons, List.countP_nil, hev]
        have h1 : (2 * d.src = 2 * u.val) ↔ d.src = u.val := by omega
        have h2 : ¬(2 * d.src + 1 = 2 * u.val) := by omega
        have h3 : (2 * d.dst = 2 * u.val) ↔ d.dst = u.val := by omega
        have h4 : ¬(2 * d.dst + 1 = 2 * u.val) := by omega
        simp only [h1, h2, h3, h4, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      simp_rw [hpt]
      rw [list_map_add_sum, hsum_ind, hsum_ind, hout, hin]; omega
    · have hpt (d : Edge (Alp → Alp → Bool)) :
          (doubleEqBlock d).countP (fun e => decide (e.src = v.val)) =
            (if decide (d.src = u.val) then 1 else 0) +
              (if decide (d.dst = u.val) then 1 else 0) := by
        simp only [doubleEqBlock, List.countP_cons, List.countP_nil, hod]
        have h1 : ¬(2 * d.src = 2 * u.val + 1) := by omega
        have h2 : (2 * d.src + 1 = 2 * u.val + 1) ↔ d.src = u.val := by omega
        have h3 : ¬(2 * d.dst = 2 * u.val + 1) := by omega
        have h4 : (2 * d.dst + 1 = 2 * u.val + 1) ↔ d.dst = u.val := by omega
        simp only [h1, h2, h3, h4, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      simp_rw [hpt]
      rw [list_map_add_sum, hsum_ind, hsum_ind, hout, hin]; omega
  · rw [hcount_flat]
    rcases hmod with hev | hod
    · have hpt (d : Edge (Alp → Alp → Bool)) :
          (doubleEqBlock d).countP (fun e => decide (e.dst = v.val)) =
            (if decide (d.dst = u.val) then 1 else 0) +
              (if decide (d.dst = u.val) then 1 else 0) := by
        simp only [doubleEqBlock, List.countP_cons, List.countP_nil, hev]
        have h1 : ¬(2 * d.dst + 1 = 2 * u.val) := by omega
        have h2 : (2 * d.dst = 2 * u.val) ↔ d.dst = u.val := by omega
        simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      simp_rw [hpt]
      rw [list_map_add_sum, hsum_ind, hin]; omega
    · have hpt (d : Edge (Alp → Alp → Bool)) :
          (doubleEqBlock d).countP (fun e => decide (e.dst = v.val)) =
            (if decide (d.dst = u.val) then 1 else 0) +
              (if decide (d.dst = u.val) then 1 else 0) := by
        simp only [doubleEqBlock, List.countP_cons, List.countP_nil, hod]
        have h1 : (2 * d.dst + 1 = 2 * u.val + 1) ↔ d.dst = u.val := by omega
        have h2 : ¬(2 * d.dst = 2 * u.val + 1) := by omega
        simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      simp_rw [hpt]
      rw [list_map_add_sum, hsum_ind, hin]; omega

/-- `doubleEq g` is connected when `g` is regular (with `deg > 0`) and connected. -/
theorem connected_doubleEq {g : Graph (Alp → Alp → Bool)} {deg : ℕ} (hdeg : 0 < deg)
    (hreg : ∀ v : Fin g.vertices,
      g.edges.countP (fun d => decide (d.src = v.val)) = deg ∧
      g.edges.countP (fun d => decide (d.dst = v.val)) = deg)
    (hconn : ∀ x y : Fin g.vertices,
      Relation.ReflTransGen (fun u v : Fin g.vertices =>
        ∃ d ∈ g.edges, d.src = u.val ∧ d.dst = v.val) x y) :
    ∀ x y : Fin (doubleEq g).vertices,
      Relation.ReflTransGen (fun u v : Fin (doubleEq g).vertices =>
        ∃ d ∈ (doubleEq g).edges,
          (d.src = u.val ∧ d.dst = v.val) ∨ (d.src = v.val ∧ d.dst = u.val)) x y := by
  let AdjH : Fin (doubleEq g).vertices → Fin (doubleEq g).vertices → Prop :=
    fun u v => ∃ d ∈ (doubleEq g).edges,
      (d.src = u.val ∧ d.dst = v.val) ∨ (d.src = v.val ∧ d.dst = u.val)
  let mkEven : Fin g.vertices → Fin (doubleEq g).vertices :=
    fun u => ⟨2 * u.val, by change 2 * u.val < 2 * g.vertices; omega⟩
  let mkOdd : Fin g.vertices → Fin (doubleEq g).vertices :=
    fun u => ⟨2 * u.val + 1, by change 2 * u.val + 1 < 2 * g.vertices; omega⟩
  have hpair (u : Fin g.vertices) : AdjH (mkEven u) (mkOdd u) := by
    have hin : 0 < g.edges.countP (fun d => decide (d.dst = u.val)) := by
      rw [(hreg u).2]; exact hdeg
    obtain ⟨d, hd, hdst⟩ := List.countP_pos_iff.mp hin
    have hdst' : d.dst = u.val := of_decide_eq_true hdst
    refine ⟨⟨2 * d.dst, 2 * d.dst + 1, fun a b => decide (a = b)⟩,
      List.mem_flatMap.mpr ⟨d, hd, by simp [doubleEqBlock]⟩, Or.inl ⟨?_, ?_⟩⟩
    · change 2 * d.dst = 2 * u.val; omega
    · change 2 * d.dst + 1 = 2 * u.val + 1; omega
  have hstep (u v : Fin g.vertices) (d : Edge (Alp → Alp → Bool)) (hd : d ∈ g.edges)
      (hs : d.src = u.val) (ht : d.dst = v.val) :
      Relation.ReflTransGen AdjH (mkEven u) (mkEven v) := by
    have h1 : AdjH (mkEven u) (mkOdd v) := by
      refine ⟨⟨2 * d.src, 2 * d.dst + 1, d.constraint⟩,
        List.mem_flatMap.mpr ⟨d, hd, by simp [doubleEqBlock]⟩, Or.inl ⟨?_, ?_⟩⟩
      · change 2 * d.src = 2 * u.val; omega
      · change 2 * d.dst + 1 = 2 * v.val + 1; omega
    have h2 : AdjH (mkOdd v) (mkEven v) := by
      obtain ⟨e, he, hlr⟩ := hpair v
      exact ⟨e, he, hlr.symm⟩
    exact (Relation.ReflTransGen.single h1).tail h2
  have heven (u v : Fin g.vertices) : Relation.ReflTransGen AdjH (mkEven u) (mkEven v) := by
    induction hconn u v with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨d, hd, hs, ht⟩ := h
      exact ih.trans (hstep _ _ d hd hs ht)
  have hhalf (x : Fin (doubleEq g).vertices) : x.val / 2 < g.vertices := by
    have := x.2; change x.val < 2 * g.vertices at this; omega
  have htoEven (x : Fin (doubleEq g).vertices) :
      Relation.ReflTransGen AdjH x (mkEven ⟨x.val / 2, hhalf x⟩) := by
    let u : Fin g.vertices := ⟨x.val / 2, hhalf x⟩
    change Relation.ReflTransGen AdjH x (mkEven u)
    by_cases hpar : x.val % 2 = 0
    · have hEq : x = mkEven u := Fin.ext (by change x.val = 2 * (x.val / 2); omega)
      rw [hEq]
    · have hEq : x = mkOdd u := Fin.ext (by change x.val = 2 * (x.val / 2) + 1; omega)
      rw [hEq]
      obtain ⟨e, he, hlr⟩ := hpair u
      exact Relation.ReflTransGen.single ⟨e, he, hlr.symm⟩
  have hfromEven (y : Fin (doubleEq g).vertices) :
      Relation.ReflTransGen AdjH (mkEven ⟨y.val / 2, hhalf y⟩) y := by
    let u : Fin g.vertices := ⟨y.val / 2, hhalf y⟩
    change Relation.ReflTransGen AdjH (mkEven u) y
    by_cases hpar : y.val % 2 = 0
    · have hEq : y = mkEven u := Fin.ext (by change y.val = 2 * (y.val / 2); omega)
      rw [hEq]
    · have hEq : y = mkOdd u := Fin.ext (by change y.val = 2 * (y.val / 2) + 1; omega)
      rw [hEq]
      exact Relation.ReflTransGen.single (hpair u)
  intro x y
  exact ((htoEven x).trans (heven ⟨x.val / 2, hhalf x⟩ ⟨y.val / 2, hhalf y⟩)).trans (hfromEven y)

/-- `doubleEq` preserves satisfiability. -/
theorem satisfiable_doubleEq_of_satisfiable {g : Graph (Alp → Alp → Bool)}
    (hsat : (g.toGraph id).Satisfiable) :
    ((doubleEq g).toGraph id).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hsat
  refine ⟨fun v => σ (v / 2), fun i => ?_⟩
  have hmem := List.get_mem (doubleEq g).edges i
  simp only [doubleEq, List.mem_flatMap, doubleEqBlock, List.mem_cons, List.not_mem_nil,
    or_false] at hmem
  obtain ⟨e, he, hcase⟩ := hmem
  obtain ⟨j, rfl⟩ := List.get_of_mem he
  have hsat_j := hσ j
  simp only [ConstraintGraph.Satisfies, Graph.toGraph, id_eq] at hsat_j ⊢
  dsimp only [doubleEq]
  rcases hcase with h | h | h | h
  all_goals
    rw [h]
    dsimp only
    simp only [show 2 * (g.edges.get j).src / 2 = (g.edges.get j).src by omega,
      show (2 * (g.edges.get j).dst + 1) / 2 = (g.edges.get j).dst by omega,
      show (2 * (g.edges.get j).src + 1) / 2 = (g.edges.get j).src by omega,
      show 2 * (g.edges.get j).dst / 2 = (g.edges.get j).dst by omega,
      hsat_j, decide_true]

/-- `doubleEq` loses at most a factor of `4` in `unsatVal`. -/
theorem quarter_unsatVal_le_doubleEq (g : Graph (Alp → Alp → Bool)) :
    (g.toGraph id).unsatVal / 4 ≤ ((doubleEq g).toGraph id).unsatVal := by
  rcases Nat.eq_zero_or_pos g.edges.length with h0 | hpos
  · have : IsEmpty (Fin g.edges.length) := ⟨fun i => absurd i.2 (by omega)⟩
    rw [(g.toGraph id).unsatVal_of_isEmpty, zero_div]
    exact ((doubleEq g).toGraph id).unsatVal_nonneg
  rw [ConstraintGraph.le_unsatVal_iff]
  intro τ
  let σ : ℕ → Alp := fun u => τ (2 * u)
  have hle : (g.toGraph id).unsatVal ≤ (g.toGraph id).unsatFrac σ :=
    (g.toGraph id).unsatVal_le σ
  refine le_trans (div_le_div_of_nonneg_right hle (by norm_num)) ?_
  rw [Graph.unsatFrac_toGraph, Graph.unsatFrac_toGraph, length_edges_doubleEq]
  have hcnt : g.edges.countP (fun d => !d.constraint (σ d.src) (σ d.dst)) ≤
      (doubleEq g).edges.countP (fun d => !d.constraint (τ d.src) (τ d.dst)) := by
    rw [doubleEq, List.countP_flatMap]
    induction g.edges with
    | nil => simp
    | cons d ds ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons, Function.comp_apply]
      have h1 : (if !d.constraint (σ d.src) (σ d.dst) then 1 else 0) ≤
          (doubleEqBlock d).countP (fun e => !e.constraint (τ e.src) (τ e.dst)) := by
        simp only [doubleEqBlock, List.countP_cons, List.countP_nil, σ]
        by_cases heq : τ (2 * d.dst) = τ (2 * d.dst + 1)
        · by_cases hc : d.constraint (τ (2 * d.src)) (τ (2 * d.dst)) = true
          · simp [hc]
          · have hc' : d.constraint (τ (2 * d.src)) (τ (2 * d.dst + 1)) = false := by
              rw [← heq]; exact Bool.eq_false_iff.mpr hc
            simp [hc, hc']
        · have hne : decide (τ (2 * d.dst) = τ (2 * d.dst + 1)) = false :=
            decide_eq_false heq
          simp only [hne, Bool.not_false, ↓reduceIte]
          split_ifs <;> omega
      omega
  have hm : (0 : ℝ) < g.edges.length := by exact_mod_cast hpos
  have hcnt' : (g.edges.countP (fun d => !d.constraint (σ d.src) (σ d.dst)) : ℝ) ≤
      ((doubleEq g).edges.countP (fun d => !d.constraint (τ d.src) (τ d.dst)) : ℝ) := by
    exact_mod_cast hcnt
  push_cast
  rw [div_div, mul_comm (g.edges.length : ℝ) 4]
  exact div_le_div_of_nonneg_right hcnt' (by positivity)


end SLCStage

end Papers.lipics_itcs_2022_22
